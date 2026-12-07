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
public import Papers.arxiv_2603_09735.CentralizedMWF
public import Papers.arxiv_2603_09735.DiscoveryAndInvariance
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Optimality of the Distributed Multichannel Wiener Filter (Theorem 1 & Algorithm 1)

Proof of Theorem 1 and periodic-discovery optimality of Algorithm 1 for the distributed
multichannel Wiener filter (dMWF) in arbitrary partially overlapping desired subspace (PODS)
wireless acoustic sensor networks, following Didier et al., *Distributed Multichannel Wiener
Filtering for Wireless Acoustic Sensor Networks* (`arXiv:2603.09735v2`).

## Main declarations

* `Papers.arxiv_2603_09735.WASNModel.Gamma`,
  `Papers.arxiv_2603_09735.WASNModel.X_central`,
  `Papers.arxiv_2603_09735.WASNModel.R_yy_inv_woodbury`,
  `Papers.arxiv_2603_09735.WASNModel.R_ss_eq_shared_add_unshared`,
  `Papers.arxiv_2603_09735.WASNModel.M_central`,
  `Papers.arxiv_2603_09735.WASNModel.M_reduced`,
  `Papers.arxiv_2603_09735.WASNModel.centralizedMWF_remote_block`: Woodbury expansion of
  $\mathbf{R}_{\mathbf{yy}}^{-1}$ and block factorization of the remote centralized MWF subblocks
  $\hat{\mathbf{W}}_{kq} = \boldsymbol{\Gamma}_q \underline{\mathring{\mathbf{C}}}_q
  \underline{\mathbf{M}}_{kq}$ for $q \neq k$.
* `Papers.arxiv_2603_09735.WASNModel.M_fusion`,
  `Papers.arxiv_2603_09735.WASNModel.fusionMatrix_eq_woodbury`,
  `Papers.arxiv_2603_09735.WASNModel.isUnit_M_fusion`: Woodbury factorization
  $\overline{\mathbf{P}}_q = \boldsymbol{\Gamma}_q \underline{\mathring{\mathbf{C}}}_q
  \underline{\mathbf{M}}_{qq}$ with invertible $\underline{\mathbf{M}}_{qq}$.
* `Papers.arxiv_2603_09735.WASNModel.Wtilde_opt`,
  `Papers.arxiv_2603_09735.WASNModel.liftMatrix_fusion_mul_opt`,
  `Papers.arxiv_2603_09735.WASNModel.dmwfEstFilter_eq_opt`,
  `Papers.arxiv_2603_09735.WASNModel.theorem1_dmwf_optimality`: exact reconstruction of the
  centralized MWF filter, signal estimate, and LMMSE objective (Theorem 1).
* `Papers.arxiv_2603_09735.alg1FusionMatrix`,
  `Papers.arxiv_2603_09735.alg1_periodic_dmwf_optimal`: periodic discovery Algorithm 1 and
  optimality at discovery steps and across static segments.

## Source correspondence

* `pd_dmwf2025.tex` Section III.D (`\label{subsec:dmwf_optimality}`, Algorithm 1 `\label{alg:dmwf}`
  lines 612–643, and Theorem 1 line 645) and Appendix A (`\label{app:dmwf_opt}`, lines 898–1082).

## Formalization notes

* In `pd_dmwf2025.tex` (`arXiv:2603.09735v2`, Appendix A, line 970 and `\label{eq:hWk_GamCMk}` at
  lines 982–984), the derivation states that the unshared speech term
  $(\boldsymbol{\Gamma} - \boldsymbol{\Gamma}\mathring{\mathbf{C}}\mathbf{X}^{-1}
  \mathring{\mathbf{C}}^{\mathrm{H}}\boldsymbol{\Gamma})\dot{\mathbf{C}}
  \mathbf{R}_{\mathbf{ss},\mathrm{ext}}^{\mathrm{lat}}\dot{\mathbf{C}}^{\mathrm{H}}\mathbf{E}_k$
  affects only $\hat{\mathbf{W}}_{kk}$. In a general PODS scenario with a local-only speech source
  at node $k$ not orthogonal to shared sources at node $k$ under $\boldsymbol{\Gamma}_k$, the
  cross-term $-\boldsymbol{\Gamma}_q\mathring{\mathbf{C}}_q\mathbf{X}^{-1}\mathring{\mathbf{C}}
  ^{\mathrm{H}}\boldsymbol{\Gamma}\dot{\mathbf{C}}
  \mathbf{R}_{\mathbf{ss},\mathrm{ext}}^{\mathrm{lat}}\dot{\mathbf{C}}^{\mathrm{H}}\mathbf{E}_k$
  is nonzero at $q \neq k$, as verified by `erratumEq45_counterexample`. Including this term in
  `WASNModel.M_central` gives exact equality.
* In `pd_dmwf2025.tex` (`arXiv:2603.09735v2`, Appendix A line 1038 and Section III.D Theorem 1,
  line 645), invertibility of $\underline{\mathbf{M}}_{qq}$ and centralized equivalence of dMWF
  require `WASNModel.DiscoveryNonDegen`; see `Papers.arxiv_2603_09735.DiscoveryCounterexamples`
  and `README.md` (`## Formalization Notes`).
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

private theorem R_ss_ext_lat_def :
    mod.R_ss_ext_lat = Matrix.fromBlocks mod.R_ss_lat 0 0 0 := rfl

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

private theorem R_yd_def (k : Fin K) :
    mod.R_yd k = mod.R_ss * centralDesiredSel cfg k := rfl

private theorem R_yy_local_def (q : Fin K) :
    mod.R_yy_local q = localSteering mod.A mod.B q * mod.R_xx_lat *
      (localSteering mod.A mod.B q)ᴴ + mod.selfNoiseCov q := rfl

private theorem R_ydot_local_def (q : Fin K) :
    mod.R_ydot_local q = unsharedLocalSteering cfg mod.A mod.B q * mod.R_xx_lat *
      (unsharedLocalSteering cfg mod.A mod.B q)ᴴ + mod.selfNoiseCov q := rfl

private theorem centralizedMWF_def (k : Fin K) :
    mod.centralizedMWF k = mod.R_yy⁻¹ * mod.R_yd k := rfl

private theorem R_ytilde_ytilde_def
    (P : ∀ q : Fin K, Matrix (Fin (cfg.M q)) (Fin (numShared cfg q)) ℂ) (k : Fin K) :
    mod.R_ytilde_ytilde P k = (liftMatrix cfg P k)ᴴ * mod.R_yy * liftMatrix cfg P k := rfl

private theorem R_ytilde_d_def
    (P : ∀ q : Fin K, Matrix (Fin (cfg.M q)) (Fin (numShared cfg q)) ℂ) (k : Fin K) :
    mod.R_ytilde_d P k = (liftMatrix cfg P k)ᴴ * mod.R_yd k := rfl

private theorem networkWideFilter_def
    (P : ∀ q : Fin K, Matrix (Fin (cfg.M q)) (Fin (numShared cfg q)) ℂ) (k : Fin K) :
    mod.networkWideFilter P k = liftMatrix cfg P k * mod.dmwfEstFilter P k := rfl

private lemma isUnit_det {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : IsUnit M) : IsUnit M.det :=
  (Matrix.isUnit_iff_isUnit_det M).mp hM

private lemma R_xx_lat_apply_ne {j₁ j₂ : SourceIdx cfg} (h : j₁ ≠ j₂) :
    mod.R_xx_lat j₁ j₂ = 0 := by
  cases j₁ <;> cases j₂ <;> simp_all [R_xx_lat_def, R_ss_lat_def, R_nn_lat_def]

private lemma R_ss_ext_lat_apply_ne {j₁ j₂ : SourceIdx cfg} (h : j₁ ≠ j₂) :
    mod.R_ss_ext_lat j₁ j₂ = 0 := by
  cases j₁ <;> cases j₂ <;> simp_all [R_ss_ext_lat_def, R_ss_lat_def]

private lemma R_ss_ext_lat_isHermitian : mod.R_ss_ext_lat.IsHermitian := by
  ext j₁ j₂
  cases j₁ <;> cases j₂ <;>
    simp only [Matrix.conjTranspose_apply, R_ss_ext_lat_def, R_ss_lat_def,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, star_zero, Matrix.diagonal_apply]
  split_ifs with h1 h2 h3
  · subst h1; simp
  · exact absurd h1.symm h2
  · exact absurd h3.symm h1
  · simp

private lemma shared_mul_star_unshared_eq_zero (q₁ q₂ : Fin K)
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

private lemma blockDiagonal'_mul_apply
    (D : ∀ q : Fin K, Matrix (Fin (cfg.M q)) (Fin (cfg.M q)) ℂ)
    {N : Type*} (W : Matrix (SensorIdx cfg) N ℂ)
    (q : Fin K) (m : Fin (cfg.M q)) (c : N) :
    (Matrix.blockDiagonal' D * W) ⟨q, m⟩ c =
      ∑ m' : Fin (cfg.M q), D q m m' * W ⟨q, m'⟩ c := by
  simp only [Matrix.mul_apply, Fintype.sum_sigma, Matrix.blockDiagonal'_apply]
  rw [Finset.sum_eq_single q]
  · simp [cast_eq]
  · intro q' _ hq'
    simp [hq'.symm]
  · intro hmem
    exact absurd (Finset.mem_univ q) hmem

/-! ### Section 1: Woodbury Expansion of the Centralized MWF (Appendix A, Eqs. (45)–(53)) -/

/-- Inverse block-diagonal unshared residual covariance matrix
$\boldsymbol{\Gamma} = \mathbf{R}_{\dot{\mathbf{y}}\dot{\mathbf{y}}}^{-1}$
(Appendix A Eq. (48) of `pd_dmwf2025.tex`). -/
noncomputable def Gamma : Matrix (SensorIdx cfg) (SensorIdx cfg) ℂ :=
  mod.R_ydot⁻¹

theorem Gamma_def : mod.Gamma = mod.R_ydot⁻¹ := by rw [Gamma]

@[simp]
theorem Gamma_apply (i j : SensorIdx cfg) : mod.Gamma i j = mod.R_ydot⁻¹ i j := by rw [Gamma]

/-- Centralized Woodbury Schur-complement matrix
$\mathbf{X} = (\mathbf{R}_{\mathbf{xx}}^{\mathrm{lat}})^{-1} +
\mathring{\mathbf{C}}^{\mathrm{H}} \mathbf{R}_{\dot{\mathbf{y}}\dot{\mathbf{y}}}^{-1}
\mathring{\mathbf{C}}$ (Appendix A Eq. (48) of `pd_dmwf2025.tex`). -/
noncomputable def X_central : Matrix (SourceIdx cfg) (SourceIdx cfg) ℂ :=
  mod.R_xx_lat⁻¹ +
    (sharedCentralSteering cfg mod.A mod.B)ᴴ * mod.R_ydot⁻¹ *
      sharedCentralSteering cfg mod.A mod.B

theorem X_central_def :
    mod.X_central =
      mod.R_xx_lat⁻¹ +
        (sharedCentralSteering cfg mod.A mod.B)ᴴ * mod.R_ydot⁻¹ *
          sharedCentralSteering cfg mod.A mod.B := by
  rw [X_central]

@[simp]
theorem X_central_apply (j₁ j₂ : SourceIdx cfg) :
    mod.X_central j₁ j₂ =
      mod.R_xx_lat⁻¹ j₁ j₂ +
        ((sharedCentralSteering cfg mod.A mod.B)ᴴ * mod.R_ydot⁻¹ *
          sharedCentralSteering cfg mod.A mod.B) j₁ j₂ := by
  rw [X_central_def, Matrix.add_apply]

/-- The centralized Schur-complement matrix $\mathbf{X}$ is positive definite. -/
theorem posDef_X_central : mod.X_central.PosDef := by
  have h1 : (mod.R_xx_lat⁻¹).PosDef := mod.posDef_R_xx_lat.inv
  have h2 :
      ((sharedCentralSteering cfg mod.A mod.B)ᴴ * mod.R_ydot⁻¹ *
        sharedCentralSteering cfg mod.A mod.B).PosSemidef :=
    mod.posDef_R_ydot.inv.posSemidef.conjTranspose_mul_mul_same
      (sharedCentralSteering cfg mod.A mod.B)
  rw [X_central_def]
  exact h1.add_posSemidef h2

/-- The centralized Schur-complement matrix $\mathbf{X}$ is invertible (`IsUnit`). -/
theorem isUnit_X_central : IsUnit mod.X_central :=
  mod.posDef_X_central.isUnit

/-- Woodbury matrix inversion identity for $\mathbf{R}_{\mathbf{yy}}^{-1}$
(Appendix A Eq. (48) of `pd_dmwf2025.tex`):
$\mathbf{R}_{\mathbf{yy}}^{-1} = \mathbf{R}_{\dot{\mathbf{y}}\dot{\mathbf{y}}}^{-1} -
\mathbf{R}_{\dot{\mathbf{y}}\dot{\mathbf{y}}}^{-1} \mathring{\mathbf{C}} \mathbf{X}^{-1}
\mathring{\mathbf{C}}^{\mathrm{H}} \mathbf{R}_{\dot{\mathbf{y}}\dot{\mathbf{y}}}^{-1}$. -/
theorem R_yy_inv_woodbury :
    mod.R_yy⁻¹ =
      mod.R_ydot⁻¹ -
        mod.R_ydot⁻¹ * sharedCentralSteering cfg mod.A mod.B * mod.X_central⁻¹ *
          (sharedCentralSteering cfg mod.A mod.B)ᴴ * mod.R_ydot⁻¹ := by
  rw [mod.R_yy_eq_shared_add_ydot, add_comm, X_central_def]
  refine Matrix.add_mul_mul_inv_eq_sub mod.R_ydot (sharedCentralSteering cfg mod.A mod.B)
    mod.R_xx_lat (sharedCentralSteering cfg mod.A mod.B)ᴴ
    mod.isUnit_R_ydot mod.posDef_R_xx_lat.isUnit ?_
  rw [← X_central_def]
  exact mod.isUnit_X_central

/-- Matrix complement identity
$\mathbf{I}_Q - \mathbf{X}^{-1}\mathring{\mathbf{C}}^{\mathrm{H}}
\mathbf{R}_{\dot{\mathbf{y}}\dot{\mathbf{y}}}^{-1}\mathring{\mathbf{C}} =
\mathbf{X}^{-1}(\mathbf{R}_{\mathbf{xx}}^{\mathrm{lat}})^{-1}$. -/
theorem one_sub_X_central_inv_mul :
    1 - mod.X_central⁻¹ *
        ((sharedCentralSteering cfg mod.A mod.B)ᴴ * mod.R_ydot⁻¹ *
          sharedCentralSteering cfg mod.A mod.B) =
      mod.X_central⁻¹ * mod.R_xx_lat⁻¹ := by
  set M :=
    (sharedCentralSteering cfg mod.A mod.B)ᴴ * mod.R_ydot⁻¹ *
      sharedCentralSteering cfg mod.A mod.B
  have h1 : (1 : Matrix (SourceIdx cfg) (SourceIdx cfg) ℂ) = mod.X_central⁻¹ * mod.X_central :=
    (Matrix.nonsing_inv_mul mod.X_central (isUnit_det mod.isUnit_X_central)).symm
  rw [h1, X_central_def, Matrix.mul_add, add_sub_cancel_right, ← X_central_def]

private lemma R_ss_eq_central_steering :
    mod.R_ss =
      centralizedSteering cfg mod.A mod.B * mod.R_ss_ext_lat *
        (centralizedSteering cfg mod.A mod.B)ᴴ := by
  ext ⟨q₁, m₁⟩ ⟨q₂, m₂⟩
  simp only [R_ss_def, R_ss_ext_lat_def, R_ss_lat_def, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Fintype.sum_sum_type, centralizedSteering_apply_inl,
    centralizedSteering_apply_inr, centralizedSpeechSteering_apply, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]

private lemma shared_R_ss_ext_unshared_eq_zero :
    sharedCentralSteering cfg mod.A mod.B * mod.R_ss_ext_lat *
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
    rw [R_ss_ext_lat_apply_ne mod hij, mul_zero]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

private lemma unshared_R_ss_ext_shared_eq_zero :
    unsharedCentralSteering cfg mod.A mod.B * mod.R_ss_ext_lat *
      (sharedCentralSteering cfg mod.A mod.B)ᴴ = 0 := by
  have h := congrArg Matrix.conjTranspose mod.shared_R_ss_ext_unshared_eq_zero
  simpa [Matrix.mul_assoc, Matrix.conjTranspose_mul,
    mod.R_ss_ext_lat_isHermitian.eq] using h

private lemma unshared_R_ss_ext_unshared_eq_zero_of_ne {q₁ q₂ : Fin K} (hq : q₁ ≠ q₂)
    (m₁ : Fin (cfg.M q₁)) (m₂ : Fin (cfg.M q₂)) :
    (unsharedCentralSteering cfg mod.A mod.B * mod.R_ss_ext_lat *
      (unsharedCentralSteering cfg mod.A mod.B)ᴴ) ⟨q₁, m₁⟩ ⟨q₂, m₂⟩ = 0 := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, unsharedCentralSteering_apply]
  apply Finset.sum_eq_zero
  intro j _
  rw [Finset.sum_eq_single j]
  · rw [mul_assoc, mul_left_comm, mod.unshared_disjoint_nodes hq j m₁ m₂, mul_zero]
  · intro i _ hij
    rw [R_ss_ext_lat_apply_ne mod hij, mul_zero]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- Shared/unshared decomposition of the centralized speech spatial covariance matrix
(Appendix A Eq. (50) of `pd_dmwf2025.tex`):
$\mathbf{R}_{\mathbf{ss}} =
\mathring{\mathbf{C}}\mathbf{R}_{\mathbf{ss},\mathrm{ext}}^{\mathrm{lat}}
\mathring{\mathbf{C}}^{\mathrm{H}} +
\dot{\mathbf{C}}\mathbf{R}_{\mathbf{ss},\mathrm{ext}}^{\mathrm{lat}}
\dot{\mathbf{C}}^{\mathrm{H}}$. -/
theorem R_ss_eq_shared_add_unshared :
    mod.R_ss =
      sharedCentralSteering cfg mod.A mod.B * mod.R_ss_ext_lat *
          (sharedCentralSteering cfg mod.A mod.B)ᴴ +
        unsharedCentralSteering cfg mod.A mod.B * mod.R_ss_ext_lat *
          (unsharedCentralSteering cfg mod.A mod.B)ᴴ := by
  have hC : centralizedSteering cfg mod.A mod.B =
      sharedCentralSteering cfg mod.A mod.B + unsharedCentralSteering cfg mod.A mod.B :=
    (sharedCentralSteering_add_unsharedCentralSteering cfg mod.A mod.B).symm
  rw [mod.R_ss_eq_central_steering, hC, Matrix.add_mul, Matrix.conjTranspose_add,
    Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
    mod.shared_R_ss_ext_unshared_eq_zero, mod.unshared_R_ss_ext_shared_eq_zero]
  abel

/-- Literal Appendix A (`\label{eq:hWk_GamCMk}`, lines 982–984) expression from
`pd_dmwf2025.tex`, omitting the unshared speech cross-term
$-\mathbf{X}^{-1}\mathring{\mathbf{C}}^{\mathrm{H}}\boldsymbol{\Gamma}
\dot{\mathbf{C}}\mathbf{R}_{\mathbf{ss},\mathrm{ext}}^{\mathrm{lat}}
\dot{\mathbf{C}}^{\mathrm{H}}\mathbf{E}_k$. -/
noncomputable def M_central_paper (k : Fin K) : Matrix (SourceIdx cfg) (Fin cfg.D) ℂ :=
  (1 - mod.X_central⁻¹ * (sharedCentralSteering cfg mod.A mod.B)ᴴ * mod.R_ydot⁻¹ *
      sharedCentralSteering cfg mod.A mod.B) *
    mod.R_ss_ext_lat * (sharedCentralSteering cfg mod.A mod.B)ᴴ * centralDesiredSel cfg k

theorem M_central_paper_def (k : Fin K) :
    mod.M_central_paper k =
      (1 - mod.X_central⁻¹ * (sharedCentralSteering cfg mod.A mod.B)ᴴ * mod.R_ydot⁻¹ *
          sharedCentralSteering cfg mod.A mod.B) *
        mod.R_ss_ext_lat * (sharedCentralSteering cfg mod.A mod.B)ᴴ * centralDesiredSel cfg k := by
  rw [M_central_paper]

/-- Exact centralized latent factor $\mathbf{M}_k \in \mathbb{C}^{Q \times D}$ (repaired
Appendix A `\label{eq:hWk_GamCMk}`, lines 982–984 of `pd_dmwf2025.tex`) capturing both the
shared-steering term and the unshared cross-coupling term through $\mathbf{X}^{-1}$. -/
noncomputable def M_central (k : Fin K) : Matrix (SourceIdx cfg) (Fin cfg.D) ℂ :=
  mod.M_central_paper k -
    mod.X_central⁻¹ * (sharedCentralSteering cfg mod.A mod.B)ᴴ * mod.R_ydot⁻¹ *
      unsharedCentralSteering cfg mod.A mod.B * mod.R_ss_ext_lat *
      (unsharedCentralSteering cfg mod.A mod.B)ᴴ * centralDesiredSel cfg k

theorem M_central_def (k : Fin K) :
    mod.M_central k =
      mod.M_central_paper k -
        mod.X_central⁻¹ * (sharedCentralSteering cfg mod.A mod.B)ᴴ * mod.R_ydot⁻¹ *
          unsharedCentralSteering cfg mod.A mod.B * mod.R_ss_ext_lat *
          (unsharedCentralSteering cfg mod.A mod.B)ᴴ * centralDesiredSel cfg k := by
  rw [M_central]

/-- Simplified form of `M_central` via `one_sub_X_central_inv_mul`. -/
theorem M_central_eq_simplified (k : Fin K) :
    mod.M_central k =
      mod.X_central⁻¹ * mod.R_xx_lat⁻¹ * mod.R_ss_ext_lat *
          (sharedCentralSteering cfg mod.A mod.B)ᴴ * centralDesiredSel cfg k -
        mod.X_central⁻¹ * (sharedCentralSteering cfg mod.A mod.B)ᴴ * mod.R_ydot⁻¹ *
          unsharedCentralSteering cfg mod.A mod.B * mod.R_ss_ext_lat *
          (unsharedCentralSteering cfg mod.A mod.B)ᴴ * centralDesiredSel cfg k := by
  rw [M_central_def, M_central_paper_def]
  have hsub :
      1 - mod.X_central⁻¹ * (sharedCentralSteering cfg mod.A mod.B)ᴴ * mod.R_ydot⁻¹ *
          sharedCentralSteering cfg mod.A mod.B =
        mod.X_central⁻¹ * mod.R_xx_lat⁻¹ := by
    simpa [Matrix.mul_assoc] using mod.one_sub_X_central_inv_mul
  rw [hsub]

/-- Reduced centralized factor $\underline{\mathbf{M}}_{kq} \in \mathbb{C}^{\bar{Q}_q \times D}$
retaining the rows of `M_central mod k` indexed by $\mathring{\mathcal{O}}_q$
(Appendix A Eq. (53) of `pd_dmwf2025.tex`). -/
noncomputable def M_reduced (k q : Fin K) : Matrix (Fin (numShared cfg q)) (Fin cfg.D) ℂ :=
  Matrix.of fun r d ↦ mod.M_central k (sharedOrderEmb cfg q r) d

theorem M_reduced_def (k q : Fin K) :
    mod.M_reduced k q = Matrix.of fun r d ↦ mod.M_central k (sharedOrderEmb cfg q r) d := by
  rw [M_reduced]

@[simp]
theorem M_reduced_apply (k q : Fin K) (r : Fin (numShared cfg q)) (d : Fin cfg.D) :
    mod.M_reduced k q r d = mod.M_central k (sharedOrderEmb cfg q r) d := by
  rw [M_reduced_def]; rfl

/-- Reduced version of the literal `lines 982–984` factor `M_central_paper` retaining rows in
$\mathring{\mathcal{O}}_q$. -/
noncomputable def M_reduced_paper (k q : Fin K) : Matrix (Fin (numShared cfg q)) (Fin cfg.D) ℂ :=
  Matrix.of fun r d ↦ mod.M_central_paper k (sharedOrderEmb cfg q r) d

theorem M_reduced_paper_def (k q : Fin K) :
    mod.M_reduced_paper k q =
      Matrix.of fun r d ↦ mod.M_central_paper k (sharedOrderEmb cfg q r) d := by
  rw [M_reduced_paper]

@[simp]
theorem M_reduced_paper_apply (k q : Fin K) (r : Fin (numShared cfg q)) (d : Fin cfg.D) :
    mod.M_reduced_paper k q r d = mod.M_central_paper k (sharedOrderEmb cfg q r) d := by
  rw [M_reduced_paper_def]; rfl

private noncomputable def sharedEquiv (cfg : WASNConfig K) (q : Fin K) :
    {j : SourceIdx cfg // j ∈ sharedObs cfg q} ≃ Fin (numShared cfg q) :=
  (sharedObs cfg q).equivFin

/-- Remote subblock factorization of the centralized MWF (repaired Appendix A Eqs. (51)–(53) of
`pd_dmwf2025.tex`): for every $q \neq k$,
$\hat{\mathbf{W}}_{kq} = \boldsymbol{\Gamma}_q \underline{\mathring{\mathbf{C}}}_q
\underline{\mathbf{M}}_{kq}$. -/
theorem centralizedMWF_remote_block (k q : Fin K) (hqk : q ≠ k)
    (m : Fin (cfg.M q)) (d : Fin cfg.D) :
    mod.centralizedMWF k ⟨q, m⟩ d =
      ((mod.R_ydot_local q)⁻¹ * reducedSharedSteering cfg mod.A mod.B q *
        mod.M_reduced k q) m d := by
  let C_sh := sharedCentralSteering cfg mod.A mod.B
  let C_un := unsharedCentralSteering cfg mod.A mod.B
  let E_k := centralDesiredSel cfg k
  have hexp :
      mod.centralizedMWF k =
        mod.R_ydot⁻¹ * C_sh * mod.M_central k +
          mod.R_ydot⁻¹ * (C_un * mod.R_ss_ext_lat * C_unᴴ * E_k) := by
    rw [centralizedMWF_def, R_yd_def, mod.R_yy_inv_woodbury, mod.R_ss_eq_shared_add_unshared]
    change
      (mod.R_ydot⁻¹ - mod.R_ydot⁻¹ * C_sh * mod.X_central⁻¹ * C_shᴴ * mod.R_ydot⁻¹) *
          ((C_sh * mod.R_ss_ext_lat * C_shᴴ + C_un * mod.R_ss_ext_lat * C_unᴴ) * E_k) =
        mod.R_ydot⁻¹ * C_sh * mod.M_central k +
          mod.R_ydot⁻¹ * (C_un * mod.R_ss_ext_lat * C_unᴴ * E_k)
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.sub_mul]
    simp only [M_central_def, M_central_paper_def, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_assoc]
    abel
  have hunsh_zero :
      (mod.R_ydot⁻¹ * (C_un * mod.R_ss_ext_lat * C_unᴴ * E_k)) ⟨q, m⟩ d = 0 := by
    rw [mod.R_ydot_inv_eq_blockDiagonal, blockDiagonal'_mul_apply]
    refine Finset.sum_eq_zero fun m' _ ↦ ?_
    have hrow : (C_un * mod.R_ss_ext_lat * C_unᴴ * E_k) ⟨q, m'⟩ d = 0 := by
      rw [Matrix.mul_apply, Fintype.sum_sigma]
      refine Finset.sum_eq_zero fun k' _ ↦ Finset.sum_eq_zero fun m'' _ ↦ ?_
      by_cases hqk' : q = k'
      · subst hqk'
        simp [E_k, centralDesiredSel_apply, hqk]
      · dsimp only [C_un]
        rw [mod.unshared_R_ss_ext_unshared_eq_zero_of_ne hqk' m' m'', zero_mul]
    rw [hrow, mul_zero]
  have hsh_row :
      (mod.R_ydot⁻¹ * C_sh * mod.M_central k) ⟨q, m⟩ d =
        ((mod.R_ydot_local q)⁻¹ * reducedSharedSteering cfg mod.A mod.B q *
          mod.M_reduced k q) m d := by
    have hleft : ∀ j : SourceIdx cfg,
        (mod.R_ydot⁻¹ * C_sh) ⟨q, m⟩ j =
          ((mod.R_ydot_local q)⁻¹ * sharedLocalSteering cfg mod.A mod.B q) m j := by
      intro j
      rw [mod.R_ydot_inv_eq_blockDiagonal, blockDiagonal'_mul_apply]
      simp [C_sh, Matrix.mul_apply]
    rw [Matrix.mul_apply]
    simp_rw [hleft]
    have hzero_out : ∀ j : SourceIdx cfg, j ∉ sharedObs cfg q →
        ((mod.R_ydot_local q)⁻¹ * sharedLocalSteering cfg mod.A mod.B q) m j *
          mod.M_central k j d = 0 := by
      intro j hj
      have hcol : ((mod.R_ydot_local q)⁻¹ * sharedLocalSteering cfg mod.A mod.B q) m j = 0 := by
        simp only [Matrix.mul_apply, sharedLocalSteering_apply, hj, ↓reduceIte, mul_zero,
          Finset.sum_const_zero]
      rw [hcol, zero_mul]
    rw [← Finset.sum_subset (Finset.subset_univ (sharedObs cfg q))
      (fun j _ hj ↦ hzero_out j hj)]
    rw [Matrix.mul_apply]
    refine Finset.sum_bij (fun j hj ↦ sharedEquiv cfg q ⟨j, hj⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun j₁ hj₁ j₂ hj₂ h ↦ congrArg Subtype.val ((sharedEquiv cfg q).injective h))
      (fun r _ ↦ ⟨sharedOrderEmb cfg q r, sharedOrderEmb_mem cfg q r,
        Equiv.apply_symm_apply (sharedEquiv cfg q) r⟩)
      (fun j hj ↦ ?_)
    have hemp : sharedOrderEmb cfg q (sharedEquiv cfg q ⟨j, hj⟩) = j :=
      congrArg Subtype.val (Equiv.symm_apply_apply (sharedEquiv cfg q) ⟨j, hj⟩)
    have h1 :
        ((mod.R_ydot_local q)⁻¹ * reducedSharedSteering cfg mod.A mod.B q) m
            (sharedEquiv cfg q ⟨j, hj⟩) =
          ((mod.R_ydot_local q)⁻¹ * sharedLocalSteering cfg mod.A mod.B q) m j := by
      rw [Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [reducedSharedSteering_apply, hemp, sharedLocalSteering_apply,
        ite_eq_left_iff.mpr (fun h ↦ absurd hj h)]
    have h2 : mod.M_reduced k q (sharedEquiv cfg q ⟨j, hj⟩) d = mod.M_central k j d :=
      (mod.M_reduced_apply k q _ d).trans (by rw [hemp])
    rw [h1, h2]
  rw [hexp, Matrix.add_apply, hunsh_zero, add_zero, hsh_row]

end WASNModel

/-! #### Explicit PODS Counterexample to Appendix A (`\label{eq:hWk_GamCMk}`, lines 982–984) -/

/-- Explicit 2-node PODS WASN configuration (`M = (2, 2)`, `Q_s = 2`, `Q_n = 1`, `D = 1`)
exhibiting a local-only speech source at node $0$ whose unshared cross-term enters node $1$'s
centralized MWF block. -/
@[expose] def erratumEq45Config : WASNConfig 2 where
  M := ![2, 2]
  Q_s := 2
  Q_n := 1
  D := 1
  hD := fun k ↦ by fin_cases k <;> decide
  obs := ![{Sum.inl 0, Sum.inl 1}, {Sum.inl 0, Sum.inr 0}]

private lemma erratum_fin2_cases (k : Fin 2) : k = 0 ∨ k = 1 := by
  rcases k with ⟨_ | _ | _, hk⟩
  · left; rfl
  · right; rfl
  · omega

private abbrev eS0 : Fin erratumEq45Config.Q_s := ⟨0, by decide⟩
private abbrev eS1 : Fin erratumEq45Config.Q_s := ⟨1, by decide⟩
private abbrev eN0 : Fin erratumEq45Config.Q_n := ⟨0, by decide⟩
private abbrev eD0 : Fin erratumEq45Config.D := ⟨0, by decide⟩
private abbrev eM00 : Fin (erratumEq45Config.M 0) := ⟨0, by decide⟩
private abbrev eM01 : Fin (erratumEq45Config.M 0) := ⟨1, by decide⟩
private abbrev eM10 : Fin (erratumEq45Config.M 1) := ⟨0, by decide⟩
private abbrev eM11 : Fin (erratumEq45Config.M 1) := ⟨1, by decide⟩

private lemma erratum_Qs_cases (s : Fin erratumEq45Config.Q_s) :
    s = eS0 ∨ s = eS1 := by
  rcases s with ⟨_ | _ | _, hs⟩
  · left; rfl
  · right; rfl
  · have : erratumEq45Config.Q_s = 2 := rfl; omega

private lemma erratum_M0_cases (m : Fin (erratumEq45Config.M 0)) :
    m = eM00 ∨ m = eM01 := by
  rcases m with ⟨_ | _ | _, hm⟩
  · left; rfl
  · right; rfl
  · have : erratumEq45Config.M 0 = 2 := rfl; omega

private lemma erratum_M1_cases (m : Fin (erratumEq45Config.M 1)) :
    m = eM10 ∨ m = eM11 := by
  rcases m with ⟨_ | _ | _, hm⟩
  · left; rfl
  · right; rfl
  · have : erratumEq45Config.M 1 = 2 := rfl; omega

private lemma erratum_Qn_eq (n : Fin erratumEq45Config.Q_n) : n = eN0 := by
  rcases n with ⟨_ | _, hn⟩
  · rfl
  · have : erratumEq45Config.Q_n = 1 := rfl; omega

private lemma erratum_D_eq (d : Fin erratumEq45Config.D) : d = eD0 := by
  rcases d with ⟨_ | _, hd⟩
  · rfl
  · have : erratumEq45Config.D = 1 := rfl; omega

private lemma erratumEq45Config_numShared (q : Fin 2) :
    numShared erratumEq45Config q = 1 := by
  rcases erratum_fin2_cases q with rfl | rfl <;> decide

private lemma erratumEq45Config_sharedObs (q : Fin 2) :
    sharedObs erratumEq45Config q = ({Sum.inl eS0} : Finset (SourceIdx erratumEq45Config)) := by
  refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · intro j hj
    rw [Finset.mem_singleton] at hj
    subst hj
    rcases erratum_fin2_cases q with rfl | rfl <;> decide
  · have h1 : (sharedObs erratumEq45Config q).card = 1 :=
      erratumEq45Config_numShared q
    rw [h1, Finset.card_singleton]

private lemma erratumEq45_sharedOrderEmb (q : Fin 2)
    (r : Fin (numShared erratumEq45Config q)) :
    sharedOrderEmb erratumEq45Config q r = (Sum.inl eS0 : SourceIdx erratumEq45Config) := by
  have hmem : sharedOrderEmb erratumEq45Config q r ∈
      ({Sum.inl eS0} : Finset (SourceIdx erratumEq45Config)) := by
    rw [← erratumEq45Config_sharedObs q]
    exact sharedOrderEmb_mem erratumEq45Config q r
  exact Finset.mem_singleton.mp hmem

/-- Speech steering matrices for the Appendix A (`lines 982–984`) counterexample:
node $0$ uses `!![1, 1; 0, 1]` and node $1$ uses `!![1, 0; 0, 0]`. -/
@[expose] def erratumA :
    ∀ k : Fin 2, Matrix (Fin (erratumEq45Config.M k)) (Fin erratumEq45Config.Q_s) ℂ
  | ⟨0, _⟩ => Matrix.of fun m s ↦ if m.val = 0 ∨ s.val = 1 then 1 else 0
  | ⟨1, _⟩ => Matrix.of fun m s ↦ if m.val = 0 ∧ s.val = 0 then 1 else 0

/-- Noise steering matrices for the Appendix A (`lines 982–984`) counterexample:
node $0$ has zero noise steering and node $1$ uses `!![0; 1]`. -/
@[expose] def erratumB :
    ∀ k : Fin 2, Matrix (Fin (erratumEq45Config.M k)) (Fin erratumEq45Config.Q_n) ℂ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => Matrix.of fun m _ ↦ if m.val = 1 then 1 else 0

private lemma erratum_hObsZero : ∀ (k : Fin 2) (j : SourceIdx erratumEq45Config),
    j ∉ erratumEq45Config.obs k → ∀ m : Fin (erratumEq45Config.M k),
      localSteering erratumA erratumB k m j = 0 := by
  intro k j hj m
  rcases erratum_fin2_cases k with rfl | rfl
  · rcases j with s | n
    · rcases erratum_Qs_cases s with rfl | rfl <;> exact absurd hj (by decide)
    · rw [erratum_Qn_eq n]
      rcases erratum_M0_cases m with rfl | rfl <;> rfl
  · rcases j with s | n
    · rcases erratum_Qs_cases s with rfl | rfl
      · exact absurd hj (by decide)
      · rcases erratum_M1_cases m with rfl | rfl <;> simp [localSteering_apply_inl, erratumA]
    · rw [erratum_Qn_eq n] at hj
      exact absurd hj (by decide)

private lemma erratum_hFullColRank : ∀ q : Fin 2,
    Function.Injective
      (reducedSharedSteering erratumEq45Config erratumA erratumB q).mulVec := by
  intro q v₁ v₂ h
  have hcard := erratumEq45Config_numShared q
  have hr : ∀ r : Fin (numShared erratumEq45Config q), v₁ r = v₂ r := by
    intro r
    have huniq : ∀ r' : Fin (numShared erratumEq45Config q), r' = r := fun r' ↦
      Fin.ext (by have := r'.isLt; have := r.isLt; omega)
    rcases erratum_fin2_cases q with rfl | rfl
    · have h0 := congr_fun h eM00
      simp only [Matrix.mulVec, dotProduct] at h0
      rw [Finset.sum_eq_single r, Finset.sum_eq_single r] at h0
      · rw [reducedSharedSteering_apply, erratumEq45_sharedOrderEmb,
          localSteering_apply_inl] at h0
        have hone : erratumA 0 eM00 eS0 = 1 := by simp [erratumA]
        simpa [hone] using h0
      · intro r' _ hr'; exact absurd (huniq r') hr'
      · intro hr'; exact absurd (Finset.mem_univ r) hr'
      · intro r' _ hr'; exact absurd (huniq r') hr'
      · intro hr'; exact absurd (Finset.mem_univ r) hr'
    · have h0 := congr_fun h eM10
      simp only [Matrix.mulVec, dotProduct] at h0
      rw [Finset.sum_eq_single r, Finset.sum_eq_single r] at h0
      · rw [reducedSharedSteering_apply, erratumEq45_sharedOrderEmb,
          localSteering_apply_inl] at h0
        have hone : erratumA 1 eM10 eS0 = 1 := by simp [erratumA]
        simpa [hone] using h0
      · intro r' _ hr'; exact absurd (huniq r') hr'
      · intro hr'; exact absurd (Finset.mem_univ r) hr'
      · intro r' _ hr'; exact absurd (huniq r') hr'
      · intro hr'; exact absurd (Finset.mem_univ r) hr'
  exact funext hr

private lemma erratum_hDiscoveryNonDegen : ∀ q : Fin 2,
    IsUnit (∑ k ∈ otherNodes 2 q,
      (reducedSharedSteeringAt erratumEq45Config erratumA erratumB k q)ᴴ *
        discoverySel erratumEq45Config k q) := by
  intro q
  rcases erratum_fin2_cases q with rfl | rfl
  · have hcard := erratumEq45Config_numShared 0
    rw [Matrix.isUnit_iff_isUnit_det, ← Matrix.det_reindex_self (finCongr hcard)]
    refine isUnit_iff_ne_zero.mpr ?_
    rw [Matrix.det_fin_one]
    have hc0 : (finCongr hcard).symm 0 = ⟨0, by omega⟩ := by ext; rfl
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hc0]
    have hother : otherNodes 2 (0 : Fin 2) = {1} := by decide
    have hsum : (∑ k ∈ otherNodes 2 (0 : Fin 2),
        (reducedSharedSteeringAt erratumEq45Config erratumA erratumB k 0)ᴴ *
          discoverySel erratumEq45Config k 0) ⟨0, by omega⟩ ⟨0, by omega⟩ = 1 := by
      rw [hother, Finset.sum_singleton, Matrix.mul_apply]
      rw [Finset.sum_eq_single eM10]
      · simp [reducedSharedSteeringAt_apply, sharedLocalSteering_apply,
          erratumEq45_sharedOrderEmb, erratumEq45Config_sharedObs, erratumA]
      · intro m _ hm
        have hm' : m.val ≠ 0 := fun h ↦ hm (Fin.ext h)
        simp [discoverySel_apply, hm']
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hsum]
    exact one_ne_zero
  · have hcard := erratumEq45Config_numShared 1
    rw [Matrix.isUnit_iff_isUnit_det, ← Matrix.det_reindex_self (finCongr hcard)]
    refine isUnit_iff_ne_zero.mpr ?_
    rw [Matrix.det_fin_one]
    have hc0 : (finCongr hcard).symm 0 = ⟨0, by omega⟩ := by ext; rfl
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hc0]
    have hother : otherNodes 2 (1 : Fin 2) = {0} := by decide
    have hsum : (∑ k ∈ otherNodes 2 (1 : Fin 2),
        (reducedSharedSteeringAt erratumEq45Config erratumA erratumB k 1)ᴴ *
          discoverySel erratumEq45Config k 1) ⟨0, by omega⟩ ⟨0, by omega⟩ = 1 := by
      rw [hother, Finset.sum_singleton, Matrix.mul_apply]
      rw [Finset.sum_eq_single eM00]
      · simp [reducedSharedSteeringAt_apply, sharedLocalSteering_apply,
          erratumEq45_sharedOrderEmb, erratumEq45Config_sharedObs, erratumA]
      · intro m _ hm
        have hm' : m.val ≠ 0 := fun h ↦ hm (Fin.ext h)
        simp [discoverySel_apply, hm']
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hsum]
    exact one_ne_zero

/-- Valid PODS `WASNModel` instance over `erratumEq45Config`. -/
noncomputable def erratumEq45Model : WASNModel erratumEq45Config where
  A := erratumA
  B := erratumB
  speechPower := fun _ ↦ 1
  hSpeechPower := fun _ ↦ zero_lt_one
  noisePower := fun _ ↦ 1
  hNoisePower := fun _ ↦ zero_lt_one
  selfNoiseCov := fun _ ↦ 1
  hSelfNoisePosDef := fun _ ↦ Matrix.PosDef.one
  hObsZero := erratum_hObsZero
  hFullColRank := erratum_hFullColRank

/-- `erratumEq45Model` also satisfies `WASNModel.DiscoveryNonDegen`. -/
theorem erratumEq45Model_discoveryNonDegen : erratumEq45Model.DiscoveryNonDegen :=
  erratum_hDiscoveryNonDegen

/-- Genuine-carrier counterexample to `pd_dmwf2025.tex` (`arXiv:2603.09735v2`, Appendix A, line 970
and `\label{eq:hWk_GamCMk}`, lines 976–984): on the valid PODS model `erratumEq45Model` (with
$K = 2$, $M_q = 2 > \bar{Q}_q = 1$, and linearly independent observed steering columns), the
actual $(0, 0)$ entry of $\hat{\mathbf{W}}_{01}$ equals $1/4$, whereas the formula without the
unshared cross-term yields $3/8$. -/
theorem erratumEq45_counterexample :
    erratumEq45Model.centralizedMWF 0 ⟨1, ⟨0, by decide⟩⟩ ⟨0, by decide⟩ ≠
      ((erratumEq45Model.R_ydot_local 1)⁻¹ *
        reducedSharedSteering erratumEq45Config erratumA erratumB 1 *
        erratumEq45Model.M_reduced_paper 0 1) ⟨0, by decide⟩ ⟨0, by decide⟩ := by
  have hsum_s : ∀ (f : Fin erratumEq45Config.Q_s → ℂ),
      (∑ s, f s) = f eS0 + f eS1 := by
    intro f
    have hU : (Finset.univ : Finset (Fin erratumEq45Config.Q_s)) = {eS0, eS1} := by decide
    rw [← Finset.sum_pair (by decide : eS0 ≠ eS1), ← hU]
  have hsum_n : ∀ (f : Fin erratumEq45Config.Q_n → ℂ),
      (∑ n, f n) = f eN0 := by
    intro f
    rw [Finset.sum_eq_single eN0]
    · intro n _ hn; exact absurd (erratum_Qn_eq n) hn
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hsum_M0 : ∀ (f : Fin (erratumEq45Config.M 0) → ℂ),
      (∑ m, f m) = f eM00 + f eM01 := by
    intro f
    have hU : (Finset.univ : Finset (Fin (erratumEq45Config.M 0))) = {eM00, eM01} := by decide
    rw [← Finset.sum_pair (by decide : eM00 ≠ eM01), ← hU]
  have hsum_M1 : ∀ (f : Fin (erratumEq45Config.M 1) → ℂ),
      (∑ m, f m) = f eM10 + f eM11 := by
    intro f
    have hU : (Finset.univ : Finset (Fin (erratumEq45Config.M 1))) = {eM10, eM11} := by decide
    rw [← Finset.sum_pair (by decide : eM10 ≠ eM11), ← hU]
  have hA_eq : erratumEq45Model.A = erratumA := rfl
  have hB_eq : erratumEq45Model.B = erratumB := rfl
  let Wopt : Matrix (SensorIdx erratumEq45Config) (Fin erratumEq45Config.D) ℂ :=
    Matrix.of fun ⟨k, m⟩ _ ↦
      if k = 0 then (if m.val = 0 then (1 / 2 : ℂ) else 1 / 4)
      else (if m.val = 0 then (1 / 4 : ℂ) else 0)
  have hWopt_eq : erratumEq45Model.centralizedMWF 0 = Wopt := by
    have hmul : erratumEq45Model.R_yy * Wopt = erratumEq45Model.R_yd 0 := by
      ext ⟨k, m⟩ d
      rw [erratum_D_eq d]
      rcases erratum_fin2_cases k with rfl | rfl
      · rcases erratum_M0_cases m with rfl | rfl <;>
          simp [erratumEq45Model, erratumA, erratumB, WASNModel.R_yy_def, WASNModel.R_ss_def,
            WASNModel.R_nn_def, WASNModel.R_vv_def, WASNModel.R_yd_def, WASNModel.R_ss_lat_def,
            WASNModel.R_nn_lat_def, Wopt, Matrix.mul_apply, Fintype.sum_sigma,
            Matrix.blockDiagonal'_apply, Matrix.one_apply, hsum_s, hsum_n, hsum_M0,
            hsum_M1] <;> norm_num
      · rcases erratum_M1_cases m with rfl | rfl <;>
          simp [erratumEq45Model, erratumA, erratumB, WASNModel.R_yy_def, WASNModel.R_ss_def,
            WASNModel.R_nn_def, WASNModel.R_vv_def, WASNModel.R_yd_def, WASNModel.R_ss_lat_def,
            WASNModel.R_nn_lat_def, Wopt, Matrix.mul_apply, Fintype.sum_sigma,
            Matrix.blockDiagonal'_apply, Matrix.one_apply, hsum_s, hsum_n, hsum_M0, hsum_M1]
        norm_num
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp erratumEq45Model.isUnit_R_yy
    rw [WASNModel.centralizedMWF_def, ← hmul, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
  have hLHS : erratumEq45Model.centralizedMWF 0 ⟨1, eM10⟩ eD0 = (1 / 4 : ℂ) := by
    rw [hWopt_eq]
    simp [Wopt]
  have hRydot0_inv : (erratumEq45Model.R_ydot_local 0)⁻¹ =
      Matrix.of fun (i j : Fin (erratumEq45Config.M 0)) ↦
        if i = j then (2 / 3 : ℂ) else -(1 / 3 : ℂ) := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    rcases erratum_M0_cases i with rfl | rfl <;>
      rcases erratum_M0_cases j with rfl | rfl <;>
      simp [erratumEq45Model, erratumA, erratumB, WASNModel.R_ydot_local_def,
        erratumEq45Config_sharedObs, WASNModel.R_xx_lat_def, WASNModel.R_ss_lat_def,
        WASNModel.R_nn_lat_def, unsharedLocalSteering_apply, Matrix.mul_apply,
        Fintype.sum_sum_type, Matrix.one_apply, hsum_s, hsum_n, hsum_M0] <;> norm_num
  have hRydot1_inv : (erratumEq45Model.R_ydot_local 1)⁻¹ =
      Matrix.of fun (i j : Fin (erratumEq45Config.M 1)) ↦
        if i = j then (if i.val = 0 then (1 : ℂ) else 1 / 2) else 0 := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    rcases erratum_M1_cases i with rfl | rfl <;>
      rcases erratum_M1_cases j with rfl | rfl <;>
      simp [erratumEq45Model, erratumA, erratumB, WASNModel.R_ydot_local_def,
        erratumEq45Config_sharedObs, WASNModel.R_xx_lat_def, WASNModel.R_ss_lat_def,
        WASNModel.R_nn_lat_def, unsharedLocalSteering_apply, Matrix.mul_apply,
        Fintype.sum_sum_type, Matrix.one_apply, hsum_s, hsum_n, hsum_M1]; norm_num
  have hinv_rx : erratumEq45Model.R_xx_lat⁻¹ = 1 := by
    refine Matrix.inv_eq_right_inv ?_
    ext j₁ j₂
    rcases j₁ with s₁ | n₁ <;> rcases j₂ with s₂ | n₂
    · rcases erratum_Qs_cases s₁ with rfl | rfl <;>
        rcases erratum_Qs_cases s₂ with rfl | rfl <;>
        simp [erratumEq45Model, WASNModel.R_xx_lat_def, WASNModel.R_ss_lat_def, Matrix.mul_apply,
          Matrix.one_apply]
    · rw [erratum_Qn_eq n₂]
      rcases erratum_Qs_cases s₁ with rfl | rfl <;>
        simp [erratumEq45Model, WASNModel.R_xx_lat_def, WASNModel.R_ss_lat_def, Matrix.mul_apply,
          Matrix.one_apply]
    · rw [erratum_Qn_eq n₁]
      rcases erratum_Qs_cases s₂ with rfl | rfl <;>
        simp [erratumEq45Model, WASNModel.R_xx_lat_def, WASNModel.R_nn_lat_def, Matrix.mul_apply,
          Matrix.one_apply]
    · rw [erratum_Qn_eq n₁, erratum_Qn_eq n₂]
      simp [erratumEq45Model, WASNModel.R_xx_lat_def, WASNModel.R_nn_lat_def, Matrix.mul_apply,
        Matrix.one_apply]
  have hXval : erratumEq45Model.X_central =
      Matrix.diagonal fun j : SourceIdx erratumEq45Config ↦
        match j with
        | Sum.inl s => if s.val = 0 then (8 / 3 : ℂ) else 1
        | Sum.inr _ => 1 := by
    ext j₁ j₂
    rw [WASNModel.X_central_def, Matrix.add_apply, hinv_rx,
      erratumEq45Model.R_ydot_inv_eq_blockDiagonal]
    rcases j₁ with s₁ | n₁ <;> rcases j₂ with s₂ | n₂
    · rcases erratum_Qs_cases s₁ with rfl | rfl <;>
        rcases erratum_Qs_cases s₂ with rfl | rfl <;>
        simp [hA_eq, hB_eq, erratumA, Matrix.mul_apply, Fintype.sum_sigma,
          Matrix.blockDiagonal'_apply, hRydot0_inv, hRydot1_inv, sharedLocalSteering_apply,
          erratumEq45Config_sharedObs, hsum_M0, hsum_M1]; norm_num
    · rw [erratum_Qn_eq n₂]
      rcases erratum_Qs_cases s₁ with rfl | rfl <;>
        simp [hA_eq, hB_eq, erratumA, Matrix.mul_apply, Fintype.sum_sigma,
          Matrix.blockDiagonal'_apply, sharedLocalSteering_apply, erratumEq45Config_sharedObs]
    · rw [erratum_Qn_eq n₁]
      rcases erratum_Qs_cases s₂ with rfl | rfl <;>
        simp [hA_eq, hB_eq, Matrix.mul_apply, Fintype.sum_sigma,
          Matrix.blockDiagonal'_apply, sharedLocalSteering_apply, erratumEq45Config_sharedObs]
    · rw [erratum_Qn_eq n₁, erratum_Qn_eq n₂]
      simp [hA_eq, hB_eq, Matrix.mul_apply, Fintype.sum_sigma, sharedLocalSteering_apply,
        erratumEq45Config_sharedObs]
  have hXinv : erratumEq45Model.X_central⁻¹ =
      Matrix.diagonal fun j : SourceIdx erratumEq45Config ↦
        match j with
        | Sum.inl s => if s.val = 0 then (3 / 8 : ℂ) else 1
        | Sum.inr _ => 1 := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hXval]
    ext j₁ j₂
    rcases j₁ with s₁ | n₁ <;> rcases j₂ with s₂ | n₂
    · rcases erratum_Qs_cases s₁ with rfl | rfl <;>
        rcases erratum_Qs_cases s₂ with rfl | rfl <;>
        simp [Matrix.mul_apply, Matrix.diagonal_apply]
    · rw [erratum_Qn_eq n₂]
      rcases erratum_Qs_cases s₁ with rfl | rfl <;>
        simp [Matrix.mul_apply, Matrix.diagonal_apply]
    · rw [erratum_Qn_eq n₁]
      rcases erratum_Qs_cases s₂ with rfl | rfl <;>
        simp [Matrix.mul_apply, Matrix.diagonal_apply]
    · rw [erratum_Qn_eq n₁, erratum_Qn_eq n₂]
      simp [Matrix.mul_apply, Matrix.diagonal_apply]
  have hRHS :
      ((erratumEq45Model.R_ydot_local 1)⁻¹ *
        reducedSharedSteering erratumEq45Config erratumA erratumB 1 *
        erratumEq45Model.M_reduced_paper 0 1) eM10 eD0 = (3 / 8 : ℂ) := by
    have hcard := erratumEq45Config_numShared 1
    let r0 : Fin (numShared erratumEq45Config 1) := ⟨0, by omega⟩
    have hMpaper : erratumEq45Model.M_reduced_paper 0 1 r0 eD0 = (3 / 8 : ℂ) := by
      rw [WASNModel.M_reduced_paper_apply, erratumEq45_sharedOrderEmb,
        WASNModel.M_central_paper_def]
      have h1sub :
          1 - erratumEq45Model.X_central⁻¹ *
              (sharedCentralSteering erratumEq45Config erratumEq45Model.A
                erratumEq45Model.B)ᴴ *
              erratumEq45Model.R_ydot⁻¹ *
              sharedCentralSteering erratumEq45Config erratumEq45Model.A erratumEq45Model.B =
            erratumEq45Model.X_central⁻¹ * erratumEq45Model.R_xx_lat⁻¹ := by
        simpa [Matrix.mul_assoc] using erratumEq45Model.one_sub_X_central_inv_mul
      rw [h1sub, hinv_rx, Matrix.mul_one, hXinv]
      simp [erratumEq45Model, erratumA, Matrix.mul_apply, Fintype.sum_sum_type,
        Fintype.sum_sigma, WASNModel.R_ss_ext_lat_def, WASNModel.R_ss_lat_def,
        sharedLocalSteering_apply, erratumEq45Config_sharedObs, hsum_s, hsum_n, hsum_M0, hsum_M1]
    rw [Matrix.mul_apply, Finset.sum_eq_single r0]
    · rw [Matrix.mul_apply, hRydot1_inv, hMpaper]
      simp [reducedSharedSteering_apply, erratumEq45_sharedOrderEmb, erratumA, hsum_M1]
    · intro r _ hr
      have hr' : r = r0 := Fin.ext (by have := r.isLt; omega)
      exact absurd hr' hr
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hLHS, hRHS]
  norm_num

namespace WASNModel

variable {cfg : WASNConfig K} (mod : WASNModel cfg)

/-! ### Section 2: Woodbury Expansion of the dMWF Fusion Matrix (Appendix A, Eq. (54)) -/

private lemma posDef_reducedLatCov (q : Fin K) : (reducedLatCov mod q).PosDef := by
  refine Matrix.PosDef.diagonal fun r ↦ ?_
  cases h : sharedOrderEmb cfg q r with
  | inl s =>
    simp only [R_xx_lat_def, R_ss_lat_def, Matrix.fromBlocks_apply₁₁, Matrix.diagonal_apply_eq]
    exact Complex.pos_iff.mpr ⟨mod.hSpeechPower s, rfl⟩
  | inr n =>
    simp only [R_xx_lat_def, R_nn_lat_def, Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply_eq]
    exact Complex.pos_iff.mpr ⟨mod.hNoisePower n, rfl⟩

private lemma shared_local_mul_R_xx_lat_eq_reduced (q : Fin K) :
    sharedLocalSteering cfg mod.A mod.B q * mod.R_xx_lat *
      (sharedLocalSteering cfg mod.A mod.B q)ᴴ =
      reducedSharedSteering cfg mod.A mod.B q * reducedLatCov mod q *
        (reducedSharedSteering cfg mod.A mod.B q)ᴴ := by
  ext m m'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, reducedLatCov_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hdiag : ∀ j : SourceIdx cfg,
      (∑ i : SourceIdx cfg,
        sharedLocalSteering cfg mod.A mod.B q m i * mod.R_xx_lat i j) *
        star (sharedLocalSteering cfg mod.A mod.B q m' j) =
      sharedLocalSteering cfg mod.A mod.B q m j * mod.R_xx_lat j j *
        star (sharedLocalSteering cfg mod.A mod.B q m' j) := by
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
      (fun j₁ hj₁ j₂ hj₂ h ↦ congrArg Subtype.val ((sharedObs cfg q).equivFin.injective h))
      (fun r _ ↦ ⟨sharedOrderEmb cfg q r, sharedOrderEmb_mem cfg q r,
        Equiv.apply_symm_apply (sharedObs cfg q).equivFin r⟩)
      (fun j hj ↦ ?_)
    have hemp : sharedOrderEmb cfg q ((sharedObs cfg q).equivFin ⟨j, hj⟩) = j :=
      congrArg Subtype.val (Equiv.symm_apply_apply (sharedObs cfg q).equivFin ⟨j, hj⟩)
    have h1 : reducedSharedSteering cfg mod.A mod.B q m ((sharedObs cfg q).equivFin ⟨j, hj⟩) =
        sharedLocalSteering cfg mod.A mod.B q m j := by
      refine (reducedSharedSteering_apply cfg mod.A mod.B q m _).trans ?_
      rw [hemp, sharedLocalSteering_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hj h)]
    have h2 : reducedSharedSteering cfg mod.A mod.B q m' ((sharedObs cfg q).equivFin ⟨j, hj⟩) =
        sharedLocalSteering cfg mod.A mod.B q m' j := by
      refine (reducedSharedSteering_apply cfg mod.A mod.B q m' _).trans ?_
      rw [hemp, sharedLocalSteering_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hj h)]
    rw [h1, h2, hemp]
  · intro j _ hj
    simp [sharedLocalSteering_apply, hj]

/-- Decomposition of the local received-signal covariance matrix at node $q$ into reduced shared
and unshared residual components:
$\mathbf{R}_{\mathbf{y}_q\mathbf{y}_q} =
\underline{\mathring{\mathbf{C}}}_q \underline{\mathring{\mathbf{R}}}_{\mathbf{xx},q}^{\mathrm{lat}}
\underline{\mathring{\mathbf{C}}}_q^{\mathrm{H}} +
\mathbf{R}_{\dot{\mathbf{y}}_q\dot{\mathbf{y}}_q}$. -/
theorem R_yy_local_eq_reduced_shared_add_ydot (q : Fin K) :
    mod.R_yy_local q =
      reducedSharedSteering cfg mod.A mod.B q * reducedLatCov mod q *
        (reducedSharedSteering cfg mod.A mod.B q)ᴴ + mod.R_ydot_local q := by
  have hcross1 :
      sharedLocalSteering cfg mod.A mod.B q * mod.R_xx_lat *
        (unsharedLocalSteering cfg mod.A mod.B q)ᴴ = 0 := by
    ext m₁ m₂
    simp only [Matrix.zero_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    apply Finset.sum_eq_zero
    intro j _
    rw [Finset.sum_eq_single j]
    · rw [mul_assoc, mul_left_comm, shared_mul_star_unshared_eq_zero mod q q j m₁ m₂, mul_zero]
    · intro i _ hij
      rw [R_xx_lat_apply_ne mod hij, mul_zero]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  have hcross2 :
      unsharedLocalSteering cfg mod.A mod.B q * mod.R_xx_lat *
        (sharedLocalSteering cfg mod.A mod.B q)ᴴ = 0 := by
    have h := congrArg Matrix.conjTranspose hcross1
    simpa [Matrix.mul_assoc, Matrix.conjTranspose_mul,
      mod.posDef_R_xx_lat.isHermitian.eq] using h
  have hloc : localSteering mod.A mod.B q =
      sharedLocalSteering cfg mod.A mod.B q + unsharedLocalSteering cfg mod.A mod.B q :=
    (sharedLocalSteering_add_unsharedLocalSteering cfg mod.A mod.B q).symm
  rw [R_yy_local_def, R_ydot_local_def, hloc, Matrix.add_mul, Matrix.conjTranspose_add,
    Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, hcross1, hcross2, add_zero, zero_add,
    shared_local_mul_R_xx_lat_eq_reduced]
  abel

/-- Local Woodbury Schur-complement matrix $\mathbf{X}_q =
(\underline{\mathring{\mathbf{R}}}_{\mathbf{xx},q}^{\mathrm{lat}})^{-1} +
\underline{\mathring{\mathbf{C}}}_q^{\mathrm{H}}
\mathbf{R}_{\dot{\mathbf{y}}_q\dot{\mathbf{y}}_q}^{-1}
\underline{\mathring{\mathbf{C}}}_q$ at node $q$. -/
noncomputable def X_local (q : Fin K) :
    Matrix (Fin (numShared cfg q)) (Fin (numShared cfg q)) ℂ :=
  (reducedLatCov mod q)⁻¹ +
    (reducedSharedSteering cfg mod.A mod.B q)ᴴ * (mod.R_ydot_local q)⁻¹ *
      reducedSharedSteering cfg mod.A mod.B q

theorem X_local_def (q : Fin K) :
    mod.X_local q =
      (reducedLatCov mod q)⁻¹ +
        (reducedSharedSteering cfg mod.A mod.B q)ᴴ * (mod.R_ydot_local q)⁻¹ *
          reducedSharedSteering cfg mod.A mod.B q := by
  rw [X_local]

/-- The local Schur-complement matrix $\mathbf{X}_q$ is positive definite. -/
theorem posDef_X_local (q : Fin K) : (mod.X_local q).PosDef := by
  have h1 : ((reducedLatCov mod q)⁻¹).PosDef := (mod.posDef_reducedLatCov q).inv
  have h2 :
      ((reducedSharedSteering cfg mod.A mod.B q)ᴴ * (mod.R_ydot_local q)⁻¹ *
        reducedSharedSteering cfg mod.A mod.B q).PosSemidef :=
    (mod.posDef_R_ydot_local q).inv.posSemidef.conjTranspose_mul_mul_same
      (reducedSharedSteering cfg mod.A mod.B q)
  rw [X_local_def]
  exact h1.add_posSemidef h2

/-- The local Schur-complement matrix $\mathbf{X}_q$ is invertible (`IsUnit`). -/
theorem isUnit_X_local (q : Fin K) : IsUnit (mod.X_local q) :=
  (mod.posDef_X_local q).isUnit

/-- Local Woodbury fusion factor $\underline{\mathbf{M}}_{qq} \in
\mathbb{C}^{\bar{Q}_q \times \bar{Q}_q}$ (Appendix A Eq. (54) and lines 995–1001, 1038 of
`pd_dmwf2025.tex`). -/
noncomputable def M_fusion (q : Fin K) :
    Matrix (Fin (numShared cfg q)) (Fin (numShared cfg q)) ℂ :=
  (mod.X_local q)⁻¹ *
    ∑ k ∈ otherNodes K q,
      (reducedSharedSteeringAt cfg mod.A mod.B k q)ᴴ * discoverySel cfg k q

theorem M_fusion_def (q : Fin K) :
    mod.M_fusion q =
      (mod.X_local q)⁻¹ *
        ∑ k ∈ otherNodes K q,
          (reducedSharedSteeringAt cfg mod.A mod.B k q)ᴴ * discoverySel cfg k q := by
  rw [M_fusion]

/-- Woodbury expansion of the dMWF fusion matrix (Appendix A Eq. (54) of `pd_dmwf2025.tex`):
$\overline{\mathbf{P}}_q = \boldsymbol{\Gamma}_q \underline{\mathring{\mathbf{C}}}_q
\underline{\mathbf{M}}_{qq}$. -/
theorem fusionMatrix_eq_woodbury (q : Fin K) :
    mod.fusionMatrix q =
      (mod.R_ydot_local q)⁻¹ * reducedSharedSteering cfg mod.A mod.B q * mod.M_fusion q := by
  let C := reducedSharedSteering cfg mod.A mod.B q
  let G := (mod.R_ydot_local q)⁻¹
  have hRyy : mod.R_yy_local q = mod.R_ydot_local q + C * reducedLatCov mod q * Cᴴ := by
    rw [mod.R_yy_local_eq_reduced_shared_add_ydot q, add_comm]
  have hinv_loc : (mod.R_yy_local q)⁻¹ = G - G * C * (mod.X_local q)⁻¹ * Cᴴ * G := by
    rw [hRyy, X_local_def]
    exact Matrix.add_mul_mul_inv_eq_sub _ C (reducedLatCov mod q) Cᴴ
      (mod.posDef_R_ydot_local q).isUnit (mod.posDef_reducedLatCov q).isUnit
      (by rw [← X_local_def]; exact mod.isUnit_X_local q)
  have hsub_loc :
      1 - (mod.X_local q)⁻¹ * (Cᴴ * G * C) = (mod.X_local q)⁻¹ * (reducedLatCov mod q)⁻¹ := by
    have h1 : (1 : Matrix (Fin (numShared cfg q)) (Fin (numShared cfg q)) ℂ) =
        (mod.X_local q)⁻¹ * mod.X_local q :=
      (Matrix.nonsing_inv_mul (mod.X_local q) (isUnit_det (mod.isUnit_X_local q))).symm
    rw [h1, X_local_def, Matrix.mul_add, add_sub_cancel_right, ← X_local_def]
  have hwood :
      (mod.R_yy_local q)⁻¹ * C = G * C * (mod.X_local q)⁻¹ * (reducedLatCov mod q)⁻¹ := by
    calc (mod.R_yy_local q)⁻¹ * C
        = G * C * (1 - (mod.X_local q)⁻¹ * (Cᴴ * G * C)) := by
          rw [hinv_loc, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = G * C * (mod.X_local q)⁻¹ * (reducedLatCov mod q)⁻¹ := by
          rw [hsub_loc]; simp only [Matrix.mul_assoc]
  have hcov :
      (reducedLatCov mod q)⁻¹ * reducedLatCov mod q = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_det (mod.posDef_reducedLatCov q).isUnit)
  calc mod.fusionMatrix q
      = (mod.R_yy_local q)⁻¹ * mod.R_yq_rho q := rfl
    _ = ((mod.R_yy_local q)⁻¹ * reducedSharedSteering cfg mod.A mod.B q) *
          (reducedLatCov mod q *
            ∑ k ∈ otherNodes K q,
              (reducedSharedSteeringAt cfg mod.A mod.B k q)ᴴ * discoverySel cfg k q) := by
        rw [mod.R_yq_rho_eq_reduced q]
        simp only [Matrix.mul_assoc]
    _ = ((mod.R_ydot_local q)⁻¹ * reducedSharedSteering cfg mod.A mod.B q *
          (mod.X_local q)⁻¹ * (reducedLatCov mod q)⁻¹) *
          (reducedLatCov mod q *
            ∑ k ∈ otherNodes K q,
              (reducedSharedSteeringAt cfg mod.A mod.B k q)ᴴ * discoverySel cfg k q) := by
        rw [hwood]
    _ = (mod.R_ydot_local q)⁻¹ * reducedSharedSteering cfg mod.A mod.B q *
          ((mod.X_local q)⁻¹ *
            ((reducedLatCov mod q)⁻¹ * reducedLatCov mod q) *
              ∑ k ∈ otherNodes K q,
                (reducedSharedSteeringAt cfg mod.A mod.B k q)ᴴ * discoverySel cfg k q) := by
        simp only [Matrix.mul_assoc]
    _ = (mod.R_ydot_local q)⁻¹ * reducedSharedSteering cfg mod.A mod.B q * mod.M_fusion q := by
        rw [hcov, Matrix.mul_one, M_fusion_def, Matrix.mul_assoc]

/-- Invertibility of the Woodbury fusion factor $\underline{\mathbf{M}}_{qq}$ under
`WASNModel.DiscoveryNonDegen` (repaired Appendix A line 1038 of `pd_dmwf2025.tex`). -/
theorem isUnit_M_fusion (hNonDegen : mod.DiscoveryNonDegen) (q : Fin K) :
    IsUnit (mod.M_fusion q) := by
  have hXinv : IsUnit (mod.X_local q)⁻¹ :=
    Matrix.isUnit_nonsing_inv_iff.mpr (mod.isUnit_X_local q)
  rw [M_fusion_def]
  exact hXinv.mul (hNonDegen q)

/-! ### Section 3: Optimal dMWF Estimation Filter and Theorem 1 (Eqs. (55)–(57)) -/

/-- Optimal local filter component $\mathbf{W}_{kk}^{\mathrm{opt}} = \hat{\mathbf{W}}_{kk}$
at node $k$ (Appendix A Eq. (57) of `pd_dmwf2025.tex`). -/
noncomputable def Wkk_opt (k : Fin K) : Matrix (Fin (cfg.M k)) (Fin cfg.D) ℂ :=
  Matrix.of fun m d ↦ mod.centralizedMWF k ⟨k, m⟩ d

theorem Wkk_opt_def (k : Fin K) :
    mod.Wkk_opt k = Matrix.of fun m d ↦ mod.centralizedMWF k ⟨k, m⟩ d := by
  rw [Wkk_opt]

@[simp]
theorem Wkk_opt_apply (k : Fin K) (m : Fin (cfg.M k)) (d : Fin cfg.D) :
    mod.Wkk_opt k m d = mod.centralizedMWF k ⟨k, m⟩ d := by
  rw [Wkk_opt_def]; rfl

/-- Candidate optimal dMWF estimation filter
$\tilde{\mathbf{W}}_k^{\mathrm{opt}} =
[\hat{\mathbf{W}}_{kk}^{\mathrm{T}} \mid
(\underline{\mathbf{M}}_{qq}^{-1}\underline{\mathbf{M}}_{kq})^{\mathrm{T}}]_{q \neq k}^{\mathrm{T}}$
(Appendix A Eqs. (56)–(57) of `pd_dmwf2025.tex`). -/
noncomputable def Wtilde_opt (k : Fin K) : Matrix (ObsIdx cfg k) (Fin cfg.D) ℂ :=
  assembleEstFilter (mod.Wkk_opt k) (fun q _ ↦ (mod.M_fusion q)⁻¹ * mod.M_reduced k q)

theorem Wtilde_opt_def (k : Fin K) :
    mod.Wtilde_opt k =
      assembleEstFilter (mod.Wkk_opt k) (fun q _ ↦ (mod.M_fusion q)⁻¹ * mod.M_reduced k q) := by
  rw [Wtilde_opt]

@[simp]
theorem Wtilde_opt_apply_inl (k : Fin K) (m : Fin (cfg.M k)) (d : Fin cfg.D) :
    mod.Wtilde_opt k (Sum.inl m) d = mod.centralizedMWF k ⟨k, m⟩ d := by
  rw [Wtilde_opt_def]; rfl

@[simp]
theorem Wtilde_opt_apply_inr (k : Fin K) (q : {q : Fin K // q ≠ k})
    (r : Fin (numShared cfg q.1)) (d : Fin cfg.D) :
    mod.Wtilde_opt k (Sum.inr ⟨q, r⟩) d = ((mod.M_fusion q.1)⁻¹ * mod.M_reduced k q.1) r d := by
  rw [Wtilde_opt_def]; rfl

/-- Exact network-wide reconstruction $\mathbf{D}_k \tilde{\mathbf{W}}_k^{\mathrm{opt}} =
\hat{\mathbf{W}}_k$ using the dMWF fusion matrices $\{\overline{\mathbf{P}}_q\}_{q \in \mathcal{K}}$
under `WASNModel.DiscoveryNonDegen`
(Appendix A Eq. (55) and Eqs. (56)–(57) of `pd_dmwf2025.tex`). -/
theorem liftMatrix_fusion_mul_opt (hNonDegen : mod.DiscoveryNonDegen) (k : Fin K) :
    liftMatrix cfg mod.fusionMatrix k * mod.Wtilde_opt k = mod.centralizedMWF k := by
  ext ⟨q, m⟩ d
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  by_cases hqk : q = k
  · subst hqk
    have hleft :
        (∑ m' : Fin (cfg.M q),
          liftMatrix cfg mod.fusionMatrix q ⟨q, m⟩ (Sum.inl m') *
            mod.Wtilde_opt q (Sum.inl m') d) = mod.centralizedMWF q ⟨q, m⟩ d := by
      simp [liftMatrix_apply_inl]
    have hright :
        (∑ qr : (q' : {q' : Fin K // q' ≠ q}) × Fin (numShared cfg q'.1),
          liftMatrix cfg mod.fusionMatrix q ⟨q, m⟩ (Sum.inr qr) *
            mod.Wtilde_opt q (Sum.inr qr) d) = 0 := by
      apply Finset.sum_eq_zero
      rintro ⟨q', r⟩ _
      rw [liftMatrix_apply_inr, dite_eq_right (fun h ↦ absurd h.symm q'.2), zero_mul]
    rw [hleft, hright, add_zero]
  · have hleft :
        (∑ m' : Fin (cfg.M k),
          liftMatrix cfg mod.fusionMatrix k ⟨q, m⟩ (Sum.inl m') *
            mod.Wtilde_opt k (Sum.inl m') d) = 0 := by
      apply Finset.sum_eq_zero
      intro m' _
      rw [liftMatrix_apply_inl, dite_eq_right (fun h ↦ absurd h hqk), zero_mul]
    have hright :
        (∑ qr : (q' : {q' : Fin K // q' ≠ k}) × Fin (numShared cfg q'.1),
          liftMatrix cfg mod.fusionMatrix k ⟨q, m⟩ (Sum.inr qr) *
            mod.Wtilde_opt k (Sum.inr qr) d) =
          (mod.fusionMatrix q * ((mod.M_fusion q)⁻¹ * mod.M_reduced k q)) m d := by
      rw [Fintype.sum_sigma]
      rw [Finset.sum_eq_single ⟨q, hqk⟩]
      · simp [liftMatrix_apply_inr, Matrix.mul_apply]
      · intro q' _ hq'
        have hne : q ≠ q'.1 := fun h ↦ hq' (Subtype.ext h.symm)
        apply Finset.sum_eq_zero
        intro r _
        rw [liftMatrix_apply_inr, dite_eq_right (fun h ↦ absurd h hne), zero_mul]
      · intro hmem
        exact absurd (Finset.mem_univ (⟨q, hqk⟩ : {q' : Fin K // q' ≠ k})) hmem
    rw [hleft, zero_add, hright, mod.fusionMatrix_eq_woodbury q]
    have hunit :
        mod.M_fusion q * (mod.M_fusion q)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ (isUnit_det (mod.isUnit_M_fusion hNonDegen q))
    have hsimp :
        (mod.R_ydot_local q)⁻¹ * reducedSharedSteering cfg mod.A mod.B q * mod.M_fusion q *
            ((mod.M_fusion q)⁻¹ * mod.M_reduced k q) =
          (mod.R_ydot_local q)⁻¹ * reducedSharedSteering cfg mod.A mod.B q *
            mod.M_reduced k q := by
      calc (mod.R_ydot_local q)⁻¹ * reducedSharedSteering cfg mod.A mod.B q * mod.M_fusion q *
              ((mod.M_fusion q)⁻¹ * mod.M_reduced k q)
          = (mod.R_ydot_local q)⁻¹ * reducedSharedSteering cfg mod.A mod.B q *
              (mod.M_fusion q * (mod.M_fusion q)⁻¹) * mod.M_reduced k q := by
            simp only [Matrix.mul_assoc]
        _ = (mod.R_ydot_local q)⁻¹ * reducedSharedSteering cfg mod.A mod.B q *
              mod.M_reduced k q := by
            rw [hunit, Matrix.mul_one]
    rw [hsimp, ← mod.centralizedMWF_remote_block k q hqk m d]

/-- The dMWF LMMSE objective at $\tilde{\mathbf{W}}_k$ equals the centralized LMMSE objective at
$\mathbf{D}_k \tilde{\mathbf{W}}_k$. -/
theorem lmmseObj_liftMatrix_eq
    (P : ∀ q : Fin K, Matrix (Fin (cfg.M q)) (Fin (numShared cfg q)) ℂ)
    (Rdd : Matrix (Fin cfg.D) (Fin cfg.D) ℂ) (k : Fin K)
    (Wtilde : Matrix (ObsIdx cfg k) (Fin cfg.D) ℂ) :
    lmmseObj (mod.R_ytilde_ytilde P k) (mod.R_ytilde_d P k) Rdd Wtilde =
      lmmseObj mod.R_yy (mod.R_yd k) Rdd (liftMatrix cfg P k * Wtilde) := by
  simp only [lmmseObj_apply, R_ytilde_ytilde_def, R_ytilde_d_def, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- Uniqueness identification of the dMWF estimation filter under `WASNModel.DiscoveryNonDegen`
(Appendix A lines 1073–1081 of `pd_dmwf2025.tex`):
$\tilde{\mathbf{W}}_k = \tilde{\mathbf{W}}_k^{\mathrm{opt}}$. -/
theorem dmwfEstFilter_eq_opt (hNonDegen : mod.DiscoveryNonDegen) (k : Fin K) :
    mod.dmwfEstFilter mod.fusionMatrix k = mod.Wtilde_opt k := by
  have hne :
      mod.R_ytilde_ytilde mod.fusionMatrix k * mod.Wtilde_opt k =
        mod.R_ytilde_d mod.fusionMatrix k := by
    calc mod.R_ytilde_ytilde mod.fusionMatrix k * mod.Wtilde_opt k
        = (liftMatrix cfg mod.fusionMatrix k)ᴴ *
            (mod.R_yy * (liftMatrix cfg mod.fusionMatrix k * mod.Wtilde_opt k)) := by
          simp only [R_ytilde_ytilde_def, Matrix.mul_assoc]
      _ = (liftMatrix cfg mod.fusionMatrix k)ᴴ * (mod.R_yy * mod.centralizedMWF k) := by
          rw [mod.liftMatrix_fusion_mul_opt hNonDegen k]
      _ = (liftMatrix cfg mod.fusionMatrix k)ᴴ * mod.R_yd k := by
          rw [centralizedMWF_def,
            ← Matrix.mul_assoc mod.R_yy mod.R_yy⁻¹ (mod.R_yd k),
            Matrix.mul_nonsing_inv _ (isUnit_det mod.isUnit_R_yy), Matrix.one_mul]
      _ = mod.R_ytilde_d mod.fusionMatrix k := rfl
  have hunit :=
    mod.isUnit_R_ytilde_ytilde mod.fusionMatrix (mod.fusionMatrix_mulVec_injective hNonDegen) k
  have hopt_eq : mod.Wtilde_opt k = mod.dmwfEstFilter mod.fusionMatrix k := by
    calc mod.Wtilde_opt k
        = ((mod.R_ytilde_ytilde mod.fusionMatrix k)⁻¹ *
            mod.R_ytilde_ytilde mod.fusionMatrix k) * mod.Wtilde_opt k := by
          rw [Matrix.nonsing_inv_mul _ (isUnit_det hunit), Matrix.one_mul]
      _ = (mod.R_ytilde_ytilde mod.fusionMatrix k)⁻¹ * mod.R_ytilde_d mod.fusionMatrix k := by
          rw [Matrix.mul_assoc, hne]
      _ = mod.dmwfEstFilter mod.fusionMatrix k := rfl
  have hobj :
      lmmseObj (mod.R_ytilde_ytilde mod.fusionMatrix k) (mod.R_ytilde_d mod.fusionMatrix k) 0
          (mod.Wtilde_opt k) =
        lmmseObj (mod.R_ytilde_ytilde mod.fusionMatrix k) (mod.R_ytilde_d mod.fusionMatrix k) 0
          (mod.dmwfEstFilter mod.fusionMatrix k) := by
    rw [hopt_eq]
  exact ((mod.dmwfEstFilter_eq_iff mod.fusionMatrix
    (mod.fusionMatrix_mulVec_injective hNonDegen) 0 k (mod.Wtilde_opt k)).mp hobj).symm

/-- **Theorem 1** (`pd_dmwf2025.tex`, Section III.D, line 645 and Appendix A, line 1081, repaired
with `WASNModel.DiscoveryNonDegen`): under `WASNModel` and `mod.DiscoveryNonDegen`, for every node
$k \in \mathcal{K}$:
1. the dMWF network-wide filter equals the centralized MWF ($\mathbf{W}_k = \hat{\mathbf{W}}_k$);
2. on any second-order `SignalRealization`, the dMWF desired signal estimate matches the
   centralized desired signal estimate ($\tilde{\mathbf{W}}_k^{\mathrm{H}}\tilde{\mathbf{y}}_k =
   \hat{\mathbf{W}}_k^{\mathrm{H}}\mathbf{y}$); and
3. the dMWF LMMSE objective equals the centralized LMMSE objective. -/
theorem theorem1_dmwf_optimality (hNonDegen : mod.DiscoveryNonDegen) (k : Fin K) :
    mod.networkWideFilter mod.fusionMatrix k = mod.centralizedMWF k ∧
    (∀ {Ω : Type*} [MeasureTheory.MeasureSpace Ω] {μ : MeasureTheory.Measure Ω}
      (sig : SignalRealization mod Ω μ) (ω : Ω),
      sig.applyEstFilter mod.fusionMatrix (mod.dmwfEstFilter mod.fusionMatrix k) ω =
        sig.applyCentralFilter (mod.centralizedMWF k) ω) ∧
    (∀ Rdd : Matrix (Fin cfg.D) (Fin cfg.D) ℂ,
      lmmseObj (mod.R_ytilde_ytilde mod.fusionMatrix k) (mod.R_ytilde_d mod.fusionMatrix k) Rdd
          (mod.dmwfEstFilter mod.fusionMatrix k) =
        lmmseObj mod.R_yy (mod.R_yd k) Rdd (mod.centralizedMWF k)) := by
  have hnw : mod.networkWideFilter mod.fusionMatrix k = mod.centralizedMWF k := by
    rw [networkWideFilter_def, mod.dmwfEstFilter_eq_opt hNonDegen k,
      mod.liftMatrix_fusion_mul_opt hNonDegen k]
  refine ⟨hnw, fun sig ω ↦ ?_, fun Rdd ↦ ?_⟩
  · rw [sig.applyEstFilter_eq_applyCentralFilter, ← networkWideFilter_def, hnw]
  · rw [mod.lmmseObj_liftMatrix_eq, ← networkWideFilter_def, hnw]

/-- Reduced-bandwidth discovery corollary of Theorem 1: whenever both `mod.DiscoveryNonDegen` and
the reduced discovery non-degeneracy condition `hRed` hold at every node, the padded
reduced-bandwidth fusion matrices `mod.reducedDiscoveryFusionMatrix pad` also achieve exact
centralized MWF optimality. -/
theorem theorem1_reducedDiscovery_optimality
    (hNonDegen : mod.DiscoveryNonDegen)
    (pad : ∀ k q : Fin K,
      Matrix (Fin (numShared cfg q - numJointObs cfg k q)) (Fin (numJointObs cfg k q)) ℂ)
    (hRed : ∀ q : Fin K,
      IsUnit (∑ k ∈ otherNodes K q,
        (reducedSharedSteeringAt cfg mod.A mod.B k q)ᴴ *
          reducedDiscoverySel cfg k q *
          (extendedDiscoveryPad cfg k q (pad k q))ᴴ))
    (k : Fin K) :
    mod.networkWideFilter (mod.reducedDiscoveryFusionMatrix pad) k = mod.centralizedMWF k ∧
    (∀ {Ω : Type*} [MeasureTheory.MeasureSpace Ω] {μ : MeasureTheory.Measure Ω}
      (sig : SignalRealization mod Ω μ) (ω : Ω),
      sig.applyEstFilter (mod.reducedDiscoveryFusionMatrix pad)
          (mod.dmwfEstFilter (mod.reducedDiscoveryFusionMatrix pad) k) ω =
        sig.applyCentralFilter (mod.centralizedMWF k) ω) ∧
    (∀ Rdd : Matrix (Fin cfg.D) (Fin cfg.D) ℂ,
      lmmseObj (mod.R_ytilde_ytilde (mod.reducedDiscoveryFusionMatrix pad) k)
          (mod.R_ytilde_d (mod.reducedDiscoveryFusionMatrix pad) k) Rdd
          (mod.dmwfEstFilter (mod.reducedDiscoveryFusionMatrix pad) k) =
        lmmseObj mod.R_yy (mod.R_yd k) Rdd (mod.centralizedMWF k)) := by
  have hred := mod.reducedDiscovery_invariance hNonDegen pad hRed
  have hthm1 := mod.theorem1_dmwf_optimality hNonDegen k
  have hnw : mod.networkWideFilter (mod.reducedDiscoveryFusionMatrix pad) k =
      mod.centralizedMWF k := (hred.2.1 k).trans hthm1.1
  refine ⟨hnw, fun sig ω ↦ (hred.2.2 k sig ω).trans (hthm1.2.1 sig ω), fun Rdd ↦ ?_⟩
  rw [mod.lmmseObj_liftMatrix_eq, ← networkWideFilter_def, hnw]

end WASNModel

/-! ### Section 4: Periodic Discovery Algorithm 1 (Section III.D, lines 612–643) -/

/-- Fusion matrix state produced by Algorithm 1 (`alg:dmwf`, `pd_dmwf2025.tex` lines 612–643) on
a time-indexed sequence of frame models `frames : ℕ → WASNModel cfg` with discovery period
`N_ds`: at frame `t`, if `t % N_ds = 0` (including `t = 0`), every node updates its fusion matrix
via the discovery step; otherwise, nodes reuse the fusion matrices from the previous frame. -/
noncomputable def alg1FusionMatrix {cfg : WASNConfig K} (frames : ℕ → WASNModel cfg)
    (N_ds : ℕ) : ℕ → ∀ q : Fin K, Matrix (Fin (cfg.M q)) (Fin (numShared cfg q)) ℂ
  | 0 => (frames 0).fusionMatrix
  | t + 1 =>
    if (t + 1) % N_ds = 0 then (frames (t + 1)).fusionMatrix
    else alg1FusionMatrix frames N_ds t

@[simp]
theorem alg1FusionMatrix_zero {cfg : WASNConfig K} (frames : ℕ → WASNModel cfg) (N_ds : ℕ) :
    alg1FusionMatrix frames N_ds 0 = (frames 0).fusionMatrix := by
  rw [alg1FusionMatrix]

theorem alg1FusionMatrix_succ {cfg : WASNConfig K} (frames : ℕ → WASNModel cfg)
    (N_ds t : ℕ) :
    alg1FusionMatrix frames N_ds (t + 1) =
      if (t + 1) % N_ds = 0 then (frames (t + 1)).fusionMatrix
      else alg1FusionMatrix frames N_ds t := by
  rw [alg1FusionMatrix]

private lemma last_discovery_succ {N_ds t : ℕ} (hN : 0 < N_ds) (hmod : (t + 1) % N_ds ≠ 0) :
    (t + 1) - (t + 1) % N_ds = t - t % N_ds := by
  have hne1 : N_ds ≠ 1 := by
    intro h1
    apply hmod
    rw [h1, Nat.mod_one]
  have hgt1 : 1 < N_ds := by omega
  have hmod1 : 1 % N_ds = 1 := Nat.mod_eq_of_lt hgt1
  have hlt : t % N_ds < N_ds := Nat.mod_lt t hN
  have hne_wrap : t % N_ds + 1 ≠ N_ds := by
    intro heq
    apply hmod
    rw [Nat.add_mod, hmod1, heq, Nat.mod_self]
  have hlt_wrap : t % N_ds + 1 < N_ds := by omega
  have hsucc_mod : (t + 1) % N_ds = t % N_ds + 1 := by
    rw [Nat.add_mod, hmod1]
    exact Nat.mod_eq_of_lt hlt_wrap
  omega

/-- For any positive discovery period `0 < N_ds`, the Algorithm 1 fusion matrix at frame `t`
equals the discovery fusion matrix computed at the most recent discovery step `t - t % N_ds`. -/
theorem alg1FusionMatrix_eq_last_discovery {cfg : WASNConfig K} (frames : ℕ → WASNModel cfg)
    {N_ds : ℕ} (hN : 0 < N_ds) (t : ℕ) :
    alg1FusionMatrix frames N_ds t = (frames (t - t % N_ds)).fusionMatrix := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [alg1FusionMatrix_succ]
    by_cases hmod : (t + 1) % N_ds = 0
    · simp [hmod]
    · simp [hmod, ih, last_discovery_succ hN hmod]

/-- At any discovery frame `t % N_ds = 0`, the Algorithm 1 fusion matrix equals
`(frames t).fusionMatrix`. -/
theorem alg1FusionMatrix_at_discovery {cfg : WASNConfig K} (frames : ℕ → WASNModel cfg)
    (N_ds t : ℕ) (ht : t % N_ds = 0) :
    alg1FusionMatrix frames N_ds t = (frames t).fusionMatrix := by
  cases t with
  | zero => simp
  | succ t => simp [alg1FusionMatrix_succ, ht]

/-- Algorithm 1 dMWF estimation filter at node `k` and frame `t` (lines 634–638 of
`pd_dmwf2025.tex`). -/
noncomputable def alg1EstFilter {cfg : WASNConfig K} (frames : ℕ → WASNModel cfg)
    (N_ds t : ℕ) (k : Fin K) : Matrix (ObsIdx cfg k) (Fin cfg.D) ℂ :=
  (frames t).dmwfEstFilter (alg1FusionMatrix frames N_ds t) k

theorem alg1EstFilter_def {cfg : WASNConfig K} (frames : ℕ → WASNModel cfg)
    (N_ds t : ℕ) (k : Fin K) :
    alg1EstFilter frames N_ds t k =
      (frames t).dmwfEstFilter (alg1FusionMatrix frames N_ds t) k := by
  rw [alg1EstFilter]

/-- Algorithm 1 equivalent network-wide filter at node `k` and frame `t`. -/
noncomputable def alg1NetworkWideFilter {cfg : WASNConfig K} (frames : ℕ → WASNModel cfg)
    (N_ds t : ℕ) (k : Fin K) : Matrix (SensorIdx cfg) (Fin cfg.D) ℂ :=
  (frames t).networkWideFilter (alg1FusionMatrix frames N_ds t) k

theorem alg1NetworkWideFilter_def {cfg : WASNConfig K} (frames : ℕ → WASNModel cfg)
    (N_ds t : ℕ) (k : Fin K) :
    alg1NetworkWideFilter frames N_ds t k =
      (frames t).networkWideFilter (alg1FusionMatrix frames N_ds t) k := by
  rw [alg1NetworkWideFilter]

/-- Algorithm 1 desired signal estimate at node `k`, frame `t`, and sample `ω` (line 639 of
`pd_dmwf2025.tex`). -/
noncomputable def alg1Estimate {cfg : WASNConfig K} (frames : ℕ → WASNModel cfg)
    {Ω : Type*} [MeasureTheory.MeasureSpace Ω] {μ : MeasureTheory.Measure Ω}
    (sig : ∀ t : ℕ, SignalRealization (frames t) Ω μ)
    (N_ds t : ℕ) (k : Fin K) (ω : Ω) : Fin cfg.D → ℂ :=
  (sig t).applyEstFilter (alg1FusionMatrix frames N_ds t) (alg1EstFilter frames N_ds t k) ω

theorem alg1Estimate_def {cfg : WASNConfig K} (frames : ℕ → WASNModel cfg)
    {Ω : Type*} [MeasureTheory.MeasureSpace Ω] {μ : MeasureTheory.Measure Ω}
    (sig : ∀ t : ℕ, SignalRealization (frames t) Ω μ)
    (N_ds t : ℕ) (k : Fin K) (ω : Ω) :
    alg1Estimate frames sig N_ds t k ω =
      (sig t).applyEstFilter (alg1FusionMatrix frames N_ds t)
        (alg1EstFilter frames N_ds t k) ω := by
  rw [alg1Estimate]

/-- Optimality of Algorithm 1 (`alg:dmwf`, `pd_dmwf2025.tex` lines 612–643) whenever `0 < N_ds`,
the acoustic environment at frame `t` agrees with the most recent discovery frame `t - t % N_ds`,
and `(frames t).DiscoveryNonDegen` holds: the Algorithm 1 filter, desired signal estimate, and
LMMSE objective equal those of the centralized MWF at frame `t`. -/
theorem alg1_periodic_dmwf_optimal {cfg : WASNConfig K} (frames : ℕ → WASNModel cfg)
    {N_ds : ℕ} (hN : 0 < N_ds) (t : ℕ) (hstat : frames (t - t % N_ds) = frames t)
    (hNonDegen : (frames t).DiscoveryNonDegen) (k : Fin K) :
    alg1NetworkWideFilter frames N_ds t k = (frames t).centralizedMWF k ∧
    (∀ {Ω : Type*} [MeasureTheory.MeasureSpace Ω] {μ : MeasureTheory.Measure Ω}
      (sig : ∀ s : ℕ, SignalRealization (frames s) Ω μ) (ω : Ω),
      alg1Estimate frames sig N_ds t k ω =
        (sig t).applyCentralFilter ((frames t).centralizedMWF k) ω) ∧
    (∀ Rdd : Matrix (Fin cfg.D) (Fin cfg.D) ℂ,
      lmmseObj ((frames t).R_ytilde_ytilde (alg1FusionMatrix frames N_ds t) k)
          ((frames t).R_ytilde_d (alg1FusionMatrix frames N_ds t) k) Rdd
          (alg1EstFilter frames N_ds t k) =
        lmmseObj (frames t).R_yy ((frames t).R_yd k) Rdd ((frames t).centralizedMWF k)) := by
  have hP : alg1FusionMatrix frames N_ds t = (frames t).fusionMatrix := by
    rw [alg1FusionMatrix_eq_last_discovery frames hN t, hstat]
  have hthm := (frames t).theorem1_dmwf_optimality hNonDegen k
  refine ⟨?_, fun sig ω ↦ ?_, fun Rdd ↦ ?_⟩
  · simpa [alg1NetworkWideFilter, hP] using hthm.1
  · simpa [alg1Estimate, alg1EstFilter, hP] using hthm.2.1 (sig t) ω
  · simpa [alg1EstFilter, hP] using hthm.2.2 Rdd

/-- Stationary specialization of Algorithm 1: for a constant `WASNModel` satisfying
`mod.DiscoveryNonDegen` across all time frames, periodic discovery achieves centralized MWF
optimality at every time frame `t : ℕ`. -/
theorem alg1_stationary_dmwf_optimal {cfg : WASNConfig K} (mod : WASNModel cfg)
    (hNonDegen : mod.DiscoveryNonDegen) {N_ds : ℕ} (hN : 0 < N_ds) (t : ℕ) (k : Fin K) :
    alg1NetworkWideFilter (fun _ ↦ mod) N_ds t k = mod.centralizedMWF k ∧
    (∀ {Ω : Type*} [MeasureTheory.MeasureSpace Ω] {μ : MeasureTheory.Measure Ω}
      (sig : SignalRealization mod Ω μ) (ω : Ω),
      alg1Estimate (fun _ ↦ mod) (fun _ ↦ sig) N_ds t k ω =
        sig.applyCentralFilter (mod.centralizedMWF k) ω) := by
  have h := alg1_periodic_dmwf_optimal (fun _ ↦ mod) hN t rfl hNonDegen k
  exact ⟨h.1, fun sig ω ↦ h.2.1 (fun _ ↦ sig) ω⟩

end Papers.arxiv_2603_09735
