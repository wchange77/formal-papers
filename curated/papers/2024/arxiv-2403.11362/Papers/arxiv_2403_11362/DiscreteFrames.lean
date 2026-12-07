module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elias Zea, Marco Laudato, Joakim Andén, "A
   boostlet transform for wave-based acoustic signal processing in space-time", arXiv:2403.11362
   (v1), https://arxiv.org/abs/2403.11362, DOI: https://doi.org/10.1016/j.sigpro.2026.110528.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Papers.arxiv_2403_11362.Admissibility
public import Papers.arxiv_2403_11362.MeyerConstruction

/-!
# Discrete Boostlet Frames

This module formalizes Section 4.1 and the first half of Section 4.2 (Definitions 4.1–4.5 and
Theorem 4.1, Appendix F) of Zea, Laudato, and Andén (`arXiv:2403.11362v1`):

* General Hilbert-space frame definitions on $L^2(\mathbb{R}^2)$: analysis operator
  (`frameAnalysis`, Definition 4.1, Eq. 33), synthesis operator (`frameSynthesis`, Definition 4.2,
  Eq. 34), frames (`HasFrameBounds`, `IsFrame`, Definition 4.3, Eq. 35), and tight / Parseval frames
  (`IsTightFrame`, `IsParsevalFrame`, Definition 4.4).
* Discrete boostlet atoms $\psi_{\ell, n, m}$ and far-field atoms $\psi^*_{\ell, n, m}$ for
  $\ell, n \in \mathbb{Z}$, $m \in \mathbb{Z}^2$, and boost step $\delta > 0$
  (`discreteBoostletAtom`, `discreteBoostletAtomLp`, `discreteFarFieldBoostletAtomLp`, Eq. 36),
  together with `IsBoostletFrame` and `IsParsevalBoostletFrame` (Definition 4.5, Eq. 37).
* Theorem 4.1 (`thm_frame`, `\label{thm:frame}`, Appendix F): if $\hat{\psi}$ is supported inside
  an open disk of diameter $1$ (radius $1/2$) and the discrete Littlewood–Paley sum
  $\sum_{\ell, n \in \mathbb{Z}} (|\hat{\psi}(D_{2^\ell} B_{n\delta}\xi)|^2 +
  |\hat{\psi}^*(D_{2^\ell} B_{n\delta}\xi)|^2)$ lies in $[A, B]$ almost everywhere with
  $0 < A \le B$,
  then $\{\psi_{\ell, n, m}, \psi^*_{\ell, n, m}\}$ forms a frame for $L^2(\mathbb{R}^2)$ with
  frame bounds $A$ and $B$.
-/

public section

open MeasureTheory Set Filter
open scoped ComplexConjugate ENNReal FourierTransform Matrix RealInnerProductSpace

namespace Papers.arxiv_2403_11362

/-! ### Frame Theory Preliminaries (Section 4.1, Definitions 4.1–4.4) -/

/-- Definition 4.1 (Eq. 33): the *decomposition* or *analysis* of a signal
$f \in L^2(\mathbb{R}^2)$ with respect to a discrete collection
$\{\psi_\gamma\}_{\gamma \in \Gamma} \subset L^2(\mathbb{R}^2)$ sends $f$ to the coefficient
sequence $c_\gamma = \langle \psi_\gamma, f \rangle$. -/
noncomputable def frameAnalysis {Γ : Type*}
    (ψ : Γ → Lp ℂ 2 (volume : Measure SpaceTime))
    (f : Lp ℂ 2 (volume : Measure SpaceTime)) (γ : Γ) : ℂ :=
  inner ℂ (ψ γ) f

/-- Definition 4.2 (Eq. 34): the *synthesis* of a coefficient sequence $c : \Gamma \to \mathbb{C}$
with respect to $\{\psi_\gamma\}_{\gamma \in \Gamma} \subset L^2(\mathbb{R}^2)$ is
$\sum_{\gamma \in \Gamma} c_\gamma \psi_\gamma$. -/
noncomputable def frameSynthesis {Γ : Type*}
    (ψ : Γ → Lp ℂ 2 (volume : Measure SpaceTime)) (c : Γ → ℂ) :
    Lp ℂ 2 (volume : Measure SpaceTime) :=
  ∑' γ : Γ, c γ • ψ γ

/-- Quantitative frame bound condition (Eq. 35): constants $0 < A \le B$ such that for all
$f \in L^2(\mathbb{R}^2)$,
$A \|f\|_2^2 \le \sum_{\gamma \in \Gamma} |\langle \psi_\gamma, f \rangle|^2 \le B \|f\|_2^2$. -/
def HasFrameBounds {Γ : Type*}
    (ψ : Γ → Lp ℂ 2 (volume : Measure SpaceTime)) (A B : ℝ) : Prop :=
  0 < A ∧ A ≤ B ∧
    ∀ f : Lp ℂ 2 (volume : Measure SpaceTime),
      Summable (fun γ : Γ ↦ ‖frameAnalysis ψ f γ‖ ^ 2) ∧
        A * ‖f‖ ^ 2 ≤ ∑' γ : Γ, ‖frameAnalysis ψ f γ‖ ^ 2 ∧
        ∑' γ : Γ, ‖frameAnalysis ψ f γ‖ ^ 2 ≤ B * ‖f‖ ^ 2

/-- Definition 4.3 (Eq. 35): a countable family $\{\psi_\gamma\}_{\gamma \in \Gamma}$ in
$L^2(\mathbb{R}^2)$ is a *frame* if it admits frame bounds $0 < A \le B$. -/
def IsFrame {Γ : Type*}
    (ψ : Γ → Lp ℂ 2 (volume : Measure SpaceTime)) : Prop :=
  ∃ A B : ℝ, HasFrameBounds ψ A B

/-- Definition 4.4: a frame $\{\psi_\gamma\}_{\gamma \in \Gamma}$ is a *tight frame* if it admits
equal frame bounds $A = B > 0$. -/
def IsTightFrame {Γ : Type*}
    (ψ : Γ → Lp ℂ 2 (volume : Measure SpaceTime)) : Prop :=
  ∃ A : ℝ, HasFrameBounds ψ A A

/-- Definition 4.4: a frame $\{\psi_\gamma\}_{\gamma \in \Gamma}$ is a *Parseval frame* if
$A = B = 1$, i.e. $\sum_{\gamma \in \Gamma} |\langle \psi_\gamma, f \rangle|^2 = \|f\|_2^2$ for
all $f \in L^2(\mathbb{R}^2)$. -/
def IsParsevalFrame {Γ : Type*}
    (ψ : Γ → Lp ℂ 2 (volume : Measure SpaceTime)) : Prop :=
  HasFrameBounds ψ 1 1

theorem IsParsevalFrame.isTightFrame {Γ : Type*}
    {ψ : Γ → Lp ℂ 2 (volume : Measure SpaceTime)} (h : IsParsevalFrame ψ) :
    IsTightFrame ψ :=
  ⟨1, h⟩

theorem IsTightFrame.isFrame {Γ : Type*}
    {ψ : Γ → Lp ℂ 2 (volume : Measure SpaceTime)} (h : IsTightFrame ψ) :
    IsFrame ψ := by
  obtain ⟨A, hA⟩ := h
  exact ⟨A, A, hA⟩

/-! ### Discrete Boostlet Atoms and Frames (Section 4.2, Eq. 36–37) -/

/-- Embedding of an integer lattice vector $m \in \mathbb{Z}^2$ into space-time $\mathbb{R}^2$. -/
noncomputable def latticeST (m : Fin 2 → ℤ) : SpaceTime :=
  mkST (m 0 : ℝ) (m 1 : ℝ)

@[simp]
theorem latticeST_apply_zero (m : Fin 2 → ℤ) : latticeST m 0 = (m 0 : ℝ) := by
  simp [latticeST, mkST_def]

@[simp]
theorem latticeST_apply_one (m : Fin 2 → ℤ) : latticeST m 1 = (m 1 : ℝ) := by
  simp [latticeST, mkST_def]

theorem latticeST_sub (m₁ m₂ : Fin 2 → ℤ) :
    latticeST (m₁ - m₂) = latticeST m₁ - latticeST m₂ := by
  apply spaceTime_ext <;> simp

theorem latticeST_ne_zero {m : Fin 2 → ℤ} (hm : m ≠ 0) : latticeST m ≠ 0 := by
  intro h
  apply hm
  ext i
  fin_cases i
  · have h0 := congr_arg (fun v : SpaceTime ↦ v 0) h
    simp only [latticeST_apply_zero, PiLp.zero_apply, Int.cast_eq_zero] at h0
    exact h0
  · have h1 := congr_arg (fun v : SpaceTime ↦ v 1) h
    simp only [latticeST_apply_one, PiLp.zero_apply, Int.cast_eq_zero] at h1
    exact h1

/-- Equation (36): discrete near-field boostlet atom
$\psi_{\ell, n, m}(\varsigma) = 2^{-\ell} e^{-|n|\delta}
\psi(D_{2^\ell}^{-1} B_{n\delta}^{-1}(\varsigma - 2^\ell e^{-|n|\delta} m))$. -/
noncomputable def discreteBoostletAtom (ψ : SpaceTime → ℂ) (δ : ℝ) (ℓ n : ℤ)
    (m : Fin 2 → ℤ) (ς : SpaceTime) : ℂ :=
  Real.exp (-|(n : ℝ)| * δ) *
    boostletAtom ψ ((2 : ℝ) ^ ℓ) ((n : ℝ) * δ)
      (((2 : ℝ) ^ ℓ * Real.exp (-|(n : ℝ)| * δ)) • latticeST m) ς

/-- Equation (36) for the far-field mother boostlet $\psi^*$:
$\psi^*_{\ell, n, m}(\varsigma) = 2^{-\ell} e^{-|n|\delta}
\psi^*(D_{2^\ell}^{-1} B_{n\delta}^{-1}(\varsigma - 2^\ell e^{-|n|\delta} m))$. -/
noncomputable def discreteFarFieldBoostletAtom (ψ : SpaceTime → ℂ) (δ : ℝ) (ℓ n : ℤ)
    (m : Fin 2 → ℤ) (ς : SpaceTime) : ℂ :=
  discreteBoostletAtom (farFieldFlip ψ) δ ℓ n m ς

/-- $L^2(\mathbb{R}^2)$ discrete near-field boostlet atom $\psi_{\ell, n, m}$. -/
noncomputable def discreteBoostletAtomLp (ψ : Lp ℂ 2 (volume : Measure SpaceTime))
    (δ : ℝ) (ℓ n : ℤ) (m : Fin 2 → ℤ) : Lp ℂ 2 (volume : Measure SpaceTime) :=
  (Real.exp (-|(n : ℝ)| * δ) : ℂ) •
    boostletAtomLp ψ (zpow_pos (by norm_num : (0 : ℝ) < 2) ℓ) ((n : ℝ) * δ)
      (((2 : ℝ) ^ ℓ * Real.exp (-|(n : ℝ)| * δ)) • latticeST m)

/-- $L^2(\mathbb{R}^2)$ discrete far-field boostlet atom $\psi^*_{\ell, n, m}$. -/
noncomputable def discreteFarFieldBoostletAtomLp (ψ : Lp ℂ 2 (volume : Measure SpaceTime))
    (δ : ℝ) (ℓ n : ℤ) (m : Fin 2 → ℤ) : Lp ℂ 2 (volume : Measure SpaceTime) :=
  discreteBoostletAtomLp (farFieldFlipLp ψ) δ ℓ n m

/-- Index set $\{ \mathrm{near}, \mathrm{far} \} \times \mathbb{Z} \times \mathbb{Z} \times
\mathbb{Z}^2$ for the combined near- and far-field discrete boostlet system. -/
abbrev BoostletGridIdx := Bool × ℤ × ℤ × (Fin 2 → ℤ)

/-- Combined near- and far-field discrete boostlet system
$\{\psi_{\ell, n, m}, \psi^*_{\ell, n, m}\}_{\ell, n \in \mathbb{Z}, m \in \mathbb{Z}^2}$. -/
noncomputable def discreteBoostletSystem (ψ : Lp ℂ 2 (volume : Measure SpaceTime))
    (δ : ℝ) (γ : BoostletGridIdx) : Lp ℂ 2 (volume : Measure SpaceTime) :=
  match γ with
  | (false, ℓ, n, m) => discreteBoostletAtomLp ψ δ ℓ n m
  | (true, ℓ, n, m) => discreteFarFieldBoostletAtomLp ψ δ ℓ n m

/-- Definition 4.5 (Eq. 37): a mother boostlet $\psi \in L^2(\mathbb{R}^2)$ generates a
*boostlet frame* at boost step $\delta > 0$ if the combined discrete system
$\{\psi_{\ell, n, m}, \psi^*_{\ell, n, m}\}_{\ell, n \in \mathbb{Z}, m \in \mathbb{Z}^2}$ is a
frame for $L^2(\mathbb{R}^2)$. -/
def IsBoostletFrame (ψ : Lp ℂ 2 (volume : Measure SpaceTime)) (δ : ℝ) : Prop :=
  IsFrame (discreteBoostletSystem ψ δ)

/-- Definition 4.5: $\psi \in L^2(\mathbb{R}^2)$ generates a *Parseval boostlet frame* at boost
step $\delta > 0$ if $\{\psi_{\ell, n, m}, \psi^*_{\ell, n, m}\}$ is a Parseval frame
($A = B = 1$). -/
def IsParsevalBoostletFrame (ψ : Lp ℂ 2 (volume : Measure SpaceTime)) (δ : ℝ) : Prop :=
  IsParsevalFrame (discreteBoostletSystem ψ δ)

/-! ### Frequency-Domain Representation and Periodization Lemmas (Appendix F) -/

private noncomputable instance instMeasureSpaceUnitAddCircle : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩

private instance instIsAddHaarMeasureUnitAddCircle :
    Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

/-- Frequency-domain inner-product formula for $\langle \psi_{\ell, n, m}, f \rangle$ (Appendix F,
Eq. 74): setting $s = 2^{-\ell} e^{|n|\delta} > 0$,
$\langle \psi_{\ell, n, m}, f \rangle = s \int_{\mathbb{R}^2} \hat{f}(s u)\,
\overline{\hat{\psi}(e^{|n|\delta} B_{n\delta} u)}\,\mathbf{e}(\langle m, u \rangle)\,
\mathrm{d}u$. -/
theorem inner_discreteBoostletAtomLp_eq
    {ψ_fn : SpaceTime → ℂ} (hψ_int : Integrable ψ_fn) (hψ_lp : MemLp ψ_fn 2)
    (f : Lp ℂ 2 (volume : Measure SpaceTime)) (δ : ℝ) (ℓ n : ℤ) (m : Fin 2 → ℤ) :
    inner ℂ (discreteBoostletAtomLp (hψ_lp.toLp ψ_fn) δ ℓ n m) f =
      (((2 : ℝ) ^ (-ℓ) * Real.exp (|(n : ℝ)| * δ) : ℝ) : ℂ) *
        ∫ u : SpaceTime,
          (𝓕 f : Lp ℂ 2 (volume : Measure SpaceTime))
              (((2 : ℝ) ^ (-ℓ) * Real.exp (|(n : ℝ)| * δ)) • u) *
            starRingEnd ℂ
              (𝓕 ψ_fn (matAction (Real.exp (|(n : ℝ)| * δ) • boostMatrix ((n : ℝ) * δ)) u)) *
            (𝐞 (⟪latticeST m, u⟫) : ℂ) := by
  let ψ := hψ_lp.toLp ψ_fn
  let a : ℝ := (2 : ℝ) ^ ℓ
  have ha : 0 < a := zpow_pos (by norm_num) ℓ
  let θ : ℝ := (n : ℝ) * δ
  let c : ℝ := Real.exp (-|(n : ℝ)| * δ)
  let s : ℝ := (2 : ℝ) ^ (-ℓ) * Real.exp (|(n : ℝ)| * δ)
  have hs : 0 < s := by positivity
  let τ : SpaceTime := (a * c) • latticeST m
  have hac_inv : (a * c)⁻¹ = s := by
    dsimp only [a, c, s]
    rw [mul_inv, zpow_neg, neg_mul, Real.exp_neg, inv_inv]
  have hatom_unfold : discreteBoostletAtomLp ψ δ ℓ n m = (c : ℂ) • boostletAtomLp ψ ha θ τ := rfl
  rw [hatom_unfold, inner_smul_left, Complex.conj_ofReal, ← Lp.inner_fourier_eq]
  let E_aff : SpaceTime ≃ₜ SpaceTime :=
    (Homeomorph.subRight τ).trans
      (dilationBoostCLE a⁻¹ (inv_ne_zero ha.ne') (-θ)).toHomeomorph
  have hmap_aff : Measure.map E_aff (volume : Measure SpaceTime) =
      ENNReal.ofReal (a ^ 2) • (volume : Measure SpaceTime) := by
    have hcomp_e : (⇑E_aff : SpaceTime → SpaceTime) =
        (⇑(dilationBoostCLE a⁻¹ (inv_ne_zero ha.ne') (-θ))) ∘
          (fun ς : SpaceTime ↦ ς + (-τ)) := by
      ext ς : 1
      simp [E_aff, sub_eq_add_neg]
    let Ainv := dilationBoostCLE a⁻¹ (inv_ne_zero ha.ne') (-θ)
    have hdet : LinearMap.det (Ainv : SpaceTime →ₗ[ℝ] SpaceTime) ≠ 0 :=
      (LinearEquiv.isUnit_det' Ainv.toLinearEquiv).ne_zero
    have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure SpaceTime) hdet
    simp only [LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv] at hmap
    rw [hcomp_e, ← Measure.map_map Ainv.continuous.measurable (measurable_add_const (-τ)),
      (measurePreserving_add_right (volume : Measure SpaceTime) (-τ)).map_eq, hmap]
    congr 2
    change |(LinearMap.det Ainv.toLinearEquiv.toLinearMap)⁻¹| = a ^ 2
    rw [det_dilationBoostCLE, abs_of_pos (inv_pos.mpr (sq_pos_of_pos (inv_pos.mpr ha))),
      inv_pow, inv_inv]
  have hqmp_aff : QuasiMeasurePreserving E_aff volume volume := by
    refine ⟨E_aff.measurable.aemeasurable, ?_⟩
    rw [hmap_aff]
    exact Measure.AbsolutelyContinuous.rfl.smul_left _
  have hae_atom : ⇑(boostletAtomLp ψ ha θ τ) =ᵐ[volume] boostletAtom ψ_fn a θ τ := by
    rw [boostletAtomLp_def]
    filter_upwards [coeFn_boostletUnitary ⟨a, ha, θ, τ⟩ ψ,
      hqmp_aff.ae_eq_comp hψ_lp.coeFn_toLp] with ς h1 h2
    rw [h1, boostletAtom_apply, boostletAtom_apply]
    have hE : matAction (dilationBoostMatrix a⁻¹ (-θ)) (ς - τ) = E_aff ς := rfl
    have h2' : (ψ : SpaceTime → ℂ) (E_aff ς) = ψ_fn (E_aff ς) := h2
    rw [hE, h2']
  have hatom_int : Integrable (boostletAtom ψ_fn a θ τ) volume := by
    have hcomp : boostletAtom ψ_fn a θ τ = fun ς ↦ ((a : ℂ)⁻¹) * (ψ_fn ∘ E_aff) ς := by
      ext ς
      rw [boostletAtom_apply]
      rfl
    rw [hcomp]
    refine Integrable.const_mul ?_ _
    rw [← E_aff.measurableEmbedding.integrable_map_iff, hmap_aff]
    exact hψ_int.smul_measure ENNReal.ofReal_ne_top
  have hatom_memLp : MemLp (boostletAtom ψ_fn a θ τ) 2 volume :=
    (Lp.memLp (boostletAtomLp ψ ha θ τ)).ae_eq hae_atom
  have hatom_lp_eq : boostletAtomLp ψ ha θ τ = hatom_memLp.toLp (boostletAtom ψ_fn a θ τ) := by
    refine Lp.ext ?_
    exact hae_atom.trans hatom_memLp.coeFn_toLp.symm
  have hae_fourier : ⇑(𝓕 (boostletAtomLp ψ ha θ τ) : Lp ℂ 2 (volume : Measure SpaceTime)) =ᵐ[volume]
      𝓕 (boostletAtom ψ_fn a θ τ) := by
    rw [hatom_lp_eq]
    exact hatom_int.coeFn_fourier_toLp hatom_memLp
  rw [MeasureTheory.L2.inner_def]
  have hint_xi : (∫ ξ : SpaceTime,
      inner ℂ ((𝓕 (boostletAtomLp ψ ha θ τ) : Lp ℂ 2 (volume : Measure SpaceTime)) ξ)
        ((𝓕 f : Lp ℂ 2 (volume : Measure SpaceTime)) ξ)) =
      ∫ ξ : SpaceTime,
        (a : ℂ) * ((𝓕 f : Lp ℂ 2 (volume : Measure SpaceTime)) ξ *
          starRingEnd ℂ (𝓕 ψ_fn (matAction (dilationBoostMatrix a θ)ᵀ ξ)) *
          (𝐞 (⟪τ, ξ⟫) : ℂ)) := by
    refine integral_congr_ae ?_
    filter_upwards [hae_fourier] with ξ hξ
    rw [hξ, RCLike.inner_apply (𝕜 := ℂ), fourier_boostletAtom ψ_fn ha θ τ ξ]
    simp only [map_mul, Complex.conj_ofReal]
    have hchar : starRingEnd ℂ (𝐞 (-⟪τ, ξ⟫) : ℂ) = (𝐞 (⟪τ, ξ⟫) : ℂ) := by
      rw [← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv, neg_neg]
    rw [hchar]
    ring
  rw [hint_xi, integral_const_mul]
  let S_homeo : SpaceTime ≃ₜ SpaceTime := Homeomorph.smulOfNeZero s hs.ne'
  have hS_map : Measure.map S_homeo (volume : Measure SpaceTime) =
      ENNReal.ofReal ((s ^ 2)⁻¹) • (volume : Measure SpaceTime) := by
    let S_cle : SpaceTime ≃L[ℝ] SpaceTime := dilationBoostCLE s hs.ne' 0
    have hcomp_s : (⇑S_homeo : SpaceTime → SpaceTime) = ⇑S_cle := by
      funext x
      apply spaceTime_ext <;>
        simp [S_homeo, S_cle, dilationBoostCLE_apply, matAction_def, dilationBoostMatrix_def]
    have hdet : LinearMap.det (S_cle : SpaceTime →ₗ[ℝ] SpaceTime) ≠ 0 :=
      (LinearEquiv.isUnit_det' S_cle.toLinearEquiv).ne_zero
    have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure SpaceTime) hdet
    simp only [LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv] at hmap
    rw [hcomp_s, hmap]
    congr 2
    change |(LinearMap.det (S_cle : SpaceTime →ₗ[ℝ] SpaceTime))⁻¹| = (s ^ 2)⁻¹
    rw [det_dilationBoostCLE, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hs))]
  have hmp_s : MeasurePreserving S_homeo
      (volume : Measure SpaceTime) (ENNReal.ofReal ((s ^ 2)⁻¹) • (volume : Measure SpaceTime)) :=
    ⟨S_homeo.measurable, hS_map⟩
  let g_xi : SpaceTime → ℂ := fun ξ ↦
    (𝓕 f : Lp ℂ 2 (volume : Measure SpaceTime)) ξ *
      starRingEnd ℂ (𝓕 ψ_fn (matAction (dilationBoostMatrix a θ)ᵀ ξ)) *
      (𝐞 (⟪τ, ξ⟫) : ℂ)
  have hchange : ∫ ξ : SpaceTime, g_xi ξ =
      (s : ℂ) ^ 2 * ∫ u : SpaceTime, g_xi (s • u) := by
    have h1 := hmp_s.integral_comp S_homeo.measurableEmbedding g_xi
    rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr (sq_nonneg s)),
      Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow] at h1
    have h1' : ∫ u : SpaceTime, g_xi (s • u) = ((s : ℂ) ^ 2)⁻¹ * ∫ ξ : SpaceTime, g_xi ξ := h1
    rw [h1', ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hs.ne')), one_mul]
  rw [hchange]
  have hpref : (c : ℂ) * ((a : ℂ) * ((s : ℂ) ^ 2)) = (s : ℂ) := by
    norm_cast
    have hcs : a * c * s = 1 := by
      rw [← hac_inv, mul_inv_cancel₀ (mul_ne_zero ha.ne' (Real.exp_pos _).ne')]
    calc c * (a * s ^ 2) = (a * c * s) * s := by ring
      _ = 1 * s := by rw [hcs]
      _ = s := one_mul s
  rw [← mul_assoc (a : ℂ), ← mul_assoc (c : ℂ), hpref]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  dsimp only [g_xi]
  have hmat_u : matAction (dilationBoostMatrix a θ)ᵀ (s • u) =
      matAction (Real.exp (|(n : ℝ)| * δ) • boostMatrix ((n : ℝ) * δ)) u := by
    apply spaceTime_ext
    · simp only [matAction_def, dilationBoostMatrix_def, boostMatrix_def, mkST_zero,
        Matrix.transpose_apply, PiLp.smul_apply, smul_eq_mul, Matrix.smul_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, a, θ, s]
      have h2l : (2 : ℝ) ^ ℓ * (2 : ℝ) ^ (-ℓ) = 1 := by
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero]
      calc (2 : ℝ) ^ ℓ * Real.cosh ((n : ℝ) * δ) *
              ((2 : ℝ) ^ (-ℓ) * Real.exp (|(n : ℝ)| * δ) * u 0) +
            -2 ^ ℓ * Real.sinh ((n : ℝ) * δ) *
              ((2 : ℝ) ^ (-ℓ) * Real.exp (|(n : ℝ)| * δ) * u 1)
          = ((2 : ℝ) ^ ℓ * (2 : ℝ) ^ (-ℓ)) *
              (Real.exp (|(n : ℝ)| * δ) * Real.cosh ((n : ℝ) * δ) * u 0 +
                Real.exp (|(n : ℝ)| * δ) * -Real.sinh ((n : ℝ) * δ) * u 1) := by ring
        _ = Real.exp (|(n : ℝ)| * δ) * Real.cosh ((n : ℝ) * δ) * u 0 +
              Real.exp (|(n : ℝ)| * δ) * -Real.sinh ((n : ℝ) * δ) * u 1 := by rw [h2l, one_mul]
    · simp only [matAction_def, dilationBoostMatrix_def, boostMatrix_def, mkST_one,
        Matrix.transpose_apply, PiLp.smul_apply, smul_eq_mul, Matrix.smul_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, a, θ, s]
      have h2l : (2 : ℝ) ^ ℓ * (2 : ℝ) ^ (-ℓ) = 1 := by
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero]
      calc -2 ^ ℓ * Real.sinh ((n : ℝ) * δ) *
              ((2 : ℝ) ^ (-ℓ) * Real.exp (|(n : ℝ)| * δ) * u 0) +
            (2 : ℝ) ^ ℓ * Real.cosh ((n : ℝ) * δ) *
              ((2 : ℝ) ^ (-ℓ) * Real.exp (|(n : ℝ)| * δ) * u 1)
          = ((2 : ℝ) ^ ℓ * (2 : ℝ) ^ (-ℓ)) *
              (Real.exp (|(n : ℝ)| * δ) * -Real.sinh ((n : ℝ) * δ) * u 0 +
                Real.exp (|(n : ℝ)| * δ) * Real.cosh ((n : ℝ) * δ) * u 1) := by ring
        _ = Real.exp (|(n : ℝ)| * δ) * -Real.sinh ((n : ℝ) * δ) * u 0 +
              Real.exp (|(n : ℝ)| * δ) * Real.cosh ((n : ℝ) * δ) * u 1 := by rw [h2l, one_mul]
  have hinner_u : ⟪τ, s • u⟫ = ⟪latticeST m, u⟫ := by
    dsimp only [τ]
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    have hacs : a * c * s = 1 := by
      rw [← hac_inv, mul_inv_cancel₀ (mul_ne_zero ha.ne' (Real.exp_pos _).ne')]
    calc a * c * (s * ⟪latticeST m, u⟫) = (a * c * s) * ⟪latticeST m, u⟫ := by ring
      _ = ⟪latticeST m, u⟫ := by rw [hacs, one_mul]
  rw [hmat_u, hinner_u]

/-! ### Unit Cube Partition and Parseval Identity on $\mathbb{T}^2$ -/

private def unitCube (k : Fin 2 → ℤ) : Set (Fin 2 → ℝ) :=
  {x : Fin 2 → ℝ | ∀ i : Fin 2, x i ∈ Ioc (k i : ℝ) ((k i : ℝ) + 1)}

private lemma measurableSet_unitCube (k : Fin 2 → ℤ) : MeasurableSet (unitCube k) := by
  have heq : unitCube k = Set.univ.pi fun i : Fin 2 ↦ Ioc (k i : ℝ) ((k i : ℝ) + 1) := by
    ext x
    simp [unitCube]
  rw [heq]
  exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc

private lemma pairwise_disjoint_unitCube :
    Pairwise fun k₁ k₂ : Fin 2 → ℤ ↦ Disjoint (unitCube k₁) (unitCube k₂) := by
  intro k₁ k₂ hne
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  apply hne
  ext i
  have h1 := hx₁ i
  have h2 := hx₂ i
  rcases lt_trichotomy (k₁ i) (k₂ i) with hlt | heq | hgt
  · have hle : ((k₁ i : ℝ) + 1) ≤ (k₂ i : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
    linarith [h1.2, h2.1]
  · exact heq
  · have hle : ((k₂ i : ℝ) + 1) ≤ (k₁ i : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
    linarith [h2.2, h1.1]

private lemma iUnion_unitCube : (⋃ k : Fin 2 → ℤ, unitCube k) = univ := by
  ext x
  simp only [mem_iUnion, mem_univ, iff_true]
  refine ⟨fun i ↦ ⌈x i⌉ - 1, fun i ↦ ?_⟩
  simp only [mem_Ioc, Int.cast_sub, Int.cast_one]
  refine ⟨?_, ?_⟩
  · linarith [Int.ceil_lt_add_one (x i)]
  · linarith [Int.le_ceil (x i)]

private noncomputable def vecMeasEquivSpaceTime : (Fin 2 → ℝ) ≃ᵐ SpaceTime :=
  (MeasurableEquiv.finTwoArrow).trans prodMeasEquivSpaceTime

private lemma vecMeasEquivSpaceTime_apply (x : Fin 2 → ℝ) :
    vecMeasEquivSpaceTime x = mkST (x 0) (x 1) := by
  simp [vecMeasEquivSpaceTime, prodMeasEquivSpaceTime_apply]

private lemma measurePreserving_vecMeasEquivSpaceTime :
    MeasurePreserving vecMeasEquivSpaceTime volume volume :=
  (volume_preserving_finTwoArrow ℝ).trans measurePreserving_prodMeasEquivSpaceTime

private lemma lintegral_vec_eq_tsum_unitCube0 (g : (Fin 2 → ℝ) → ℝ≥0∞)
    (_hg : AEMeasurable g volume) :
    (∫⁻ x : Fin 2 → ℝ, g x) =
      ∑' k : Fin 2 → ℤ, ∫⁻ x in unitCube 0, g (x + fun i : Fin 2 ↦ (k i : ℝ)) := by
  rw [← setLIntegral_univ, ← iUnion_unitCube,
    lintegral_iUnion measurableSet_unitCube pairwise_disjoint_unitCube]
  refine tsum_congr fun k ↦ ?_
  let T : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ x + fun i : Fin 2 ↦ (k i : ℝ)
  have hT_mp : MeasurePreserving T volume volume :=
    measurePreserving_add_right volume (fun i : Fin 2 ↦ (k i : ℝ))
  have himg : T '' unitCube 0 = unitCube k := by
    ext y
    simp only [mem_image, unitCube, Pi.zero_apply, Int.cast_zero, zero_add, mem_Ioc, T]
    constructor
    · rintro ⟨x, hx, rfl⟩ i
      simp only [Pi.add_apply]
      exact ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩
    · intro hy
      refine ⟨fun i ↦ y i - (k i : ℝ), fun i ↦ ?_, ?_⟩
      · exact ⟨sub_pos.mpr (hy i).1, sub_le_iff_le_add'.mpr (by linarith [(hy i).2])⟩
      · ext i
        simp
  rw [← himg]
  exact (hT_mp.setLIntegral_comp_emb
    (measurableEmbedding_addRight (fun i : Fin 2 ↦ (k i : ℝ))) g (unitCube 0)).symm

private lemma integral_vec_eq_tsum_unitCube0 {g : (Fin 2 → ℝ) → ℂ} (hg : Integrable g volume) :
    Summable (fun k : Fin 2 → ℤ ↦ ∫ x in unitCube 0, g (x + fun i : Fin 2 ↦ (k i : ℝ))) ∧
      (∫ x : Fin 2 → ℝ, g x) =
        ∑' k : Fin 2 → ℤ, ∫ x in unitCube 0, g (x + fun i : Fin 2 ↦ (k i : ℝ)) := by
  have hint_pieces : ∀ k : Fin 2 → ℤ,
      IntegrableOn (fun x : Fin 2 → ℝ ↦ g (x + fun i : Fin 2 ↦ (k i : ℝ))) (unitCube 0) volume := by
    intro k
    let T : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ x + fun i : Fin 2 ↦ (k i : ℝ)
    have hT_mp : MeasurePreserving T volume volume :=
      measurePreserving_add_right volume (fun i : Fin 2 ↦ (k i : ℝ))
    exact (hT_mp.integrable_comp_emb
      (measurableEmbedding_addRight (fun i : Fin 2 ↦ (k i : ℝ)))).mpr hg |>.integrableOn
  have heq_pieces : ∀ k : Fin 2 → ℤ,
      (∫ x in unitCube 0, g (x + fun i : Fin 2 ↦ (k i : ℝ))) = ∫ x in unitCube k, g x := by
    intro k
    let T : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ x + fun i : Fin 2 ↦ (k i : ℝ)
    have hT_mp : MeasurePreserving T volume volume :=
      measurePreserving_add_right volume (fun i : Fin 2 ↦ (k i : ℝ))
    have himg : T '' unitCube 0 = unitCube k := by
      ext y
      simp only [mem_image, unitCube, Pi.zero_apply, Int.cast_zero, zero_add, mem_ofPred_eq,
        mem_Ioc, T]
      constructor
      · rintro ⟨x, hx, rfl⟩ i
        simp only [Pi.add_apply]
        exact ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩
      · intro hy
        refine ⟨fun i ↦ y i - (k i : ℝ), fun i ↦ ?_, ?_⟩
        · exact ⟨sub_pos.mpr (hy i).1, sub_le_iff_le_add'.mpr (by linarith [(hy i).2])⟩
        · ext i
          simp
    rw [← himg, ← hT_mp.setIntegral_preimage_emb
        (measurableEmbedding_addRight (fun i : Fin 2 ↦ (k i : ℝ))) g,
      Set.preimage_image_eq _ (add_left_injective _)]
  have hg_union : IntegrableOn g (⋃ k : Fin 2 → ℤ, unitCube k) volume := by
    rw [iUnion_unitCube, integrableOn_univ]
    exact hg
  have hsum := hasSum_integral_iUnion measurableSet_unitCube pairwise_disjoint_unitCube hg_union
  rw [iUnion_unitCube, setIntegral_univ] at hsum
  simp_rw [heq_pieces]
  exact ⟨hsum.summable, hsum.tsum_eq.symm⟩

/-- Slice Parseval identity (Appendix F, Eq. 77): when $\hat{\psi}$ is supported inside an open
ball of diameter $1$ (radius $1/2$) and $\delta \ge 0$, summing $|\langle \psi_{\ell, n, m}, f
\rangle|^2$ over all $m \in \mathbb{Z}^2$ at fixed $(\ell, n) \in \mathbb{Z} \times \mathbb{Z}$
eliminates all aliasing cross terms and yields
$\sum_{m \in \mathbb{Z}^2} |\langle \psi_{\ell, n, m}, f \rangle|^2 =
\int_{\mathbb{R}^2} |\hat{f}(\xi)|^2 |\hat{\psi}(D_{2^\ell} B_{n\delta} \xi)|^2\,\mathrm{d}\xi$. -/
theorem sum_m_sq_inner_discreteBoostletAtomLp_eq
    {ψ_fn : SpaceTime → ℂ} (hψ_int : Integrable ψ_fn) (hψ_lp : MemLp ψ_fn 2)
    {ξ₀ : SpaceTime} (hsupp : ∀ η : SpaceTime, η ∉ Metric.ball ξ₀ (1 / 2) → 𝓕 ψ_fn η = 0)
    (f : Lp ℂ 2 (volume : Measure SpaceTime)) {δ : ℝ} (hδ : 0 ≤ δ) (ℓ n : ℤ) :
    HasSum
      (fun m : Fin 2 → ℤ ↦
        ‖inner ℂ (discreteBoostletAtomLp (hψ_lp.toLp ψ_fn) δ ℓ n m) f‖ ^ 2)
      (∫ ξ : SpaceTime,
        ‖(𝓕 f : Lp ℂ 2 (volume : Measure SpaceTime)) ξ‖ ^ 2 *
          ‖𝓕 ψ_fn (matAction (dilationBoostMatrix ((2 : ℝ) ^ ℓ) ((n : ℝ) * δ)) ξ)‖ ^ 2) := by
  let s : ℝ := (2 : ℝ) ^ (-ℓ) * Real.exp (|(n : ℝ)| * δ)
  have hs : 0 < s := by positivity
  let B_mat : Matrix (Fin 2) (Fin 2) ℝ :=
    Real.exp (|(n : ℝ)| * δ) • boostMatrix ((n : ℝ) * δ)
  let H : SpaceTime → ℂ := fun u ↦
    (𝓕 f : Lp ℂ 2 (volume : Measure SpaceTime)) (s • u) *
      starRingEnd ℂ (𝓕 ψ_fn (matAction B_mat u))
  have hcont_ψ : Continuous (𝓕 ψ_fn) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hψ_int
  have hC_ψ : ∀ η : SpaceTime, ‖𝓕 ψ_fn η‖ ≤ ∫ x : SpaceTime, ‖ψ_fn x‖ := by
    intro η
    rw [Real.fourier_eq]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    exact Circle.norm_smul _ _
  have hnonneg_ψ : 0 ≤ ∫ x : SpaceTime, ‖ψ_fn x‖ := integral_nonneg fun _ ↦ norm_nonneg _
  have hS_map : Measure.map (Homeomorph.smulOfNeZero s hs.ne') (volume : Measure SpaceTime) =
      ENNReal.ofReal ((s ^ 2)⁻¹) • (volume : Measure SpaceTime) := by
    let S_cle : SpaceTime ≃L[ℝ] SpaceTime := dilationBoostCLE s hs.ne' 0
    have hcomp_s : (⇑(Homeomorph.smulOfNeZero s hs.ne') : SpaceTime → SpaceTime) = ⇑S_cle := by
      funext x
      apply spaceTime_ext <;>
        simp [S_cle, dilationBoostCLE_apply, matAction_def, dilationBoostMatrix_def]
    have hdet : LinearMap.det (S_cle : SpaceTime →ₗ[ℝ] SpaceTime) ≠ 0 :=
      (LinearEquiv.isUnit_det' S_cle.toLinearEquiv).ne_zero
    have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure SpaceTime) hdet
    simp only [LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv] at hmap
    rw [hcomp_s, hmap]
    congr 2
    change |(LinearMap.det (S_cle : SpaceTime →ₗ[ℝ] SpaceTime))⁻¹| = (s ^ 2)⁻¹
    rw [det_dilationBoostCLE, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hs))]
  let S_homeo0 : SpaceTime ≃ₜ SpaceTime := Homeomorph.smulOfNeZero s hs.ne'
  have hqmp_s : QuasiMeasurePreserving S_homeo0 volume volume := by
    refine ⟨S_homeo0.measurable.aemeasurable, ?_⟩
    rw [hS_map]
    exact (Measure.AbsolutelyContinuous.rfl (μ := (volume : Measure SpaceTime))).smul_left _
  have hH_aem : AEMeasurable H volume := by
    dsimp only [H]
    refine
      ((Lp.memLp (𝓕 f : Lp ℂ 2 volume)).aestronglyMeasurable.aemeasurable
        |>.comp_quasiMeasurePreserving hqmp_s).mul ?_
    refine Complex.continuous_conj.measurable.comp_aemeasurable
      (hcont_ψ.measurable.comp_aemeasurable ?_)
    have hlin_cont : Continuous (matAction B_mat) := by
      have hpair : Continuous fun u : SpaceTime ↦
          ![B_mat 0 0 * u 0 + B_mat 0 1 * u 1, B_mat 1 0 * u 0 + B_mat 1 1 * u 1] := by
        rw [continuous_pi_iff]
        intro i
        fin_cases i
        · exact (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).add
            (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
        · exact (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).add
            (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
      have heq : matAction B_mat = (EuclideanSpace.equiv (Fin 2) ℝ).symm ∘
          fun u : SpaceTime ↦
            ![B_mat 0 0 * u 0 + B_mat 0 1 * u 1, B_mat 1 0 * u 0 + B_mat 1 1 * u 1] := by
        funext u
        apply spaceTime_ext <;> simp [matAction_def]
      rw [heq]
      exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp hpair
    exact hlin_cont.measurable.aemeasurable
  have hunique : ∀ (u : SpaceTime) (k₁ k₂ : Fin 2 → ℤ),
      H (u + latticeST k₁) ≠ 0 → H (u + latticeST k₂) ≠ 0 → k₁ = k₂ := by
    intro u k₁ k₂ h1 h2
    by_contra hne
    have hψ1 : 𝓕 ψ_fn (matAction B_mat (u + latticeST k₁)) ≠ 0 := by
      intro h0
      apply h1
      simp [H, h0]
    have hψ2 : 𝓕 ψ_fn (matAction B_mat (u + latticeST k₂)) ≠ 0 := by
      intro h0
      apply h2
      simp [H, h0]
    have hb1 : matAction B_mat (u + latticeST k₁) ∈ Metric.ball ξ₀ (1 / 2) := by
      by_contra hnot
      exact hψ1 (hsupp _ hnot)
    have hb2 : matAction B_mat (u + latticeST k₂) ∈ Metric.ball ξ₀ (1 / 2) := by
      by_contra hnot
      exact hψ2 (hsupp _ hnot)
    have hdiff_eq : matAction B_mat (u + latticeST k₂) - matAction B_mat (u + latticeST k₁) =
        (Real.exp (|(n : ℝ)| * δ)) •
          matAction (boostMatrix ((n : ℝ) * δ)) (mkST ((k₂ - k₁) 0) ((k₂ - k₁) 1)) := by
      apply spaceTime_ext <;>
        simp [B_mat, matAction_def, latticeST, mkST_def, Matrix.smul_apply] <;> ring
    have hge : 1 ≤ ‖matAction B_mat (u + latticeST k₂) - matAction B_mat (u + latticeST k₁)‖ := by
      rw [hdiff_eq]
      exact norm_scaled_boost_int_ge_one hδ n (k₂ - k₁) (sub_ne_zero.mpr (Ne.symm hne))
    have hlt : ‖matAction B_mat (u + latticeST k₂) - matAction B_mat (u + latticeST k₁)‖ < 1 := by
      rw [← dist_eq_norm]
      calc dist (matAction B_mat (u + latticeST k₂)) (matAction B_mat (u + latticeST k₁))
          ≤ dist (matAction B_mat (u + latticeST k₂)) ξ₀ +
              dist ξ₀ (matAction B_mat (u + latticeST k₁)) := dist_triangle _ _ _
        _ = dist (matAction B_mat (u + latticeST k₂)) ξ₀ +
              dist (matAction B_mat (u + latticeST k₁)) ξ₀ := by rw [dist_comm ξ₀]
        _ < 1 / 2 + 1 / 2 := add_lt_add hb2 hb1
        _ = 1 := add_halves 1
    linarith
  let rep : UnitAddTorus (Fin 2) → (Fin 2 → ℝ) :=
    fun t ↦ (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 2 ↦ (0 : ℝ)) t).1
  let G_torus : UnitAddTorus (Fin 2) → ℂ :=
    fun t ↦ ∑' k : Fin 2 → ℤ, H (vecMeasEquivSpaceTime (rep t + fun i : Fin 2 ↦ (k i : ℝ)))
  have h_vec_add : ∀ (x : Fin 2 → ℝ) (k : Fin 2 → ℤ),
      vecMeasEquivSpaceTime (x + fun i : Fin 2 ↦ (k i : ℝ)) =
        vecMeasEquivSpaceTime x + latticeST k := by
    intro x k
    apply spaceTime_ext <;> simp [vecMeasEquivSpaceTime_apply, mkST_def, latticeST]
  have hG_summable : ∀ t : UnitAddTorus (Fin 2),
      Summable fun k : Fin 2 → ℤ ↦
        H (vecMeasEquivSpaceTime (rep t + fun i : Fin 2 ↦ (k i : ℝ))) := by
    intro t
    by_cases hex : ∃ k₀ : Fin 2 → ℤ,
        H (vecMeasEquivSpaceTime (rep t + fun i : Fin 2 ↦ (k₀ i : ℝ))) ≠ 0
    · obtain ⟨k₀, hk₀⟩ := hex
      refine summable_of_ne_finset_zero (s := {k₀}) fun k hk ↦ ?_
      simp only [Finset.mem_singleton] at hk
      by_contra hne0
      apply hk
      have h1 := hunique (vecMeasEquivSpaceTime (rep t)) k k₀
      rw [← h_vec_add, ← h_vec_add] at h1
      exact h1 hne0 hk₀
    · push Not at hex
      simp_rw [hex]
      exact summable_zero
  have hG_norm_sq : ∀ t : UnitAddTorus (Fin 2),
      ‖G_torus t‖ ^ 2 =
        ∑' k : Fin 2 → ℤ,
          ‖H (vecMeasEquivSpaceTime (rep t + fun i : Fin 2 ↦ (k i : ℝ)))‖ ^ 2 := by
    intro t
    by_cases hex : ∃ k₀ : Fin 2 → ℤ,
        H (vecMeasEquivSpaceTime (rep t + fun i : Fin 2 ↦ (k₀ i : ℝ))) ≠ 0
    · obtain ⟨k₀, hk₀⟩ := hex
      have honly : ∀ k : Fin 2 → ℤ, k ≠ k₀ →
          H (vecMeasEquivSpaceTime (rep t + fun i : Fin 2 ↦ (k i : ℝ))) = 0 := by
        intro k hk
        by_contra hne0
        apply hk
        have h1 := hunique (vecMeasEquivSpaceTime (rep t)) k k₀
        rw [← h_vec_add, ← h_vec_add] at h1
        exact h1 hne0 hk₀
      have hsum1 : G_torus t =
          H (vecMeasEquivSpaceTime (rep t + fun i : Fin 2 ↦ (k₀ i : ℝ))) := by
        dsimp only [G_torus]
        exact tsum_eq_single k₀ honly
      have hsum2 : (∑' k : Fin 2 → ℤ,
          ‖H (vecMeasEquivSpaceTime (rep t + fun i : Fin 2 ↦ (k i : ℝ)))‖ ^ 2) =
          ‖H (vecMeasEquivSpaceTime (rep t + fun i : Fin 2 ↦ (k₀ i : ℝ)))‖ ^ 2 := by
        refine tsum_eq_single k₀ fun k hk ↦ ?_
        rw [honly k hk, norm_zero, sq, zero_mul]
      rw [hsum1, hsum2]
    · push Not at hex
      have hsum1 : G_torus t = 0 := by
        dsimp only [G_torus]
        simp [hex]
      have hsum2 : (∑' k : Fin 2 → ℤ,
          ‖H (vecMeasEquivSpaceTime (rep t + fun i : Fin 2 ↦ (k i : ℝ)))‖ ^ 2) = 0 := by
        simp [hex]
      rw [hsum1, hsum2, norm_zero, sq, zero_mul]
  have hf_dil_memLp : MemLp (fun u : SpaceTime ↦
      (𝓕 f : Lp ℂ 2 (volume : Measure SpaceTime)) (s • u)) 2 volume := by
    change eLpNorm ((𝓕 f : Lp ℂ 2 volume) ∘ (Homeomorph.smulOfNeZero s hs.ne')) 2 volume < ⊤
    rw [← (Homeomorph.smulOfNeZero s hs.ne').measurableEmbedding.eLpNorm_map_measure, hS_map,
      eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_pos.mpr (inv_pos.mpr (sq_pos_of_pos hs))).ne']
    exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.coe_ne_top)
      (Lp.memLp (𝓕 f : Lp ℂ 2 volume)).eLpNorm_lt_top
  have hH_memLp : MemLp H 2 volume := by
    refine (hf_dil_memLp.const_mul ((∫ x : SpaceTime, ‖ψ_fn x‖ : ℝ) : ℂ)).mono
      hH_aem.aestronglyMeasurable
      (Eventually.of_forall fun u ↦ ?_)
    dsimp only [H]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnonneg_ψ,
      starRingEnd_apply, norm_star, mul_comm]
    exact mul_le_mul_of_nonneg_right (hC_ψ _) (norm_nonneg _)
  have hH_norm_sq_int : Integrable (fun u : SpaceTime ↦ ‖H u‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hH_aem.aestronglyMeasurable).mp hH_memLp
  have hH_int : Integrable H volume := by
    let cB : ℝ := Real.exp (|(n : ℝ)| * δ)
    have hcB : 0 < cB := Real.exp_pos _
    let B_cle : SpaceTime ≃L[ℝ] SpaceTime := dilationBoostCLE cB hcB.ne' ((n : ℝ) * δ)
    have hB_map : Measure.map B_cle.toHomeomorph (volume : Measure SpaceTime) =
        ENNReal.ofReal ((cB⁻¹) ^ 2) • (volume : Measure SpaceTime) := by
      have hdet : LinearMap.det (B_cle : SpaceTime →ₗ[ℝ] SpaceTime) ≠ 0 :=
        (LinearEquiv.isUnit_det' B_cle.toLinearEquiv).ne_zero
      have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure SpaceTime) hdet
      simp only [LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv] at hmap
      change Measure.map (⇑B_cle) (volume : Measure SpaceTime) = _
      rw [hmap]
      congr 2
      change |(LinearMap.det (B_cle : SpaceTime →ₗ[ℝ] SpaceTime))⁻¹| = (cB⁻¹) ^ 2
      rw [det_dilationBoostCLE, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hcB)), inv_pow]
    have hB_apply : ∀ u : SpaceTime, B_cle.toHomeomorph u = matAction B_mat u := by
      intro u
      apply spaceTime_ext <;>
        simp [B_cle, B_mat, dilationBoostCLE_apply, matAction_def, dilationBoostMatrix_def,
          boostMatrix_def, cB]
    have hψ_dil_memLp : MemLp
        (fun u : SpaceTime ↦ starRingEnd ℂ (𝓕 ψ_fn (matAction B_mat u))) 2 volume := by
      have h1 : MemLp (fun u : SpaceTime ↦ 𝓕 ψ_fn (B_cle.toHomeomorph u)) 2 volume := by
        change eLpNorm ((𝓕 ψ_fn) ∘ B_cle.toHomeomorph) 2 volume < ⊤
        rw [← B_cle.toHomeomorph.measurableEmbedding.eLpNorm_map_measure, hB_map,
          eLpNorm_smul_measure_of_ne_zero
            (ENNReal.ofReal_pos.mpr (sq_pos_of_pos (inv_pos.mpr hcB))).ne']
        exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.coe_ne_top)
          (hψ_int.memLp_fourier_two hψ_lp).eLpNorm_lt_top
      have h2 : MemLp (fun u : SpaceTime ↦ 𝓕 ψ_fn (matAction B_mat u)) 2 volume := by
        simpa only [hB_apply] using h1
      exact h2.star
    exact hf_dil_memLp.integrable_mul hψ_dil_memLp
  have hG_aem : AEMeasurable G_torus volume := by
    have hrep_meas : Measurable rep :=
      measurable_subtype_coe.comp
        (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 2 ↦ (0 : ℝ))).measurable
    refine AEMeasurable.tsum fun k : Fin 2 → ℤ ↦ ?_
    have hqmp_k : QuasiMeasurePreserving
        (fun t : UnitAddTorus (Fin 2) ↦ vecMeasEquivSpaceTime (rep t + fun i : Fin 2 ↦ (k i : ℝ)))
        volume volume := by
      have hcomp_k :
          (fun t : UnitAddTorus (Fin 2) ↦
            vecMeasEquivSpaceTime (rep t + fun i : Fin 2 ↦ (k i : ℝ))) =
          (Homeomorph.addRight (latticeST k)) ∘ vecMeasEquivSpaceTime ∘ rep := by
        funext t
        simp [h_vec_add]
      rw [hcomp_k]
      have hmp_add : MeasurePreserving (Homeomorph.addRight (latticeST k)) volume volume :=
        measurePreserving_add_right volume (latticeST k)
      have hqmp_rep : QuasiMeasurePreserving rep volume volume := by
        refine ⟨hrep_meas.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs_meas hs0 ↦ ?_⟩
        rw [Measure.map_apply hrep_meas hs_meas,
          ← lintegral_indicator_one (hrep_meas hs_meas),
          UnitAddTorus.lintegral_preimage
            ((rep ⁻¹' s).indicator (1 : UnitAddTorus (Fin 2) → ℝ≥0∞)) (fun _ ↦ 0)]
        have hcube_eq :
            {x : Fin 2 → ℝ | ∀ i : Fin 2, x i ∈ Ioc (0 : ℝ) (0 + 1)} = unitCube 0 := by
          ext x
          simp [unitCube]
        rw [hcube_eq]
        have hrep_coe_eq : ∀ x ∈ unitCube 0,
            rep (fun i : Fin 2 ↦ (x i : UnitAddCircle)) = x := by
          intro x hx
          ext i
          change ((AddCircle.equivIoc (1 : ℝ) (0 : ℝ) (x i : UnitAddCircle) : ℝ)) = x i
          have hxi : x i ∈ Ioc (0 : ℝ) (0 + 1) := by
            simpa using hx i
          exact congr_arg Subtype.val (AddCircle.equivIoc_coe_eq (p := (1 : ℝ)) (a := 0) hxi)
        refine le_antisymm ?_ zero_le
        calc (∫⁻ x in unitCube 0,
              (rep ⁻¹' s).indicator (1 : UnitAddTorus (Fin 2) → ℝ≥0∞)
                (fun i : Fin 2 ↦ (x i : UnitAddCircle)))
            = ∫⁻ x in unitCube 0, s.indicator 1 x := by
              refine setLIntegral_congr_fun (measurableSet_unitCube 0) fun x hx ↦ ?_
              by_cases hxs : x ∈ s
              · have hpre : (fun i : Fin 2 ↦ (x i : UnitAddCircle)) ∈ rep ⁻¹' s := by
                  simpa [hrep_coe_eq x hx] using hxs
                rw [Set.indicator_of_mem hpre, Set.indicator_of_mem hxs, Pi.one_apply,
                  Pi.one_apply]
              · have hpre : (fun i : Fin 2 ↦ (x i : UnitAddCircle)) ∉ rep ⁻¹' s := by
                  simpa [hrep_coe_eq x hx] using hxs
                rw [Set.indicator_of_notMem hpre, Set.indicator_of_notMem hxs]
          _ ≤ ∫⁻ x : Fin 2 → ℝ, s.indicator 1 x := setLIntegral_le_lintegral _ _
          _ = 0 := by rw [lintegral_indicator_one hs_meas, hs0]
      exact (hmp_add.quasiMeasurePreserving.comp
        measurePreserving_vecMeasEquivSpaceTime.quasiMeasurePreserving).comp hqmp_rep
    exact hH_aem.comp_quasiMeasurePreserving hqmp_k
  have hH_vec_aem : AEMeasurable (fun x : Fin 2 → ℝ ↦ H (vecMeasEquivSpaceTime x)) volume :=
    hH_aem.comp_quasiMeasurePreserving
      measurePreserving_vecMeasEquivSpaceTime.quasiMeasurePreserving
  have hH_shift_aem : ∀ k : Fin 2 → ℤ,
      AEMeasurable (fun x : Fin 2 → ℝ ↦
        H (vecMeasEquivSpaceTime (x + fun i : Fin 2 ↦ (k i : ℝ)))) volume := fun k ↦
    hH_vec_aem.comp_quasiMeasurePreserving
      (measurePreserving_add_right volume (fun i : Fin 2 ↦ (k i : ℝ))).quasiMeasurePreserving
  have hrep_coe : ∀ x : Fin 2 → ℝ, x ∈ unitCube 0 →
      rep (fun i : Fin 2 ↦ (x i : UnitAddCircle)) = x := by
    intro x hx
    ext i
    change ((AddCircle.equivIoc (1 : ℝ) (0 : ℝ) (x i : UnitAddCircle) : ℝ)) = x i
    have hxi : x i ∈ Ioc (0 : ℝ) (0 + 1) := by
      simpa using hx i
    exact congr_arg Subtype.val (AddCircle.equivIoc_coe_eq (p := (1 : ℝ)) (a := 0) hxi)
  have hG_sq_int : Integrable (fun t : UnitAddTorus (Fin 2) ↦ ‖G_torus t‖ ^ 2) volume := by
    refine ⟨(hG_aem.norm.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ sq_nonneg _),
      UnitAddTorus.lintegral_preimage
        (fun t : UnitAddTorus (Fin 2) ↦ ENNReal.ofReal (‖G_torus t‖ ^ 2)) (fun _ ↦ 0)]
    have hcube_eq :
        {x : Fin 2 → ℝ | ∀ i : Fin 2, x i ∈ Ioc (0 : ℝ) (0 + 1)} = unitCube 0 := by
      ext x
      simp [unitCube]
    rw [hcube_eq]
    have hcongr : (∫⁻ x in unitCube 0,
        ENNReal.ofReal (‖G_torus (fun i : Fin 2 ↦ (x i : UnitAddCircle))‖ ^ 2)) =
        ∫⁻ x in unitCube 0,
          ∑' k : Fin 2 → ℤ,
            ENNReal.ofReal
              (‖H (vecMeasEquivSpaceTime (x + fun i : Fin 2 ↦ (k i : ℝ)))‖ ^ 2) := by
      refine setLIntegral_congr_fun (measurableSet_unitCube 0) fun x hx ↦ ?_
      rw [hG_norm_sq, hrep_coe x hx, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) ?_]
      by_cases hex : ∃ k₀ : Fin 2 → ℤ,
          H (vecMeasEquivSpaceTime (x + fun i : Fin 2 ↦ (k₀ i : ℝ))) ≠ 0
      · obtain ⟨k₀, hk₀⟩ := hex
        refine summable_of_ne_finset_zero (s := {k₀}) fun k hk ↦ ?_
        simp only [Finset.mem_singleton] at hk
        by_contra hne0
        apply hk
        have h1 := hunique (vecMeasEquivSpaceTime x) k k₀
        rw [← h_vec_add, ← h_vec_add] at h1
        exact h1 (fun h0 ↦ hne0 (by simp [h0])) hk₀
      · push Not at hex
        simp [hex]
    rw [hcongr,
      lintegral_tsum
        (f := fun (k : Fin 2 → ℤ) (x : Fin 2 → ℝ) ↦
          ENNReal.ofReal (‖H (vecMeasEquivSpaceTime (x + fun i : Fin 2 ↦ (k i : ℝ)))‖ ^ 2))
        (fun k : Fin 2 → ℤ ↦
          (ENNReal.measurable_ofReal.comp_aemeasurable
            ((hH_shift_aem k).norm.pow_const 2)).restrict),
      ← lintegral_vec_eq_tsum_unitCube0
        (fun x : Fin 2 → ℝ ↦ ENNReal.ofReal (‖H (vecMeasEquivSpaceTime x)‖ ^ 2))
        (ENNReal.measurable_ofReal.comp_aemeasurable (hH_vec_aem.norm.pow_const 2)),
      measurePreserving_vecMeasEquivSpaceTime.lintegral_comp_emb
        vecMeasEquivSpaceTime.measurableEmbedding
        (fun u : SpaceTime ↦ ENNReal.ofReal (‖H u‖ ^ 2))]
    exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ sq_nonneg _)).mp
      hH_norm_sq_int.2
  have hG_memLp : MemLp G_torus 2 (volume : Measure (UnitAddTorus (Fin 2))) :=
    (memLp_two_iff_integrable_sq_norm hG_aem.aestronglyMeasurable).mpr hG_sq_int
  have hG_norm_eq : (∫ t : UnitAddTorus (Fin 2), ‖(hG_memLp.toLp G_torus) t‖ ^ 2) =
      ∫ u : SpaceTime, ‖H u‖ ^ 2 := by
    have h1 : (∫ t : UnitAddTorus (Fin 2), ‖(hG_memLp.toLp G_torus) t‖ ^ 2) =
        ∫ t : UnitAddTorus (Fin 2), ‖G_torus t‖ ^ 2 :=
      integral_congr_ae (hG_memLp.coeFn_toLp.mono fun _ ht ↦ by dsimp only; rw [ht])
    rw [h1, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (hG_aem.norm.pow_const 2).aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (hH_aem.norm.pow_const 2).aestronglyMeasurable]
    congr 1
    rw [UnitAddTorus.lintegral_preimage
      (fun t : UnitAddTorus (Fin 2) ↦ ENNReal.ofReal (‖G_torus t‖ ^ 2)) (fun _ ↦ 0)]
    have hcube_eq :
        {x : Fin 2 → ℝ | ∀ i : Fin 2, x i ∈ Ioc (0 : ℝ) (0 + 1)} = unitCube 0 := by
      ext x
      simp [unitCube]
    rw [hcube_eq]
    have hcongr : (∫⁻ x in unitCube 0,
        ENNReal.ofReal (‖G_torus (fun i : Fin 2 ↦ (x i : UnitAddCircle))‖ ^ 2)) =
        ∫⁻ x in unitCube 0,
          ∑' k : Fin 2 → ℤ,
            ENNReal.ofReal
              (‖H (vecMeasEquivSpaceTime (x + fun i : Fin 2 ↦ (k i : ℝ)))‖ ^ 2) := by
      refine setLIntegral_congr_fun (measurableSet_unitCube 0) fun x hx ↦ ?_
      rw [hG_norm_sq, hrep_coe x hx, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) ?_]
      by_cases hex : ∃ k₀ : Fin 2 → ℤ,
          H (vecMeasEquivSpaceTime (x + fun i : Fin 2 ↦ (k₀ i : ℝ))) ≠ 0
      · obtain ⟨k₀, hk₀⟩ := hex
        refine summable_of_ne_finset_zero (s := {k₀}) fun k hk ↦ ?_
        simp only [Finset.mem_singleton] at hk
        by_contra hne0
        apply hk
        have h1 := hunique (vecMeasEquivSpaceTime x) k k₀
        rw [← h_vec_add, ← h_vec_add] at h1
        exact h1 (fun h0 ↦ hne0 (by simp [h0])) hk₀
      · push Not at hex
        simp [hex]
    rw [hcongr,
      lintegral_tsum
        (f := fun (k : Fin 2 → ℤ) (x : Fin 2 → ℝ) ↦
          ENNReal.ofReal (‖H (vecMeasEquivSpaceTime (x + fun i : Fin 2 ↦ (k i : ℝ)))‖ ^ 2))
        (fun k : Fin 2 → ℤ ↦
          (ENNReal.measurable_ofReal.comp_aemeasurable
            ((hH_shift_aem k).norm.pow_const 2)).restrict),
      ← lintegral_vec_eq_tsum_unitCube0
        (fun x : Fin 2 → ℝ ↦ ENNReal.ofReal (‖H (vecMeasEquivSpaceTime x)‖ ^ 2))
        (ENNReal.measurable_ofReal.comp_aemeasurable (hH_vec_aem.norm.pow_const 2)),
      measurePreserving_vecMeasEquivSpaceTime.lintegral_comp_emb
        vecMeasEquivSpaceTime.measurableEmbedding
        (fun u : SpaceTime ↦ ENNReal.ofReal (‖H u‖ ^ 2))]
  have hcoeff_eq : ∀ m : Fin 2 → ℤ,
      UnitAddTorus.mFourierCoeff (hG_memLp.toLp G_torus) (-m) =
        ∫ u : SpaceTime, H u * (𝐞 (⟪latticeST m, u⟫) : ℂ) := by
    intro m
    have hcoeff_ae : UnitAddTorus.mFourierCoeff (hG_memLp.toLp G_torus) (-m) =
        UnitAddTorus.mFourierCoeff G_torus (-m) := by
      refine integral_congr_ae ?_
      filter_upwards [hG_memLp.coeFn_toLp] with t ht
      rw [ht]
    rw [hcoeff_ae, UnitAddTorus.mFourierCoeff_eq_integral G_torus (-m) (fun _ ↦ 0), neg_neg]
    have hcube_eq :
        {x : Fin 2 → ℝ | ∀ i : Fin 2, x i ∈ Ioc (0 : ℝ) (0 + 1)} = unitCube 0 := by
      ext x
      simp [unitCube]
    rw [hcube_eq]
    have hchar_shift : ∀ (x : Fin 2 → ℝ) (k : Fin 2 → ℤ),
        UnitAddTorus.mFourier m (fun i : Fin 2 ↦ (x i : UnitAddCircle)) =
          (𝐞 (⟪latticeST m,
            vecMeasEquivSpaceTime (x + fun i : Fin 2 ↦ (k i : ℝ))⟫) : ℂ) := by
      intro x k
      simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Fin.prod_univ_two, fourier_coe_apply]
      rw [Real.fourierChar_apply]
      have hinner_id :
          ⟪latticeST m, vecMeasEquivSpaceTime (x + fun i : Fin 2 ↦ (k i : ℝ))⟫ =
          ((m 0 : ℝ) * x 0 + (m 1 : ℝ) * x 1) + ((m 0 * k 0 + m 1 * k 1 : ℤ) : ℝ) := by
        simp only [inner_spaceTime_eq, latticeST_apply_zero, latticeST_apply_one,
          vecMeasEquivSpaceTime_apply, mkST_zero, mkST_one, Pi.add_apply, Int.cast_add,
          Int.cast_mul]
        ring
      rw [hinner_id]
      have harg : (↑(2 * Real.pi *
          (((m 0 : ℝ) * x 0 + (m 1 : ℝ) * x 1) + ((m 0 * k 0 + m 1 * k 1 : ℤ) : ℝ))) : ℂ) *
          Complex.I =
          (2 * (Real.pi : ℂ) * Complex.I * (m 0 : ℂ) * (x 0 : ℂ) / (1 : ℝ) +
            2 * (Real.pi : ℂ) * Complex.I * (m 1 : ℂ) * (x 1 : ℂ) / (1 : ℝ)) +
          ((m 0 * k 0 + m 1 * k 1 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        push_cast
        ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_add]
    have hintegrand_eq : ∀ x ∈ unitCube 0,
        UnitAddTorus.mFourier m (fun i : Fin 2 ↦ (x i : UnitAddCircle)) •
          G_torus (fun i : Fin 2 ↦ (x i : UnitAddCircle)) =
        ∑' k : Fin 2 → ℤ,
          H (vecMeasEquivSpaceTime (x + fun i : Fin 2 ↦ (k i : ℝ))) *
            (𝐞 (⟪latticeST m,
              vecMeasEquivSpaceTime (x + fun i : Fin 2 ↦ (k i : ℝ))⟫) : ℂ) := by
      intro x hx
      rw [smul_eq_mul, mul_comm]
      dsimp only [G_torus]
      rw [hrep_coe x hx, ← tsum_mul_right]
      refine tsum_congr fun k ↦ ?_
      rw [hchar_shift x k]
    have hchar_cont : Continuous (fun u : SpaceTime ↦ (𝐞 (⟪latticeST m, u⟫) : ℂ)) :=
      continuous_subtype_val.comp
        (Real.continuous_fourierChar.comp (continuous_const.inner continuous_id))
    have hHm_int :
        Integrable (fun u : SpaceTime ↦ H u * (𝐞 (⟪latticeST m, u⟫) : ℂ)) volume := by
      refine ⟨hH_aem.aestronglyMeasurable.mul hchar_cont.aestronglyMeasurable, ?_⟩
      change ∫⁻ u : SpaceTime, ‖H u * (𝐞 (⟪latticeST m, u⟫) : ℂ)‖ₑ < ∞
      simp_rw [eNorm_mul, Circle.eNorm_coe, mul_one]
      exact hH_int.2
    have hHm_vec_int : Integrable
        (fun x : Fin 2 → ℝ ↦
          H (vecMeasEquivSpaceTime x) * (𝐞 (⟪latticeST m, vecMeasEquivSpaceTime x⟫) : ℂ))
        volume :=
      (measurePreserving_vecMeasEquivSpaceTime.integrable_comp_emb
        vecMeasEquivSpaceTime.measurableEmbedding).mpr hHm_int
    rw [setIntegral_congr_fun (measurableSet_unitCube 0) hintegrand_eq, integral_tsum]
    · rw [← (integral_vec_eq_tsum_unitCube0 hHm_vec_int).2,
        measurePreserving_vecMeasEquivSpaceTime.integral_comp
          vecMeasEquivSpaceTime.measurableEmbedding
          (fun u : SpaceTime ↦ H u * (𝐞 (⟪latticeST m, u⟫) : ℂ))]
    · intro k
      exact ((hH_shift_aem k).aestronglyMeasurable.mul
        (hchar_cont.measurable.comp (measurePreserving_vecMeasEquivSpaceTime.measurable.comp
          (measurable_add_const _))).aestronglyMeasurable).restrict
    · have hnorm_tsum : (∑' k : Fin 2 → ℤ, ∫⁻ x in unitCube 0,
          ‖H (vecMeasEquivSpaceTime (x + fun i : Fin 2 ↦ (k i : ℝ))) *
            (𝐞 (⟪latticeST m,
              vecMeasEquivSpaceTime (x + fun i : Fin 2 ↦ (k i : ℝ))⟫) : ℂ)‖ₑ) =
          ∫⁻ u : SpaceTime, ‖H u‖ₑ := by
        have hstep : ∀ k : Fin 2 → ℤ, (∫⁻ x in unitCube 0,
            ‖H (vecMeasEquivSpaceTime (x + fun i : Fin 2 ↦ (k i : ℝ))) *
              (𝐞 (⟪latticeST m,
                vecMeasEquivSpaceTime (x + fun i : Fin 2 ↦ (k i : ℝ))⟫) : ℂ)‖ₑ) =
            ∫⁻ x in unitCube 0, ‖H (vecMeasEquivSpaceTime (x + fun i : Fin 2 ↦ (k i : ℝ)))‖ₑ := by
          intro k
          refine setLIntegral_congr_fun (measurableSet_unitCube 0) fun x _ ↦ ?_
          rw [eNorm_mul, Circle.eNorm_coe, mul_one]
        simp_rw [hstep]
        rw [← lintegral_vec_eq_tsum_unitCube0
            (fun x : Fin 2 → ℝ ↦ ‖H (vecMeasEquivSpaceTime x)‖ₑ) hH_vec_aem.eNorm,
          measurePreserving_vecMeasEquivSpaceTime.lintegral_comp_emb
            vecMeasEquivSpaceTime.measurableEmbedding (fun u : SpaceTime ↦ ‖H u‖ₑ)]
      rw [hnorm_tsum]
      exact ne_of_lt hH_int.2
  have hparseval : HasSum
      (fun m : Fin 2 → ℤ ↦ ‖UnitAddTorus.mFourierCoeff (hG_memLp.toLp G_torus) (-m)‖ ^ 2)
      (∫ u : SpaceTime, ‖H u‖ ^ 2) := by
    rw [← hG_norm_eq]
    exact (Equiv.neg (Fin 2 → ℤ)).hasSum_iff.mpr
      (UnitAddTorus.hasSum_sq_mFourierCoeff (hG_memLp.toLp G_torus))
  have hparseval_scaled := hparseval.mul_left (s ^ 2)
  have hterm_eq : ∀ m : Fin 2 → ℤ,
      s ^ 2 * ‖UnitAddTorus.mFourierCoeff (hG_memLp.toLp G_torus) (-m)‖ ^ 2 =
        ‖inner ℂ (discreteBoostletAtomLp (hψ_lp.toLp ψ_fn) δ ℓ n m) f‖ ^ 2 := by
    intro m
    rw [inner_discreteBoostletAtomLp_eq hψ_int hψ_lp f δ ℓ n m, hcoeff_eq m, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, mul_pow]
    dsimp only [s]
    ring
  simp_rw [hterm_eq] at hparseval_scaled
  have hrhs_eq : s ^ 2 * ∫ u : SpaceTime, ‖H u‖ ^ 2 =
      ∫ ξ : SpaceTime,
        ‖(𝓕 f : Lp ℂ 2 (volume : Measure SpaceTime)) ξ‖ ^ 2 *
          ‖𝓕 ψ_fn (matAction (dilationBoostMatrix ((2 : ℝ) ^ ℓ) ((n : ℝ) * δ)) ξ)‖ ^ 2 := by
    let S_homeo : SpaceTime ≃ₜ SpaceTime := Homeomorph.smulOfNeZero s hs.ne'
    have hmp_s : MeasurePreserving S_homeo
        (volume : Measure SpaceTime) (ENNReal.ofReal ((s ^ 2)⁻¹) • (volume : Measure SpaceTime)) :=
      ⟨S_homeo.measurable, hS_map⟩
    let g_xi : SpaceTime → ℝ := fun ξ ↦
      ‖(𝓕 f : Lp ℂ 2 (volume : Measure SpaceTime)) ξ‖ ^ 2 *
        ‖𝓕 ψ_fn (matAction (dilationBoostMatrix ((2 : ℝ) ^ ℓ) ((n : ℝ) * δ)) ξ)‖ ^ 2
    have h1 := hmp_s.integral_comp S_homeo.measurableEmbedding g_xi
    rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr (sq_nonneg s)),
      smul_eq_mul] at h1
    have h1' : ∫ u : SpaceTime, g_xi (s • u) = (s ^ 2)⁻¹ * ∫ ξ : SpaceTime, g_xi ξ := h1
    have h1'' : ∫ ξ : SpaceTime, g_xi ξ = s ^ 2 * ∫ u : SpaceTime, g_xi (s • u) := by
      rw [h1', ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hs.ne'), one_mul]
    rw [h1'']
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only [g_xi, H]
    rw [norm_mul, starRingEnd_apply, norm_star, mul_pow]
    have hmat_u : matAction (dilationBoostMatrix ((2 : ℝ) ^ ℓ) ((n : ℝ) * δ)) (s • u) =
        matAction B_mat u := by
      apply spaceTime_ext
      · simp only [matAction_def, dilationBoostMatrix_def, mkST_zero,
          PiLp.smul_apply, smul_eq_mul, Matrix.smul_apply, boostMatrix_def, B_mat, s]
        have h2l : (2 : ℝ) ^ ℓ * (2 : ℝ) ^ (-ℓ) = 1 := by
          rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero]
        calc (2 : ℝ) ^ ℓ * Real.cosh ((n : ℝ) * δ) *
                ((2 : ℝ) ^ (-ℓ) * Real.exp (|(n : ℝ)| * δ) * u 0) +
              -(2 : ℝ) ^ ℓ * Real.sinh ((n : ℝ) * δ) *
                ((2 : ℝ) ^ (-ℓ) * Real.exp (|(n : ℝ)| * δ) * u 1)
            = ((2 : ℝ) ^ ℓ * (2 : ℝ) ^ (-ℓ)) *
                (Real.exp (|(n : ℝ)| * δ) * Real.cosh ((n : ℝ) * δ) * u 0 +
                  Real.exp (|(n : ℝ)| * δ) * -Real.sinh ((n : ℝ) * δ) * u 1) := by ring
          _ = Real.exp (|(n : ℝ)| * δ) * Real.cosh ((n : ℝ) * δ) * u 0 +
                Real.exp (|(n : ℝ)| * δ) * -Real.sinh ((n : ℝ) * δ) * u 1 := by rw [h2l, one_mul]
      · simp only [matAction_def, dilationBoostMatrix_def, mkST_one,
          PiLp.smul_apply, smul_eq_mul, Matrix.smul_apply, boostMatrix_def, B_mat, s]
        have h2l : (2 : ℝ) ^ ℓ * (2 : ℝ) ^ (-ℓ) = 1 := by
          rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero]
        calc -(2 : ℝ) ^ ℓ * Real.sinh ((n : ℝ) * δ) *
                ((2 : ℝ) ^ (-ℓ) * Real.exp (|(n : ℝ)| * δ) * u 0) +
              (2 : ℝ) ^ ℓ * Real.cosh ((n : ℝ) * δ) *
                ((2 : ℝ) ^ (-ℓ) * Real.exp (|(n : ℝ)| * δ) * u 1)
            = ((2 : ℝ) ^ ℓ * (2 : ℝ) ^ (-ℓ)) *
                (Real.exp (|(n : ℝ)| * δ) * -Real.sinh ((n : ℝ) * δ) * u 0 +
                  Real.exp (|(n : ℝ)| * δ) * Real.cosh ((n : ℝ) * δ) * u 1) := by ring
          _ = Real.exp (|(n : ℝ)| * δ) * -Real.sinh ((n : ℝ) * δ) * u 0 +
                Real.exp (|(n : ℝ)| * δ) * Real.cosh ((n : ℝ) * δ) * u 1 := by rw [h2l, one_mul]
    rw [hmat_u]
  rwa [hrhs_eq] at hparseval_scaled

/-! ### Theorem 4.1: Sufficient Condition for Discrete Boostlet Frames (Appendix F) -/

/-- Theorem 4.1 (`\label{thm:frame}`, Eq. 38, Appendix F): if $\psi \in L^1(\mathbb{R}^2) \cap
L^2(\mathbb{R}^2)$ has Fourier transform supported inside an open ball of diameter $1$
($\mathrm{supp}(\hat{\psi}) \subseteq B(\xi_0, 1/2)$), $\delta \ge 0$, and there exist
constants $0 < A \le B$ such that
$A \le \sum_{\ell, n \in \mathbb{Z}} (|\hat{\psi}(D_{2^\ell} B_{n\delta}\xi)|^2 +
|\hat{\psi}^*(D_{2^\ell} B_{n\delta}\xi)|^2) \le B$ for almost every $\xi \in \mathbb{R}^2$,
then $\{\psi_{\ell, n, m}, \psi^*_{\ell, n, m}\}_{\ell, n \in \mathbb{Z}, m \in \mathbb{Z}^2}$
forms a frame for $L^2(\mathbb{R}^2)$ with frame bounds $A$ and $B$. -/
theorem thm_frame
    {ψ_fn : SpaceTime → ℂ} (hψ_int : Integrable ψ_fn) (hψ_lp : MemLp ψ_fn 2)
    {ξ₀ : SpaceTime} (hsupp : ∀ η : SpaceTime, η ∉ Metric.ball ξ₀ (1 / 2) → 𝓕 ψ_fn η = 0)
    {δ A B : ℝ} (hδ : 0 ≤ δ) (hA : 0 < A) (hAB : A ≤ B)
    (hLP : ∀ᵐ ξ : SpaceTime ∂(volume : Measure SpaceTime),
      Summable (fun p : ℤ × ℤ ↦
        ‖𝓕 ψ_fn (matAction (dilationBoostMatrix ((2 : ℝ) ^ p.1) ((p.2 : ℝ) * δ)) ξ)‖ ^ 2 +
        ‖𝓕 (farFieldFlip ψ_fn)
          (matAction (dilationBoostMatrix ((2 : ℝ) ^ p.1) ((p.2 : ℝ) * δ)) ξ)‖ ^ 2) ∧
      A ≤ ∑' p : ℤ × ℤ,
        (‖𝓕 ψ_fn (matAction (dilationBoostMatrix ((2 : ℝ) ^ p.1) ((p.2 : ℝ) * δ)) ξ)‖ ^ 2 +
          ‖𝓕 (farFieldFlip ψ_fn)
            (matAction (dilationBoostMatrix ((2 : ℝ) ^ p.1) ((p.2 : ℝ) * δ)) ξ)‖ ^ 2) ∧
      (∑' p : ℤ × ℤ,
        (‖𝓕 ψ_fn (matAction (dilationBoostMatrix ((2 : ℝ) ^ p.1) ((p.2 : ℝ) * δ)) ξ)‖ ^ 2 +
          ‖𝓕 (farFieldFlip ψ_fn)
            (matAction (dilationBoostMatrix ((2 : ℝ) ^ p.1) ((p.2 : ℝ) * δ)) ξ)‖ ^ 2)) ≤ B) :
    HasFrameBounds (discreteBoostletSystem (hψ_lp.toLp ψ_fn) δ) A B := by
  let ψ := hψ_lp.toLp ψ_fn
  have hemb : MeasurableEmbedding swapST := swapST.toHomeomorph.measurableEmbedding
  have hflip_int : Integrable (farFieldFlip ψ_fn) volume := by
    have hcomp : farFieldFlip ψ_fn = ψ_fn ∘ swapST := by ext ς; rw [farFieldFlip_apply]; rfl
    rw [hcomp, ← hemb.integrable_map_iff, map_swapST_volume]
    exact hψ_int
  have hflip_lp : MemLp (farFieldFlip ψ_fn) 2 volume := by
    change eLpNorm (farFieldFlip ψ_fn) 2 volume < ⊤
    have hcomp : farFieldFlip ψ_fn = ψ_fn ∘ swapST := by ext ς; rw [farFieldFlip_apply]; rfl
    rw [hcomp, ← hemb.eLpNorm_map_measure, map_swapST_volume]
    exact hψ_lp.eLpNorm_lt_top
  have hqmp_swap : QuasiMeasurePreserving swapST volume volume := by
    refine ⟨swapST.continuous.measurable.aemeasurable, ?_⟩
    rw [map_swapST_volume]
  have hflip_eq : farFieldFlipLp ψ = hflip_lp.toLp (farFieldFlip ψ_fn) := by
    refine Lp.ext ?_
    filter_upwards [coeFn_farFieldFlipLp ψ,
      hqmp_swap.ae_eq_comp hψ_lp.coeFn_toLp, hflip_lp.coeFn_toLp] with ς h1 h2 h3
    rw [h1, h3, farFieldFlip_apply, farFieldFlip_apply]
    exact h2
  have hsupp_flip : ∀ η : SpaceTime,
      η ∉ Metric.ball (swapST ξ₀) (1 / 2) → 𝓕 (farFieldFlip ψ_fn) η = 0 := by
    intro η hη
    rw [fourier_farFieldFlip]
    apply hsupp
    intro hmem
    apply hη
    rw [Metric.mem_ball] at hmem ⊢
    have hdist : dist (swapST η) ξ₀ = dist η (swapST ξ₀) := by
      have hsq : dist (swapST η) ξ₀ ^ 2 = dist η (swapST ξ₀) ^ 2 := by
        rw [dist_eq_norm, dist_eq_norm, norm_sq_spaceTime_eq, norm_sq_spaceTime_eq]
        simp only [PiLp.sub_apply, swapST_apply_zero, swapST_apply_one]
        ring
      nlinarith [dist_nonneg (x := swapST η) (y := ξ₀), dist_nonneg (x := η) (y := swapST ξ₀)]
    rwa [← hdist]
  refine ⟨hA, hAB, fun f ↦ ?_⟩
  let fhat : SpaceTime → ℂ := ⇑(𝓕 f : Lp ℂ 2 (volume : Measure SpaceTime))
  have hf2_aem : AEMeasurable (fun ξ : SpaceTime ↦ ‖fhat ξ‖ ^ 2) volume :=
    (Lp.memLp (𝓕 f : Lp ℂ 2 volume)).aestronglyMeasurable.aemeasurable.norm.pow_const 2
  have hf2_int : Integrable (fun ξ : SpaceTime ↦ ‖fhat ξ‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm
      (Lp.memLp (𝓕 f : Lp ℂ 2 volume)).aestronglyMeasurable).mp
      (Lp.memLp (𝓕 f : Lp ℂ 2 volume))
  have hnorm_fhat : ∫ ξ : SpaceTime, ‖fhat ξ‖ ^ 2 = ‖f‖ ^ 2 := by
    have h1 : ((∫ ξ : SpaceTime, ‖fhat ξ‖ ^ 2 : ℝ) : ℂ) =
        ∫ ξ : SpaceTime, ((‖fhat ξ‖ ^ 2 : ℝ) : ℂ) :=
      (Complex.ofRealCLM.integral_comp_comm hf2_int).symm
    have h2 : (fun ξ : SpaceTime ↦ ((‖fhat ξ‖ ^ 2 : ℝ) : ℂ)) =
        fun ξ : SpaceTime ↦ inner ℂ ((𝓕 f : Lp ℂ 2 volume) ξ) ((𝓕 f : Lp ℂ 2 volume) ξ) := by
      ext ξ
      dsimp only [fhat]
      rw [RCLike.inner_apply (𝕜 := ℂ), RCLike.mul_conj]
      simp [Complex.ofReal_pow]
    rw [h2, ← MeasureTheory.L2.inner_def,
      inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (𝓕 f : Lp ℂ 2 volume),
      Lp.norm_fourier_eq] at h1
    exact Complex.ofReal_injective (by simpa [Complex.ofReal_pow] using h1)
  let W : (ℤ × ℤ) → SpaceTime → ℝ := fun p ξ ↦
    ‖𝓕 ψ_fn (matAction (dilationBoostMatrix ((2 : ℝ) ^ p.1) ((p.2 : ℝ) * δ)) ξ)‖ ^ 2 +
      ‖𝓕 (farFieldFlip ψ_fn)
        (matAction (dilationBoostMatrix ((2 : ℝ) ^ p.1) ((p.2 : ℝ) * δ)) ξ)‖ ^ 2
  have hcont1 : Continuous (𝓕 ψ_fn) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hψ_int
  have hcont2 : Continuous (𝓕 (farFieldFlip ψ_fn)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hflip_int
  have hC1 : ∀ η : SpaceTime, ‖𝓕 ψ_fn η‖ ≤ ∫ x : SpaceTime, ‖ψ_fn x‖ := by
    intro η
    rw [Real.fourier_eq]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    exact Circle.norm_smul _ _
  have hnonneg_ψ : 0 ≤ ∫ x : SpaceTime, ‖ψ_fn x‖ := integral_nonneg fun _ ↦ norm_nonneg _
  have hW_meas : ∀ p : ℤ × ℤ, Measurable (W p) := by
    intro p
    have hact_cont : Continuous fun ξ : SpaceTime ↦
        matAction (dilationBoostMatrix ((2 : ℝ) ^ p.1) ((p.2 : ℝ) * δ)) ξ :=
      (dilationBoostCLE ((2 : ℝ) ^ p.1)
        (zpow_pos (by norm_num : (0 : ℝ) < 2) p.1).ne' ((p.2 : ℝ) * δ)).continuous
    exact ((hcont1.comp hact_cont).measurable.norm.pow_const 2).add
      ((hcont2.comp hact_cont).measurable.norm.pow_const 2)
  have hslice_hasSum : ∀ p : ℤ × ℤ,
      HasSum
        (fun m : Fin 2 → ℤ ↦
          ‖inner ℂ (discreteBoostletAtomLp ψ δ p.1 p.2 m) f‖ ^ 2 +
            ‖inner ℂ (discreteFarFieldBoostletAtomLp ψ δ p.1 p.2 m) f‖ ^ 2)
        (∫ ξ : SpaceTime, ‖fhat ξ‖ ^ 2 * W p ξ) := by
    intro p
    have h1 := sum_m_sq_inner_discreteBoostletAtomLp_eq hψ_int hψ_lp hsupp f hδ p.1 p.2
    have h2 := sum_m_sq_inner_discreteBoostletAtomLp_eq
      hflip_int hflip_lp hsupp_flip f hδ p.1 p.2
    have h2_rw : ∀ m : Fin 2 → ℤ,
        ‖inner ℂ (discreteBoostletAtomLp (hflip_lp.toLp (farFieldFlip ψ_fn)) δ p.1 p.2 m) f‖ ^ 2 =
          ‖inner ℂ (discreteFarFieldBoostletAtomLp ψ δ p.1 p.2 m) f‖ ^ 2 := by
      intro m
      dsimp only [discreteFarFieldBoostletAtomLp]
      rw [hflip_eq]
    simp_rw [h2_rw] at h2
    have hact_cont : Continuous fun ξ : SpaceTime ↦
        matAction (dilationBoostMatrix ((2 : ℝ) ^ p.1) ((p.2 : ℝ) * δ)) ξ :=
      (dilationBoostCLE ((2 : ℝ) ^ p.1)
        (zpow_pos (by norm_num : (0 : ℝ) < 2) p.1).ne' ((p.2 : ℝ) * δ)).continuous
    have hi1 : Integrable (fun ξ : SpaceTime ↦
        ‖fhat ξ‖ ^ 2 *
          ‖𝓕 ψ_fn (matAction (dilationBoostMatrix ((2 : ℝ) ^ p.1) ((p.2 : ℝ) * δ)) ξ)‖ ^ 2)
        volume := by
      have hb : Integrable (fun ξ : SpaceTime ↦
          ‖𝓕 ψ_fn (matAction (dilationBoostMatrix ((2 : ℝ) ^ p.1) ((p.2 : ℝ) * δ)) ξ)‖ ^ 2 *
            ‖fhat ξ‖ ^ 2) volume := by
        refine hf2_int.bdd_mul (c := (∫ x : SpaceTime, ‖ψ_fn x‖) ^ 2)
          ((hcont1.comp hact_cont).measurable.norm.pow_const 2).aestronglyMeasurable
          (Eventually.of_forall fun ξ ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have h1' := hC1 (matAction (dilationBoostMatrix ((2 : ℝ) ^ p.1) ((p.2 : ℝ) * δ)) ξ)
        exact sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hnonneg_ψ])
      exact hb.congr (Eventually.of_forall fun ξ ↦ mul_comm _ _)
    have hi2 : Integrable (fun ξ : SpaceTime ↦
        ‖fhat ξ‖ ^ 2 *
          ‖𝓕 (farFieldFlip ψ_fn)
            (matAction (dilationBoostMatrix ((2 : ℝ) ^ p.1) ((p.2 : ℝ) * δ)) ξ)‖ ^ 2)
        volume := by
      have hb : Integrable (fun ξ : SpaceTime ↦
          ‖𝓕 (farFieldFlip ψ_fn)
            (matAction (dilationBoostMatrix ((2 : ℝ) ^ p.1) ((p.2 : ℝ) * δ)) ξ)‖ ^ 2 *
            ‖fhat ξ‖ ^ 2) volume := by
        refine hf2_int.bdd_mul (c := (∫ x : SpaceTime, ‖ψ_fn x‖) ^ 2)
          ((hcont2.comp hact_cont).measurable.norm.pow_const 2).aestronglyMeasurable
          (Eventually.of_forall fun ξ ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _), fourier_farFieldFlip]
        have h2' := hC1
          (swapST (matAction (dilationBoostMatrix ((2 : ℝ) ^ p.1) ((p.2 : ℝ) * δ)) ξ))
        exact sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hnonneg_ψ])
      exact hb.congr (Eventually.of_forall fun ξ ↦ mul_comm _ _)
    have hcomb : (fun ξ : SpaceTime ↦
        ‖fhat ξ‖ ^ 2 *
          ‖𝓕 ψ_fn (matAction (dilationBoostMatrix ((2 : ℝ) ^ p.1) ((p.2 : ℝ) * δ)) ξ)‖ ^ 2 +
        ‖fhat ξ‖ ^ 2 *
          ‖𝓕 (farFieldFlip ψ_fn)
            (matAction (dilationBoostMatrix ((2 : ℝ) ^ p.1) ((p.2 : ℝ) * δ)) ξ)‖ ^ 2) =
        fun ξ : SpaceTime ↦ ‖fhat ξ‖ ^ 2 * W p ξ := by
      ext ξ
      dsimp only [W]
      ring
    have h1_eq : HasSum
        (fun m : Fin 2 → ℤ ↦ ‖inner ℂ (discreteBoostletAtomLp ψ δ p.1 p.2 m) f‖ ^ 2)
        (∫ ξ : SpaceTime,
          ‖fhat ξ‖ ^ 2 *
            ‖𝓕 ψ_fn (matAction (dilationBoostMatrix ((2 : ℝ) ^ p.1) ((p.2 : ℝ) * δ)) ξ)‖ ^ 2) :=
      h1
    have h2_eq : HasSum
        (fun m : Fin 2 → ℤ ↦ ‖inner ℂ (discreteFarFieldBoostletAtomLp ψ δ p.1 p.2 m) f‖ ^ 2)
        (∫ ξ : SpaceTime,
          ‖fhat ξ‖ ^ 2 *
            ‖𝓕 (farFieldFlip ψ_fn)
              (matAction (dilationBoostMatrix ((2 : ℝ) ^ p.1) ((p.2 : ℝ) * δ)) ξ)‖ ^ 2) :=
      h2
    have hsum := h1_eq.add h2_eq
    rw [← integral_add hi1 hi2, hcomb] at hsum
    exact hsum
  let S_slice : ℤ × ℤ → ℝ := fun p ↦
    ∑' m : Fin 2 → ℤ,
      (‖inner ℂ (discreteBoostletAtomLp ψ δ p.1 p.2 m) f‖ ^ 2 +
        ‖inner ℂ (discreteFarFieldBoostletAtomLp ψ δ p.1 p.2 m) f‖ ^ 2)
  have hS_slice_eq : ∀ p : ℤ × ℤ, S_slice p = ∫ ξ : SpaceTime, ‖fhat ξ‖ ^ 2 * W p ξ :=
    fun p ↦ (hslice_hasSum p).tsum_eq
  have hW_sum_meas : Measurable fun ξ : SpaceTime ↦ ∑' p : ℤ × ℤ, W p ξ :=
    Measurable.tsum hW_meas
  have hW_sum_int : Integrable (fun ξ : SpaceTime ↦ ‖fhat ξ‖ ^ 2 * ∑' p : ℤ × ℤ, W p ξ) volume := by
    refine (hf2_int.const_mul B).mono'
      (hf2_aem.mul hW_sum_meas.aemeasurable).aestronglyMeasurable ?_
    filter_upwards [hLP] with ξ ⟨_, _, hleB⟩
    have hnonneg_sum : 0 ≤ ∑' p : ℤ × ℤ, W p ξ := tsum_nonneg fun p ↦ by dsimp only [W]; positivity
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hnonneg_sum), mul_comm]
    exact mul_le_mul_of_nonneg_right hleB (sq_nonneg _)
  have hS_enn_eq : (∑' p : ℤ × ℤ, ENNReal.ofReal (S_slice p)) =
      ENNReal.ofReal (∫ ξ : SpaceTime, ‖fhat ξ‖ ^ 2 * ∑' p : ℤ × ℤ, W p ξ) := by
    have hstep : ∀ p : ℤ × ℤ, ENNReal.ofReal (S_slice p) =
        ∫⁻ ξ : SpaceTime, ENNReal.ofReal (‖fhat ξ‖ ^ 2 * W p ξ) := by
      intro p
      rw [hS_slice_eq p,
        ofReal_integral_eq_lintegral_ofReal
          (by
            refine (hf2_int.const_mul (2 * (∫ x : SpaceTime, ‖ψ_fn x‖) ^ 2)).mono'
              (hf2_aem.mul (hW_meas p).aemeasurable).aestronglyMeasurable
              (Eventually.of_forall fun ξ ↦ ?_)
            have hW_nonneg : 0 ≤ W p ξ := by dsimp only [W]; positivity
            rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hW_nonneg), mul_comm]
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            dsimp only [W]
            have h1' := hC1 (matAction (dilationBoostMatrix ((2 : ℝ) ^ p.1) ((p.2 : ℝ) * δ)) ξ)
            have h2' := hC1
              (swapST (matAction (dilationBoostMatrix ((2 : ℝ) ^ p.1) ((p.2 : ℝ) * δ)) ξ))
            rw [fourier_farFieldFlip]
            nlinarith [norm_nonneg
              (𝓕 ψ_fn (matAction (dilationBoostMatrix ((2 : ℝ) ^ p.1) ((p.2 : ℝ) * δ)) ξ)),
              norm_nonneg (𝓕 ψ_fn
                (swapST (matAction (dilationBoostMatrix ((2 : ℝ) ^ p.1) ((p.2 : ℝ) * δ)) ξ)))])
          (Eventually.of_forall fun ξ ↦ mul_nonneg (sq_nonneg _) (by dsimp only [W]; positivity))]
    simp_rw [hstep]
    have hterm_aem : ∀ p : ℤ × ℤ,
        AEMeasurable (fun ξ : SpaceTime ↦ ENNReal.ofReal (‖fhat ξ‖ ^ 2 * W p ξ)) volume :=
      fun p ↦ ENNReal.measurable_ofReal.comp_aemeasurable (hf2_aem.mul (hW_meas p).aemeasurable)
    have hrhs_ofReal :
        ENNReal.ofReal (∫ ξ : SpaceTime, ‖fhat ξ‖ ^ 2 * ∑' p : ℤ × ℤ, W p ξ) =
          ∫⁻ ξ : SpaceTime, ENNReal.ofReal (‖fhat ξ‖ ^ 2 * ∑' p : ℤ × ℤ, W p ξ) :=
      ofReal_integral_eq_lintegral_ofReal hW_sum_int
        (Eventually.of_forall fun ξ ↦
          mul_nonneg (sq_nonneg _) (tsum_nonneg fun p ↦ by dsimp only [W]; positivity))
    rw [← lintegral_tsum hterm_aem, hrhs_ofReal]
    refine lintegral_congr_ae ?_
    filter_upwards [hLP] with ξ ⟨hsumm_W, _, _⟩
    rw [ENNReal.ofReal_mul (sq_nonneg _),
      ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)) hsumm_W]
    simp_rw [ENNReal.ofReal_mul (sq_nonneg _)]
    exact ENNReal.tsum_mul_left
  have hS_nonneg : ∀ p : ℤ × ℤ, 0 ≤ S_slice p :=
    fun _ ↦ tsum_nonneg fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hS_summable : Summable S_slice := by
    have hs1 := ENNReal.summable_toReal (f := fun p : ℤ × ℤ ↦ ENNReal.ofReal (S_slice p))
      (by rw [hS_enn_eq]; exact ENNReal.ofReal_ne_top)
    simpa only [ENNReal.toReal_ofReal (hS_nonneg _)] using hs1
  have hS_tsum : (∑' p : ℤ × ℤ, S_slice p) =
      ∫ ξ : SpaceTime, ‖fhat ξ‖ ^ 2 * ∑' p : ℤ × ℤ, W p ξ := by
    have h1 := hS_enn_eq
    rw [← ENNReal.ofReal_tsum_of_nonneg hS_nonneg hS_summable] at h1
    have h2 := congr_arg ENNReal.toReal h1
    rw [ENNReal.toReal_ofReal (tsum_nonneg hS_nonneg),
      ENNReal.toReal_ofReal (integral_nonneg fun ξ ↦
        mul_nonneg (sq_nonneg _) (tsum_nonneg fun p ↦ by dsimp only [W]; positivity))] at h2
    exact h2
  let e_grid' : (ℤ × ℤ ⊕ ℤ × ℤ) × (Fin 2 → ℤ) ≃ BoostletGridIdx :=
    ((Equiv.boolProdEquivSum (ℤ × ℤ)).symm.prodCongr (Equiv.refl (Fin 2 → ℤ))).trans
      ((Equiv.prodAssoc Bool (ℤ × ℤ) (Fin 2 → ℤ)).trans
        ((Equiv.refl Bool).prodCongr (Equiv.prodAssoc ℤ ℤ (Fin 2 → ℤ))))
  have hfull_hasSum : HasSum
      (fun γ : BoostletGridIdx ↦ ‖frameAnalysis (discreteBoostletSystem ψ δ) f γ‖ ^ 2)
      (∑' p : ℤ × ℤ, S_slice p) := by
    rw [← e_grid'.hasSum_iff]
    let f_slice : (ℤ × ℤ) → ℝ := fun p ↦ ∫ ξ : SpaceTime, ‖fhat ξ‖ ^ 2 * W p ξ
    let g_sigma : (Σ _ : ℤ × ℤ, Fin 2 → ℤ) → ℝ := fun q ↦
      ‖inner ℂ (discreteBoostletAtomLp ψ δ q.1.1 q.1.2 q.2) f‖ ^ 2 +
        ‖inner ℂ (discreteFarFieldBoostletAtomLp ψ δ q.1.1 q.1.2 q.2) f‖ ^ 2
    have hS_int_hasSum : HasSum f_slice (∑' p : ℤ × ℤ, S_slice p) :=
      hS_summable.hasSum.congr_fun fun p ↦ (hS_slice_eq p).symm
    have hsig_summable : Summable g_sigma :=
      (summable_sigma_of_nonneg (fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))).mpr
        ⟨fun p ↦ (hslice_hasSum p).summable,
          hS_int_hasSum.summable.congr fun p ↦ (hslice_hasSum p).tsum_eq.symm⟩
    have hsig : HasSum g_sigma (∑' p : ℤ × ℤ, S_slice p) := by
      convert hsig_summable.hasSum using 1
      rw [hsig_summable.tsum_sigma]
    have hpair_hasSum : HasSum
        (fun q : (ℤ × ℤ) × (Fin 2 → ℤ) ↦
          ‖inner ℂ (discreteBoostletAtomLp ψ δ q.1.1 q.1.2 q.2) f‖ ^ 2 +
            ‖inner ℂ (discreteFarFieldBoostletAtomLp ψ δ q.1.1 q.1.2 q.2) f‖ ^ 2)
        (∑' p : ℤ × ℤ, S_slice p) :=
      (Equiv.sigmaEquivProd (ℤ × ℤ) (Fin 2 → ℤ)).hasSum_iff.mp hsig
    let f1 : (ℤ × ℤ) × (Fin 2 → ℤ) → ℝ := fun q ↦
      ‖inner ℂ (discreteBoostletAtomLp ψ δ q.1.1 q.1.2 q.2) f‖ ^ 2
    let f2 : (ℤ × ℤ) × (Fin 2 → ℤ) → ℝ := fun q ↦
      ‖inner ℂ (discreteFarFieldBoostletAtomLp ψ δ q.1.1 q.1.2 q.2) f‖ ^ 2
    have h1' : Summable f1 :=
      Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
        (fun q ↦ le_add_of_nonneg_right (sq_nonneg _)) hpair_hasSum.summable
    have h2' : Summable f2 :=
      Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
        (fun q ↦ le_add_of_nonneg_left (sq_nonneg _)) hpair_hasSum.summable
    have h1_ext : HasSum
        (Sum.elim f1 (fun _ : (ℤ × ℤ) × (Fin 2 → ℤ) ↦ (0 : ℝ))) (∑' q, f1 q) :=
      (Sum.inl_injective.hasSum_iff (f := Sum.elim f1 (fun _ ↦ (0 : ℝ)))
        (by rintro (_ | y) hy <;> [simp at hy; rfl])).mp h1'.hasSum
    have h2_ext : HasSum
        (Sum.elim (fun _ : (ℤ × ℤ) × (Fin 2 → ℤ) ↦ (0 : ℝ)) f2) (∑' q, f2 q) :=
      (Sum.inr_injective.hasSum_iff (f := Sum.elim (fun _ ↦ (0 : ℝ)) f2)
        (by rintro (y | _) hy <;> [rfl; simp at hy])).mp h2'.hasSum
    have hsum_lr' : HasSum (Sum.elim f1 f2) (∑' p : ℤ × ℤ, S_slice p) := by
      have hadd : HasSum (Sum.elim f1 f2) ((∑' q, f1 q) + ∑' q, f2 q) := by
        convert h1_ext.add h2_ext using 1
        funext x
        rcases x with q | q <;> simp
      rwa [← h1'.tsum_add h2', hpair_hasSum.tsum_eq] at hadd
    have hsum_equiv :=
      (Equiv.sumProdDistrib (ℤ × ℤ) (ℤ × ℤ) (Fin 2 → ℤ)).hasSum_iff.mpr hsum_lr'
    refine hsum_equiv.congr_fun fun x ↦ ?_
    rcases x with ⟨⟨ℓ, n⟩ | ⟨ℓ, n⟩, m⟩ <;> rfl
  refine ⟨hfull_hasSum.summable, ?_, ?_⟩
  · rw [hfull_hasSum.tsum_eq, hS_tsum, ← hnorm_fhat, ← integral_const_mul]
    refine integral_mono_ae (hf2_int.const_mul A) hW_sum_int ?_
    filter_upwards [hLP] with ξ ⟨_, hgeA, _⟩
    rw [mul_comm A]
    exact mul_le_mul_of_nonneg_left hgeA (sq_nonneg _)
  · rw [hfull_hasSum.tsum_eq, hS_tsum, ← hnorm_fhat, ← integral_const_mul]
    refine integral_mono_ae hW_sum_int (hf2_int.const_mul B) ?_
    filter_upwards [hLP] with ξ ⟨_, _, hleB⟩
    rw [mul_comm B]
    exact mul_le_mul_of_nonneg_left hleB (sq_nonneg _)

/-- Corollary of Theorem 4.1: under the diameter-1 Fourier support condition and Littlewood–Paley
bounds $0 < A \le B$, the mother boostlet $\psi$ generates a discrete boostlet frame
(`IsBoostletFrame`). -/
theorem thm_frame_isBoostletFrame
    {ψ_fn : SpaceTime → ℂ} (hψ_int : Integrable ψ_fn) (hψ_lp : MemLp ψ_fn 2)
    {ξ₀ : SpaceTime} (hsupp : ∀ η : SpaceTime, η ∉ Metric.ball ξ₀ (1 / 2) → 𝓕 ψ_fn η = 0)
    {δ A B : ℝ} (hδ : 0 ≤ δ) (hA : 0 < A) (hAB : A ≤ B)
    (hLP : ∀ᵐ ξ : SpaceTime ∂(volume : Measure SpaceTime),
      Summable (fun p : ℤ × ℤ ↦
        ‖𝓕 ψ_fn (matAction (dilationBoostMatrix ((2 : ℝ) ^ p.1) ((p.2 : ℝ) * δ)) ξ)‖ ^ 2 +
        ‖𝓕 (farFieldFlip ψ_fn)
          (matAction (dilationBoostMatrix ((2 : ℝ) ^ p.1) ((p.2 : ℝ) * δ)) ξ)‖ ^ 2) ∧
      A ≤ ∑' p : ℤ × ℤ,
        (‖𝓕 ψ_fn (matAction (dilationBoostMatrix ((2 : ℝ) ^ p.1) ((p.2 : ℝ) * δ)) ξ)‖ ^ 2 +
          ‖𝓕 (farFieldFlip ψ_fn)
            (matAction (dilationBoostMatrix ((2 : ℝ) ^ p.1) ((p.2 : ℝ) * δ)) ξ)‖ ^ 2) ∧
      (∑' p : ℤ × ℤ,
        (‖𝓕 ψ_fn (matAction (dilationBoostMatrix ((2 : ℝ) ^ p.1) ((p.2 : ℝ) * δ)) ξ)‖ ^ 2 +
          ‖𝓕 (farFieldFlip ψ_fn)
            (matAction (dilationBoostMatrix ((2 : ℝ) ^ p.1) ((p.2 : ℝ) * δ)) ξ)‖ ^ 2)) ≤ B) :
    IsBoostletFrame (hψ_lp.toLp ψ_fn) δ :=
  ⟨A, B, thm_frame hψ_int hψ_lp hsupp hδ hA hAB hLP⟩

/-- Parseval frame specialization of Theorem 4.1 (Eq. 39): when $A = B = 1$ almost everywhere,
the discrete boostlet system $\{\psi_{\ell, n, m}, \psi^*_{\ell, n, m}\}$ is a Parseval frame for
$L^2(\mathbb{R}^2)$. -/
theorem thm_parseval_boostlet_frame
    {ψ_fn : SpaceTime → ℂ} (hψ_int : Integrable ψ_fn) (hψ_lp : MemLp ψ_fn 2)
    {ξ₀ : SpaceTime} (hsupp : ∀ η : SpaceTime, η ∉ Metric.ball ξ₀ (1 / 2) → 𝓕 ψ_fn η = 0)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hLP : ∀ᵐ ξ : SpaceTime ∂(volume : Measure SpaceTime),
      Summable (fun p : ℤ × ℤ ↦
        ‖𝓕 ψ_fn (matAction (dilationBoostMatrix ((2 : ℝ) ^ p.1) ((p.2 : ℝ) * δ)) ξ)‖ ^ 2 +
        ‖𝓕 (farFieldFlip ψ_fn)
          (matAction (dilationBoostMatrix ((2 : ℝ) ^ p.1) ((p.2 : ℝ) * δ)) ξ)‖ ^ 2) ∧
      (∑' p : ℤ × ℤ,
        (‖𝓕 ψ_fn (matAction (dilationBoostMatrix ((2 : ℝ) ^ p.1) ((p.2 : ℝ) * δ)) ξ)‖ ^ 2 +
          ‖𝓕 (farFieldFlip ψ_fn)
            (matAction (dilationBoostMatrix ((2 : ℝ) ^ p.1) ((p.2 : ℝ) * δ)) ξ)‖ ^ 2)) = 1) :
    IsParsevalBoostletFrame (hψ_lp.toLp ψ_fn) δ := by
  refine thm_frame hψ_int hψ_lp hsupp hδ zero_lt_one le_rfl ?_
  filter_upwards [hLP] with ξ ⟨hsumm, heq⟩
  exact ⟨hsumm, le_of_eq heq.symm, le_of_eq heq⟩

end Papers.arxiv_2403_11362
