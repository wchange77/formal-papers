module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Zozoulenko, Daniel Falkowski, Thomas
   Cass, Lukas Gonon, "Affine-invariant Cubic Newton with Weak Learners", arXiv:2610.33516 (v1),
   https://arxiv.org/abs/2610.33516. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_33516.Defs

/-!
# Duality and Cubic-to-Quadratic Reduction for Weak-AICN

Formalization of the local quadratic-vs-directional-improvement duality and the algebraic
reduction of weak-AICN cubic model minimization to damped weak-Newton updates on an arbitrary
real Hilbert space `E`, under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2610.33516».quadraticModel_smul_eq_ray`,
  `Papers.«arxiv-2610.33516».isMinOn_quadraticModel_ray`,
  `Papers.«arxiv-2610.33516».isMinOn_quadraticModel_ray_iff`, and
  `Papers.«arxiv-2610.33516».sInf_quadraticModel_ray`: exact 1D ray minimization of `Q_k`.
* `Papers.«arxiv-2610.33516».sSup_directionalImprovement_sq_eq`,
  `Papers.«arxiv-2610.33516».sInf_quadraticModel_eq`, and
  `Papers.«arxiv-2610.33516».isMaxOn_directionalImprovement_iff_isMinOn_quadraticModel`:
  equivalence between quadratic model minimization and maximal directional improvement over a
  scalable weak-learner family, together with minimizer norm, inner-product, and cosine-angle
  identities.
* `Papers.«arxiv-2610.33516».scalarCubicModel`, `Papers.«arxiv-2610.33516».phi`,
  `Papers.«arxiv-2610.33516».isMinOn_cubicModel_of_isMinOn_quadraticModel`,
  `Papers.«arxiv-2610.33516».isMinOn_quadraticModel_of_isMinOn_cubicModel`, and
  `Papers.«arxiv-2610.33516».isMinOn_cubicModel_iff_exists_isMinOn_quadraticModel`:
  two-way equivalence between cubic model minimization and damped weak-Newton updates, plus
  monotone convergence of `weakAICNAlpha` to `1` as `δ → 0⁺` and the gradient inner-product
  identity `√|⟪g, f_wN⟫| = δ(Fset)`.
* `Papers.«arxiv-2610.33516».cubicModel_damped_weakNewton_eq`,
  `Papers.«arxiv-2610.33516».sInf_cubicModel_eq_damped_weakNewton`,
  `Papers.«arxiv-2610.33516».cubicModel_damped_weakNewton_le_theta_sq`, and
  `Papers.«arxiv-2610.33516».sInf_cubicModel_le_weakCosineAngle_sq_mul`:
  explicit value of the minimized cubic model and the `Θ_k^2` weak improvement comparison.

## Source correspondence

Read against `references.tex` (`arXiv:2610.33516v1`):

* Appendix A (`\label{lem:ray_min}`, `\label{prop:deltak_Qk}`): `quadraticModel_smul_eq_ray`,
  `isMinOn_quadraticModel_ray_iff`, `sInf_quadraticModel_eq`,
  `isMaxOn_directionalImprovement_iff_isMinOn_quadraticModel`, and minimizer identities.
* Section 3 & Appendix B.1 (`\label{theorem:wAICN_is_wNewton}`, `\label{alg:wAICN}`):
  `scalarCubicModel`, `phi`, `strictAntiOn_phi`, `isMinOn_cubicModel_of_isMinOn_quadraticModel`,
  `isMinOn_quadraticModel_of_isMinOn_cubicModel`,
  `isMinOn_cubicModel_iff_exists_isMinOn_quadraticModel`,
  `sqrt_abs_inner_eq_maxDirectionalImprovement_of_isMinOn_quadraticModel`,
  `tendsto_weakAICNAlpha_nhdsWithin_zero`, and `antitoneOn_weakAICNAlpha`.
* Section 3 & Appendix B.2 (`\label{prop:weak_cubic_improvement_theta_factor}`):
  `cubicModel_damped_weakNewton_eq`, `sInf_cubicModel_eq_damped_weakNewton`,
  `sInf_cubicModel_univ_eq`, `antitoneOn_cubicPrefactor`,
  `cubicModel_damped_weakNewton_le_theta_sq`, and `sInf_cubicModel_le_weakCosineAngle_sq_mul`.
-/

@[expose] public section

open Filter InnerProductSpace Set Topology

noncomputable section

namespace Papers.arxiv_2610_33516

section RayMinimization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Completing-the-square representation of `quadraticModel H g` along a ray `t ↦ t • f`. -/
theorem quadraticModel_smul_eq_ray {H : E →L[ℝ] E} (hH : IsStrictlyPositive H) (g f : E)
    (t : ℝ) :
    quadraticModel H g (t • f) =
      -(1 / 2 : ℝ) * directionalImprovement H g f ^ 2 +
        (1 / 2 : ℝ) * (t - directionalImprovement H g f / hessianNorm H f) ^ 2 *
          hessianNorm H f ^ 2 := by
  rw [quadraticModel_smul, ← hessianNorm_sq hH f]
  by_cases hf : f = 0
  · subst hf; simp
  · have hn : hessianNorm H f ≠ 0 := (hessianNorm_eq_zero_iff hH f).not.mpr hf
    have hfg : ⟪f, g⟫_ℝ = -(directionalImprovement H g f * hessianNorm H f) := by
      rw [real_inner_comm, directionalImprovement_def, div_mul_cancel₀ _ hn, neg_neg]
    rw [hfg]
    field_simp [hn]
    ring

/-- Value of `quadraticModel H g` at the ray minimizer `tStar • f`. -/
theorem quadraticModel_ray_min_value {H : E →L[ℝ] E} (hH : IsStrictlyPositive H) (g f : E) :
    quadraticModel H g ((directionalImprovement H g f / hessianNorm H f) • f) =
      -(1 / 2 : ℝ) * directionalImprovement H g f ^ 2 := by
  rw [quadraticModel_smul_eq_ray hH g f]
  ring

/-- The scalar parameter `directionalImprovement H g f / hessianNorm H f` minimizes
`t ↦ quadraticModel H g (t • f)` over `ℝ`. -/
theorem isMinOn_quadraticModel_ray {H : E →L[ℝ] E} (hH : IsStrictlyPositive H) (g f : E) :
    IsMinOn (fun t : ℝ ↦ quadraticModel H g (t • f)) Set.univ
      (directionalImprovement H g f / hessianNorm H f) := by
  intro t _
  change quadraticModel H g ((directionalImprovement H g f / hessianNorm H f) • f) ≤
    quadraticModel H g (t • f)
  rw [quadraticModel_ray_min_value hH g f, quadraticModel_smul_eq_ray hH g f t]
  have hnonneg :
      0 ≤ (1 / 2 : ℝ) * (t - directionalImprovement H g f / hessianNorm H f) ^ 2 *
        hessianNorm H f ^ 2 := by positivity
  linarith

/-- For a nonzero direction `f`, `t` minimizes `s ↦ quadraticModel H g (s • f)` on `ℝ` if and
only if `t = directionalImprovement H g f / hessianNorm H f`. -/
theorem isMinOn_quadraticModel_ray_iff {H : E →L[ℝ] E} (hH : IsStrictlyPositive H) (g : E)
    {f : E} (hf : f ≠ 0) (t : ℝ) :
    IsMinOn (fun s : ℝ ↦ quadraticModel H g (s • f)) Set.univ t ↔
      t = directionalImprovement H g f / hessianNorm H f := by
  constructor
  · intro hmin
    have hle :
        quadraticModel H g (t • f) ≤
          quadraticModel H g ((directionalImprovement H g f / hessianNorm H f) • f) :=
      hmin (Set.mem_univ _)
    rw [quadraticModel_smul_eq_ray hH g f t, quadraticModel_ray_min_value hH g f] at hle
    have hquad_nonpos :
        (1 / 2 : ℝ) * (t - directionalImprovement H g f / hessianNorm H f) ^ 2 *
          hessianNorm H f ^ 2 ≤ 0 := by linarith
    have hn_pos : 0 < hessianNorm H f := hessianNorm_pos hH hf
    have hhalf_pos : 0 < (1 / 2 : ℝ) * hessianNorm H f ^ 2 := by positivity
    have hsq_nonpos :
        (t - directionalImprovement H g f / hessianNorm H f) ^ 2 ≤ 0 := by
      nlinarith
    have hsq_zero : (t - directionalImprovement H g f / hessianNorm H f) ^ 2 = 0 :=
      le_antisymm hsq_nonpos (sq_nonneg _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero)
  · rintro rfl
    exact isMinOn_quadraticModel_ray hH g f

/-- Infimum of `quadraticModel H g` along the ray `{t • f : t ∈ ℝ}`. -/
theorem sInf_quadraticModel_ray {H : E →L[ℝ] E} (hH : IsStrictlyPositive H) (g f : E) :
    sInf ((fun t : ℝ ↦ quadraticModel H g (t • f)) '' Set.univ) =
      -(1 / 2 : ℝ) * directionalImprovement H g f ^ 2 := by
  refine IsLeast.csInf_eq ⟨?_, ?_⟩
  · exact ⟨directionalImprovement H g f / hessianNorm H f, Set.mem_univ _,
      quadraticModel_ray_min_value hH g f⟩
  · rintro _ ⟨t, _, rfl⟩
    rw [← quadraticModel_ray_min_value hH g f]
    exact isMinOn_quadraticModel_ray hH g f (Set.mem_univ t)

end RayMinimization

section QuadraticDirectionalDuality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Over a scalable family `Fset`, the supremum of squared directional improvements equals the
square of the maximal directional improvement. -/
theorem sSup_directionalImprovement_sq_eq {H : E →L[ℝ] E} (hH : IsStrictlyPositive H)
    {Fset : Set E} (hF : IsScalable Fset) (g : E) :
    sSup ((fun f ↦ directionalImprovement H g f ^ 2) '' (Fset \ {0})) =
      maxDirectionalImprovement H Fset g ^ 2 := by
  let S₂ : Set ℝ := (fun f ↦ directionalImprovement H g f ^ 2) '' (Fset \ {0})
  change sSup S₂ = maxDirectionalImprovement H Fset g ^ 2
  by_cases hne : (Fset \ {0}).Nonempty
  · have hbdd₂ : BddAbove S₂ := by
      refine ⟨hessianDualNorm H g ^ 2, ?_⟩
      rintro _ ⟨f, _, rfl⟩
      have habs := abs_directionalImprovement_le hH g f
      have hsq : |directionalImprovement H g f| ^ 2 ≤ hessianDualNorm H g ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) habs 2
      simpa only [sq_abs] using hsq
    have hsSup_nonneg : 0 ≤ sSup S₂ := by
      obtain ⟨f, hf⟩ := hne
      exact (sq_nonneg _).trans (le_csSup hbdd₂ ⟨f, hf, rfl⟩)
    refine le_antisymm ?_ ?_
    · refine csSup_le (hne.image _) ?_
      rintro _ ⟨f, ⟨hf, hf0⟩, rfl⟩
      have habs :=
        abs_directionalImprovement_le_maxDirectionalImprovement hH hF (g := g) hf hf0
      have hsq : |directionalImprovement H g f| ^ 2 ≤ maxDirectionalImprovement H Fset g ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) habs 2
      simpa only [sq_abs] using hsq
    · have hδ_le : maxDirectionalImprovement H Fset g ≤ Real.sqrt (sSup S₂) := by
        rw [maxDirectionalImprovement_def]
        refine csSup_le (hne.image _) ?_
        rintro _ ⟨f, hf, rfl⟩
        have hle := le_csSup hbdd₂ ⟨f, hf, rfl⟩
        calc
          directionalImprovement H g f ≤ |directionalImprovement H g f| := le_abs_self _
          _ = Real.sqrt (directionalImprovement H g f ^ 2) := (Real.sqrt_sq_eq_abs _).symm
          _ ≤ Real.sqrt (sSup S₂) := Real.sqrt_le_sqrt hle
      have hδ_nonneg := maxDirectionalImprovement_nonneg hH hF g
      calc
        maxDirectionalImprovement H Fset g ^ 2 ≤ Real.sqrt (sSup S₂) ^ 2 :=
          pow_le_pow_left₀ hδ_nonneg hδ_le 2
        _ = sSup S₂ := Real.sq_sqrt hsSup_nonneg
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    simp [S₂, maxDirectionalImprovement_def, hne]

private theorem bddBelow_quadraticModel_image {H : E →L[ℝ] E} (hH : IsStrictlyPositive H)
    {Fset : Set E} (hF : IsScalable Fset) (g : E) :
    BddBelow (quadraticModel H g '' Fset) := by
  refine ⟨-(1 / 2 : ℝ) * maxDirectionalImprovement H Fset g ^ 2, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  by_cases hf0 : f = 0
  · subst hf0
    rw [quadraticModel_zero]
    have hnonneg : 0 ≤ maxDirectionalImprovement H Fset g ^ 2 := sq_nonneg _
    linarith
  · have hray : quadraticModel H g f ≥ -(1 / 2 : ℝ) * directionalImprovement H g f ^ 2 := by
      have h1 := quadraticModel_smul_eq_ray hH g f 1
      rw [one_smul] at h1
      have hnonneg :
          0 ≤ (1 / 2 : ℝ) * (1 - directionalImprovement H g f / hessianNorm H f) ^ 2 *
            hessianNorm H f ^ 2 := by positivity
      linarith
    have habs :=
      abs_directionalImprovement_le_maxDirectionalImprovement hH hF (g := g) hf hf0
    have hsq : directionalImprovement H g f ^ 2 ≤ maxDirectionalImprovement H Fset g ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) habs 2
      simpa only [sq_abs] using this
    linarith

/-- Over a nonempty scalable family `Fset`, the infimum of `quadraticModel H g` equals
`-(1 / 2) * maxDirectionalImprovement H Fset g ^ 2`. -/
theorem sInf_quadraticModel_eq {H : E →L[ℝ] E} (hH : IsStrictlyPositive H)
    {Fset : Set E} (hF : IsScalable Fset) (hne : Fset.Nonempty) (g : E) :
    sInf (quadraticModel H g '' Fset) = -(1 / 2 : ℝ) * maxDirectionalImprovement H Fset g ^ 2 := by
  have hbdd := bddBelow_quadraticModel_image hH hF g
  refine le_antisymm ?_ ?_
  · by_cases hne0 : (Fset \ {0}).Nonempty
    · have hsSup_le :
          sSup ((fun φ ↦ directionalImprovement H g φ ^ 2) '' (Fset \ {0})) ≤
            -2 * sInf (quadraticModel H g '' Fset) := by
        refine csSup_le (hne0.image _) ?_
        rintro _ ⟨φ, ⟨hφ, _⟩, rfl⟩
        let tStar : ℝ := directionalImprovement H g φ / hessianNorm H φ
        have ht_mem : tStar • φ ∈ Fset := hF.smul_mem hφ tStar
        have hle := csInf_le hbdd ⟨tStar • φ, ht_mem, rfl⟩
        rw [quadraticModel_ray_min_value hH g φ] at hle
        linarith
      rw [sSup_directionalImprovement_sq_eq hH hF g] at hsSup_le
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hne0
      have hδ0 : maxDirectionalImprovement H Fset g = 0 := by
        simp [maxDirectionalImprovement_def, hne0]
      have h0_mem : (0 : E) ∈ Fset := zero_mem_of_isScalable hF hne
      have hle := csInf_le hbdd ⟨0, h0_mem, quadraticModel_zero H g⟩
      rw [hδ0]
      linarith
  · refine le_csInf (hne.image _) ?_
    rintro _ ⟨f, hf, rfl⟩
    by_cases hf0 : f = 0
    · subst hf0
      rw [quadraticModel_zero]
      have hsq : 0 ≤ maxDirectionalImprovement H Fset g ^ 2 := sq_nonneg _
      linarith
    · have hray : -(1 / 2 : ℝ) * directionalImprovement H g f ^ 2 ≤ quadraticModel H g f := by
        have h1 := quadraticModel_smul_eq_ray hH g f 1
        rw [one_smul] at h1
        have hnonneg :
            0 ≤ (1 / 2 : ℝ) * (1 - directionalImprovement H g f / hessianNorm H f) ^ 2 *
              hessianNorm H f ^ 2 := by positivity
        linarith
      have habs :=
        abs_directionalImprovement_le_maxDirectionalImprovement hH hF (g := g) hf hf0
      have hsq : directionalImprovement H g f ^ 2 ≤ maxDirectionalImprovement H Fset g ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) habs 2
        simpa only [sq_abs] using this
      linarith

/-- Duality between maximizing `directionalImprovement H g` on `Fset \ {0}` and minimizing
`quadraticModel H g` on `Fset`. -/
theorem isMaxOn_directionalImprovement_iff_isMinOn_quadraticModel {H : E →L[ℝ] E}
    (hH : IsStrictlyPositive H) {Fset : Set E} (hF : IsScalable Fset) (g : E)
    {φ : E} (hφ : φ ∈ Fset) (hφ0 : φ ≠ 0) (hφ_nonneg : 0 ≤ directionalImprovement H g φ) :
    IsMaxOn (directionalImprovement H g) (Fset \ {0}) φ ↔
      IsMinOn (quadraticModel H g) Fset
        ((directionalImprovement H g φ / hessianNorm H φ) • φ) := by
  have hne : Fset.Nonempty := ⟨φ, hφ⟩
  have hne0 : (Fset \ {0}).Nonempty := ⟨φ, hφ, hφ0⟩
  have hbddQ := bddBelow_quadraticModel_image hH hF g
  have hsInfQ := sInf_quadraticModel_eq hH hF hne g
  constructor
  · intro hmax
    have hδ_le : maxDirectionalImprovement H Fset g ≤ directionalImprovement H g φ := by
      rw [maxDirectionalImprovement_def]
      exact csSup_le (hne0.image _) fun _ ⟨ψ, hψ, hy⟩ ↦ hy ▸ hmax hψ
    have hδ_eq : directionalImprovement H g φ = maxDirectionalImprovement H Fset g :=
      le_antisymm (directionalImprovement_le_maxDirectionalImprovement hH hφ hφ0) hδ_le
    intro f hf
    change quadraticModel H g ((directionalImprovement H g φ / hessianNorm H φ) • φ) ≤
      quadraticModel H g f
    rw [quadraticModel_ray_min_value hH g φ, hδ_eq, ← hsInfQ]
    exact csInf_le hbddQ ⟨f, hf, rfl⟩
  · intro hmin
    have hle_sInf :
        quadraticModel H g ((directionalImprovement H g φ / hessianNorm H φ) • φ) ≤
          sInf (quadraticModel H g '' Fset) :=
      le_csInf (hne.image _) fun _ ⟨f, hf, hy⟩ ↦ hy ▸ hmin hf
    rw [quadraticModel_ray_min_value hH g φ, hsInfQ] at hle_sInf
    have hsq_le : maxDirectionalImprovement H Fset g ^ 2 ≤ directionalImprovement H g φ ^ 2 := by
      linarith
    have hδ_nonneg := maxDirectionalImprovement_nonneg hH hF g
    have hδ_le : maxDirectionalImprovement H Fset g ≤ directionalImprovement H g φ := by
      nlinarith
    intro ψ hψ
    exact (directionalImprovement_le_maxDirectionalImprovement hH hψ.1 hψ.2).trans hδ_le

omit [CompleteSpace E] in
/-- Any minimizer of `quadraticModel H g` on a scalable family `Fset` minimizes the model along
its own ray at `t = 1`. -/
theorem isMinOn_quadraticModel_ray_one {Fset : Set E} (hF : IsScalable Fset) (H : E →L[ℝ] E)
    (g : E) {f_wN : E} (hf_wN : f_wN ∈ Fset) (hmin : IsMinOn (quadraticModel H g) Fset f_wN) :
    IsMinOn (fun t : ℝ ↦ quadraticModel H g (t • f_wN)) Set.univ 1 := by
  intro t _
  change quadraticModel H g ((1 : ℝ) • f_wN) ≤ quadraticModel H g (t • f_wN)
  rw [one_smul]
  exact hmin (hF.smul_mem hf_wN t)

/-- Value of `quadraticModel H g` at any `Fset`-minimizer. -/
theorem quadraticModel_eq_of_isMinOn_quadraticModel {H : E →L[ℝ] E}
    (hH : IsStrictlyPositive H) {Fset : Set E} (hF : IsScalable Fset) (g : E)
    {f_wN : E} (hf_wN : f_wN ∈ Fset) (hmin : IsMinOn (quadraticModel H g) Fset f_wN) :
    quadraticModel H g f_wN = -(1 / 2 : ℝ) * maxDirectionalImprovement H Fset g ^ 2 := by
  have hne : Fset.Nonempty := ⟨f_wN, hf_wN⟩
  have hsInf := sInf_quadraticModel_eq hH hF hne g
  have hle : quadraticModel H g f_wN ≤ sInf (quadraticModel H g '' Fset) :=
    le_csInf (hne.image _) fun _ ⟨f, hf, hy⟩ ↦ hy ▸ hmin hf
  have hge : sInf (quadraticModel H g '' Fset) ≤ quadraticModel H g f_wN :=
    csInf_le (bddBelow_quadraticModel_image hH hF g) ⟨f_wN, hf_wN, rfl⟩
  linarith [hsInf]

/-- At any nonzero `Fset`-minimizer `f_wN` of `quadraticModel H g`, directional improvement equals
`hessianNorm H f_wN`. -/
theorem directionalImprovement_eq_hessianNorm_of_isMinOn_quadraticModel {H : E →L[ℝ] E}
    (hH : IsStrictlyPositive H) {Fset : Set E} (hF : IsScalable Fset) (g : E)
    {f_wN : E} (hf_wN : f_wN ∈ Fset) (hf0 : f_wN ≠ 0)
    (hmin : IsMinOn (quadraticModel H g) Fset f_wN) :
    directionalImprovement H g f_wN = hessianNorm H f_wN := by
  have hray1 := isMinOn_quadraticModel_ray_one hF H g hf_wN hmin
  have h1 := (isMinOn_quadraticModel_ray_iff hH g hf0 1).mp hray1
  have hn : hessianNorm H f_wN ≠ 0 := (hessianNorm_eq_zero_iff hH f_wN).not.mpr hf0
  exact (div_eq_one_iff_eq hn).mp h1.symm

/-- Any `Fset`-minimizer `f_wN` of `quadraticModel H g` satisfies `-⟪f_wN, g⟫ = ‖f_wN‖_H^2`. -/
theorem neg_inner_eq_hessianNorm_sq_of_isMinOn_quadraticModel {H : E →L[ℝ] E}
    (hH : IsStrictlyPositive H) {Fset : Set E} (hF : IsScalable Fset) (g : E)
    {f_wN : E} (hf_wN : f_wN ∈ Fset) (hmin : IsMinOn (quadraticModel H g) Fset f_wN) :
    -⟪f_wN, g⟫_ℝ = hessianNorm H f_wN ^ 2 := by
  by_cases hf0 : f_wN = 0
  · subst hf0; simp
  · have hdir :=
      directionalImprovement_eq_hessianNorm_of_isMinOn_quadraticModel hH hF g hf_wN hf0 hmin
    have hn : hessianNorm H f_wN ≠ 0 := (hessianNorm_eq_zero_iff hH f_wN).not.mpr hf0
    rw [directionalImprovement_def, div_eq_iff hn, ← sq, real_inner_comm] at hdir
    exact hdir

/-- Any `Fset`-minimizer `f_wN` of `quadraticModel H g` satisfies `⟪g, f_wN⟫ = -‖f_wN‖_H^2`. -/
theorem inner_grad_eq_neg_hessianNorm_sq_of_isMinOn_quadraticModel {H : E →L[ℝ] E}
    (hH : IsStrictlyPositive H) {Fset : Set E} (hF : IsScalable Fset) (g : E)
    {f_wN : E} (hf_wN : f_wN ∈ Fset) (hmin : IsMinOn (quadraticModel H g) Fset f_wN) :
    ⟪g, f_wN⟫_ℝ = -hessianNorm H f_wN ^ 2 := by
  have h := neg_inner_eq_hessianNorm_sq_of_isMinOn_quadraticModel hH hF g hf_wN hmin
  rw [real_inner_comm] at h
  linarith

/-- The Hessian norm of any `Fset`-minimizer of `quadraticModel H g` equals
`maxDirectionalImprovement H Fset g`. -/
theorem hessianNorm_eq_maxDirectionalImprovement_of_isMinOn_quadraticModel {H : E →L[ℝ] E}
    (hH : IsStrictlyPositive H) {Fset : Set E} (hF : IsScalable Fset) (g : E)
    {f_wN : E} (hf_wN : f_wN ∈ Fset) (hmin : IsMinOn (quadraticModel H g) Fset f_wN) :
    hessianNorm H f_wN = maxDirectionalImprovement H Fset g := by
  have hQ := quadraticModel_eq_of_isMinOn_quadraticModel hH hF g hf_wN hmin
  have hneg := neg_inner_eq_hessianNorm_sq_of_isMinOn_quadraticModel hH hF g hf_wN hmin
  have hQ' : quadraticModel H g f_wN = -(1 / 2 : ℝ) * hessianNorm H f_wN ^ 2 := by
    rw [quadraticModel_def, ← hessianNorm_sq hH f_wN]
    linarith
  have hsq : hessianNorm H f_wN ^ 2 = maxDirectionalImprovement H Fset g ^ 2 := by linarith
  have h1 : 0 ≤ hessianNorm H f_wN := hessianNorm_nonneg H f_wN
  have h2 : 0 ≤ maxDirectionalImprovement H Fset g := maxDirectionalImprovement_nonneg hH hF g
  nlinarith

/-- At any nonzero `Fset`-minimizer `f_wN` of `quadraticModel H g`, directional improvement equals
`maxDirectionalImprovement H Fset g`. -/
theorem directionalImprovement_eq_maxDirectionalImprovement_of_isMinOn_quadraticModel
    {H : E →L[ℝ] E} (hH : IsStrictlyPositive H) {Fset : Set E} (hF : IsScalable Fset) (g : E)
    {f_wN : E} (hf_wN : f_wN ∈ Fset) (hf0 : f_wN ≠ 0)
    (hmin : IsMinOn (quadraticModel H g) Fset f_wN) :
    directionalImprovement H g f_wN = maxDirectionalImprovement H Fset g :=
  (directionalImprovement_eq_hessianNorm_of_isMinOn_quadraticModel hH hF g hf_wN hf0 hmin).trans
    (hessianNorm_eq_maxDirectionalImprovement_of_isMinOn_quadraticModel hH hF g hf_wN hmin)

/-- Hessian inner product between the exact Newton step and any `Fset`-minimizer `f_wN`. -/
theorem hessianInner_exactNewtonStep_eq_of_isMinOn_quadraticModel {H : E →L[ℝ] E}
    (hH : IsStrictlyPositive H) {Fset : Set E} (hF : IsScalable Fset) (g : E)
    {f_wN : E} (hf_wN : f_wN ∈ Fset) (hmin : IsMinOn (quadraticModel H g) Fset f_wN) :
    hessianInner H (exactNewtonStep H g) f_wN = hessianNorm H f_wN ^ 2 := by
  rw [hessianInner_exactNewtonStep_left hH, real_inner_comm]
  exact neg_inner_eq_hessianNorm_sq_of_isMinOn_quadraticModel hH hF g hf_wN hmin

/-- Ratio representation of the Hessian cosine angle at any `Fset`-minimizer `f_wN`, valid even
when `f_wN = 0` or `g = 0`. -/
theorem cosineAngle_eq_hessianNorm_div_of_isMinOn_quadraticModel {H : E →L[ℝ] E}
    (hH : IsStrictlyPositive H) {Fset : Set E} (hF : IsScalable Fset) (g : E)
    {f_wN : E} (hf_wN : f_wN ∈ Fset) (hmin : IsMinOn (quadraticModel H g) Fset f_wN) :
    cosineAngle H (exactNewtonStep H g) f_wN =
      hessianNorm H f_wN / hessianNorm H (exactNewtonStep H g) := by
  rw [cosineAngle_def]
  split_ifs with hzero
  · rcases hzero with hN | hwN
    · rw [hN, div_zero]
    · rw [hwN, zero_div]
  · push Not at hzero
    rw [hessianInner_exactNewtonStep_eq_of_isMinOn_quadraticModel hH hF g hf_wN hmin]
    have hmul :
        hessianNorm H (exactNewtonStep H g) * hessianNorm H f_wN ≠ 0 :=
      mul_ne_zero hzero.1 hzero.2
    field_simp [hzero.1, hzero.2]

/-- Equality between the Hessian cosine angle at a `quadraticModel` minimizer `f_wN` and
`weakCosineAngle H Fset g`. -/
theorem cosineAngle_eq_weakCosineAngle_of_isMinOn_quadraticModel {H : E →L[ℝ] E}
    (hH : IsStrictlyPositive H) {Fset : Set E} (hF : IsScalable Fset) (g : E)
    {f_wN : E} (hf_wN : f_wN ∈ Fset) (hmin : IsMinOn (quadraticModel H g) Fset f_wN) :
    cosineAngle H (exactNewtonStep H g) f_wN = weakCosineAngle H Fset g := by
  rw [cosineAngle_eq_hessianNorm_div_of_isMinOn_quadraticModel hH hF g hf_wN hmin,
    hessianNorm_exactNewtonStep hH g,
    hessianNorm_eq_maxDirectionalImprovement_of_isMinOn_quadraticModel hH hF g hf_wN hmin,
    weakCosineAngle_def]
  split_ifs with h0
  · rw [h0, div_zero]
  · rfl

/-- Fundamental identity `cosineAngle H (exactNewtonStep H g) f_wN * ‖g‖_H^* = δ(Fset)` for any
`quadraticModel` minimizer `f_wN`. -/
theorem cosineAngle_mul_hessianDualNorm_of_isMinOn_quadraticModel {H : E →L[ℝ] E}
    (hH : IsStrictlyPositive H) {Fset : Set E} (hF : IsScalable Fset) (g : E)
    {f_wN : E} (hf_wN : f_wN ∈ Fset) (hmin : IsMinOn (quadraticModel H g) Fset f_wN) :
    cosineAngle H (exactNewtonStep H g) f_wN * hessianDualNorm H g =
      maxDirectionalImprovement H Fset g := by
  rw [cosineAngle_eq_weakCosineAngle_of_isMinOn_quadraticModel hH hF g hf_wN hmin]
  exact weakCosineAngle_mul_hessianDualNorm hH Fset g

end QuadraticDirectionalDuality

section WeakAICNReduction

/-- Scalar 1D radial cubic model `m_δ(r) = -δ r + (1 / 2) r^2 + (cEst / 6) r^3`. -/
def scalarCubicModel (cEst δ r : ℝ) : ℝ :=
  -δ * r + (1 / 2 : ℝ) * r ^ 2 + (cEst / 6) * r ^ 3

/-- Unfolding lemma for `scalarCubicModel`. -/
theorem scalarCubicModel_def (cEst δ r : ℝ) :
    scalarCubicModel cEst δ r = -δ * r + (1 / 2 : ℝ) * r ^ 2 + (cEst / 6) * r ^ 3 := rfl

/-- Evaluation of `scalarCubicModel` at `r = 0`. -/
@[simp]
theorem scalarCubicModel_zero (cEst δ : ℝ) : scalarCubicModel cEst δ 0 = 0 := by
  simp [scalarCubicModel_def]

/-- Antitonicity of `scalarCubicModel cEst · r` in `δ` for `r ≥ 0`. -/
theorem scalarCubicModel_le_of_le_delta (cEst : ℝ) {δ₁ δ₂ r : ℝ} (hδ : δ₁ ≤ δ₂) (hr : 0 ≤ r) :
    scalarCubicModel cEst δ₂ r ≤ scalarCubicModel cEst δ₁ r := by
  rw [scalarCubicModel_def, scalarCubicModel_def]
  nlinarith

/-- Exact difference identity around `r* = weakAICNAlpha cEst δ * δ` for `cEst ≥ 0`, `δ ≥ 0`. -/
theorem scalarCubicModel_sub_opt {cEst δ : ℝ} (hc : 0 ≤ cEst) (hδ : 0 ≤ δ) (r : ℝ) :
    scalarCubicModel cEst δ r - scalarCubicModel cEst δ (weakAICNAlpha cEst δ * δ) =
      (r - weakAICNAlpha cEst δ * δ) ^ 2 *
        (1 / 2 + (cEst / 6) * (r + 2 * (weakAICNAlpha cEst δ * δ))) := by
  let α : ℝ := weakAICNAlpha cEst δ
  let rStar : ℝ := α * δ
  have hid := weakAICNAlpha_quadratic_identity hc hδ
  have hδ_eq : δ = rStar + (cEst / 2) * rStar ^ 2 := by
    have hmul := congrArg (fun x ↦ δ * x) hid
    have hmul' : (1 / 2 : ℝ) * cEst * (α * δ) ^ 2 = δ - α * δ := by linarith
    change δ = α * δ + (cEst / 2) * (α * δ) ^ 2
    linarith
  change scalarCubicModel cEst δ r - scalarCubicModel cEst δ rStar =
    (r - rStar) ^ 2 * (1 / 2 + (cEst / 6) * (r + 2 * rStar))
  rw [scalarCubicModel_def, scalarCubicModel_def, hδ_eq]
  ring

/-- Value of `scalarCubicModel cEst δ` at `r* = weakAICNAlpha cEst δ * δ`. -/
theorem scalarCubicModel_at_opt {cEst δ : ℝ} (hc : 0 ≤ cEst) (hδ : 0 ≤ δ) :
    scalarCubicModel cEst δ (weakAICNAlpha cEst δ * δ) =
      -(weakAICNAlpha cEst δ * (4 - weakAICNAlpha cEst δ) / 6) * δ ^ 2 := by
  let α : ℝ := weakAICNAlpha cEst δ
  have hid := weakAICNAlpha_quadratic_identity hc hδ
  change scalarCubicModel cEst δ (α * δ) = -(α * (4 - α) / 6) * δ ^ 2
  rw [scalarCubicModel_def]
  have hcube : (cEst / 6) * (α * δ) ^ 3 = (1 / 3 : ℝ) * α * δ ^ 2 * (1 - α) := by
    calc
      (cEst / 6) * (α * δ) ^ 3 = (1 / 3 : ℝ) * α * δ ^ 2 * ((1 / 2 : ℝ) * cEst * δ * α ^ 2) := by
        ring
      _ = (1 / 3 : ℝ) * α * δ ^ 2 * (1 - α) := by rw [hid]
  linarith [show -(δ * (α * δ)) + (1 / 2 : ℝ) * (α * δ) ^ 2 +
      (1 / 3 : ℝ) * α * δ ^ 2 * (1 - α) = -(α * (4 - α) / 6) * δ ^ 2 by ring,
    show -δ * (α * δ) + (1 / 2 : ℝ) * (α * δ) ^ 2 + (cEst / 6) * (α * δ) ^ 3 =
      -(δ * (α * δ)) + (1 / 2 : ℝ) * (α * δ) ^ 2 + (1 / 3 : ℝ) * α * δ ^ 2 * (1 - α) by
      linarith [hcube]]

/-- For `cEst ≥ 0` and `δ ≥ 0`, `r* = weakAICNAlpha cEst δ * δ` minimizes `scalarCubicModel cEst δ`
over `Set.Ici 0`. -/
theorem isMinOn_scalarCubicModel {cEst δ : ℝ} (hc : 0 ≤ cEst) (hδ : 0 ≤ δ) :
    IsMinOn (scalarCubicModel cEst δ) (Set.Ici 0) (weakAICNAlpha cEst δ * δ) := by
  intro r hr
  change scalarCubicModel cEst δ (weakAICNAlpha cEst δ * δ) ≤ scalarCubicModel cEst δ r
  have hsub := scalarCubicModel_sub_opt hc hδ r
  have hα : 0 ≤ weakAICNAlpha cEst δ := (weakAICNAlpha_pos hc hδ).le
  have hrStar : 0 ≤ weakAICNAlpha cEst δ * δ := mul_nonneg hα hδ
  have hr0 : 0 ≤ r := hr
  have hfac : 0 ≤ (r - weakAICNAlpha cEst δ * δ) ^ 2 *
      (1 / 2 + (cEst / 6) * (r + 2 * (weakAICNAlpha cEst δ * δ))) := by positivity
  linarith

/-- Uniqueness of the minimizer of `scalarCubicModel cEst δ` on `Set.Ici 0`. -/
theorem isMinOn_scalarCubicModel_iff {cEst δ : ℝ} (hc : 0 ≤ cEst) (hδ : 0 ≤ δ)
    {r : ℝ} (hr : 0 ≤ r) :
    IsMinOn (scalarCubicModel cEst δ) (Set.Ici 0) r ↔ r = weakAICNAlpha cEst δ * δ := by
  constructor
  · intro hmin
    have hα : 0 ≤ weakAICNAlpha cEst δ := (weakAICNAlpha_pos hc hδ).le
    have hrStar : 0 ≤ weakAICNAlpha cEst δ * δ := mul_nonneg hα hδ
    have hle : scalarCubicModel cEst δ r ≤ scalarCubicModel cEst δ (weakAICNAlpha cEst δ * δ) :=
      hmin hrStar
    have hsub := scalarCubicModel_sub_opt hc hδ r
    have hprod_nonpos :
        (r - weakAICNAlpha cEst δ * δ) ^ 2 *
          (1 / 2 + (cEst / 6) * (r + 2 * (weakAICNAlpha cEst δ * δ))) ≤ 0 := by linarith
    have hpos : 0 < 1 / 2 + (cEst / 6) * (r + 2 * (weakAICNAlpha cEst δ * δ)) := by positivity
    have hsq_nonpos : (r - weakAICNAlpha cEst δ * δ) ^ 2 ≤ 0 := by nlinarith
    have hsq_zero : (r - weakAICNAlpha cEst δ * δ) ^ 2 = 0 := le_antisymm hsq_nonpos (sq_nonneg _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero)
  · rintro rfl
    exact isMinOn_scalarCubicModel hc hδ

/-- Optimal 1D radial cubic value `φ(cEst, δ) = inf_{r ≥ 0} scalarCubicModel cEst δ r`. -/
def phi (cEst δ : ℝ) : ℝ := sInf (scalarCubicModel cEst δ '' Set.Ici 0)

/-- Unfolding lemma for `phi`. -/
theorem phi_def (cEst δ : ℝ) : phi cEst δ = sInf (scalarCubicModel cEst δ '' Set.Ici 0) := rfl

/-- Closed-form expression for `phi cEst δ` when `cEst ≥ 0` and `δ ≥ 0`. -/
theorem phi_eq_mul_sq {cEst δ : ℝ} (hc : 0 ≤ cEst) (hδ : 0 ≤ δ) :
    phi cEst δ = -(weakAICNAlpha cEst δ * (4 - weakAICNAlpha cEst δ) / 6) * δ ^ 2 := by
  have hα : 0 ≤ weakAICNAlpha cEst δ := (weakAICNAlpha_pos hc hδ).le
  have hrStar : weakAICNAlpha cEst δ * δ ∈ Set.Ici (0 : ℝ) := mul_nonneg hα hδ
  have hleast :
      IsLeast (scalarCubicModel cEst δ '' Set.Ici 0)
        (scalarCubicModel cEst δ (weakAICNAlpha cEst δ * δ)) := by
    refine ⟨⟨weakAICNAlpha cEst δ * δ, hrStar, rfl⟩, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    exact isMinOn_scalarCubicModel hc hδ hr
  rw [phi_def, hleast.csInf_eq, scalarCubicModel_at_opt hc hδ]

/-- Value `phi cEst 0 = 0` for `cEst ≥ 0`. -/
@[simp]
theorem phi_zero_right {cEst : ℝ} (hc : 0 ≤ cEst) : phi cEst 0 = 0 := by
  rw [phi_eq_mul_sq hc le_rfl]; ring

/-- Lower bound `phi cEst δ ≤ scalarCubicModel cEst δ r` for `r ≥ 0`. -/
theorem phi_le_scalarCubicModel {cEst δ r : ℝ} (hc : 0 ≤ cEst) (hδ : 0 ≤ δ) (hr : 0 ≤ r) :
    phi cEst δ ≤ scalarCubicModel cEst δ r := by
  have hα : 0 ≤ weakAICNAlpha cEst δ := (weakAICNAlpha_pos hc hδ).le
  have hmin := isMinOn_scalarCubicModel hc hδ hr
  change scalarCubicModel cEst δ (weakAICNAlpha cEst δ * δ) ≤ scalarCubicModel cEst δ r at hmin
  rwa [scalarCubicModel_at_opt hc hδ, ← phi_eq_mul_sq hc hδ] at hmin

/-- Strict antitonicity of `phi cEst` on `[0, ∞)` when `cEst ≥ 0`. -/
theorem strictAntiOn_phi {cEst : ℝ} (hc : 0 ≤ cEst) : StrictAntiOn (phi cEst) (Set.Ici 0) := by
  intro δ₁ hδ₁ δ₂ hδ₂ hlt
  change 0 ≤ δ₁ at hδ₁
  change 0 ≤ δ₂ at hδ₂
  rcases eq_or_lt_of_le hδ₁ with rfl | hδ₁_pos
  · rw [phi_zero_right hc, phi_eq_mul_sq hc hδ₂]
    have hα_pos : 0 < weakAICNAlpha cEst δ₂ := weakAICNAlpha_pos hc hδ₂
    have hα_le : weakAICNAlpha cEst δ₂ ≤ 1 := weakAICNAlpha_le_one hc hδ₂
    have hfac_pos : 0 < weakAICNAlpha cEst δ₂ * (4 - weakAICNAlpha cEst δ₂) / 6 := by nlinarith
    have hsq_pos : 0 < δ₂ ^ 2 := sq_pos_of_pos hlt
    nlinarith
  · have hα_pos : 0 < weakAICNAlpha cEst δ₁ := weakAICNAlpha_pos hc hδ₁
    let r₁ : ℝ := weakAICNAlpha cEst δ₁ * δ₁
    have hr₁_pos : 0 < r₁ := mul_pos hα_pos hδ₁_pos
    have h1 : phi cEst δ₂ ≤ scalarCubicModel cEst δ₂ r₁ :=
      phi_le_scalarCubicModel hc hδ₂ hr₁_pos.le
    have h2 : scalarCubicModel cEst δ₂ r₁ = phi cEst δ₁ - (δ₂ - δ₁) * r₁ := by
      have hphi1 : phi cEst δ₁ = scalarCubicModel cEst δ₁ r₁ := by
        rw [phi_eq_mul_sq hc hδ₁, scalarCubicModel_at_opt hc hδ₁]
      rw [hphi1, scalarCubicModel_def, scalarCubicModel_def]
      ring
    have hdiff_pos : 0 < (δ₂ - δ₁) * r₁ := mul_pos (sub_pos.mpr hlt) hr₁_pos
    linarith

/-- Antitonicity of `weakAICNAlpha cEst` on `[0, ∞)` when `cEst ≥ 0`. -/
theorem antitoneOn_weakAICNAlpha {cEst : ℝ} (hc : 0 ≤ cEst) :
    AntitoneOn (weakAICNAlpha cEst) (Set.Ici 0) :=
  fun _ hδ₁ _ _ hle ↦ weakAICNAlpha_antitone hc hδ₁ hle

/-- Right-hand limit `weakAICNAlpha cEst δ → 1` as `δ → 0⁺`. -/
theorem tendsto_weakAICNAlpha_nhdsWithin_zero (cEst : ℝ) :
    Tendsto (weakAICNAlpha cEst) (𝓝[≥] 0) (𝓝 1) := by
  have hcont : ContinuousAt (weakAICNAlpha cEst) 0 := by
    have hfun : weakAICNAlpha cEst = fun δ ↦ 2 / (1 + Real.sqrt (1 + 2 * cEst * δ)) := by
      ext δ; exact weakAICNAlpha_def cEst δ
    rw [hfun]
    have hden : (1 + Real.sqrt (1 + 2 * cEst * 0) : ℝ) ≠ 0 := by norm_num
    refine ContinuousAt.div continuousAt_const ?_ hden
    exact continuousAt_const.add (Continuous.continuousAt (by fun_prop))
  have hlim : Tendsto (weakAICNAlpha cEst) (𝓝 0) (𝓝 1) := by
    simpa [weakAICNAlpha_zero_right cEst] using hcont.tendsto
  exact hlim.mono_left nhdsWithin_le_nhds

section HilbertReduction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Relation between `cubicModel` along `t • f` (`t ≥ 0`) and `scalarCubicModel`. -/
theorem cubicModel_smul_eq_scalarCubicModel {H : E →L[ℝ] E} (hH : IsStrictlyPositive H)
    (g : E) (cEst : ℝ) {t : ℝ} (ht : 0 ≤ t) (f : E) :
    cubicModel H g cEst (t • f) =
      scalarCubicModel cEst (directionalImprovement H g f) (t * hessianNorm H f) := by
  rw [cubicModel_smul_of_nonneg H g cEst ht f, scalarCubicModel_def, ← hessianNorm_sq hH f]
  by_cases hf : f = 0
  · subst hf; simp
  · have hn : hessianNorm H f ≠ 0 := (hessianNorm_eq_zero_iff hH f).not.mpr hf
    have hfg : ⟪f, g⟫_ℝ = -(directionalImprovement H g f * hessianNorm H f) := by
      rw [real_inner_comm, directionalImprovement_def, div_mul_cancel₀ _ hn, neg_neg]
    rw [hfg]
    ring

/-- Evaluation of `cubicModel H g cEst f` as `scalarCubicModel cEst (δ(f)) ‖f‖_H`. -/
theorem cubicModel_eq_scalarCubicModel {H : E →L[ℝ] E} (hH : IsStrictlyPositive H)
    (g : E) (cEst : ℝ) (f : E) :
    cubicModel H g cEst f =
      scalarCubicModel cEst (directionalImprovement H g f) (hessianNorm H f) := by
  simpa using cubicModel_smul_eq_scalarCubicModel hH g cEst zero_le_one f

/-- Pointwise lower bound `phi cEst (δ(Fset)) ≤ cubicModel H g cEst f` for every `f ∈ Fset`. -/
theorem phi_le_cubicModel {H : E →L[ℝ] E} (hH : IsStrictlyPositive H)
    {Fset : Set E} (hF : IsScalable Fset) (g : E) {cEst : ℝ} (hc : 0 ≤ cEst)
    {f : E} (hf : f ∈ Fset) :
    phi cEst (maxDirectionalImprovement H Fset g) ≤ cubicModel H g cEst f := by
  have hδ : 0 ≤ maxDirectionalImprovement H Fset g := maxDirectionalImprovement_nonneg hH hF g
  by_cases hf0 : f = 0
  · subst hf0
    rw [cubicModel_zero]
    have hle := phi_le_scalarCubicModel hc hδ le_rfl (cEst := cEst)
    simpa only [scalarCubicModel_zero] using hle
  · rw [cubicModel_eq_scalarCubicModel hH g cEst f]
    have hdir_le : directionalImprovement H g f ≤ maxDirectionalImprovement H Fset g :=
      directionalImprovement_le_maxDirectionalImprovement hH hf hf0
    have hn : 0 ≤ hessianNorm H f := hessianNorm_nonneg H f
    exact (phi_le_scalarCubicModel hc hδ hn).trans
      (scalarCubicModel_le_of_le_delta cEst hdir_le hn)

/-- Exact identification `sInf (cubicModel H g cEst '' Fset) = phi cEst (δ(Fset))` for any
nonempty scalable family `Fset`. -/
theorem sInf_cubicModel_eq_phi {H : E →L[ℝ] E} (hH : IsStrictlyPositive H)
    {Fset : Set E} (hF : IsScalable Fset) (hne : Fset.Nonempty) (g : E)
    {cEst : ℝ} (hc : 0 ≤ cEst) :
    sInf (cubicModel H g cEst '' Fset) = phi cEst (maxDirectionalImprovement H Fset g) := by
  let δ : ℝ := maxDirectionalImprovement H Fset g
  let r : ℝ := weakAICNAlpha cEst δ * δ
  have hδ : 0 ≤ δ := maxDirectionalImprovement_nonneg hH hF g
  have hbdd : BddBelow (cubicModel H g cEst '' Fset) := by
    refine ⟨phi cEst δ, ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    exact phi_le_cubicModel hH hF g hc hf
  refine le_antisymm ?_ ?_
  · rcases eq_or_lt_of_le hδ with hδ0 | hδpos
    · have h0_mem : (0 : E) ∈ Fset := zero_mem_of_isScalable hF hne
      have hle := csInf_le hbdd ⟨0, h0_mem, cubicModel_zero H g cEst⟩
      have hphi0 : phi cEst δ = 0 := by rw [← hδ0, phi_zero_right hc]
      linarith
    · have hne0 : (Fset \ {0}).Nonempty := by
        by_contra hcon
        rw [Set.not_nonempty_iff_eq_empty] at hcon
        have : δ = 0 := by simp [δ, maxDirectionalImprovement_def, hcon]
        linarith
      have hrpos : 0 < r := mul_pos (weakAICNAlpha_pos hc hδ) hδpos
      have hsSup_le :
          maxDirectionalImprovement H Fset g ≤
            (phi cEst δ + δ * r - sInf (cubicModel H g cEst '' Fset)) / r := by
        rw [maxDirectionalImprovement_def]
        refine csSup_le (hne0.image _) ?_
        rintro _ ⟨u, ⟨hu, hu0⟩, rfl⟩
        rw [le_div_iff₀ hrpos]
        have hn : 0 < hessianNorm H u := hessianNorm_pos hH hu0
        let t : ℝ := r / hessianNorm H u
        have ht : 0 ≤ t := div_nonneg hrpos.le hn.le
        have htu_mem : t • u ∈ Fset := hF.smul_mem hu t
        have hle := csInf_le hbdd ⟨t • u, htu_mem, rfl⟩
        rw [cubicModel_smul_eq_scalarCubicModel hH g cEst ht u] at hle
        have htr : t * hessianNorm H u = r := div_mul_cancel₀ r hn.ne'
        rw [htr] at hle
        have hdiff :
            scalarCubicModel cEst (directionalImprovement H g u) r =
              scalarCubicModel cEst δ r + (δ - directionalImprovement H g u) * r := by
          rw [scalarCubicModel_def, scalarCubicModel_def]; ring
        have hphi_eq : scalarCubicModel cEst δ r = phi cEst δ := by
          rw [phi_eq_mul_sq hc hδ, scalarCubicModel_at_opt hc hδ]
        rw [hdiff, hphi_eq] at hle
        linarith
      change δ ≤ (phi cEst δ + δ * r - sInf (cubicModel H g cEst '' Fset)) / r at hsSup_le
      rw [le_div_iff₀ hrpos] at hsSup_le
      linarith
  · refine le_csInf (hne.image _) ?_
    rintro _ ⟨f, hf, rfl⟩
    exact phi_le_cubicModel hH hF g hc hf

/-- Forward direction of the weak-AICN reduction: if `f_wN ∈ Fset` minimizes `quadraticModel H g`,
then `weakAICNAlpha cEst (hessianNorm H f_wN) • f_wN` minimizes `cubicModel H g cEst` on
`Fset`. -/
theorem isMinOn_cubicModel_of_isMinOn_quadraticModel {H : E →L[ℝ] E}
    (hH : IsStrictlyPositive H) {Fset : Set E} (hF : IsScalable Fset) (g : E)
    {cEst : ℝ} (hc : 0 ≤ cEst) {f_wN : E} (hf_wN : f_wN ∈ Fset)
    (hmin : IsMinOn (quadraticModel H g) Fset f_wN) :
    IsMinOn (cubicModel H g cEst) Fset
      (weakAICNAlpha cEst (hessianNorm H f_wN) • f_wN) := by
  have hnorm :=
    hessianNorm_eq_maxDirectionalImprovement_of_isMinOn_quadraticModel hH hF g hf_wN hmin
  have hδ : 0 ≤ maxDirectionalImprovement H Fset g := maxDirectionalImprovement_nonneg hH hF g
  have hα : 0 ≤ weakAICNAlpha cEst (hessianNorm H f_wN) := by
    rw [hnorm]; exact (weakAICNAlpha_pos hc hδ).le
  have hfg : ⟪f_wN, g⟫_ℝ = -hessianNorm H f_wN ^ 2 := by
    have := neg_inner_eq_hessianNorm_sq_of_isMinOn_quadraticModel hH hF g hf_wN hmin
    linarith
  intro f hf
  change cubicModel H g cEst (weakAICNAlpha cEst (hessianNorm H f_wN) • f_wN) ≤
    cubicModel H g cEst f
  have hval :
      cubicModel H g cEst (weakAICNAlpha cEst (hessianNorm H f_wN) • f_wN) =
        phi cEst (maxDirectionalImprovement H Fset g) := by
    rw [cubicModel_smul_of_nonneg H g cEst hα f_wN, hfg, ← hessianNorm_sq hH f_wN, hnorm]
    have hcalc :
        weakAICNAlpha cEst (maxDirectionalImprovement H Fset g) *
            (-(maxDirectionalImprovement H Fset g ^ 2)) +
          (1 / 2 : ℝ) * weakAICNAlpha cEst (maxDirectionalImprovement H Fset g) ^ 2 *
            maxDirectionalImprovement H Fset g ^ 2 +
          (cEst / 6) * weakAICNAlpha cEst (maxDirectionalImprovement H Fset g) ^ 3 *
            maxDirectionalImprovement H Fset g ^ 3 =
          scalarCubicModel cEst (maxDirectionalImprovement H Fset g)
            (weakAICNAlpha cEst (maxDirectionalImprovement H Fset g) *
              maxDirectionalImprovement H Fset g) := by
      rw [scalarCubicModel_def]; ring
    rw [hcalc, scalarCubicModel_at_opt hc hδ, phi_eq_mul_sq hc hδ]
  rw [hval]
  exact phi_le_cubicModel hH hF g hc hf

omit [CompleteSpace E] in
/-- Membership of the damped weak-Newton step in `Fset`. -/
theorem weakAICNAlpha_smul_mem_of_mem {H : E →L[ℝ] E} {Fset : Set E} (hF : IsScalable Fset)
    (cEst : ℝ) {f_wN : E} (hf_wN : f_wN ∈ Fset) :
    weakAICNAlpha cEst (hessianNorm H f_wN) • f_wN ∈ Fset :=
  hF.smul_mem hf_wN _

/-- Converse direction of the weak-AICN reduction: if `f_wAICN ∈ Fset` minimizes
`cubicModel H g cEst` on `Fset`, then `(weakAICNAlpha cEst δ)⁻¹ • f_wAICN` minimizes
`quadraticModel H g` on `Fset`. -/
theorem isMinOn_quadraticModel_of_isMinOn_cubicModel {H : E →L[ℝ] E}
    (hH : IsStrictlyPositive H) {Fset : Set E} (hF : IsScalable Fset) (g : E)
    {cEst : ℝ} (hc : 0 ≤ cEst) {f_wAICN : E} (hf : f_wAICN ∈ Fset)
    (hmin : IsMinOn (cubicModel H g cEst) Fset f_wAICN) :
    IsMinOn (quadraticModel H g) Fset
      ((weakAICNAlpha cEst (maxDirectionalImprovement H Fset g))⁻¹ • f_wAICN) := by
  let δ : ℝ := maxDirectionalImprovement H Fset g
  let α : ℝ := weakAICNAlpha cEst δ
  have hδ : 0 ≤ δ := maxDirectionalImprovement_nonneg hH hF g
  have hα_pos : 0 < α := weakAICNAlpha_pos hc hδ
  have hne : Fset.Nonempty := ⟨f_wAICN, hf⟩
  have hsInfM := sInf_cubicModel_eq_phi hH hF hne g hc
  have hvalM : cubicModel H g cEst f_wAICN = phi cEst δ := by
    have hle : cubicModel H g cEst f_wAICN ≤ sInf (cubicModel H g cEst '' Fset) :=
      le_csInf (hne.image _) fun _ ⟨y, hy, hyeq⟩ ↦ hyeq ▸ hmin hy
    have hge : phi cEst δ ≤ cubicModel H g cEst f_wAICN := phi_le_cubicModel hH hF g hc hf
    linarith [hsInfM]
  have hQ_eq : quadraticModel H g (α⁻¹ • f_wAICN) = -(1 / 2 : ℝ) * δ ^ 2 := by
    by_cases hf0 : f_wAICN = 0
    · subst hf0
      rw [cubicModel_zero] at hvalM
      have hδ0 : δ = 0 := by
        by_contra hne0
        have hδpos : 0 < δ := lt_of_le_of_ne hδ (Ne.symm hne0)
        have hlt := strictAntiOn_phi hc (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hδ) hδpos
        rw [phi_zero_right hc] at hlt
        linarith
      simp [hδ0]
    · have hge1 :
          phi cEst δ ≤ scalarCubicModel cEst δ (hessianNorm H f_wAICN) :=
        phi_le_scalarCubicModel hc hδ (hessianNorm_nonneg H f_wAICN)
      have hge2 :
          scalarCubicModel cEst δ (hessianNorm H f_wAICN) ≤ cubicModel H g cEst f_wAICN := by
        rw [cubicModel_eq_scalarCubicModel hH g cEst f_wAICN]
        exact scalarCubicModel_le_of_le_delta cEst
          (directionalImprovement_le_maxDirectionalImprovement hH hf hf0)
          (hessianNorm_nonneg H f_wAICN)
      have hsc_eq : scalarCubicModel cEst δ (hessianNorm H f_wAICN) = phi cEst δ := by
        linarith
      have hmin_r : IsMinOn (scalarCubicModel cEst δ) (Set.Ici 0) (hessianNorm H f_wAICN) := by
        intro r hr
        change scalarCubicModel cEst δ (hessianNorm H f_wAICN) ≤ scalarCubicModel cEst δ r
        rw [hsc_eq]
        exact phi_le_scalarCubicModel hc hδ hr
      have hnorm_eq : hessianNorm H f_wAICN = α * δ :=
        (isMinOn_scalarCubicModel_iff hc hδ (hessianNorm_nonneg H f_wAICN)).mp hmin_r
      have hsc_eq2 :
          scalarCubicModel cEst (directionalImprovement H g f_wAICN) (hessianNorm H f_wAICN) =
            scalarCubicModel cEst δ (hessianNorm H f_wAICN) := by
        rw [← cubicModel_eq_scalarCubicModel hH g cEst f_wAICN, hvalM, hsc_eq]
      rw [scalarCubicModel_def, scalarCubicModel_def] at hsc_eq2
      have hn_pos : 0 < hessianNorm H f_wAICN := hessianNorm_pos hH hf0
      have hdir_eq : directionalImprovement H g f_wAICN = δ := by
        have hmul : directionalImprovement H g f_wAICN * hessianNorm H f_wAICN =
            δ * hessianNorm H f_wAICN := by linarith
        exact mul_right_cancel₀ hn_pos.ne' hmul
      have hfg : ⟪f_wAICN, g⟫_ℝ = -(α * δ ^ 2) := by
        have h1 : -⟪g, f_wAICN⟫_ℝ = directionalImprovement H g f_wAICN * hessianNorm H f_wAICN := by
          rw [directionalImprovement_def, div_mul_cancel₀ _ hn_pos.ne']
        rw [hdir_eq, hnorm_eq, real_inner_comm] at h1
        linarith
      rw [quadraticModel_smul, ← hessianNorm_sq hH f_wAICN, hfg, hnorm_eq]
      field_simp [hα_pos.ne']
      ring
  intro y hy
  change quadraticModel H g (α⁻¹ • f_wAICN) ≤ quadraticModel H g y
  rw [hQ_eq, ← sInf_quadraticModel_eq hH hF hne g]
  exact csInf_le (bddBelow_quadraticModel_image hH hF g) ⟨y, hy, rfl⟩

/-- Complete equivalence between minimizing `cubicModel H g cEst` on `Fset` and damped
minimizers of `quadraticModel H g` on `Fset`. -/
theorem isMinOn_cubicModel_iff_exists_isMinOn_quadraticModel {H : E →L[ℝ] E}
    (hH : IsStrictlyPositive H) {Fset : Set E} (hF : IsScalable Fset) (g : E)
    {cEst : ℝ} (hc : 0 ≤ cEst) (f_wAICN : E) :
    (f_wAICN ∈ Fset ∧ IsMinOn (cubicModel H g cEst) Fset f_wAICN) ↔
      ∃ f_wN ∈ Fset, IsMinOn (quadraticModel H g) Fset f_wN ∧
        f_wAICN = weakAICNAlpha cEst (maxDirectionalImprovement H Fset g) • f_wN := by
  constructor
  · rintro ⟨hf, hmin⟩
    let δ : ℝ := maxDirectionalImprovement H Fset g
    let α : ℝ := weakAICNAlpha cEst δ
    have hδ : 0 ≤ δ := maxDirectionalImprovement_nonneg hH hF g
    have hα_pos : 0 < α := weakAICNAlpha_pos hc hδ
    refine ⟨α⁻¹ • f_wAICN, hF.smul_mem hf α⁻¹,
      isMinOn_quadraticModel_of_isMinOn_cubicModel hH hF g hc hf hmin, ?_⟩
    exact (smul_inv_smul₀ hα_pos.ne' f_wAICN).symm
  · rintro ⟨f_wN, hf_wN, hmin, rfl⟩
    have hnorm :=
      hessianNorm_eq_maxDirectionalImprovement_of_isMinOn_quadraticModel hH hF g hf_wN hmin
    refine ⟨hF.smul_mem hf_wN _, ?_⟩
    rw [← hnorm]
    exact isMinOn_cubicModel_of_isMinOn_quadraticModel hH hF g hc hf_wN hmin

/-- Algorithm identity `√|⟪g, f_wN⟫| = maxDirectionalImprovement H Fset g` for any `Q`-minimizer
`f_wN ∈ Fset`. -/
theorem sqrt_abs_inner_eq_maxDirectionalImprovement_of_isMinOn_quadraticModel {H : E →L[ℝ] E}
    (hH : IsStrictlyPositive H) {Fset : Set E} (hF : IsScalable Fset) (g : E)
    {f_wN : E} (hf_wN : f_wN ∈ Fset) (hmin : IsMinOn (quadraticModel H g) Fset f_wN) :
    Real.sqrt |⟪g, f_wN⟫_ℝ| = maxDirectionalImprovement H Fset g := by
  rw [inner_grad_eq_neg_hessianNorm_sq_of_isMinOn_quadraticModel hH hF g hf_wN hmin, abs_neg,
    abs_of_nonneg (sq_nonneg _), Real.sqrt_sq (hessianNorm_nonneg H f_wN)]
  exact hessianNorm_eq_maxDirectionalImprovement_of_isMinOn_quadraticModel hH hF g hf_wN hmin

/-- Algorithm identity `√|⟪g, f_wN⟫| = hessianNorm H f_wN` for any `Q`-minimizer `f_wN ∈ Fset`. -/
theorem sqrt_abs_inner_eq_hessianNorm_of_isMinOn_quadraticModel {H : E →L[ℝ] E}
    (hH : IsStrictlyPositive H) {Fset : Set E} (hF : IsScalable Fset) (g : E)
    {f_wN : E} (hf_wN : f_wN ∈ Fset) (hmin : IsMinOn (quadraticModel H g) Fset f_wN) :
    Real.sqrt |⟪g, f_wN⟫_ℝ| = hessianNorm H f_wN := by
  rw [sqrt_abs_inner_eq_maxDirectionalImprovement_of_isMinOn_quadraticModel hH hF g hf_wN hmin]
  exact (hessianNorm_eq_maxDirectionalImprovement_of_isMinOn_quadraticModel
    hH hF g hf_wN hmin).symm

end HilbertReduction

end WeakAICNReduction

section WeakImprovementThetaFactor

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Explicit value of `cubicModel H g cEst` at the damped weak-Newton update `α • f_wN`. -/
theorem cubicModel_damped_weakNewton_eq {H : E →L[ℝ] E} (hH : IsStrictlyPositive H)
    {Fset : Set E} (hF : IsScalable Fset) (g : E) {cEst : ℝ} (hc : 0 ≤ cEst)
    {f_wN : E} (hf_wN : f_wN ∈ Fset) (hmin : IsMinOn (quadraticModel H g) Fset f_wN) :
    cubicModel H g cEst (weakAICNAlpha cEst (hessianNorm H f_wN) • f_wN) =
      (weakAICNAlpha cEst (hessianNorm H f_wN) *
        (weakAICNAlpha cEst (hessianNorm H f_wN) - 4) / 6) * hessianNorm H f_wN ^ 2 := by
  have hnorm :=
    hessianNorm_eq_maxDirectionalImprovement_of_isMinOn_quadraticModel hH hF g hf_wN hmin
  have hδ : 0 ≤ hessianNorm H f_wN := hessianNorm_nonneg H f_wN
  have hα : 0 ≤ weakAICNAlpha cEst (hessianNorm H f_wN) := (weakAICNAlpha_pos hc hδ).le
  have hfg : ⟪f_wN, g⟫_ℝ = -hessianNorm H f_wN ^ 2 := by
    have := neg_inner_eq_hessianNorm_sq_of_isMinOn_quadraticModel hH hF g hf_wN hmin
    linarith
  rw [cubicModel_smul_of_nonneg H g cEst hα f_wN, hfg, ← hessianNorm_sq hH f_wN]
  have hid := weakAICNAlpha_quadratic_identity hc hδ
  have hcube :
      (cEst / 6) * weakAICNAlpha cEst (hessianNorm H f_wN) ^ 3 * hessianNorm H f_wN ^ 3 =
        (1 / 3 : ℝ) * weakAICNAlpha cEst (hessianNorm H f_wN) * hessianNorm H f_wN ^ 2 *
          (1 - weakAICNAlpha cEst (hessianNorm H f_wN)) := by
    calc
      (cEst / 6) * weakAICNAlpha cEst (hessianNorm H f_wN) ^ 3 * hessianNorm H f_wN ^ 3 =
          (1 / 3 : ℝ) * weakAICNAlpha cEst (hessianNorm H f_wN) * hessianNorm H f_wN ^ 2 *
            ((1 / 2 : ℝ) * cEst * hessianNorm H f_wN *
              weakAICNAlpha cEst (hessianNorm H f_wN) ^ 2) := by ring
      _ = (1 / 3 : ℝ) * weakAICNAlpha cEst (hessianNorm H f_wN) * hessianNorm H f_wN ^ 2 *
            (1 - weakAICNAlpha cEst (hessianNorm H f_wN)) := by rw [hid]
  linarith [show weakAICNAlpha cEst (hessianNorm H f_wN) * (-hessianNorm H f_wN ^ 2) +
      (1 / 2 : ℝ) * weakAICNAlpha cEst (hessianNorm H f_wN) ^ 2 * hessianNorm H f_wN ^ 2 +
      (1 / 3 : ℝ) * weakAICNAlpha cEst (hessianNorm H f_wN) * hessianNorm H f_wN ^ 2 *
        (1 - weakAICNAlpha cEst (hessianNorm H f_wN)) =
      (weakAICNAlpha cEst (hessianNorm H f_wN) *
        (weakAICNAlpha cEst (hessianNorm H f_wN) - 4) / 6) * hessianNorm H f_wN ^ 2 by ring]

/-- Infimum of `cubicModel H g cEst` over any nonempty scalable family `Fset` in damped
weak-Newton form. -/
theorem sInf_cubicModel_eq_damped_weakNewton {H : E →L[ℝ] E} (hH : IsStrictlyPositive H)
    {Fset : Set E} (hF : IsScalable Fset) (hne : Fset.Nonempty) (g : E)
    {cEst : ℝ} (hc : 0 ≤ cEst) :
    sInf (cubicModel H g cEst '' Fset) =
      (weakAICNAlpha cEst (maxDirectionalImprovement H Fset g) *
        (weakAICNAlpha cEst (maxDirectionalImprovement H Fset g) - 4) / 6) *
        maxDirectionalImprovement H Fset g ^ 2 := by
  have hδ : 0 ≤ maxDirectionalImprovement H Fset g := maxDirectionalImprovement_nonneg hH hF g
  rw [sInf_cubicModel_eq_phi hH hF hne g hc, phi_eq_mul_sq hc hδ]
  ring

/-- Global infimum of `cubicModel H g cEst` over the whole Hilbert space `Set.univ`. -/
theorem sInf_cubicModel_univ_eq {H : E →L[ℝ] E} (hH : IsStrictlyPositive H) (g : E)
    {cEst : ℝ} (hc : 0 ≤ cEst) :
    sInf (cubicModel H g cEst '' Set.univ) =
      (weakAICNAlpha cEst (hessianDualNorm H g) *
        (weakAICNAlpha cEst (hessianDualNorm H g) - 4) / 6) * hessianDualNorm H g ^ 2 := by
  have h := sInf_cubicModel_eq_damped_weakNewton hH isScalable_univ Set.univ_nonempty g hc
  rwa [maxDirectionalImprovement_univ hH g] at h

/-- Antitonicity of the cubic decrease prefactor `s ↦ α(s) * (4 - α(s)) / 6` on `[0, ∞)` when
`cEst ≥ 0`. -/
theorem antitoneOn_cubicPrefactor {cEst : ℝ} (hc : 0 ≤ cEst) :
    AntitoneOn (fun s ↦ weakAICNAlpha cEst s * (4 - weakAICNAlpha cEst s) / 6) (Set.Ici 0) := by
  intro s₁ hs₁ s₂ hs₂ hle
  change 0 ≤ s₁ at hs₁
  change 0 ≤ s₂ at hs₂
  change weakAICNAlpha cEst s₂ * (4 - weakAICNAlpha cEst s₂) / 6 ≤
    weakAICNAlpha cEst s₁ * (4 - weakAICNAlpha cEst s₁) / 6
  have hα_anti := weakAICNAlpha_antitone hc hs₁ hle
  have hα₁_le : weakAICNAlpha cEst s₁ ≤ 1 := weakAICNAlpha_le_one hc hs₁
  have hα₂_le : weakAICNAlpha cEst s₂ ≤ 1 := weakAICNAlpha_le_one hc hs₂
  have hdiff :
      weakAICNAlpha cEst s₁ * (4 - weakAICNAlpha cEst s₁) / 6 -
        weakAICNAlpha cEst s₂ * (4 - weakAICNAlpha cEst s₂) / 6 =
        (weakAICNAlpha cEst s₁ - weakAICNAlpha cEst s₂) *
          (4 - (weakAICNAlpha cEst s₁ + weakAICNAlpha cEst s₂)) / 6 := by ring
  have hprod :
      0 ≤ (weakAICNAlpha cEst s₁ - weakAICNAlpha cEst s₂) *
        (4 - (weakAICNAlpha cEst s₁ + weakAICNAlpha cEst s₂)) / 6 := by
    have h1 : 0 ≤ weakAICNAlpha cEst s₁ - weakAICNAlpha cEst s₂ := sub_nonneg.mpr hα_anti
    have h2 : 0 ≤ 4 - (weakAICNAlpha cEst s₁ + weakAICNAlpha cEst s₂) := by linarith
    positivity
  linarith

/-- Pointwise `Θ_k^2` weak-improvement inequality comparing the damped weak-Newton step and the
damped exact Newton step. -/
theorem cubicModel_damped_weakNewton_le_theta_sq {H : E →L[ℝ] E} (hH : IsStrictlyPositive H)
    {Fset : Set E} (hF : IsScalable Fset) (g : E) {cEst : ℝ} (hc : 0 ≤ cEst)
    {f_wN : E} (hf_wN : f_wN ∈ Fset) (hmin : IsMinOn (quadraticModel H g) Fset f_wN) :
    cubicModel H g cEst (weakAICNAlpha cEst (hessianNorm H f_wN) • f_wN) ≤
      cosineAngle H (exactNewtonStep H g) f_wN ^ 2 *
        cubicModel H g cEst
          (weakAICNAlpha cEst (hessianDualNorm H g) • exactNewtonStep H g) := by
  let t : ℝ := hessianNorm H f_wN
  let s : ℝ := hessianDualNorm H g
  let pref : ℝ → ℝ := fun r ↦ weakAICNAlpha cEst r * (4 - weakAICNAlpha cEst r) / 6
  have ht0 : 0 ≤ t := hessianNorm_nonneg H f_wN
  have hs0 : 0 ≤ s := hessianDualNorm_nonneg H g
  have hts : t ≤ s := by
    dsimp only [t, s]
    rw [hessianNorm_eq_maxDirectionalImprovement_of_isMinOn_quadraticModel hH hF g hf_wN hmin]
    exact maxDirectionalImprovement_le_hessianDualNorm hH Fset g
  have hLHS : cubicModel H g cEst (weakAICNAlpha cEst t • f_wN) = -pref t * t ^ 2 := by
    rw [cubicModel_damped_weakNewton_eq hH hF g hc hf_wN hmin]
    dsimp only [pref, t]
    ring
  have hN_eq :
      cubicModel H g cEst (weakAICNAlpha cEst s • exactNewtonStep H g) = -pref s * s ^ 2 := by
    have hminN := isMinOn_quadraticModel_exactNewtonStep hH g
    have hnormN : hessianNorm H (exactNewtonStep H g) = s := hessianNorm_exactNewtonStep hH g
    have h :=
      cubicModel_damped_weakNewton_eq hH isScalable_univ g hc (Set.mem_univ _) hminN
    rw [hnormN] at h
    rw [h]
    dsimp only [pref, s]
    ring
  have hθ : cosineAngle H (exactNewtonStep H g) f_wN = t / s := by
    rw [cosineAngle_eq_hessianNorm_div_of_isMinOn_quadraticModel hH hF g hf_wN hmin,
      hessianNorm_exactNewtonStep hH g]
  rw [hLHS, hN_eq, hθ]
  rcases eq_or_lt_of_le hs0 with hs_zero | hs_pos
  · have ht_zero : t = 0 := le_antisymm (hts.trans hs_zero.symm.le) ht0
    simp [← hs_zero, ht_zero]
  · have hpref : pref s ≤ pref t :=
      antitoneOn_cubicPrefactor hc (Set.mem_Ici.mpr ht0) (Set.mem_Ici.mpr hs0) hts
    have hmul : pref s * t ^ 2 ≤ pref t * t ^ 2 := mul_le_mul_of_nonneg_right hpref (sq_nonneg t)
    have hRHS : (t / s) ^ 2 * (-pref s * s ^ 2) = -pref s * t ^ 2 := by
      field_simp [hs_pos.ne']
    rw [hRHS]
    linarith

/-- Infimum `Θ_k^2` weak-improvement inequality `sInf (M_k '' Fset) ≤ Θ_k^2 * sInf (M_k '' univ)`
for any nonempty scalable family `Fset`. -/
theorem sInf_cubicModel_le_weakCosineAngle_sq_mul {H : E →L[ℝ] E} (hH : IsStrictlyPositive H)
    {Fset : Set E} (hF : IsScalable Fset) (hne : Fset.Nonempty) (g : E)
    {cEst : ℝ} (hc : 0 ≤ cEst) :
    sInf (cubicModel H g cEst '' Fset) ≤
      weakCosineAngle H Fset g ^ 2 * sInf (cubicModel H g cEst '' Set.univ) := by
  let t : ℝ := maxDirectionalImprovement H Fset g
  let s : ℝ := hessianDualNorm H g
  let pref : ℝ → ℝ := fun r ↦ weakAICNAlpha cEst r * (4 - weakAICNAlpha cEst r) / 6
  have ht0 : 0 ≤ t := maxDirectionalImprovement_nonneg hH hF g
  have hs0 : 0 ≤ s := hessianDualNorm_nonneg H g
  have hts : t ≤ s := maxDirectionalImprovement_le_hessianDualNorm hH Fset g
  have hLHS : sInf (cubicModel H g cEst '' Fset) = -pref t * t ^ 2 := by
    rw [sInf_cubicModel_eq_damped_weakNewton hH hF hne g hc]
    dsimp only [pref, t]
    ring
  have hRHS_val : sInf (cubicModel H g cEst '' Set.univ) = -pref s * s ^ 2 := by
    rw [sInf_cubicModel_univ_eq hH g hc]
    dsimp only [pref, s]
    ring
  have hθ : weakCosineAngle H Fset g * s = t := weakCosineAngle_mul_hessianDualNorm hH Fset g
  have hRHS :
      weakCosineAngle H Fset g ^ 2 * sInf (cubicModel H g cEst '' Set.univ) = -pref s * t ^ 2 := by
    rw [hRHS_val]
    calc
      weakCosineAngle H Fset g ^ 2 * (-pref s * s ^ 2) =
          -pref s * (weakCosineAngle H Fset g * s) ^ 2 := by ring
      _ = -pref s * t ^ 2 := by rw [hθ]
  rw [hLHS, hRHS]
  have hpref : pref s ≤ pref t :=
    antitoneOn_cubicPrefactor hc (Set.mem_Ici.mpr ht0) (Set.mem_Ici.mpr hs0) hts
  have hmul : pref s * t ^ 2 ≤ pref t * t ^ 2 := mul_le_mul_of_nonneg_right hpref (sq_nonneg t)
  linarith

end WeakImprovementThetaFactor

end Papers.arxiv_2610_33516
