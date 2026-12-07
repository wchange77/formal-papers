module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Esten Nicolai Wøien, Markus Grasmair, "A
   PDE-based Method for Shape Registration", arXiv:2103.16537, https://arxiv.org/abs/2103.16537.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_16537.Defs
public import Papers.arxiv_2103_16537.ValueFunctionPaths
public import Papers.arxiv_2103_16537.ValueFunctionProperties
public import Papers.arxiv_2103_16537.ViscosityHJB
public import Papers.arxiv_2103_16537.SchemeFrameworkCore
public import Papers.arxiv_2103_16537.SchemeFrameworkDu
public import Papers.arxiv_2103_16537.SchemeFrameworkQuad
public import Papers.arxiv_2103_16537.ProposedSchemesPart1
public import Papers.arxiv_2103_16537.SchemeConvergenceQuad

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Perturbed-Forcing Convergence for Causal $Du$ Schemes

Causal forcing comparison theorems for $Du$ and $D(u^2)$ schemes and Barles–Souganidis uniform
grid convergence for causal $Du$-based monotone schemes (covering `linCellInterp` on any $\ell^r$
sphere, hence $U_1$ and $U_\infty$) driven by bounded, locally uniformly convergent perturbed
forcing sequences `fSeq` (`arXiv:2103.16537`, Section 4.1).

## Main declarations

* `Papers.arxiv_2103_16537.duScheme_le_of_le_forcing_of_causal`,
  `duSqScheme_le_of_le_forcing_of_causal`, `duSqScheme_quadInterp_le_of_le_forcing`: causal
  forcing comparison principles for $Du$ and $D(u^2)$ schemes.
* `Papers.arxiv_2103_16537.duScheme_upperHalfRelaxed_subsolution_of_perturbedForcing`,
  `duScheme_lowerHalfRelaxed_supersolution_of_perturbedForcing`,
  `duScheme_convergesOnGrid_of_perturbedForcing`: Barles–Souganidis consistency and convergence of
  causal $Du$ schemes with locally uniformly convergent perturbed forcing.
* `Papers.arxiv_2103_16537.duScheme_linCell_lp_convergesOnGrid_of_perturbedForcing`,
  `duScheme_linCell_lp1_convergesOnGrid_of_perturbedForcing`,
  `duScheme_linCell_lpTop_convergesOnGrid_of_perturbedForcing`: perturbed-forcing convergence for
  linear-cell $Du$ schemes on $\ell^r$ spheres, including $U_1$ and $U_\infty$.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_16537

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal Gradient NNReal

/-! ### Section 1: Perturbed-Forcing Half-Relaxed and Grid-Step Limit Utilities -/

/-- Monotonicity of the upper half-relaxed limit `upperHalfRelaxed` with respect to eventual
pointwise ordering on the grids `grid01 N`. -/
theorem upperHalfRelaxed_mono {uSeq vSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ} {M : ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ box01)
    (hbd_u : ∀ᶠ N in atTop, ∀ y ∈ grid01 N, |uSeq N y| ≤ M)
    (hbd_v : ∀ᶠ N in atTop, ∀ y ∈ grid01 N, |vSeq N y| ≤ M)
    (hle : ∀ᶠ N in atTop, ∀ y ∈ grid01 N, uSeq N y ≤ vSeq N y) :
    upperHalfRelaxed uSeq x ≤ upperHalfRelaxed vSeq x := by
  have hbd_nu : ∀ᶠ N in atTop, ∀ y ∈ grid01 N, |-uSeq N y| ≤ M :=
    hbd_u.mono fun N hN y hy ↦ by simpa [abs_neg] using hN y hy
  have hbd_nv : ∀ᶠ N in atTop, ∀ y ∈ grid01 N, |-vSeq N y| ≤ M :=
    hbd_v.mono fun N hN y hy ↦ by simpa [abs_neg] using hN y hy
  have hlo := lowerHalfRelaxed_mono hx hbd_nv hbd_nu
    (hle.mono fun N hN y hy ↦ neg_le_neg (hN y hy))
  rw [lowerHalfRelaxed_apply, lowerHalfRelaxed_apply] at hlo
  have h1 : (fun N y ↦ -(-vSeq N y)) = vSeq := by ext N y; ring
  have h2 : (fun N y ↦ -(-uSeq N y)) = uSeq := by ext N y; ring
  rw [h1, h2] at hlo
  linarith

/-- If `uSeq` converges uniformly on grids to a continuous function `u` on `[0, 1]^2`, then
`u x ≤ lowerHalfRelaxed uSeq x` on `[0, 1]^2`. -/
theorem lowerHalfRelaxed_le_of_convergesOnGrid
    {uSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ} {u : EuclideanSpace ℝ (Fin 2) → ℝ} {M : ℝ}
    (hbd : ∀ᶠ N in atTop, ∀ y ∈ grid01 N, |uSeq N y| ≤ M)
    (hu_cont : ContinuousOn u box01) (hconv : ConvergesOnGrid uSeq u)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ box01) :
    u x ≤ lowerHalfRelaxed uSeq x := by
  rw [lowerHalfRelaxed_apply, le_neg]
  rw [convergesOnGrid_iff] at hconv
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp (hu_cont x hx) (ε / 2) (half_pos hε)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hconv (ε / 2) (half_pos hε))
  have hbd_neg : ∀ᶠ N in atTop, ∀ y ∈ grid01 N, |-uSeq N y| ≤ M :=
    hbd.mono fun N hN y hy ↦ by simpa [abs_neg] using hN y hy
  refine upperHalfRelaxed_le_of_eventually_le hx hbd_neg ⟨δ, hδ, N₀, fun N hN y hy hdy ↦ ?_⟩
  have hcu := hN₀ N hN y hy
  have hdu := hball (grid01_subset_box01 N hy) hdy
  rw [abs_lt] at hcu
  rw [Real.dist_eq, abs_lt] at hdu
  linarith

/-- Along any interior grid sequence `ySeq (idx j) → x₀ ∈ (0, 1]^2` with `NSeq (idx j) → ∞`,
locally uniformly convergent forcing sequences `fSeq` satisfy `fSeq (NSeq (idx j)) (ySeq (idx j)) →
f x₀`. -/
theorem tendsto_perturbedForcing_subseq {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContinuousOn f box01) {fSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ∈ hjbDomain)
    (hfSeq_loc : ∀ x ∈ hjbDomain, ∃ δ > 0, ∀ ε > 0, ∀ᶠ N in atTop,
      ∀ y ∈ gridInterior N, dist y x < δ → |fSeq N y - f y| < ε)
    {NSeq : ℕ → ℕ} {ySeq : ℕ → EuclideanSpace ℝ (Fin 2)} {idx : ℕ → ℕ}
    (hidx_tend : Tendsto (NSeq ∘ idx) atTop atTop)
    (hy_int : ∀ j, ySeq (idx j) ∈ gridInterior (NSeq (idx j)))
    (hy_tend : Tendsto (fun j ↦ ySeq (idx j)) atTop (𝓝 x₀)) :
    Tendsto (fun j ↦ fSeq (NSeq (idx j)) (ySeq (idx j))) atTop (𝓝 (f x₀)) := by
  obtain ⟨δ, hδ, hloc⟩ := hfSeq_loc x₀ hx₀
  have hf_tend : Tendsto (fun j ↦ f (ySeq (idx j))) atTop (𝓝 (f x₀)) :=
    (hf x₀ (hjbDomain_subset_box01 hx₀)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hy_tend
        (Filter.Eventually.of_forall fun j ↦
          grid01_subset_box01 _ (gridInterior_subset_grid01 _ (hy_int j))))
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hev := (hf_tend.eventually (Metric.ball_mem_nhds (f x₀) (half_pos hε))).and
    ((hy_tend.eventually (Metric.ball_mem_nhds x₀ hδ)).and
      (hidx_tend.eventually (hloc (ε / 2) (half_pos hε))))
  refine eventually_atTop.mp (hev.mono fun j ⟨hfj, hdyj, hlocj⟩ ↦ ?_)
  have h2 := hlocj (ySeq (idx j)) (hy_int j) hdyj
  rw [Real.dist_eq] at hfj ⊢
  calc |fSeq (NSeq (idx j)) (ySeq (idx j)) - f x₀|
      ≤ |fSeq (NSeq (idx j)) (ySeq (idx j)) - f (ySeq (idx j))| +
          |f (ySeq (idx j)) - f x₀| := abs_sub_le _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add h2 hfj
    _ = ε := add_halves ε

/-- Step-size and modulus-of-continuity limit package along any strictly increasing index sequence
`NSeq` with `1 ≤ NSeq k`. -/
theorem gridStep_modulus_tendsto (C : ℝ) {ω : ℝ → ℝ} (hω_m : IsModulusOfContinuity ω)
    {NSeq : ℕ → ℕ} (hN_mono : StrictMono NSeq) (hN1 : ∀ k, 1 ≤ NSeq k) :
    (∀ k, 0 < gridStep (NSeq k)) ∧
    Tendsto (fun k ↦ gridStep (NSeq k)) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ C * gridStep (NSeq k)) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ ω (gridStep (NSeq k))) atTop (𝓝 0) := by
  have hh_pos : ∀ k, 0 < gridStep (NSeq k) := fun k ↦ gridStep_pos (hN1 k)
  have hh_tend : Tendsto (fun k ↦ gridStep (NSeq k)) atTop (𝓝 0) :=
    tendsto_gridStep_atTop.comp hN_mono.tendsto_atTop
  refine ⟨hh_pos, hh_tend, by simpa using hh_tend.const_mul C, ?_⟩
  exact (isModulusOfContinuity_iff.mp hω_m).2.2.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hh_tend
      (Filter.Eventually.of_forall hh_pos))

/-- Extending `fSeq N` by `0` outside `gridInterior N` preserves `IsDuSchemeSolution` and
`IsDuSqSchemeSolution` while enforcing global `[0, M_f]` bounds on `[0, 1]^2`. -/
theorem exists_clampedForcing_props (fSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ) (M_f : ℝ)
    (hM_f : 0 ≤ M_f) {N : ℕ}
    (hfN : ∀ y ∈ gridInterior N, 0 ≤ fSeq N y ∧ fSeq N y ≤ M_f) :
    ∃ f_c : EuclideanSpace ℝ (Fin 2) → ℝ,
      (∀ x ∈ box01, 0 ≤ f_c x ∧ f_c x ≤ M_f) ∧
      (∀ A g u, IsDuSchemeSolution A (fSeq N) g N u ↔ IsDuSchemeSolution A f_c g N u) ∧
      (∀ A g u, IsDuSqSchemeSolution A (fSeq N) g N u ↔ IsDuSqSchemeSolution A f_c g N u) := by
  let f_c : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    @ite ℝ (x ∈ gridInterior N) (Classical.propDecidable _) (fSeq N x) 0
  have hfc_eq : ∀ x ∈ gridInterior N, f_c x = fSeq N x := fun x hx ↦ by
    dsimp only [f_c]; split_ifs; rfl
  refine ⟨f_c, fun x _ ↦ ?_, fun A g u ↦ ?_, fun A g u ↦ ?_⟩
  · dsimp only [f_c]; split_ifs with hx
    · exact hfN x hx
    · exact ⟨le_rfl, hM_f⟩
  · simp only [isDuSchemeSolution_iff, duSchemeRhs_def]
    exact and_congr_right fun _ ↦ forall₂_congr fun x hx ↦ by simp only [hfc_eq x hx]
  · simp only [isDuSqSchemeSolution_iff, duSqSchemeRhs_def]
    exact and_congr_right fun _ ↦ forall₂_congr fun x hx ↦ by simp only [hfc_eq x hx]

/-! ### Section 2: Causal Forcing Comparison for $Du$ and $D(u^2)$ Schemes -/

/-- Causal forcing comparison for $Du$-based schemes: if $f_1 \le f_2$ on `gridInterior N` and
$g$ is causal, then the corresponding $Du$-scheme solutions satisfy $u_1 \le u_2$ on
`grid01 N`. -/
theorem duScheme_le_of_le_forcing_of_causal {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : IsCompactDirectionSet A) {g : InterpFamily} (hg : IsCausalInterpFamily A g)
    {f₁ f₂ : EuclideanSpace ℝ (Fin 2) → ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hf_le : ∀ x ∈ gridInterior N, f₁ x ≤ f₂ x)
    {u₁ u₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu₁ : IsDuSchemeSolution A f₁ g N u₁) (hu₂ : IsDuSchemeSolution A f₂ g N u₂) :
    ∀ y ∈ grid01 N, u₁ y ≤ u₂ y := by
  classical
  rcases isCausalInterpFamily_iff.mp hg with ⟨hg_mono, hg_cloc, hg_const, _⟩
  rw [isDuSchemeSolution_iff] at hu₁ hu₂
  have hind : ∀ s : ℕ, ∀ i j : ℕ, i ≤ N → j ≤ N → i + j ≤ s →
      u₁ (vec2 ((i : ℝ) * gridStep N) ((j : ℝ) * gridStep N)) ≤
        u₂ (vec2 ((i : ℝ) * gridStep N) ((j : ℝ) * gridStep N)) := by
    intro s
    induction s with
    | zero =>
        intro i j hi hj hij
        have hi0 : i = 0 := by omega
        have hj0 : j = 0 := by omega
        subst hi0 hj0
        have hg0 : vec2 ((0 : ℕ) * gridStep N) ((0 : ℕ) * gridStep N) ∈ grid01 N :=
          mem_grid01_iff.mpr ⟨0, 0, hi, hj, rfl⟩
        have hbd0 : vec2 ((0 : ℕ) * gridStep N) ((0 : ℕ) * gridStep N) ∈ gridBoundary N :=
          mem_gridBoundary_iff.mpr ⟨hg0, mem_inflowBoundary_iff.mpr
            ⟨grid01_subset_box01 N hg0, Or.inl (by simp)⟩⟩
        rw [hu₁.1 _ hbd0, hu₂.1 _ hbd0]
    | succ s ih =>
        intro i j hi hj hij
        set x := vec2 ((i : ℝ) * gridStep N) ((j : ℝ) * gridStep N)
        have hx_u : x ∈ gridBoundary N ∪ gridInterior N := by
          rw [← grid01_eq_union N]; exact mem_grid01_iff.mpr ⟨i, j, hi, hj, rfl⟩
        rcases hx_u with hbd_x | hint_x
        · rw [hu₁.1 x hbd_x, hu₂.1 x hbd_x]
        · rw [hu₁.2 x hint_x, hu₂.2 x hint_x, duSchemeRhs_def, duSchemeRhs_def]
          refine csSup_le (hA.nonempty.image _) ?_
          rintro _ ⟨α, hα, rfl⟩
          dsimp only
          let w₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦
            if CoordLe y x ∧ y ≠ x then u₁ y else 0
          let w₂ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦
            if CoordLe y x ∧ y ≠ x then u₂ y else 0
          obtain ⟨C, _, hloc⟩ := isCausalLocalisedInterp_iff.mp hg_cloc
          have hg1 : g N x α u₁ = g N x α w₁ :=
            hloc N hN x hint_x α hα u₁ w₁ fun y _ hle hne _ ↦ by
              dsimp only [w₁]; split_ifs with hc
              · rfl
              · exact absurd ⟨hle, hne⟩ hc
          have hg2 : g N x α u₂ = g N x α w₂ :=
            hloc N hN x hint_x α hα u₂ w₂ fun y _ hle hne _ ↦ by
              dsimp only [w₂]; split_ifs with hc
              · rfl
              · exact absurd ⟨hle, hne⟩ hc
          have hg_le : g N x α u₁ ≤ g N x α u₂ := by
            rw [hg1, hg2]
            refine isMonotoneInterp_iff.mp hg_mono N hN x hint_x α hα w₁ w₂ fun y hy ↦ ?_
            dsimp only [w₁, w₂]; split_ifs with hc
            · rw [mem_grid01_iff] at hy
              rcases hy with ⟨i', j', hi', hj', rfl⟩
              exact ih i' j' hi' hj'
                (by have := grid_index_sum_lt_of_coordLe_ne hN hc.1 hc.2; omega)
            · exact le_rfl
          have hf_t : gridStep N * f₁ x * Real.sqrt (α 0 * α 1) ≤
              gridStep N * f₂ x * Real.sqrt (α 0 * α 1) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hf_le x hint_x) (gridStep_nonneg N))
              (Real.sqrt_nonneg _)
          exact (add_le_add hg_le hf_t).trans (le_csSup
            (duSchemeRhs_bddAbove hA hg_mono hg_const f₂ hN hint_x u₂) ⟨α, hα, rfl⟩)
  intro y hy
  rw [mem_grid01_iff] at hy
  rcases hy with ⟨i, j, hi, hj, rfl⟩
  exact hind (2 * N) i j hi hj (by omega)

private lemma causal_duSq_le_engine {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : IsCompactDirectionSet A) {g : InterpFamily}
    (hg_cloc : IsCausalLocalisedInterp A g)
    (hg_nn : ∀ N ≥ 1, ∀ x ∈ gridInterior N, ∀ α ∈ A, ∀ u : EuclideanSpace ℝ (Fin 2) → ℝ,
      (∀ y ∈ grid01 N, 0 ≤ u y) → 0 ≤ g N x α u)
    (hg_mono_nn : ∀ N ≥ 1, ∀ x ∈ gridInterior N, ∀ α ∈ A, ∀ u v : EuclideanSpace ℝ (Fin 2) → ℝ,
      (∀ y ∈ grid01 N, 0 ≤ u y) → (∀ y ∈ grid01 N, u y ≤ v y) → g N x α u ≤ g N x α v)
    (hg_bdd : ∀ N ≥ 1, ∀ x ∈ gridInterior N, ∀ u : EuclideanSpace ℝ (Fin 2) → ℝ,
      ∃ M ≥ 0, ∀ α ∈ A, |g N x α u| ≤ M)
    {f₁ f₂ : EuclideanSpace ℝ (Fin 2) → ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hf_nn : ∀ x ∈ gridInterior N, 0 ≤ f₁ x)
    (hf_le : ∀ x ∈ gridInterior N, f₁ x ≤ f₂ x)
    {u₁ u₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu₁ : IsDuSqSchemeSolution A f₁ g N u₁) (hu₂ : IsDuSqSchemeSolution A f₂ g N u₂) :
    ∀ y ∈ grid01 N, 0 ≤ u₁ y ∧ u₁ y ≤ u₂ y := by
  classical
  rw [isDuSqSchemeSolution_iff] at hu₁ hu₂
  have hind : ∀ s : ℕ, ∀ i j : ℕ, i ≤ N → j ≤ N → i + j ≤ s →
      let pt := vec2 ((i : ℝ) * gridStep N) ((j : ℝ) * gridStep N)
      0 ≤ u₁ pt ∧ u₁ pt ≤ u₂ pt := by
    intro s
    induction s with
    | zero =>
        intro i j hi hj hij
        have hi0 : i = 0 := by omega
        have hj0 : j = 0 := by omega
        subst hi0 hj0
        have hg0 : vec2 ((0 : ℕ) * gridStep N) ((0 : ℕ) * gridStep N) ∈ grid01 N :=
          mem_grid01_iff.mpr ⟨0, 0, hi, hj, rfl⟩
        have hbd0 : vec2 ((0 : ℕ) * gridStep N) ((0 : ℕ) * gridStep N) ∈ gridBoundary N :=
          mem_gridBoundary_iff.mpr ⟨hg0, mem_inflowBoundary_iff.mpr
            ⟨grid01_subset_box01 N hg0, Or.inl (by simp)⟩⟩
        dsimp only
        rw [hu₁.1 _ hbd0, hu₂.1 _ hbd0]
        exact ⟨le_rfl, le_rfl⟩
    | succ s ih =>
        intro i j hi hj hij
        set x := vec2 ((i : ℝ) * gridStep N) ((j : ℝ) * gridStep N)
        have hx_u : x ∈ gridBoundary N ∪ gridInterior N := by
          rw [← grid01_eq_union N]; exact mem_grid01_iff.mpr ⟨i, j, hi, hj, rfl⟩
        rcases hx_u with hbd_x | hint_x
        · dsimp only; rw [hu₁.1 x hbd_x, hu₂.1 x hbd_x]; exact ⟨le_rfl, le_rfl⟩
        · dsimp only
          have hf1 := hf_nn x hint_x
          have hf2 : 0 ≤ f₂ x := hf1.trans (hf_le x hint_x)
          obtain ⟨M₂, hM₂_nn, hg_bd2⟩ := hg_bdd N hN x hint_x u₂
          have hbdd₂ := duSqSchemeRhs_bddAbove_of_abs_le hA f₂ u₂ hM₂_nn hg_bd2 hf2
          obtain ⟨M₁, hM₁_nn, hg_bd1⟩ := hg_bdd N hN x hint_x u₁
          have hbdd₁ := duSqSchemeRhs_bddAbove_of_abs_le hA f₁ u₁ hM₁_nn hg_bd1 hf1
          obtain ⟨α₀, hα₀⟩ := hA.nonempty
          have hu₁_ge0 : 0 ≤ u₁ x := by
            rw [hu₁.2 x hint_x, duSqSchemeRhs_def]
            have h0 : 0 ≤ gridStep N * f₁ x * Real.sqrt (α₀ 0 * α₀ 1) +
                Real.sqrt ((gridStep N) ^ 2 * (f₁ x) ^ 2 * (α₀ 0 * α₀ 1) +
                  (g N x α₀ u₁) ^ 2) :=
              add_nonneg (mul_nonneg (mul_nonneg (gridStep_nonneg N) hf1) (Real.sqrt_nonneg _))
                (Real.sqrt_nonneg _)
            exact h0.trans (le_csSup hbdd₁ ⟨α₀, hα₀, rfl⟩)
          refine ⟨hu₁_ge0, ?_⟩
          rw [hu₁.2 x hint_x, hu₂.2 x hint_x, duSqSchemeRhs_def, duSqSchemeRhs_def]
          refine csSup_le (hA.nonempty.image _) ?_
          rintro _ ⟨α, hα, rfl⟩
          dsimp only
          let w₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦
            if CoordLe y x ∧ y ≠ x then u₁ y else 0
          let w₂ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦
            if CoordLe y x ∧ y ≠ x then u₂ y else 0
          obtain ⟨C, _, hloc⟩ := isCausalLocalisedInterp_iff.mp hg_cloc
          have hg1 : g N x α u₁ = g N x α w₁ :=
            hloc N hN x hint_x α hα u₁ w₁ fun y _ hle hne _ ↦ by
              dsimp only [w₁]; split_ifs with hc
              · rfl
              · exact absurd ⟨hle, hne⟩ hc
          have hg2 : g N x α u₂ = g N x α w₂ :=
            hloc N hN x hint_x α hα u₂ w₂ fun y _ hle hne _ ↦ by
              dsimp only [w₂]; split_ifs with hc
              · rfl
              · exact absurd ⟨hle, hne⟩ hc
          have hw1_nn : ∀ y ∈ grid01 N, 0 ≤ w₁ y := fun y hy ↦ by
            dsimp only [w₁]; split_ifs with hc
            · rw [mem_grid01_iff] at hy
              rcases hy with ⟨i', j', hi', hj', rfl⟩
              exact (ih i' j' hi' hj'
                (by have := grid_index_sum_lt_of_coordLe_ne hN hc.1 hc.2; omega)).1
            · exact le_rfl
          have hw1_le : ∀ y ∈ grid01 N, w₁ y ≤ w₂ y := fun y hy ↦ by
            dsimp only [w₁, w₂]; split_ifs with hc
            · rw [mem_grid01_iff] at hy
              rcases hy with ⟨i', j', hi', hj', rfl⟩
              exact (ih i' j' hi' hj'
                (by have := grid_index_sum_lt_of_coordLe_ne hN hc.1 hc.2; omega)).2
            · exact le_rfl
          have hg1_nn : 0 ≤ g N x α u₁ := by
            rw [hg1]; exact hg_nn N hN x hint_x α hα w₁ hw1_nn
          have hg_le : g N x α u₁ ≤ g N x α u₂ := by
            rw [hg1, hg2]; exact hg_mono_nn N hN x hint_x α hα w₁ w₂ hw1_nn hw1_le
          have hlin_le : gridStep N * f₁ x * Real.sqrt (α 0 * α 1) ≤
              gridStep N * f₂ x * Real.sqrt (α 0 * α 1) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hf_le x hint_x) (gridStep_nonneg N))
              (Real.sqrt_nonneg _)
          have hsq_nn_α : 0 ≤ α 0 * α 1 := by
            have := mem_nonnegQuadrant_iff.mp ((isAdmissibleDirectionSet_iff.mp
              (isCompactDirectionSet_iff.mp hA).1).1 hα)
            exact mul_nonneg this.1 this.2
          have hrad_le : (gridStep N) ^ 2 * (f₁ x) ^ 2 * (α 0 * α 1) + (g N x α u₁) ^ 2 ≤
              (gridStep N) ^ 2 * (f₂ x) ^ 2 * (α 0 * α 1) + (g N x α u₂) ^ 2 := by
            have hf_sq : (f₁ x) ^ 2 ≤ (f₂ x) ^ 2 := pow_le_pow_left₀ hf1 (hf_le x hint_x) 2
            have hg_sq : (g N x α u₁) ^ 2 ≤ (g N x α u₂) ^ 2 :=
              pow_le_pow_left₀ hg1_nn hg_le 2
            exact add_le_add (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hf_sq (sq_nonneg _)) hsq_nn_α) hg_sq
          exact (add_le_add hlin_le (Real.sqrt_le_sqrt hrad_le)).trans (le_csSup hbdd₂ ⟨α, hα, rfl⟩)
  intro y hy
  rw [mem_grid01_iff] at hy
  rcases hy with ⟨i, j, hi, hj, rfl⟩
  exact hind (2 * N) i j hi hj (by omega)

/-- Causal forcing comparison for $u$-interpolated $D(u^2)$-based schemes. -/
theorem duSqScheme_le_of_le_forcing_of_causal {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : IsCompactDirectionSet A) {g : InterpFamily} (hg : IsCausalInterpFamily A g)
    {f₁ f₂ : EuclideanSpace ℝ (Fin 2) → ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hf_nn : ∀ x ∈ gridInterior N, 0 ≤ f₁ x) (hf_le : ∀ x ∈ gridInterior N, f₁ x ≤ f₂ x)
    {u₁ u₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu₁ : IsDuSqSchemeSolution A f₁ g N u₁) (hu₂ : IsDuSqSchemeSolution A f₂ g N u₂) :
    ∀ y ∈ grid01 N, 0 ≤ u₁ y ∧ u₁ y ≤ u₂ y := by
  rcases isCausalInterpFamily_iff.mp hg with ⟨hg_mono, hg_cloc, hg_const, _⟩
  refine causal_duSq_le_engine hA hg_cloc
    (fun N' hN' x hx α hα u hu ↦ by
      rw [← isConstPreservingInterp_iff.mp hg_const N' hN' x hx α hα 0]
      exact isMonotoneInterp_iff.mp hg_mono N' hN' x hx α hα _ u fun y hy ↦ hu y hy)
    (fun N' hN' x hx α hα u v _ huv ↦
      isMonotoneInterp_iff.mp hg_mono N' hN' x hx α hα u v huv)
    (fun N' hN' x hx u ↦ by
      obtain ⟨m, M, _, hu_bd⟩ := exists_grid01_bounds N' u
      refine ⟨max |m| |M|, le_trans (abs_nonneg m) (le_max_left _ _), fun α hα ↦ ?_⟩
      have hb := interp_bdd_of_grid01_bdd hg_mono hg_const hN' hx hα hu_bd
      exact abs_le.mpr ⟨by linarith [neg_abs_le m, le_max_left |m| |M|],
        hb.2.trans ((le_abs_self M).trans (le_max_right |m| |M|))⟩)
    hN hf_nn hf_le hu₁ hu₂

/-- Causal forcing comparison for $v = u^2$-interpolated $D(u^2)$ schemes (`quadSqrtInterp G`). -/
theorem duSqScheme_quadInterp_le_of_le_forcing {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : IsCompactDirectionSet A) {G : InterpFamily} (hG : IsCausalInterpFamily A G)
    {f₁ f₂ : EuclideanSpace ℝ (Fin 2) → ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hf_nn : ∀ x ∈ gridInterior N, 0 ≤ f₁ x) (hf_le : ∀ x ∈ gridInterior N, f₁ x ≤ f₂ x)
    {u₁ u₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu₁ : IsDuSqSchemeSolution A f₁ (quadSqrtInterp G) N u₁)
    (hu₂ : IsDuSqSchemeSolution A f₂ (quadSqrtInterp G) N u₂) :
    ∀ y ∈ grid01 N, 0 ≤ u₁ y ∧ u₁ y ≤ u₂ y := by
  rcases isCausalInterpFamily_iff.mp hG with ⟨hG_mono, hG_cloc, hG_const, _⟩
  refine causal_duSq_le_engine hA (isCausalLocalisedInterp_quadSqrtInterp hG_cloc)
    (fun _ _ _ _ _ _ _ _ ↦ quadSqrtInterp_nonneg _ _ _ _ _)
    (fun N' hN' x hx α hα _ _ hu huv ↦ quadSqrtInterp_mono_nonneg hG_mono hN' hx hα hu huv)
    (fun N' hN' x hx u ↦ by
      obtain ⟨m, M, _, hu_bd⟩ := exists_grid01_bounds N' (fun z ↦ (u z) ^ 2)
      set B := max |m| |M|
      have hB : 0 ≤ B := le_trans (abs_nonneg m) (le_max_left _ _)
      refine ⟨Real.sqrt B, Real.sqrt_nonneg _, fun α hα ↦ ?_⟩
      have hb := interp_bdd_of_grid01_bdd hG_mono hG_const hN' hx hα hu_bd
      rw [quadSqrtInterp_def, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt (max_le (hb.2.trans ((le_abs_self M).trans (le_max_right _ _))) hB))
    hN hf_nn hf_le hu₁ hu₂

/-! ### Section 3: Perturbed-Forcing Convergence for Causal $Du$ Schemes -/

private lemma strictTouchesFromAbove_add_norm_sq_cInfty {u φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (ht : TauCeti.PDE.TouchesFromAboveOn hjbDomain u φ x₀) :
    let ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ φ y + ‖y - x₀‖ ^ 2
    ContDiff ℝ (⊤ : ℕ∞) ψ ∧
      TauCeti.PDE.StrictTouchesFromAboveOn hjbDomain u ψ x₀ ∧ ∇ ψ x₀ = ∇ φ x₀ := by
  rw [TauCeti.PDE.touchesFromAboveOn_iff] at ht
  have hsq_cd : ContDiff ℝ (⊤ : ℕ∞) (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y - x₀‖ ^ 2) := by
    have hsub : ContDiff ℝ (⊤ : ℕ∞) (fun y : EuclideanSpace ℝ (Fin 2) ↦ y - x₀) :=
      contDiff_id.sub contDiff_const
    simpa [real_inner_self_eq_norm_sq] using hsub.inner ℝ hsub
  refine ⟨hφ.add hsq_cd, ?_, ?_⟩
  · rw [TauCeti.PDE.strictTouchesFromAboveOn_iff]
    refine ⟨ht.1, by simp [ht.2.1], ht.2.2.mono fun y hy hne ↦ ?_⟩
    linarith [sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))]
  · change ∇ (φ + fun y ↦ ‖y - x₀‖ ^ 2) x₀ = ∇ φ x₀
    rw [TauCeti.gradient_add (hφ.differentiable (by simp) x₀)
        (hsq_cd.differentiable (by simp) x₀),
      TauCeti.gradient_norm_sq_sub x₀ x₀, sub_self, smul_zero, add_zero]

private lemma tendsto_backward_diff_quotient_cInfty {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x₀ α₀ : EuclideanSpace ℝ (Fin 2)} {ySeq αSeq : ℕ → EuclideanSpace ℝ (Fin 2)}
    {hSeq : ℕ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hy : Tendsto ySeq atTop (𝓝 x₀))
    (hα : Tendsto αSeq atTop (𝓝 α₀)) (hh : Tendsto hSeq atTop (𝓝 0))
    (hh_pos : ∀ k, 0 < hSeq k) :
    Tendsto (fun k ↦ (ψ (ySeq k - hSeq k • αSeq k) - ψ (ySeq k)) / hSeq k) atTop
      (𝓝 (-⟪∇ ψ x₀, α₀⟫_ℝ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let p₀ := ∇ ψ x₀
  let r_fn : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ ψ z - ⟪p₀, z⟫_ℝ
  have hfderiv_r : ∀ z,
      HasFDerivAt r_fn (InnerProductSpace.toDual ℝ _ (∇ ψ z - p₀)) z := fun z ↦ by
    have h1 := hasGradientAt_iff_hasFDerivAt.mp (hψ.differentiable (by simp) z).hasGradientAt
    have h2 : HasFDerivAt (fun w ↦ ⟪p₀, w⟫_ℝ) (InnerProductSpace.toDual ℝ _ p₀) z :=
      ((innerSL ℝ p₀).hasFDerivAt (x := z)).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)
    exact (h1.sub h2).congr_fderiv (map_sub _ _ _).symm
  set Cα := ‖α₀‖ + 2
  have hCα : 0 < Cα := by positivity
  have hcont0 : ∀ᶠ z in 𝓝 x₀, ‖∇ ψ z - p₀‖ < ε / (2 * Cα) := by
    have ht :=
      ((hψ.continuous_gradient (by simp)).tendsto x₀).sub (tendsto_const_nhds (x := p₀))
    rw [sub_self] at ht
    exact (ht.eventually
      (Metric.ball_mem_nhds 0 (show 0 < ε / (2 * Cα) by positivity))).mono fun z hz ↦ by
      simpa [dist_zero_right] using hz
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hcont0
  have hshift_tend : Tendsto (fun k ↦ ySeq k - hSeq k • αSeq k) atTop (𝓝 x₀) := by
    simpa using hy.sub (hh.smul hα)
  have hev := (hy.eventually (Metric.ball_mem_nhds x₀ hδ)).and
    ((hshift_tend.eventually (Metric.ball_mem_nhds x₀ hδ)).and
      (((hα.norm).eventually (Iio_mem_nhds (show ‖α₀‖ < Cα by dsimp [Cα]; linarith))).and
        (((tendsto_const_nhds.inner hα).neg).eventually
          (Metric.ball_mem_nhds (-⟪p₀, α₀⟫_ℝ) (half_pos hε)))))
  refine eventually_atTop.mp (hev.mono fun k ⟨hyk, hsk, hαk, hink⟩ ↦ ?_)
  have hmvt := (convex_ball x₀ δ).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ (hfderiv_r z).differentiableAt)
    (fun z hz ↦ by
      rw [(hfderiv_r z).fderiv, LinearIsometryEquiv.norm_map]
      exact (hball hz).le) (Metric.mem_ball.mpr hyk) (Metric.mem_ball.mpr hsk)
  have hrem_eq : r_fn (ySeq k - hSeq k • αSeq k) - r_fn (ySeq k) =
      (ψ (ySeq k - hSeq k • αSeq k) - ψ (ySeq k)) + hSeq k * ⟪p₀, αSeq k⟫_ℝ := by
    dsimp only [r_fn]; rw [inner_sub_right, real_inner_smul_right]; ring
  rw [hrem_eq, Real.norm_eq_abs, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
    abs_of_pos (hh_pos k)] at hmvt
  have hquot : |(ψ (ySeq k - hSeq k • αSeq k) - ψ (ySeq k)) / hSeq k - (-⟪p₀, αSeq k⟫_ℝ)| ≤
      ε / 2 := by
    have hdiv : ((ψ (ySeq k - hSeq k • αSeq k) - ψ (ySeq k)) + hSeq k * ⟪p₀, αSeq k⟫_ℝ) / hSeq k =
        (ψ (ySeq k - hSeq k • αSeq k) - ψ (ySeq k)) / hSeq k - (-⟪p₀, αSeq k⟫_ℝ) := by
      field_simp [(hh_pos k).ne']; ring
    rw [← hdiv, abs_div, abs_of_pos (hh_pos k), div_le_iff₀ (hh_pos k)]
    refine hmvt.trans ?_
    calc ε / (2 * Cα) * (hSeq k * ‖αSeq k‖)
        ≤ ε / (2 * Cα) * (hSeq k * Cα) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (le_of_lt hαk) (hh_pos k).le) (by positivity)
      _ = ε / 2 * hSeq k := by field_simp [hCα.ne']
  rw [Real.dist_eq] at hink ⊢
  calc |(ψ (ySeq k - hSeq k • αSeq k) - ψ (ySeq k)) / hSeq k - -⟪p₀, α₀⟫_ℝ|
      ≤ |(ψ (ySeq k - hSeq k • αSeq k) - ψ (ySeq k)) / hSeq k - -⟪p₀, αSeq k⟫_ℝ| +
          |-⟪p₀, αSeq k⟫_ℝ - -⟪p₀, α₀⟫_ℝ| := abs_sub_le _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt hquot hink
    _ = ε := add_halves ε

/-- Barles–Souganidis subsolution consistency for $Du$-based monotone schemes with locally
uniformly convergent perturbed forcing `fSeq`. -/
theorem duScheme_upperHalfRelaxed_subsolution_of_perturbedForcing
    {A : Set (EuclideanSpace ℝ (Fin 2))} (hA : IsCompactDirectionSet A)
    {g : InterpFamily} (hg : IsValidInterpFamily A g)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContinuousOn f box01)
    {fSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hfSeq_loc : ∀ x₀ ∈ hjbDomain, ∃ δ > 0, ∀ ε > 0, ∀ᶠ N in atTop,
      ∀ y ∈ gridInterior N, dist y x₀ < δ → |fSeq N y - f y| < ε)
    {uSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ} {M : ℝ}
    (hbd : ∀ᶠ N in atTop, ∀ y ∈ grid01 N, |uSeq N y| ≤ M)
    (hsol : ∀ᶠ N in atTop, IsDuSchemeSolution A (fSeq N) g N (uSeq N)) :
    ∀ x₀ ∈ hjbDomain, ∀ φ : EuclideanSpace ℝ (Fin 2) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ →
        TauCeti.PDE.TouchesFromAboveOn hjbDomain (upperHalfRelaxed uSeq) φ x₀ →
          (0 : EReal) ≤ hamiltonianEReal A f x₀ (∇ φ x₀) := by
  intro x₀ hx₀ φ hφ htouch
  rcases isCompactDirectionSet_iff.mp hA with ⟨_, hA_comp⟩
  rcases isValidInterpFamily_iff.mp hg with ⟨hg_mono, hg_loc, _, hg_sup⟩
  obtain ⟨hψ_cd, hψ_strict, hψ_grad⟩ := strictTouchesFromAbove_add_norm_sq_cInfty hφ htouch
  let ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ φ y + ‖y - x₀‖ ^ 2
  obtain ⟨r, NSeq, ySeq, hr, hN_mono, hy_mem, hy_tend, hξ_tend, hmax⟩ :=
    exists_gridInterior_max_seq_of_strictTouchesFromAbove hbd hψ_cd.continuous hψ_strict
  obtain ⟨C, _, hloc⟩ := isLocalisedInterp_iff.mp hg_loc
  obtain ⟨ω, hω_m, hω_bd⟩ :=
    isSuperlinearInterp_iff.mp hg_sup ψ hψ_cd 1 zero_lt_one
  let ξSeq : ℕ → ℝ := fun k ↦ uSeq (NSeq k) (ySeq k) - ψ (ySeq k)
  let hSeq : ℕ → ℝ := fun k ↦ gridStep (NSeq k)
  obtain ⟨hh_pos, hh_tend, hCh_tend, hω_tend⟩ :=
    gridStep_modulus_tendsto C hω_m hN_mono fun k ↦ (hy_mem k).1
  have hev_k : ∀ᶠ k in atTop, IsDuSchemeSolution A (fSeq (NSeq k)) g (NSeq k) (uSeq (NSeq k)) ∧
      dist (ySeq k) x₀ < r / 2 ∧ C * hSeq k < r / 2 ∧ |ξSeq k| ≤ 1 := by
    filter_upwards [hN_mono.tendsto_atTop.eventually hsol,
      hy_tend.eventually (Metric.ball_mem_nhds x₀ (half_pos hr)),
      hCh_tend.eventually (Iio_mem_nhds (half_pos hr)),
      hξ_tend.eventually (Metric.ball_mem_nhds 0 zero_lt_one)] with k hk1 hk2 hk3 hk4
    exact ⟨hk1, hk2, hk3, (by simpa [Real.dist_eq] using hk4 : |ξSeq k| < 1).le⟩
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp hev_k
  have hex_α : ∀ m : ℕ, ∃ α ∈ A,
      -hSeq (m + k₀) ≤
        (ψ (ySeq (m + k₀) - hSeq (m + k₀) • α) - ψ (ySeq (m + k₀))) / hSeq (m + k₀) +
          ω (hSeq (m + k₀)) + fSeq (NSeq (m + k₀)) (ySeq (m + k₀)) * Real.sqrt (α 0 * α 1) := by
    intro m
    let k := m + k₀
    rcases hk₀ k (Nat.le_add_left k₀ m) with ⟨hsol_k, hdy_k, hCh_k, hξ_k⟩
    have hy_int := (hy_mem k).2.1
    have h1N := (hy_mem k).1
    have hrhs_eq := (isDuSchemeSolution_iff.mp hsol_k).2 (ySeq k) hy_int
    have hlt_sup : duSchemeRhs A (fSeq (NSeq k)) g (NSeq k) (ySeq k) (uSeq (NSeq k)) -
          (hSeq k) ^ 2 <
        duSchemeRhs A (fSeq (NSeq k)) g (NSeq k) (ySeq k) (uSeq (NSeq k)) := by
      linarith [sq_pos_of_pos (hh_pos k)]
    rw [duSchemeRhs_def] at hlt_sup
    obtain ⟨_, ⟨α, hα, rfl⟩, hα_gt⟩ := exists_lt_of_lt_csSup (hA.nonempty.image _) hlt_sup
    rw [← duSchemeRhs_def, ← hrhs_eq] at hα_gt
    let w : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ min (uSeq (NSeq k) z) (ψ z + ξSeq k)
    have hg_loc_eq : g (NSeq k) (ySeq k) α (uSeq (NSeq k)) = g (NSeq k) (ySeq k) α w :=
      hloc (NSeq k) h1N (ySeq k) hy_int α hα _ _ fun z hz hdz ↦ by
        have hzr : dist z x₀ ≤ r :=
          ((dist_triangle z (ySeq k) x₀).trans_lt
            ((add_lt_add (hdz.trans hCh_k) hdy_k).trans_eq (add_halves r))).le
        have hm := hmax k z hz hzr
        exact (min_eq_left (by dsimp [ξSeq]; linarith)).symm
    have hg_m : g (NSeq k) (ySeq k) α w ≤ g (NSeq k) (ySeq k) α (fun z ↦ ψ z + ξSeq k) :=
      isMonotoneInterp_iff.mp hg_mono (NSeq k) h1N (ySeq k) hy_int α hα _ _
        fun z _ ↦ min_le_right _ _
    have hsup := hω_bd (NSeq k) h1N (ySeq k) hy_int α hα (ξSeq k) hξ_k
    rw [abs_div, abs_of_pos (hh_pos k), div_le_iff₀ (hh_pos k)] at hsup
    have hu_yk : uSeq (NSeq k) (ySeq k) = ψ (ySeq k) + ξSeq k := by dsimp [ξSeq]; ring
    dsimp only at hα_gt
    rw [hu_yk, hg_loc_eq] at hα_gt
    have hcomb : ψ (ySeq k) - (hSeq k) ^ 2 ≤
        ψ (ySeq k - hSeq k • α) + ω (hSeq k) * hSeq k +
          hSeq k * fSeq (NSeq k) (ySeq k) * Real.sqrt (α 0 * α 1) := by
      linarith [(abs_le.mp hsup).2]
    refine ⟨α, hα, ?_⟩
    have hdiv := div_le_div_of_nonneg_right
      (show -((hSeq k) ^ 2) ≤ (ψ (ySeq k - hSeq k • α) - ψ (ySeq k)) +
          ω (hSeq k) * hSeq k + hSeq k * fSeq (NSeq k) (ySeq k) * Real.sqrt (α 0 * α 1) by
        linarith) (hh_pos k).le
    have h1 : -((hSeq k) ^ 2) / hSeq k = -hSeq k := by field_simp [(hh_pos k).ne']
    have h2 : ((ψ (ySeq k - hSeq k • α) - ψ (ySeq k)) +
        ω (hSeq k) * hSeq k + hSeq k * fSeq (NSeq k) (ySeq k) * Real.sqrt (α 0 * α 1)) / hSeq k =
        (ψ (ySeq k - hSeq k • α) - ψ (ySeq k)) / hSeq k + ω (hSeq k) +
          fSeq (NSeq k) (ySeq k) * Real.sqrt (α 0 * α 1) := by
      dsimp only [hSeq]; field_simp [(hh_pos k).ne']
    rwa [h1, h2] at hdiv
  choose αSeq hα_mem hα_ineq using hex_α
  obtain ⟨α_star, hα_star, φ_sub, hφ_mono, hα_sub⟩ := hA_comp.tendsto_subseq hα_mem
  let idx : ℕ → ℕ := fun j ↦ φ_sub j + k₀
  have hidx_tend : Tendsto idx atTop atTop :=
    (tendsto_add_atTop_nat k₀).comp hφ_mono.tendsto_atTop
  have hquot_tend := tendsto_backward_diff_quotient_cInfty hψ_cd (hy_tend.comp hidx_tend)
    hα_sub (hh_tend.comp hidx_tend) (fun j ↦ hh_pos (idx j))
  have hf_tend := tendsto_perturbedForcing_subseq hf hx₀ hfSeq_loc
    (hN_mono.tendsto_atTop.comp hidx_tend) (fun j ↦ (hy_mem (idx j)).2.1)
    (hy_tend.comp hidx_tend)
  have hsqrt_tend : Tendsto (fun j ↦ Real.sqrt (αSeq (φ_sub j) 0 * αSeq (φ_sub j) 1)) atTop
      (𝓝 (Real.sqrt (α_star 0 * α_star 1))) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp
      (((continuous_apply_fin2 0).tendsto _ |>.comp hα_sub).mul
        ((continuous_apply_fin2 1).tendsto _ |>.comp hα_sub))
  have hrhs_tend := (hquot_tend.add (hω_tend.comp hidx_tend)).add (hf_tend.mul hsqrt_tend)
  have hlhs_tend : Tendsto (fun j ↦ -hSeq (idx j)) atTop (𝓝 0) := by
    simpa using (hh_tend.comp hidx_tend).neg
  have hlim_ineq := le_of_tendsto_of_tendsto hlhs_tend hrhs_tend
    (Filter.Eventually.of_forall fun j ↦ hα_ineq (φ_sub j))
  rw [add_zero, hψ_grad, ← hamiltonianTerm_def] at hlim_ineq
  rw [hamiltonianEReal_def]
  exact (EReal.coe_le_coe_iff.mpr hlim_ineq).trans (le_iSup₂_of_le α_star hα_star le_rfl)

/-- Barles–Souganidis supersolution consistency for $Du$-based monotone schemes with locally
uniformly convergent perturbed forcing `fSeq`. -/
theorem duScheme_lowerHalfRelaxed_supersolution_of_perturbedForcing
    {A : Set (EuclideanSpace ℝ (Fin 2))} (hA : IsCompactDirectionSet A)
    {g : InterpFamily} (hg : IsValidInterpFamily A g)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContinuousOn f box01)
    {fSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hfSeq_loc : ∀ x₀ ∈ hjbDomain, ∃ δ > 0, ∀ ε > 0, ∀ᶠ N in atTop,
      ∀ y ∈ gridInterior N, dist y x₀ < δ → |fSeq N y - f y| < ε)
    {uSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ} {M : ℝ}
    (hbd : ∀ᶠ N in atTop, ∀ y ∈ grid01 N, |uSeq N y| ≤ M)
    (hsol : ∀ᶠ N in atTop, IsDuSchemeSolution A (fSeq N) g N (uSeq N)) :
    ∀ x₀ ∈ hjbDomain, ∀ φ : EuclideanSpace ℝ (Fin 2) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ →
        TauCeti.PDE.TouchesFromBelowOn hjbDomain (lowerHalfRelaxed uSeq) φ x₀ →
          hamiltonianEReal A f x₀ (∇ φ x₀) ≤ 0 := by
  intro x₀ hx₀ φ hφ htouch
  rcases isValidInterpFamily_iff.mp hg with ⟨hg_mono, hg_loc, hg_const, hg_sup⟩
  have hbd_neg : ∀ᶠ N in atTop, ∀ y ∈ grid01 N, |-uSeq N y| ≤ M :=
    hbd.mono fun N hN y hy ↦ by simpa [abs_neg] using hN y hy
  have htouch_neg : TauCeti.PDE.TouchesFromAboveOn hjbDomain
      (upperHalfRelaxed (fun N y ↦ -uSeq N y)) (-φ) x₀ := by
    have := TauCeti.PDE.touchesFromBelowOn_iff_neg.mp htouch
    have heq : -(lowerHalfRelaxed uSeq) = upperHalfRelaxed (fun N y ↦ -uSeq N y) := by
      ext z; simp [lowerHalfRelaxed_apply]
    rwa [heq] at this
  obtain ⟨hψ_neg_cd, hψ_strict, hψ_neg_grad⟩ :=
    strictTouchesFromAbove_add_norm_sq_cInfty hφ.neg htouch_neg
  let ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ φ y - ‖y - x₀‖ ^ 2
  have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ := by
    have heq : ψ = -(fun y ↦ -φ y + ‖y - x₀‖ ^ 2) := by ext y; simp [ψ]; ring
    rw [heq]; exact hψ_neg_cd.neg
  have hψ_grad : ∇ ψ x₀ = ∇ φ x₀ := by
    have heq : ψ = -(fun y ↦ -φ y + ‖y - x₀‖ ^ 2) := by ext y; simp [ψ]; ring
    have hneg_fn : (fun x ↦ -φ x) = -φ := rfl
    rw [heq, TauCeti.gradient_neg, hψ_neg_grad, hneg_fn, TauCeti.gradient_neg, neg_neg]
  obtain ⟨r, NSeq, ySeq, hr, hN_mono, hy_mem, hy_tend, hξ_neg_tend, hmax_neg⟩ :=
    exists_gridInterior_max_seq_of_strictTouchesFromAbove hbd_neg hψ_neg_cd.continuous hψ_strict
  obtain ⟨C, _, hloc⟩ := isLocalisedInterp_iff.mp hg_loc
  obtain ⟨ω, hω_m, hω_bd⟩ :=
    isSuperlinearInterp_iff.mp hg_sup ψ hψ_cd 1 zero_lt_one
  let ξSeq : ℕ → ℝ := fun k ↦ uSeq (NSeq k) (ySeq k) - ψ (ySeq k)
  let hSeq : ℕ → ℝ := fun k ↦ gridStep (NSeq k)
  obtain ⟨hh_pos, hh_tend, hCh_tend, hω_tend⟩ :=
    gridStep_modulus_tendsto C hω_m hN_mono fun k ↦ (hy_mem k).1
  have hξ_tend : Tendsto ξSeq atTop (𝓝 0) := by
    have heq : ξSeq = fun k ↦ -((-uSeq (NSeq k) (ySeq k)) - (-φ (ySeq k) + ‖ySeq k - x₀‖ ^ 2)) :=
      by ext k; dsimp [ξSeq, ψ]; ring
    rw [heq]; simpa using hξ_neg_tend.neg
  rw [hamiltonianEReal_def]
  refine iSup₂_le fun α hα ↦ EReal.coe_le_coe_iff.mpr ?_
  have hev : ∀ᶠ k in atTop,
      (ψ (ySeq k - hSeq k • α) - ψ (ySeq k)) / hSeq k - ω (hSeq k) +
        fSeq (NSeq k) (ySeq k) * Real.sqrt (α 0 * α 1) ≤ 0 := by
    filter_upwards [hN_mono.tendsto_atTop.eventually hsol,
      hy_tend.eventually (Metric.ball_mem_nhds x₀ (half_pos hr)),
      hCh_tend.eventually (Iio_mem_nhds (half_pos hr)),
      hξ_tend.eventually (Metric.ball_mem_nhds 0 zero_lt_one)] with k hsol_k hdy_k hCh_k hξ_k
    have hy_int := (hy_mem k).2.1
    have h1N := (hy_mem k).1
    have hξ_le : |ξSeq k| ≤ 1 := (by simpa [Real.dist_eq] using hξ_k : |ξSeq k| < 1).le
    let w : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ max (uSeq (NSeq k) z) (ψ z + ξSeq k)
    have hg_loc_eq : g (NSeq k) (ySeq k) α (uSeq (NSeq k)) = g (NSeq k) (ySeq k) α w :=
      hloc (NSeq k) h1N (ySeq k) hy_int α hα _ _ fun z hz hdz ↦ by
        have hzr : dist z x₀ ≤ r :=
          ((dist_triangle z (ySeq k) x₀).trans_lt
            ((add_lt_add (hdz.trans hCh_k) hdy_k).trans_eq (add_halves r))).le
        have hm := hmax_neg k z hz hzr
        exact (max_eq_left (by dsimp [ξSeq, ψ] at hm ⊢; linarith)).symm
    have hg_m : g (NSeq k) (ySeq k) α (fun z ↦ ψ z + ξSeq k) ≤ g (NSeq k) (ySeq k) α w :=
      isMonotoneInterp_iff.mp hg_mono (NSeq k) h1N (ySeq k) hy_int α hα _ _
        fun z _ ↦ le_max_right _ _
    have hsup := hω_bd (NSeq k) h1N (ySeq k) hy_int α hα (ξSeq k) hξ_le
    rw [abs_div, abs_of_pos (hh_pos k), div_le_iff₀ (hh_pos k)] at hsup
    have hrhs_le : g (NSeq k) (ySeq k) α (uSeq (NSeq k)) +
        hSeq k * fSeq (NSeq k) (ySeq k) * Real.sqrt (α 0 * α 1) ≤ uSeq (NSeq k) (ySeq k) := by
      have := le_csSup
        (duSchemeRhs_bddAbove hA hg_mono hg_const (fSeq (NSeq k)) h1N hy_int (uSeq (NSeq k)))
        ⟨α, hα, rfl⟩
      rwa [← duSchemeRhs_def, ← (isDuSchemeSolution_iff.mp hsol_k).2 (ySeq k) hy_int] at this
    have hu_yk : uSeq (NSeq k) (ySeq k) = ψ (ySeq k) + ξSeq k := by dsimp [ξSeq]; ring
    rw [hu_yk, hg_loc_eq] at hrhs_le
    have hcomb : (ψ (ySeq k - hSeq k • α) - ψ (ySeq k)) - ω (hSeq k) * hSeq k +
        hSeq k * fSeq (NSeq k) (ySeq k) * Real.sqrt (α 0 * α 1) ≤ 0 := by
      linarith [(abs_le.mp hsup).1]
    have hdiv := div_le_div_of_nonneg_right hcomb (hh_pos k).le
    have heq_div : ((ψ (ySeq k - hSeq k • α) - ψ (ySeq k)) - ω (hSeq k) * hSeq k +
        hSeq k * fSeq (NSeq k) (ySeq k) * Real.sqrt (α 0 * α 1)) / hSeq k =
        (ψ (ySeq k - hSeq k • α) - ψ (ySeq k)) / hSeq k - ω (hSeq k) +
          fSeq (NSeq k) (ySeq k) * Real.sqrt (α 0 * α 1) := by
      dsimp only [hSeq]; field_simp [(hh_pos k).ne']
    rwa [heq_div, zero_div] at hdiv
  have hquot_tend := tendsto_backward_diff_quotient_cInfty (αSeq := fun _ ↦ α) hψ_cd hy_tend
    (tendsto_const_nhds (x := α)) hh_tend hh_pos
  have hf_tend := tendsto_perturbedForcing_subseq hf hx₀ hfSeq_loc
    (hN_mono.tendsto_atTop.comp (tendsto_id : Tendsto id atTop atTop))
    (fun k ↦ (hy_mem k).2.1) hy_tend
  have hsqrt_tend : Tendsto (fun _ : ℕ ↦ Real.sqrt (α 0 * α 1)) atTop
      (𝓝 (Real.sqrt (α 0 * α 1))) := tendsto_const_nhds
  have hlhs_tend := (hquot_tend.sub hω_tend).add (hf_tend.mul hsqrt_tend)
  have hlim := le_of_tendsto hlhs_tend hev
  rw [hamiltonianTerm_def, ← hψ_grad]
  linarith

/-- Uniform convergence on $[0, 1]_{1/N}^2$ of any causal $Du$-scheme solution sequence with
uniformly bounded, locally uniformly convergent perturbed forcing `fSeq`. -/
theorem duScheme_convergesOnGrid_of_perturbedForcing {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : IsCompactDirectionSet A) {g : InterpFamily} (hg : IsCausalInterpFamily A g)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContinuousOn f box01)
    (hf_nonneg : ∀ x ∈ box01, 0 ≤ f x)
    {fSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ} {M_f : ℝ} (hM_f : 0 ≤ M_f)
    (hfSeq_bd : ∀ᶠ N in atTop, ∀ y ∈ gridInterior N, 0 ≤ fSeq N y ∧ fSeq N y ≤ M_f)
    (hfSeq_loc : ∀ x₀ ∈ hjbDomain, ∃ δ > 0, ∀ ε > 0, ∀ᶠ N in atTop,
      ∀ y ∈ gridInterior N, dist y x₀ < δ → |fSeq N y - f y| < ε)
    {uSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol : ∀ᶠ N in atTop, IsDuSchemeSolution A (fSeq N) g N (uSeq N)) :
    ConvergesOnGrid uSeq (valueFunction f) := by
  classical
  have hM_nn : 0 ≤ 2 * M_f * dirMaxGeomMean A :=
    mul_nonneg (mul_nonneg zero_le_two hM_f) (dirMaxGeomMean_nonneg hA)
  have hbd0 : ∀ᶠ N in atTop, ∀ y ∈ grid01 N,
      0 ≤ uSeq N y ∧ uSeq N y ≤ 2 * M_f * dirMaxGeomMean A := by
    filter_upwards [eventually_ge_atTop 1, hfSeq_bd, hsol] with N hN hfN hsolN y hy
    obtain ⟨_, hfc_bd, hfc_du, _⟩ := exists_clampedForcing_props fSeq M_f hM_f hfN
    obtain ⟨⟨u₀, hu₀_sol, hu₀_bd⟩, huniq⟩ :=
      exists_unique_duSchemeSolution_of_causal hA hg hM_f hfc_bd hN
    rw [huniq (uSeq N) u₀ ((hfc_du A g (uSeq N)).mp hsolN) hu₀_sol y hy]
    exact hu₀_bd y hy
  have hbd : ∀ᶠ N in atTop, ∀ y ∈ grid01 N, |uSeq N y| ≤ 2 * M_f * dirMaxGeomMean A :=
    hbd0.mono fun N hN y hy ↦ abs_le.mpr ⟨by linarith [(hN y hy).1, hM_nn], (hN y hy).2⟩
  let f_const : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ M_f
  have hex_top : ∀ N ≥ 1, ∃ u : EuclideanSpace ℝ (Fin 2) → ℝ,
      IsDuSchemeSolution A f_const g N u ∧
      ∀ y ∈ grid01 N, 0 ≤ u y ∧ u y ≤ 2 * M_f * dirMaxGeomMean A := fun N hN ↦
    (exists_unique_duSchemeSolution_of_causal hA hg hM_f (fun _ _ ↦ ⟨hM_f, le_rfl⟩) hN).1
  let uTopSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun N ↦
    if h : 1 ≤ N then Classical.choose (hex_top N h) else 0
  have htop_sol : ∀ᶠ N in atTop, IsDuSchemeSolution A f_const g N (uTopSeq N) :=
    eventually_ge_atTop 1 |>.mono fun N hN ↦ by
      dsimp only [uTopSeq]; split_ifs with h_if
      · exact (Classical.choose_spec (hex_top N hN)).1
      · exact absurd hN h_if
  have htop_bd : ∀ᶠ N in atTop, ∀ y ∈ grid01 N, |uTopSeq N y| ≤ 2 * M_f * dirMaxGeomMean A :=
    eventually_ge_atTop 1 |>.mono fun N hN y hy ↦ by
      dsimp only [uTopSeq]; split_ifs with h_if
      · have hb := (Classical.choose_spec (hex_top N hN)).2 y hy
        exact abs_le.mpr ⟨by linarith [hb.1, hM_nn], hb.2⟩
      · exact absurd hN h_if
  have hle_top : ∀ᶠ N in atTop, ∀ y ∈ grid01 N, uSeq N y ≤ uTopSeq N y := by
    filter_upwards [eventually_ge_atTop 1, hfSeq_bd, hsol, htop_sol]
      with N hN hfN hsolN htopN y hy
    exact duScheme_le_of_le_forcing_of_causal hA hg hN (fun x hx ↦ (hfN x hx).2) hsolN htopN y hy
  have hbd_inflow : ∀ z ∈ inflowBoundary,
      upperHalfRelaxed uSeq z = 0 ∧ lowerHalfRelaxed uSeq z = 0 := fun z hz ↦ by
    have hbox_z := (mem_inflowBoundary_iff.mp hz).1
    have htop0 := duScheme_inflowBoundary_zero hA hg.isValidInterpFamily hM_f
      (fun _ _ ↦ abs_of_nonneg hM_f |>.le) htop_bd htop_sol hz
    have hup_le : upperHalfRelaxed uSeq z ≤ 0 :=
      (upperHalfRelaxed_mono hbox_z hbd htop_bd hle_top).trans_eq htop0.1
    have hlo_ge : 0 ≤ lowerHalfRelaxed uSeq z := by
      rw [lowerHalfRelaxed_apply, Left.nonneg_neg_iff]
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hbd0
      have hbd_neg : ∀ᶠ N in atTop, ∀ y ∈ grid01 N, |-uSeq N y| ≤ 2 * M_f * dirMaxGeomMean A :=
        hbd.mono fun N hN y hy ↦ by simpa [abs_neg] using hN y hy
      exact upperHalfRelaxed_le_of_eventually_le hbox_z hbd_neg
        ⟨1, zero_lt_one, N₀, fun N hN y hy _ ↦ by linarith [(hN₀ N hN y hy).1]⟩
    have hord := lowerHalfRelaxed_le_upperHalfRelaxed hbox_z hbd
    exact ⟨by linarith, by linarith⟩
  have hvis := valueFunction_isHJBViscositySolution hA hf hf_nonneg
  rcases isHJBViscositySolution_iff.mp hvis with ⟨hu_cont, _, hu_sub, hu_sup⟩
  rw [isHJBSubsolution_iff] at hu_sub
  rw [isHJBSupersolution_iff] at hu_sup
  have hup_le : ∀ x ∈ box01, upperHalfRelaxed uSeq x ≤ valueFunction f x :=
    hjb_comparisonPrinciple_smooth hA hf (upperSemicontinuousOn_upperHalfRelaxed hbd)
      hu_cont.lowerSemicontinuousOn
      (fun z hz ↦ by rw [(hbd_inflow z hz).1]; exact (valueFunction_eq_zero_of_mem_inflowBoundary
        f hz).ge)
      (fun x hx φ hφ ht ↦ duScheme_upperHalfRelaxed_subsolution_of_perturbedForcing hA
        hg.isValidInterpFamily hf hfSeq_loc hbd hsol x hx φ (hφ.of_le le_top) ht)
      (fun x hx φ hφ ht ↦ hu_sup x hx φ (hφ.of_le le_top).contDiffAt ht)
  have hle_lo : ∀ x ∈ box01, valueFunction f x ≤ lowerHalfRelaxed uSeq x :=
    hjb_comparisonPrinciple_smooth hA hf hu_cont.upperSemicontinuousOn
      (lowerSemicontinuousOn_lowerHalfRelaxed hbd)
      (fun z hz ↦ by rw [(hbd_inflow z hz).2]; exact (valueFunction_eq_zero_of_mem_inflowBoundary
        f hz).le)
      (fun x hx φ hφ ht ↦ hu_sub x hx φ (hφ.of_le le_top).contDiffAt ht)
      (fun x hx φ hφ ht ↦ duScheme_lowerHalfRelaxed_supersolution_of_perturbedForcing hA
        hg.isValidInterpFamily hf hfSeq_loc hbd hsol x hx φ (hφ.of_le le_top) ht)
  exact convergesOnGrid_of_halfRelaxed_sandwich hbd hu_cont fun x hx ↦ ⟨hup_le x hx, hle_lo x hx⟩

/-- Perturbed-forcing convergence of the linear-cell $Du$ scheme on any $\ell^r$ direction
sphere ($1 \le r \le \infty$), covering $U_1$ ($r = 1$) and $U_\infty$ ($r = \infty$). -/
theorem duScheme_linCell_lp_convergesOnGrid_of_perturbedForcing {r : ℝ≥0∞} (hr : 1 ≤ r)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContinuousOn f box01)
    (hf_nonneg : ∀ x ∈ box01, 0 ≤ f x)
    {fSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ} {M_f : ℝ} (hM_f : 0 ≤ M_f)
    (hfSeq_bd : ∀ᶠ N in atTop, ∀ y ∈ gridInterior N, 0 ≤ fSeq N y ∧ fSeq N y ≤ M_f)
    (hfSeq_loc : ∀ x₀ ∈ hjbDomain, ∃ δ > 0, ∀ ε > 0, ∀ᶠ N in atTop,
      ∀ y ∈ gridInterior N, dist y x₀ < δ → |fSeq N y - f y| < ε)
    {uSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol : ∀ᶠ N in atTop,
      IsDuSchemeSolution (lpDirectionSphere r 1) (fSeq N) linCellInterp N (uSeq N)) :
    ConvergesOnGrid uSeq (valueFunction f) :=
  duScheme_convergesOnGrid_of_perturbedForcing (isCompactDirectionSet_lpDirectionSphere hr)
    (linCellInterp_isCausalInterpFamily hr) hf hf_nonneg hM_f hfSeq_bd hfSeq_loc hsol

/-- Perturbed-forcing convergence of the explicit $U_1$ scheme ($A = A_1(1)$, `linCellInterp`). -/
theorem duScheme_linCell_lp1_convergesOnGrid_of_perturbedForcing
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContinuousOn f box01)
    (hf_nonneg : ∀ x ∈ box01, 0 ≤ f x)
    {fSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ} {M_f : ℝ} (hM_f : 0 ≤ M_f)
    (hfSeq_bd : ∀ᶠ N in atTop, ∀ y ∈ gridInterior N, 0 ≤ fSeq N y ∧ fSeq N y ≤ M_f)
    (hfSeq_loc : ∀ x₀ ∈ hjbDomain, ∃ δ > 0, ∀ ε > 0, ∀ᶠ N in atTop,
      ∀ y ∈ gridInterior N, dist y x₀ < δ → |fSeq N y - f y| < ε)
    {uSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol : ∀ᶠ N in atTop,
      IsDuSchemeSolution (lpDirectionSphere 1 1) (fSeq N) linCellInterp N (uSeq N)) :
    ConvergesOnGrid uSeq (valueFunction f) :=
  duScheme_linCell_lp_convergesOnGrid_of_perturbedForcing le_rfl hf hf_nonneg hM_f hfSeq_bd
    hfSeq_loc hsol

/-- Perturbed-forcing convergence of the explicit $U_\infty$ scheme ($A = A_\infty(1)$,
`linCellInterp`). -/
theorem duScheme_linCell_lpTop_convergesOnGrid_of_perturbedForcing
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContinuousOn f box01)
    (hf_nonneg : ∀ x ∈ box01, 0 ≤ f x)
    {fSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ} {M_f : ℝ} (hM_f : 0 ≤ M_f)
    (hfSeq_bd : ∀ᶠ N in atTop, ∀ y ∈ gridInterior N, 0 ≤ fSeq N y ∧ fSeq N y ≤ M_f)
    (hfSeq_loc : ∀ x₀ ∈ hjbDomain, ∃ δ > 0, ∀ ε > 0, ∀ᶠ N in atTop,
      ∀ y ∈ gridInterior N, dist y x₀ < δ → |fSeq N y - f y| < ε)
    {uSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol : ∀ᶠ N in atTop,
      IsDuSchemeSolution (lpDirectionSphere ⊤ 1) (fSeq N) linCellInterp N (uSeq N)) :
    ConvergesOnGrid uSeq (valueFunction f) :=
  duScheme_linCell_lp_convergesOnGrid_of_perturbedForcing le_top hf hf_nonneg hM_f hfSeq_bd
    hfSeq_loc hsol

end Papers.arxiv_2103_16537
