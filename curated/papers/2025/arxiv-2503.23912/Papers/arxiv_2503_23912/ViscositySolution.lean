module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashant Solanki, Nikolaus Vertovec, Yannik
   Schnitzer, Jasper Van Beers, Coen de Visser, Alessandro Abate, "Certified Approximate
   Reachability (CARe): Formal Error Bounds on Deep Learning of Reachable Sets",
   arXiv:2503.23912 (v1), https://arxiv.org/abs/2503.23912. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Viscosity.HamiltonJacobiComparison
public import PaperLib.Analysis.Viscosity.NonautonomousHamiltonJacobi
public import Papers.arxiv_2503_23912.BellmanOptimality
public import Papers.arxiv_2503_23912.HamiltonianTest
public import Papers.arxiv_2503_23912.ObstacleComparison

import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Viscosity Solution Characterization of the Reachability Value Functions

Viscosity-solution characterizations of `valueFun`, `valueFunStar`, `upperValueFun`, and
`lowerValueFun`, including:

1. Regularity, Lipschitz adjoint speed bounds, and spatial modulus bounds for shifted and
   obstacle-truncated Hamiltonians `H + b` and `min a (H + b)` needed for comparison.
2. Unconditional PDE subsolution property (`valueFun_isBackwardHJSubsolutionOn_add`),
   strict-subobstacle supersolution property (`valueFun_supersol_at_lt`,
   `valueFun_isBackwardHJSupersolutionOn_add_of_lt`), and unconditional global obstacle-PDE
   characterization and uniqueness (`valueFun_isBackwardObstacleHJSolutionOn`,
   `valueFun_eq_of_isBackwardObstacleHJSolutionOn`) of `valueFun`.
3. Under autonomous game dynamics `IsAutonomousGame f`, `valueFunStar` is the unique backward
   viscosity solution of $\partial_t V^* + \min\{0, \mathcal{H}(t, x, \nabla_x V^*)\} = 0$
   with terminal condition $V^*(T, x) = g(x)$ (`valueFunStar_isBackwardHJSolutionOn`,
   `valueFunStar_eq_of_isBackwardHJSolutionOn`).
4. Valid partial cases of `theorem_viscosity_sol_hjiPde` (`sec5_e_accurate.tex:49-75`): under
   `IsAutonomousGame f` and `0 ≤ ε₂`, `upperValueFun` is a global backward subsolution of
   `min ε₂ (H + ε₂)` (`upperValueFun_isBackwardHJSubsolutionOn_min`) and a full backward solution
   on open subregions where `upperValueFun < g` (`upperValueFun_isBackwardHJSolutionOn_min_of_lt`),
   while `lowerValueFun` is a global backward supersolution of `min (-ε₂) (H - ε₂)`
   (`lowerValueFun_isBackwardHJSupersolutionOn_min`).

## Main declarations

* `Papers.«arxiv-2503.23912».valueFun_isBackwardHJSubsolutionOn_add`,
  `Papers.«arxiv-2503.23912».valueFun_supersol_at_lt`,
  `Papers.«arxiv-2503.23912».valueFun_isBackwardHJSupersolutionOn_add_of_lt`,
  `Papers.«arxiv-2503.23912».valueFun_isBackwardObstacleHJSolutionOn`,
  `Papers.«arxiv-2503.23912».valueFun_eq_of_isBackwardObstacleHJSolutionOn`.
* `Papers.«arxiv-2503.23912».valueFunStar_isBackwardHJSolutionOn`,
  `Papers.«arxiv-2503.23912».valueFunStar_eq_of_isBackwardHJSolutionOn`.
* `Papers.«arxiv-2503.23912».upperValueFun_isBackwardHJSubsolutionOn_min`,
  `Papers.«arxiv-2503.23912».upperValueFun_isBackwardHJSolutionOn_min_of_lt`,
  `Papers.«arxiv-2503.23912».lowerValueFun_isBackwardHJSupersolutionOn_min`.

## Source correspondence

* `sec2_Problem_Setup.tex` (`\eqref{eq_hjb_Pde_star}`): `valueFunStar_isBackwardHJSolutionOn`,
  `valueFunStar_eq_of_isBackwardHJSolutionOn`.
* `sec5_e_accurate.tex` (`\label{theorem_viscosity_sol_hjiPde}`) and `appedix.tex`:
  `valueFun_isBackwardObstacleHJSolutionOn`, `valueFun_eq_of_isBackwardObstacleHJSolutionOn`,
  `upperValueFun_isBackwardHJSubsolutionOn_min`,
  `upperValueFun_isBackwardHJSolutionOn_min_of_lt`,
  `lowerValueFun_isBackwardHJSupersolutionOn_min`.
-/

public section

open Filter Function InnerProductSpace MeasureTheory Set intervalIntegral
open scoped Gradient NNReal Topology

namespace Papers.arxiv_2503_23912

/-! ### Section 1: Hamiltonian Regularity for Comparison -/

section HamiltonianRegularity

private lemma abs_min_sub_min_le (a u v : ℝ) : |min a u - min a v| ≤ |u - v| := by
  rw [abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · have h1 : min a u ≤ min (a + |u - v|) (v + |u - v|) :=
      min_le_min (by linarith [abs_nonneg (u - v)]) (by linarith [le_abs_self (u - v)])
    rw [min_add_add_right] at h1
    linarith
  · have h1 : min a v ≤ min (a + |u - v|) (u + |u - v|) :=
      min_le_min (by linarith [abs_nonneg (u - v)]) (by linarith [neg_le_abs (u - v)])
    rw [min_add_add_right] at h1
    linarith

private lemma min_sub_min_le_of_sub_le {a u v M : ℝ} (hM : 0 ≤ M) (huv : u - v ≤ M) :
    min a u - min a v ≤ M := by
  have h1 : min a u ≤ min (a + M) (v + M) :=
    min_le_min (by linarith) (by linarith)
  rw [min_add_add_right] at h1
  linarith

/-- Continuity of the shifted Hamiltonian `(t, x, r, p) ↦ hamiltonian f U D t x p + b` on
`([t₀, T] × Ω) × (ℝ × ℝ^m)`. -/
theorem continuousOn_hamiltonian_add {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))}
    {D : Set (EuclideanSpace ℝ (Fin l))}
    {t₀ T C₁ C₂ : ℝ} (hf : IsGameDynamics f U D t₀ T C₁ C₂)
    (Ω : Set (EuclideanSpace ℝ (Fin m))) (b : ℝ) :
    ContinuousOn
      (fun q : (ℝ × EuclideanSpace ℝ (Fin m)) × (ℝ × EuclideanSpace ℝ (Fin m)) ↦
        hamiltonian f U D q.1.1 q.1.2 q.2.2 + b)
      ((Icc t₀ T ×ˢ Ω) ×ˢ Set.univ) := by
  let proj : (ℝ × EuclideanSpace ℝ (Fin m)) × (ℝ × EuclideanSpace ℝ (Fin m)) →
      (ℝ × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m) :=
    fun q ↦ (q.1, q.2.2)
  have hproj : Continuous proj := continuous_fst.prodMk (continuous_snd.comp continuous_snd)
  have hmaps : MapsTo proj ((Icc t₀ T ×ˢ Ω) ×ˢ Set.univ) ((Icc t₀ T ×ˢ Set.univ) ×ˢ Set.univ) :=
    fun q hq ↦ ⟨⟨hq.1.1, trivial⟩, trivial⟩
  exact ((continuousOn_hamiltonian hf).comp hproj.continuousOn hmaps).add continuousOn_const

/-- Continuity of the obstacle-truncated Hamiltonian `min a (hamiltonian f U D t x p + b)` on
`([t₀, T] × Ω) × (ℝ × ℝ^m)`. -/
theorem continuousOn_min_hamiltonian_add {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))}
    {D : Set (EuclideanSpace ℝ (Fin l))}
    {t₀ T C₁ C₂ : ℝ} (hf : IsGameDynamics f U D t₀ T C₁ C₂)
    (Ω : Set (EuclideanSpace ℝ (Fin m))) (a b : ℝ) :
    ContinuousOn
      (fun q : (ℝ × EuclideanSpace ℝ (Fin m)) × (ℝ × EuclideanSpace ℝ (Fin m)) ↦
        min a (hamiltonian f U D q.1.1 q.1.2 q.2.2 + b))
      ((Icc t₀ T ×ˢ Ω) ×ˢ Set.univ) := by
  have hmin : Continuous (fun p : ℝ × ℝ ↦ min p.1 p.2) := continuous_fst.min continuous_snd
  exact hmin.comp_continuousOn (continuousOn_const.prodMk (continuousOn_hamiltonian_add hf Ω b))

/-- Adjoint Lipschitz bound for `min a (hamiltonian f U D t x p + b)`. -/
theorem abs_min_hamiltonian_add_sub_le {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))}
    {D : Set (EuclideanSpace ℝ (Fin l))}
    {t₀ T C₁ C₂ : ℝ} (hf : IsGameDynamics f U D t₀ T C₁ C₂)
    (a b : ℝ) {t : ℝ} (ht : t ∈ Icc t₀ T) (x p₁ p₂ : EuclideanSpace ℝ (Fin m)) :
    |min a (hamiltonian f U D t x p₁ + b) - min a (hamiltonian f U D t x p₂ + b)| ≤
      C₁ * ‖p₁ - p₂‖ := by
  refine (abs_min_sub_min_le a _ _).trans ?_
  have heq : (hamiltonian f U D t x p₁ + b) - (hamiltonian f U D t x p₂ + b) =
      hamiltonian f U D t x p₁ - hamiltonian f U D t x p₂ := by ring
  rw [heq]
  exact abs_hamiltonian_sub_le hf ht x p₁ p₂

/-- Spatial modulus bound for `hamiltonian f U D t x p + b` suitable for HJ comparison. -/
theorem exists_modulus_hamiltonian_add {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))}
    {D : Set (EuclideanSpace ℝ (Fin l))}
    {t₀ T C₁ C₂ : ℝ} (hf : IsGameDynamics f U D t₀ T C₁ C₂)
    (Ω : Set (EuclideanSpace ℝ (Fin m))) (b : ℝ) (M : ℝ) (_ : 0 ≤ M) :
    ∃ ω : ℝ → ℝ, Tendsto ω (𝓝 0) (𝓝 0) ∧
      ∀ t ∈ Ioo t₀ T, ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ r : ℝ, |r| ≤ M → ∀ α : ℝ, 0 ≤ α →
        (hamiltonian f U D t x (α • (x - y)) + b) -
          (hamiltonian f U D t y (α • (x - y)) + b) ≤
          ω (α * ‖x - y‖ ^ 2 + ‖x - y‖) := by
  refine ⟨fun s ↦ C₂ * s, ?_, ?_⟩
  · have hc : Continuous (fun s : ℝ ↦ C₂ * s) := continuous_const.mul continuous_id
    simpa using hc.tendsto 0
  · intro t ht x _ y _ _ _ α hα
    have hsub := hamiltonian_sub_le_of_lip hf (Ioo_subset_Icc_self ht) x y hα
    have hnonneg : 0 ≤ C₂ * ‖x - y‖ := mul_nonneg hf.nonneg_lip (norm_nonneg _)
    linarith

/-- Spatial modulus bound for `min a (hamiltonian f U D t x p + b)` suitable for HJ comparison. -/
theorem exists_modulus_min_hamiltonian_add {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))}
    {D : Set (EuclideanSpace ℝ (Fin l))}
    {t₀ T C₁ C₂ : ℝ} (hf : IsGameDynamics f U D t₀ T C₁ C₂)
    (Ω : Set (EuclideanSpace ℝ (Fin m))) (a b : ℝ) (M : ℝ) (_ : 0 ≤ M) :
    ∃ ω : ℝ → ℝ, Tendsto ω (𝓝 0) (𝓝 0) ∧
      ∀ t ∈ Ioo t₀ T, ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ r : ℝ, |r| ≤ M → ∀ α : ℝ, 0 ≤ α →
        min a (hamiltonian f U D t x (α • (x - y)) + b) -
          min a (hamiltonian f U D t y (α • (x - y)) + b) ≤
          ω (α * ‖x - y‖ ^ 2 + ‖x - y‖) := by
  refine ⟨fun s ↦ C₂ * s, ?_, ?_⟩
  · have hc : Continuous (fun s : ℝ ↦ C₂ * s) := continuous_const.mul continuous_id
    simpa using hc.tendsto 0
  · intro t ht x _ y _ _ _ α hα
    have hsub := hamiltonian_sub_le_of_lip hf (Ioo_subset_Icc_self ht) x y hα
    have hM_nn : 0 ≤ C₂ * (α * ‖x - y‖ ^ 2 + ‖x - y‖) :=
      mul_nonneg hf.nonneg_lip (add_nonneg (mul_nonneg hα (sq_nonneg _)) (norm_nonneg _))
    refine min_sub_min_le_of_sub_le hM_nn ?_
    have hxy_nn : 0 ≤ C₂ * ‖x - y‖ := mul_nonneg hf.nonneg_lip (norm_nonneg _)
    linarith

end HamiltonianRegularity

/-! ### Section 2: Viscosity Subsolution and Supersolution Properties of `valueFun` -/

section ValueFunViscosity

private lemma touchesAbove_ball {m : ℕ} {t₀ T t : ℝ} {x₀ : EuclideanSpace ℝ (Fin m)}
    {u φ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ} (ht : t ∈ Ioo t₀ T)
    (htouch : TauCeti.PDE.TouchesEvoFromAboveOn (Ioo t₀ T) Set.univ u φ t x₀) :
    u t x₀ = φ t x₀ ∧ ∃ r > 0, ∀ q ∈ Metric.ball (t, x₀) r, u q.1 q.2 ≤ φ q.1 q.2 := by
  rw [TauCeti.PDE.touchesEvoFromAboveOn_iff] at htouch
  rcases htouch with ⟨_, _, heq, hle_nhds⟩
  have hopen : IsOpen (Ioo t₀ T ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin m)))) :=
    isOpen_Ioo.prod isOpen_univ
  rw [nhdsWithin_eq_nhds.mpr (hopen.mem_nhds ⟨ht, trivial⟩)] at hle_nhds
  exact ⟨heq, Metric.eventually_nhds_iff_ball.mp hle_nhds⟩

private lemma touchesBelow_ball {m : ℕ} {t₀ T t : ℝ} {x₀ : EuclideanSpace ℝ (Fin m)}
    {u φ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ} (ht : t ∈ Ioo t₀ T)
    (htouch : TauCeti.PDE.TouchesEvoFromBelowOn (Ioo t₀ T) Set.univ u φ t x₀) :
    u t x₀ = φ t x₀ ∧ ∃ r > 0, ∀ q ∈ Metric.ball (t, x₀) r, φ q.1 q.2 ≤ u q.1 q.2 := by
  obtain ⟨heq, r, hr_pos, hr_ball⟩ :=
    touchesAbove_ball ht (TauCeti.PDE.touchesEvoFromBelowOn_iff_neg.mp htouch)
  exact ⟨by linarith, r, hr_pos, fun q hq ↦ by linarith [hr_ball q hq]⟩

private lemma valueFun_subsol_at {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))}
    {D : Set (EuclideanSpace ℝ (Fin l))}
    {g : EuclideanSpace ℝ (Fin m) → ℝ}
    {t₀ T C₁ C₂ C_g : ℝ} (hf : IsGameDynamics f U D t₀ T C₁ C₂) (hg : IsTargetCost g C_g)
    (c : ℝ) {t : ℝ} (ht : t ∈ Ioo t₀ T) {x₀ : EuclideanSpace ℝ (Fin m)}
    {φ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ}
    (hφ : ContDiffAt ℝ 1 (Function.uncurry φ) (t, x₀))
    (htouch : TauCeti.PDE.TouchesEvoFromAboveOn (Ioo t₀ T) Set.univ
      (fun s y ↦ valueFun f U D g c s T y) φ t x₀) :
    0 ≤ deriv (fun r ↦ φ r x₀) t + hamiltonian f U D t x₀ (gradient (φ t) x₀) + c := by
  by_contra hlt
  push Not at hlt
  set θ : ℝ := -(deriv (fun r ↦ φ r x₀) t + hamiltonian f U D t x₀ (gradient (φ t) x₀) + c)
  have hθ : 0 < θ := by dsimp only [θ]; linarith
  have hle_neg :
      deriv (fun r ↦ φ r x₀) t + hamiltonian f U D t x₀ (gradient (φ t) x₀) + c ≤ -θ := by
    dsimp only [θ]; linarith
  obtain ⟨σ₀, hσ₀_pos, htest⟩ :=
    hamiltonianTest_upper_of_le hf c θ hθ (Ioo_subset_Icc_self ht) hφ hle_neg
  obtain ⟨heq, r, hr_pos, hr_ball⟩ := touchesAbove_ball ht htouch
  let σ : ℝ := min (σ₀ / 2) (min ((T - t) / 2) (r / (2 * (C₁ + 1))))
  have hσ_pos : 0 < σ := by
    refine lt_min (half_pos hσ₀_pos) (lt_min (half_pos (sub_pos.mpr ht.2)) ?_)
    exact div_pos hr_pos (by linarith [hf.nonneg_bound])
  have hσ_mem : σ ∈ Ioc 0 σ₀ := ⟨hσ_pos, (min_le_left _ _).trans (half_lt_self hσ₀_pos).le⟩
  have htσ_le : t + σ ≤ T := by
    have h1 : σ ≤ (T - t) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith [ht.2]
  have hσ_r : σ < r := by
    have h1 : σ ≤ r / (2 * (C₁ + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    have hden : (2 : ℝ) ≤ 2 * (C₁ + 1) := by linarith [hf.nonneg_bound]
    have h2 : r / (2 * (C₁ + 1)) ≤ r / 2 := div_le_div_of_nonneg_left hr_pos.le (by positivity) hden
    linarith [half_lt_self hr_pos]
  have hCσ_r : C₁ * σ < r := by
    have h1 : σ ≤ r / (2 * (C₁ + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    have hpos : 0 < 2 * (C₁ + 1) := by linarith [hf.nonneg_bound]
    have h2 : C₁ * σ ≤ C₁ * (r / (2 * (C₁ + 1))) :=
      mul_le_mul_of_nonneg_left h1 hf.nonneg_bound
    have h3 : C₁ * (r / (2 * (C₁ + 1))) < r := by
      rw [mul_div_assoc', div_lt_iff₀ hpos]
      nlinarith [hf.nonneg_bound]
    exact h2.trans_lt h3
  obtain ⟨β, hβ, hβ_ineq⟩ := htest σ hσ_mem htσ_le
  have htσ_mem : t + σ ∈ Icc t₀ T := ⟨by linarith [ht.1, hσ_pos], htσ_le⟩
  have hf_sub : IsGameDynamics f U D t (t + σ) C₁ C₂ :=
    hf.mono_interval (Ioo_subset_Icc_self ht) htσ_mem (by linarith)
  have hbell := bellmanOptimality hf hg c (Ioo_subset_Icc_self ht) hσ_pos.le htσ_le x₀
  let stepQ : (ℝ → EuclideanSpace ℝ (Fin k)) → ℝ := fun u ↦
    min
      (valueFun f U D g c (t + σ) T (caratheodoryTraj f t x₀ u (β u) (t + σ) (t + σ)) +
        ∫ _ in t..(t + σ), c)
      (sInf (trajCost f g c t (t + σ) x₀ u (β u) '' Icc t (t + σ)))
  let W_u : Set ℝ := {q | ∃ u, IsControlOn U t (t + σ) u ∧ q = stepQ u}
  have hW_ne : W_u.Nonempty := by
    obtain ⟨u₀, hu₀⟩ := hf.nonempty_U
    exact ⟨_, _, isControlOn_const hu₀, rfl⟩
  have hsup_le : sSup W_u ≤ valueFun f U D g c t T x₀ - θ * σ / 2 := by
    refine csSup_le hW_ne ?_
    rintro _ ⟨u, hu, rfl⟩
    refine (min_le_left _ _).trans ?_
    have hd : IsDisturbanceOn D t (t + σ) (β u) := (isNonanticipative_iff.mp hβ).1 u hu
    let y : EuclideanSpace ℝ (Fin m) := caratheodoryTraj f t x₀ u (β u) (t + σ) (t + σ)
    have hy_norm : ‖y - x₀‖ ≤ C₁ * σ := by
      have h1 := norm_caratheodoryTraj_sub_init_le hf_sub hu hd x₀ (right_mem_Icc.mpr (by linarith))
      simpa [y] using h1
    have hdist : dist (t + σ, y) (t, x₀) < r := by
      rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm, add_sub_cancel_left, abs_of_pos hσ_pos]
      exact max_lt hσ_r (hy_norm.trans_lt hCσ_r)
    have hV_le_φ : valueFun f U D g c (t + σ) T y ≤ φ (t + σ) y := hr_ball (t + σ, y) hdist
    have hφ_ineq := hβ_ineq u hu
    linarith [hV_le_φ, hφ_ineq, heq]
  have hW_below : BddBelow
      {r | ∃ β', IsNonanticipative U D t (t + σ) β' ∧
        r = sSup {q | ∃ u, IsControlOn U t (t + σ) u ∧
          q = min
            (valueFun f U D g c (t + σ) T
                (caratheodoryTraj f t x₀ u (β' u) (t + σ) (t + σ)) +
              ∫ _ in t..(t + σ), c)
            (sInf (trajCost f g c t (t + σ) x₀ u (β' u) '' Icc t (t + σ)))}} := by
    obtain ⟨u₀, hu₀⟩ := hf.nonempty_U
    refine ⟨-(|c| * (T - t) + C_g), ?_⟩
    rintro _ ⟨β', _, rfl⟩
    let W'_u : Set ℝ := {q | ∃ u, IsControlOn U t (t + σ) u ∧
      q = min
        (valueFun f U D g c (t + σ) T (caratheodoryTraj f t x₀ u (β' u) (t + σ) (t + σ)) +
          ∫ _ in t..(t + σ), c)
        (sInf (trajCost f g c t (t + σ) x₀ u (β' u) '' Icc t (t + σ)))}
    have hbdd' : BddAbove W'_u := by
      refine ⟨|c| * (T - t) + C_g, ?_⟩
      rintro _ ⟨u, _, rfl⟩
      refine (min_le_left _ _).trans ?_
      rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left, mul_comm]
      have hv :=
        (abs_le.mp (abs_valueFun_le hf hg c htσ_le
          (caratheodoryTraj f t x₀ u (β' u) (t + σ) (t + σ)))).2
      have hcs : c * σ ≤ |c| * σ := (le_abs_self _).trans (by rw [abs_mul, abs_of_nonneg hσ_pos.le])
      linarith
    have hmem' : min
        (valueFun f U D g c (t + σ) T
            (caratheodoryTraj f t x₀ (fun _ ↦ u₀) (β' (fun _ ↦ u₀)) (t + σ) (t + σ)) +
          ∫ _ in t..(t + σ), c)
        (sInf (trajCost f g c t (t + σ) x₀ (fun _ ↦ u₀) (β' (fun _ ↦ u₀)) '' Icc t (t + σ))) ∈
        W'_u := ⟨_, isControlOn_const hu₀, rfl⟩
    refine le_trans ?_ (le_csSup hbdd' hmem')
    refine le_min ?_ ?_
    · rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left, mul_comm]
      have hv :=
        (abs_le.mp (abs_valueFun_le hf hg c htσ_le
          (caratheodoryTraj f t x₀ (fun _ ↦ u₀) (β' (fun _ ↦ u₀)) (t + σ) (t + σ)))).1
      have hcs : -(|c| * σ) ≤ c * σ := by
        have h := (abs_le.mp (le_rfl : |c * σ| ≤ |c * σ|)).1
        rw [abs_mul, abs_of_nonneg hσ_pos.le] at h
        exact h
      linarith
    · rw [← playerCost_def]
      have hpc :=
        (abs_le.mp (abs_playerCost_le f hg c (by linarith : t ≤ t + σ) x₀
          (fun _ ↦ u₀) (β' (fun _ ↦ u₀)))).1
      have h1 : t + σ - t ≤ T - t := by linarith
      linarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg c)]
  have hV_le_inf : valueFun f U D g c t T x₀ ≤ sSup W_u := by
    rw [hbell]
    exact csInf_le hW_below ⟨β, hβ, rfl⟩
  have hpos_eps : 0 < θ * σ / 2 := by positivity
  linarith

/-- Unconditional backward Hamilton–Jacobi viscosity subsolution property of `valueFun`
for the shifted Hamiltonian `hamiltonian f U D t x p + c` on `(t₀, T) × ℝ^m`. -/
theorem valueFun_isBackwardHJSubsolutionOn_add {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))}
    {D : Set (EuclideanSpace ℝ (Fin l))}
    {g : EuclideanSpace ℝ (Fin m) → ℝ}
    {t₀ T C₁ C₂ C_g : ℝ} (hf : IsGameDynamics f U D t₀ T C₁ C₂) (hg : IsTargetCost g C_g)
    (c : ℝ) :
    TauCeti.PDE.IsBackwardHJSubsolutionOn
      (fun t x _ p ↦ hamiltonian f U D t x p + c)
      (Ioo t₀ T) Set.univ (fun t x ↦ valueFun f U D g c t T x) := by
  rw [TauCeti.PDE.isBackwardHJSubsolutionOn_iff]
  intro t x₀ φ hφ htouch
  have ht := (TauCeti.PDE.touchesEvoFromAboveOn_iff.mp htouch).1
  linarith [valueFun_subsol_at hf hg c ht hφ htouch]

/-- Pointwise backward Hamilton–Jacobi supersolution inequality for `valueFun` at any interior
point `(t, x₀)` strictly below the obstacle `g x₀`. -/
theorem valueFun_supersol_at_lt {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))}
    {D : Set (EuclideanSpace ℝ (Fin l))}
    {g : EuclideanSpace ℝ (Fin m) → ℝ}
    {t₀ T C₁ C₂ C_g : ℝ} (hf : IsGameDynamics f U D t₀ T C₁ C₂) (hg : IsTargetCost g C_g)
    (c : ℝ) {t : ℝ} (ht : t ∈ Ioo t₀ T) {x₀ : EuclideanSpace ℝ (Fin m)}
    (hlt_obs : valueFun f U D g c t T x₀ < g x₀)
    {φ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ}
    (hφ : ContDiffAt ℝ 1 (Function.uncurry φ) (t, x₀))
    (htouch : TauCeti.PDE.TouchesEvoFromBelowOn (Ioo t₀ T) Set.univ
      (fun s y ↦ valueFun f U D g c s T y) φ t x₀) :
    deriv (fun r ↦ φ r x₀) t + hamiltonian f U D t x₀ (gradient (φ t) x₀) + c ≤ 0 := by
  by_contra hgt
  push Not at hgt
  set θ : ℝ := deriv (fun r ↦ φ r x₀) t + hamiltonian f U D t x₀ (gradient (φ t) x₀) + c
  have hθ : 0 < θ := hgt
  have hge : θ ≤ deriv (fun r ↦ φ r x₀) t + hamiltonian f U D t x₀ (gradient (φ t) x₀) + c :=
    le_rfl
  obtain ⟨σ₀, hσ₀_pos, htest⟩ :=
    hamiltonianTest_lower_of_ge hf c θ hθ (Ioo_subset_Icc_self ht) hφ hge
  obtain ⟨heq, r, hr_pos, hr_ball⟩ := touchesBelow_ball ht htouch
  set δg : ℝ := (g x₀ - valueFun f U D g c t T x₀) / 2
  have hδg_pos : 0 < δg := by dsimp only [δg]; linarith
  let Lc : ℝ := C_g * C₁ + |c| + 1
  have hLc_pos : 0 < Lc := by
    have h1 : 0 ≤ C_g * C₁ := mul_nonneg hg.nonneg hf.nonneg_bound
    have h2 : 0 ≤ |c| := abs_nonneg c
    dsimp only [Lc]
    linarith
  let σ : ℝ := min (σ₀ / 2) (min ((T - t) / 2) (min (r / (2 * (C₁ + 1))) (δg / Lc)))
  have hσ_pos : 0 < σ := by
    refine lt_min (half_pos hσ₀_pos)
      (lt_min (half_pos (sub_pos.mpr ht.2)) (lt_min ?_ (div_pos hδg_pos hLc_pos)))
    exact div_pos hr_pos (by linarith [hf.nonneg_bound])
  have hσ_mem : σ ∈ Ioc 0 σ₀ := ⟨hσ_pos, (min_le_left _ _).trans (half_lt_self hσ₀_pos).le⟩
  have htσ_le : t + σ ≤ T := by
    have h1 : σ ≤ (T - t) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith [ht.2]
  have hσ_r : σ < r := by
    have h1 : σ ≤ r / (2 * (C₁ + 1)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hden : (2 : ℝ) ≤ 2 * (C₁ + 1) := by linarith [hf.nonneg_bound]
    have h2 : r / (2 * (C₁ + 1)) ≤ r / 2 := div_le_div_of_nonneg_left hr_pos.le (by positivity) hden
    linarith [half_lt_self hr_pos]
  have hCσ_r : C₁ * σ < r := by
    have h1 : σ ≤ r / (2 * (C₁ + 1)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hpos : 0 < 2 * (C₁ + 1) := by linarith [hf.nonneg_bound]
    have h2 : C₁ * σ ≤ C₁ * (r / (2 * (C₁ + 1))) :=
      mul_le_mul_of_nonneg_left h1 hf.nonneg_bound
    have h3 : C₁ * (r / (2 * (C₁ + 1))) < r := by
      rw [mul_div_assoc', div_lt_iff₀ hpos]
      nlinarith [hf.nonneg_bound]
    exact h2.trans_lt h3
  have hLcσ : (C_g * C₁ + |c|) * σ ≤ δg := by
    have h1 : σ ≤ δg / Lc := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have h2 : Lc * σ ≤ δg := by
      rw [mul_comm]
      exact (le_div_iff₀ hLc_pos).mp h1
    have h3 : (C_g * C₁ + |c|) * σ ≤ Lc * σ := by
      dsimp only [Lc]; nlinarith [hσ_pos.le]
    exact h3.trans h2
  obtain ⟨u, hu, hu_ineq⟩ := htest σ hσ_mem htσ_le
  have htσ_mem : t + σ ∈ Icc t₀ T := ⟨by linarith [ht.1, hσ_pos], htσ_le⟩
  have hf_sub : IsGameDynamics f U D t (t + σ) C₁ C₂ :=
    hf.mono_interval (Ioo_subset_Icc_self ht) htσ_mem (by linarith)
  have hbell := bellmanOptimality hf hg c (Ioo_subset_Icc_self ht) hσ_pos.le htσ_le x₀
  let η : ℝ := min (θ * σ / 2) δg
  have hη_pos : 0 < η := lt_min (by positivity) hδg_pos
  let W_set : Set ℝ :=
    {r | ∃ β, IsNonanticipative U D t (t + σ) β ∧
      r = sSup {q | ∃ u', IsControlOn U t (t + σ) u' ∧
        q = min
          (valueFun f U D g c (t + σ) T
              (caratheodoryTraj f t x₀ u' (β u') (t + σ) (t + σ)) +
            ∫ _ in t..(t + σ), c)
          (sInf (trajCost f g c t (t + σ) x₀ u' (β u') '' Icc t (t + σ)))}}
  have hW_ne : W_set.Nonempty := by
    obtain ⟨d₀, hd₀⟩ := hf.nonempty_D
    exact ⟨_, _, isNonanticipative_const hd₀, rfl⟩
  have hinf_ge : valueFun f U D g c t T x₀ + η ≤ sInf W_set := by
    refine le_csInf hW_ne ?_
    rintro _ ⟨β, hβ, rfl⟩
    let W_u : Set ℝ := {q | ∃ u', IsControlOn U t (t + σ) u' ∧
      q = min
        (valueFun f U D g c (t + σ) T (caratheodoryTraj f t x₀ u' (β u') (t + σ) (t + σ)) +
          ∫ _ in t..(t + σ), c)
        (sInf (trajCost f g c t (t + σ) x₀ u' (β u') '' Icc t (t + σ)))}
    have hWu_above : BddAbove W_u := by
      refine ⟨|c| * (T - t) + C_g, ?_⟩
      rintro _ ⟨u', _, rfl⟩
      refine (min_le_left _ _).trans ?_
      rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left, mul_comm]
      have hv :=
        (abs_le.mp (abs_valueFun_le hf hg c htσ_le
          (caratheodoryTraj f t x₀ u' (β u') (t + σ) (t + σ)))).2
      have hcs : c * σ ≤ |c| * σ := (le_abs_self _).trans (by rw [abs_mul, abs_of_nonneg hσ_pos.le])
      linarith
    refine le_trans ?_ (le_csSup hWu_above ⟨u, hu, rfl⟩)
    refine le_min ?_ ?_
    · have hd : IsDisturbanceOn D t (t + σ) (β u) := (isNonanticipative_iff.mp hβ).1 u hu
      let y : EuclideanSpace ℝ (Fin m) := caratheodoryTraj f t x₀ u (β u) (t + σ) (t + σ)
      have hy_norm : ‖y - x₀‖ ≤ C₁ * σ := by
        have h1 := norm_caratheodoryTraj_sub_init_le hf_sub hu hd x₀
          (right_mem_Icc.mpr (by linarith))
        simpa [y] using h1
      have hdist : dist (t + σ, y) (t, x₀) < r := by
        rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm, add_sub_cancel_left, abs_of_pos hσ_pos]
        exact max_lt hσ_r (hy_norm.trans_lt hCσ_r)
      have hφ_le_V : φ (t + σ) y ≤ valueFun f U D g c (t + σ) T y := hr_ball (t + σ, y) hdist
      have hφ_ineq := hu_ineq β hβ
      have hη_le : η ≤ θ * σ / 2 := min_le_left _ _
      linarith [hφ_le_V, hφ_ineq, heq, hη_le]
    · have hd : IsDisturbanceOn D t (t + σ) (β u) := (isNonanticipative_iff.mp hβ).1 u hu
      refine le_csInf (Set.Nonempty.image _ ⟨t, left_mem_Icc.mpr (by linarith)⟩) ?_
      rintro _ ⟨τ, hτ, rfl⟩
      rw [trajCost_def]
      have htraj_norm : ‖caratheodoryTraj f t x₀ u (β u) (t + σ) τ - x₀‖ ≤ C₁ * σ := by
        have h1 := norm_caratheodoryTraj_sub_init_le hf_sub hu hd x₀ hτ
        have h2 : C₁ * (τ - t) ≤ C₁ * σ :=
          mul_le_mul_of_nonneg_left (by linarith [hτ.2]) hf.nonneg_bound
        exact h1.trans h2
      have hcg_le : g x₀ - g (caratheodoryTraj f t x₀ u (β u) (t + σ) τ) ≤ C_g * (C₁ * σ) := by
        refine (le_abs_self _).trans ((hg.lip_le x₀ _).trans ?_)
        rw [norm_sub_rev]
        exact mul_le_mul_of_nonneg_left htraj_norm hg.nonneg
      have hcτ : -(c * (τ - t)) ≤ |c| * σ := by
        have h1 : |c * (τ - t)| = |c| * (τ - t) := by
          rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hτ.1)]
        have h2 : -(c * (τ - t)) ≤ |c * (τ - t)| := neg_le_abs _
        have h3 : |c| * (τ - t) ≤ |c| * σ :=
          mul_le_mul_of_nonneg_left (by linarith [hτ.2]) (abs_nonneg c)
        linarith
      have hη_le : η ≤ δg := min_le_right _ _
      dsimp only [δg] at hLcσ hη_le ⊢
      linarith [hcg_le, hcτ, hLcσ, hη_le]
  rw [← hbell] at hinf_ge
  linarith

/-- Unconditional backward Hamilton–Jacobi supersolution property of `valueFun` on any open
space-time domain `I ×ˢ Ω` with `I ⊆ Ioo t₀ T` where `valueFun` lies strictly below `g`. -/
theorem valueFun_isBackwardHJSupersolutionOn_add_of_lt {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))}
    {D : Set (EuclideanSpace ℝ (Fin l))}
    {g : EuclideanSpace ℝ (Fin m) → ℝ}
    {t₀ T C₁ C₂ C_g : ℝ} (hf : IsGameDynamics f U D t₀ T C₁ C₂) (hg : IsTargetCost g C_g)
    (c : ℝ) {I : Set ℝ} {Ω : Set (EuclideanSpace ℝ (Fin m))}
    (hIΩ : IsOpen (I ×ˢ Ω)) (hI : I ⊆ Ioo t₀ T)
    (hlt : ∀ t ∈ I, ∀ x ∈ Ω, valueFun f U D g c t T x < g x) :
    TauCeti.PDE.IsBackwardHJSupersolutionOn
      (fun t x _ p ↦ hamiltonian f U D t x p + c)
      I Ω (fun t x ↦ valueFun f U D g c t T x) := by
  rw [TauCeti.PDE.isBackwardHJSupersolutionOn_iff]
  intro t x₀ φ hφ htouch
  rw [TauCeti.PDE.touchesEvoFromBelowOn_iff] at htouch
  rcases htouch with ⟨ht, hx₀, heq, hle_nhds⟩
  rw [nhdsWithin_eq_nhds.mpr (hIΩ.mem_nhds ⟨ht, hx₀⟩)] at hle_nhds
  have htouch_univ : TauCeti.PDE.TouchesEvoFromBelowOn (Ioo t₀ T) Set.univ
      (fun s y ↦ valueFun f U D g c s T y) φ t x₀ :=
    TauCeti.PDE.touchesEvoFromBelowOn_iff.mpr
      ⟨hI ht, trivial, heq, hle_nhds.filter_mono nhdsWithin_le_nhds⟩
  linarith [valueFun_supersol_at_lt hf hg c (hI ht) (hlt t ht x₀ hx₀) hφ htouch_univ]

/-- Unconditional backward obstacle Hamilton–Jacobi viscosity solution property of `valueFun`
with obstacle `g` on `(t₀, T) × ℝ^m`. -/
theorem valueFun_isBackwardObstacleHJSolutionOn {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))}
    {D : Set (EuclideanSpace ℝ (Fin l))}
    {g : EuclideanSpace ℝ (Fin m) → ℝ}
    {t₀ T C₁ C₂ C_g : ℝ} (hf : IsGameDynamics f U D t₀ T C₁ C₂) (hg : IsTargetCost g C_g)
    (c : ℝ) :
    IsBackwardObstacleHJSolutionOn
      (fun t x _ p ↦ hamiltonian f U D t x p + c) g
      (Ioo t₀ T) Set.univ (fun t x ↦ valueFun f U D g c t T x) := by
  rw [isBackwardObstacleHJSolutionOn_iff, isBackwardObstacleHJSubsolutionOn_iff,
    isBackwardObstacleHJSupersolutionOn_iff]
  refine ⟨⟨fun t ht x _ ↦ valueFun_le_target hf hg c (Ioo_subset_Icc_self ht) x,
      valueFun_isBackwardHJSubsolutionOn_add hf hg c⟩,
    fun t x₀ φ hφ htouch hlt_obs ↦ ?_⟩
  have ht := (TauCeti.PDE.touchesEvoFromBelowOn_iff.mp htouch).1
  rw [← add_assoc]
  exact valueFun_supersol_at_lt hf hg c ht hlt_obs hφ htouch

/-- Unconditional uniqueness of `valueFun` as a bounded continuous backward obstacle
Hamilton–Jacobi viscosity solution on `[t₀, T] × ℝ^m`. -/
theorem valueFun_eq_of_isBackwardObstacleHJSolutionOn {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))}
    {D : Set (EuclideanSpace ℝ (Fin l))}
    {g : EuclideanSpace ℝ (Fin m) → ℝ}
    {t₀ T C₁ C₂ C_g : ℝ} (ht₀T : t₀ < T)
    (hf : IsGameDynamics f U D t₀ T C₁ C₂) (hg : IsTargetCost g C_g)
    (c : ℝ) {M_bd : ℝ} (hM_bd : 0 ≤ M_bd)
    {w : ℝ → EuclideanSpace ℝ (Fin m) → ℝ}
    (hw_cont : ContinuousOn (Function.uncurry w) (Icc t₀ T ×ˢ Set.univ))
    (hw_bd : ∀ t ∈ Icc t₀ T, ∀ x, |w t x| ≤ M_bd)
    (hw_sol : IsBackwardObstacleHJSolutionOn
      (fun t x _ p ↦ hamiltonian f U D t x p + c) g (Ioo t₀ T) Set.univ w)
    (hw_term : ∀ x, w T x = g x) :
    ∀ t ∈ Icc t₀ T, ∀ x, w t x = valueFun f U D g c t T x := by
  let M : ℝ := max M_bd (|c| * (T - t₀) + C_g)
  have hM : 0 ≤ M := le_max_of_le_left hM_bd
  have hV_bd : ∀ t ∈ Icc t₀ T, ∀ x, |valueFun f U D g c t T x| ≤ M := fun t ht x ↦ by
    have h1 := abs_valueFun_le hf hg c ht.2 x
    have h2 : |c| * (T - t) ≤ |c| * (T - t₀) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_left ht.1 T) (abs_nonneg c)
    exact (h1.trans (by linarith)).trans (le_max_right _ _)
  have hF_speed : ∀ t ∈ Ioo t₀ T, ∀ (x : EuclideanSpace ℝ (Fin m)) (_ : ℝ)
      (p₁ p₂ : EuclideanSpace ℝ (Fin m)),
      |(hamiltonian f U D t x p₁ + c) - (hamiltonian f U D t x p₂ + c)| ≤
        C₁ * ‖p₁ - p₂‖ := fun t ht x _ p₁ p₂ ↦ by
    rw [show (hamiltonian f U D t x p₁ + c) - (hamiltonian f U D t x p₂ + c) =
      hamiltonian f U D t x p₁ - hamiltonian f U D t x p₂ by ring]
    exact abs_hamiltonian_sub_le hf (Ioo_subset_Icc_self ht) x p₁ p₂
  have hF_mod : ∀ K : ℝ, 0 ≤ K → ∃ ω : ℝ → ℝ, Tendsto ω (𝓝 0) (𝓝 0) ∧
      ∀ t ∈ Ioo t₀ T, ∀ (x y : EuclideanSpace ℝ (Fin m)) (r : ℝ), |r| ≤ K →
        ∀ α : ℝ, 0 ≤ α →
        (hamiltonian f U D t x (α • (x - y)) + c) -
          (hamiltonian f U D t y (α • (x - y)) + c) ≤
          ω (α * ‖x - y‖ ^ 2 + ‖x - y‖) := fun K hK ↦ by
    obtain ⟨ω, hω1, hω2⟩ := exists_modulus_hamiltonian_add hf Set.univ c K hK
    exact ⟨ω, hω1, fun t ht x y r hr α hα ↦ hω2 t ht x trivial y trivial r hr α hα⟩
  exact eq_of_isBackwardObstacleHJSolutionOn ht₀T hf.nonneg_bound hM hg.continuous
    hw_cont (continuousOn_valueFun hf hg c)
    (fun t ht x ↦ (hw_bd t ht x).trans (le_max_left _ _)) hV_bd
    hw_sol (valueFun_isBackwardObstacleHJSolutionOn hf hg c)
    (fun x ↦ (hw_term x).trans (valueFun_terminal hf c x).symm)
    (continuousOn_hamiltonian_add hf Set.univ c) (fun _ _ _ _ _ _ _ ↦ le_rfl)
    hF_speed hF_mod

end ValueFunViscosity

/-! ### Section 3: Autonomous HJB Solution for `valueFunStar` and Partial Cases -/

section AutonomousAndMinPDE

private lemma deriv_time_nonneg_of_touches_valueFun {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))}
    {D : Set (EuclideanSpace ℝ (Fin l))}
    {g : EuclideanSpace ℝ (Fin m) → ℝ}
    {t₀ T C₁ C₂ C_g : ℝ} (haut : IsAutonomousGame f)
    (hf : IsGameDynamics f U D t₀ T C₁ C₂) (hg : IsTargetCost g C_g)
    (c : ℝ) {t : ℝ} (ht : t ∈ Ioo t₀ T) {x₀ : EuclideanSpace ℝ (Fin m)}
    {φ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ}
    (hφ : ContDiffAt ℝ 1 (Function.uncurry φ) (t, x₀))
    (htouch : TauCeti.PDE.TouchesEvoFromAboveOn (Ioo t₀ T) Set.univ
      (fun s y ↦ valueFun f U D g c s T y) φ t x₀) :
    0 ≤ deriv (fun r ↦ φ r x₀) t := by
  obtain ⟨heq, r, hr_pos, hr_ball⟩ := touchesAbove_ball ht htouch
  have hdiff_t : DifferentiableAt ℝ (fun τ ↦ φ τ x₀) t := by
    have h1 := hφ.differentiableAt one_ne_zero
    have hline : DifferentiableAt ℝ (fun τ : ℝ ↦ (τ, x₀)) t :=
      (differentiableAt_id (𝕜 := ℝ)).prodMk (differentiableAt_const x₀)
    simpa [Function.comp_def] using h1.comp t hline
  have htend : Tendsto (fun σ : ℝ ↦ σ⁻¹ * (φ (t + σ) x₀ - φ t x₀)) (𝓝[>] 0)
      (𝓝 (deriv (fun τ ↦ φ τ x₀) t)) := by
    have h0 := hdiff_t.hasDerivAt.tendsto_slope_zero_right
    simpa only [smul_eq_mul] using h0
  have hev : ∀ᶠ σ in 𝓝[>] (0 : ℝ), 0 ≤ σ⁻¹ * (φ (t + σ) x₀ - φ t x₀) := by
    have hmem : Ioo (0 : ℝ) (min r (T - t)) ∈ 𝓝[>] (0 : ℝ) :=
      Ioo_mem_nhdsGT (lt_min hr_pos (sub_pos.mpr ht.2))
    filter_upwards [hmem] with σ hσ
    have hσ_pos : 0 < σ := hσ.1
    have hσ_r : σ < r := hσ.2.trans_le (min_le_left _ _)
    have htσ_T : t + σ ≤ T := by linarith [hσ.2.trans_le (min_le_right _ _)]
    have hdist : dist (t + σ, x₀) (t, x₀) < r := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq, add_sub_cancel_left, abs_of_pos hσ_pos]
      exact max_lt hσ_r hr_pos
    have hV_le : valueFun f U D g c (t + σ) T x₀ ≤ φ (t + σ) x₀ := hr_ball (t + σ, x₀) hdist
    have hmono := valueFun_mono_time_of_autonomous haut hf hg c (Ioo_subset_Icc_self ht)
      hσ_pos.le htσ_T x₀
    have hsub_nn : 0 ≤ φ (t + σ) x₀ - φ t x₀ := by linarith [hV_le, hmono, heq]
    exact mul_nonneg (inv_nonneg.mpr hσ_pos.le) hsub_nn
  exact ge_of_tendsto htend hev

private lemma deriv_time_eq_zero_of_touches_below_eq_target {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))}
    {D : Set (EuclideanSpace ℝ (Fin l))}
    {g : EuclideanSpace ℝ (Fin m) → ℝ}
    {t₀ T C₁ C₂ C_g : ℝ} (hf : IsGameDynamics f U D t₀ T C₁ C₂) (hg : IsTargetCost g C_g)
    (c : ℝ) {t : ℝ} (ht : t ∈ Ioo t₀ T) {x₀ : EuclideanSpace ℝ (Fin m)}
    (heq_g : valueFun f U D g c t T x₀ = g x₀)
    {φ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ}
    (htouch : TauCeti.PDE.TouchesEvoFromBelowOn (Ioo t₀ T) Set.univ
      (fun s y ↦ valueFun f U D g c s T y) φ t x₀) :
    deriv (fun r ↦ φ r x₀) t = 0 := by
  obtain ⟨heq, r, hr_pos, hr_ball⟩ := touchesBelow_ball ht htouch
  have hmax : IsLocalMax (fun r' ↦ φ r' x₀) t := by
    have hnhds : Ioo (max t₀ (t - r)) (min T (t + r)) ∈ 𝓝 t :=
      Ioo_mem_nhds (max_lt ht.1 (by linarith)) (lt_min ht.2 (by linarith))
    refine Filter.eventually_of_mem hnhds fun s hs ↦ ?_
    have hs_Icc : s ∈ Icc t₀ T := ⟨(le_max_left _ _).trans hs.1.le, hs.2.le.trans (min_le_left _ _)⟩
    have hdist : dist (s, x₀) (t, x₀) < r := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq]
      refine max_lt (abs_lt.mpr ⟨by linarith [(le_max_right _ _).trans_lt hs.1],
        by linarith [hs.2.trans_le (min_le_right _ _)]⟩) hr_pos
    have h1 : φ s x₀ ≤ valueFun f U D g c s T x₀ := hr_ball (s, x₀) hdist
    have h2 : valueFun f U D g c s T x₀ ≤ g x₀ := valueFun_le_target hf hg c hs_Icc x₀
    linarith [h1, h2, heq_g, heq]
  exact hmax.deriv_eq_zero

/-- Under autonomous game dynamics, `valueFunStar` (`V^*`) is a backward Hamilton–Jacobi viscosity
solution of $\partial_t V^* + \min\{0, \mathcal{H}(t, x, \nabla_x V^*)\} = 0$ on `(t₀, T) × ℝ^m`
(`\eqref{eq_hjb_Pde_star}`). -/
theorem valueFunStar_isBackwardHJSolutionOn {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))}
    {D : Set (EuclideanSpace ℝ (Fin l))}
    {g : EuclideanSpace ℝ (Fin m) → ℝ}
    {t₀ T C₁ C₂ C_g : ℝ} (haut : IsAutonomousGame f)
    (hf : IsGameDynamics f U D t₀ T C₁ C₂) (hg : IsTargetCost g C_g) :
    TauCeti.PDE.IsBackwardHJSolutionOn
      (fun t x _ p ↦ min 0 (hamiltonian f U D t x p))
      (Ioo t₀ T) Set.univ (fun t x ↦ valueFunStar f U D g t T x) := by
  have heq_fun : (fun t x ↦ valueFunStar f U D g t T x) = fun t x ↦ valueFun f U D g 0 t T x := by
    ext t x; exact valueFunStar_def f U D g t T x
  rw [heq_fun, TauCeti.PDE.isBackwardHJSolutionOn_iff]
  refine ⟨?_, ?_⟩
  · rw [TauCeti.PDE.isBackwardHJSubsolutionOn_iff]
    intro t x₀ φ hφ htouch
    have ht := (TauCeti.PDE.touchesEvoFromAboveOn_iff.mp htouch).1
    have hdt := deriv_time_nonneg_of_touches_valueFun haut hf hg 0 ht hφ htouch
    have hH := valueFun_subsol_at hf hg 0 ht hφ htouch
    rw [add_zero] at hH
    rw [add_min, add_zero]
    exact le_min hdt hH
  · rw [TauCeti.PDE.isBackwardHJSupersolutionOn_iff]
    intro t x₀ φ hφ htouch
    have ht := (TauCeti.PDE.touchesEvoFromBelowOn_iff.mp htouch).1
    have hobs := valueFun_le_target hf hg 0 (Ioo_subset_Icc_self ht) x₀
    rcases eq_or_lt_of_le hobs with heq_g | hlt_g
    · have hdt := deriv_time_eq_zero_of_touches_below_eq_target hf hg 0 ht heq_g htouch
      rw [hdt, zero_add]
      exact min_le_left _ _
    · have hH := valueFun_supersol_at_lt hf hg 0 ht hlt_g hφ htouch
      rw [add_min]
      exact (min_le_right _ _).trans (by linarith)

/-- Uniqueness of `valueFunStar` as a continuous backward Hamilton–Jacobi viscosity solution of
$\partial_t w + \min\{0, \mathcal{H}(t, x, \nabla_x w)\} = 0$ with terminal condition
`w T x = g x` under autonomous game dynamics (`\eqref{eq_hjb_Pde_star}`). -/
theorem valueFunStar_eq_of_isBackwardHJSolutionOn {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))}
    {D : Set (EuclideanSpace ℝ (Fin l))}
    {g : EuclideanSpace ℝ (Fin m) → ℝ}
    {t₀ T C₁ C₂ C_g : ℝ} (ht₀T : t₀ < T) (haut : IsAutonomousGame f)
    (hf : IsGameDynamics f U D t₀ T C₁ C₂) (hg : IsTargetCost g C_g)
    {w : ℝ → EuclideanSpace ℝ (Fin m) → ℝ}
    (hw_cont : ContinuousOn (Function.uncurry w) (Icc t₀ T ×ˢ Set.univ))
    (hw_sol : TauCeti.PDE.IsBackwardHJSolutionOn
      (fun t x _ p ↦ min 0 (hamiltonian f U D t x p)) (Ioo t₀ T) Set.univ w)
    (hw_term : ∀ x, w T x = g x) :
    ∀ t ∈ Icc t₀ T, ∀ x, w t x = valueFunStar f U D g t T x := by
  have hF_cont : ContinuousOn
      (fun q : (ℝ × EuclideanSpace ℝ (Fin m)) × (ℝ × EuclideanSpace ℝ (Fin m)) ↦
        min 0 (hamiltonian f U D q.1.1 q.1.2 q.2.2))
      ((Icc t₀ T ×ˢ Set.univ) ×ˢ Set.univ) := by
    simpa only [add_zero] using continuousOn_min_hamiltonian_add hf Set.univ 0 0
  have hF_speed : ∀ t ∈ Ioo t₀ T, ∀ (x : EuclideanSpace ℝ (Fin m)) (_ : ℝ)
      (p₁ p₂ : EuclideanSpace ℝ (Fin m)),
      |min 0 (hamiltonian f U D t x p₁) - min 0 (hamiltonian f U D t x p₂)| ≤
        C₁ * ‖p₁ - p₂‖ := fun t ht x _ p₁ p₂ ↦ by
    simpa only [add_zero] using
      abs_min_hamiltonian_add_sub_le hf 0 0 (Ioo_subset_Icc_self ht) x p₁ p₂
  have hF_mod : ∀ M : ℝ, 0 ≤ M → ∃ ω : ℝ → ℝ, Tendsto ω (𝓝 0) (𝓝 0) ∧
      ∀ t ∈ Ioo t₀ T, ∀ (x y : EuclideanSpace ℝ (Fin m)) (r : ℝ), |r| ≤ M →
        ∀ α : ℝ, 0 ≤ α →
        min 0 (hamiltonian f U D t x (α • (x - y))) -
          min 0 (hamiltonian f U D t y (α • (x - y))) ≤
          ω (α * ‖x - y‖ ^ 2 + ‖x - y‖) := fun M hM ↦ by
    obtain ⟨ω, hω1, hω2⟩ := exists_modulus_min_hamiltonian_add hf Set.univ 0 0 M hM
    exact ⟨ω, hω1, fun t ht x y r hr α hα ↦ by
      simpa only [add_zero] using hω2 t ht x trivial y trivial r hr α hα⟩
  have hV_term : ∀ x, valueFunStar f U D g T T x = g x := fun x ↦ by
    rw [valueFunStar_def, valueFun_terminal hf 0 x]
  exact TauCeti.PDE.eq_of_isBackwardHJSolutionOn ht₀T hf.nonneg_bound hw_cont
    (continuousOn_valueFunStar hf hg) hw_sol (valueFunStar_isBackwardHJSolutionOn haut hf hg)
    (fun x ↦ (hw_term x).trans (hV_term x).symm) hF_cont (fun _ _ _ _ _ _ _ ↦ le_rfl)
    hF_speed hF_mod

/-- Under autonomous dynamics and `0 ≤ ε₂`, `upperValueFun` (`\overline{V}`) is a global backward
viscosity subsolution of $\partial_t w + \min\{\varepsilon_2, \mathcal{H}(t, x, \nabla_x w) +
\varepsilon_2\} = 0$ on `(t₀, T) × ℝ^m` (valid half of `\label{theorem_viscosity_sol_hjiPde}`). -/
theorem upperValueFun_isBackwardHJSubsolutionOn_min {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))}
    {D : Set (EuclideanSpace ℝ (Fin l))}
    {g : EuclideanSpace ℝ (Fin m) → ℝ}
    {t₀ T C₁ C₂ C_g : ℝ} (haut : IsAutonomousGame f)
    (hf : IsGameDynamics f U D t₀ T C₁ C₂) (hg : IsTargetCost g C_g)
    {ε₂ : ℝ} (hε₂ : 0 ≤ ε₂) :
    TauCeti.PDE.IsBackwardHJSubsolutionOn
      (fun t x _ p ↦ min ε₂ (hamiltonian f U D t x p + ε₂))
      (Ioo t₀ T) Set.univ (fun t x ↦ upperValueFun f U D g ε₂ t T x) := by
  have heq_fun : (fun t x ↦ upperValueFun f U D g ε₂ t T x) =
      fun t x ↦ valueFun f U D g ε₂ t T x := by
    ext t x; exact upperValueFun_def f U D g ε₂ t T x
  rw [heq_fun, TauCeti.PDE.isBackwardHJSubsolutionOn_iff]
  intro t x₀ φ hφ htouch
  have ht := (TauCeti.PDE.touchesEvoFromAboveOn_iff.mp htouch).1
  have hdt := deriv_time_nonneg_of_touches_valueFun haut hf hg ε₂ ht hφ htouch
  have hH := valueFun_subsol_at hf hg ε₂ ht hφ htouch
  rw [add_min]
  exact le_min (add_nonneg hdt hε₂) (by linarith)

/-- Under autonomous dynamics and `0 ≤ ε₂`, `upperValueFun` (`\overline{V}`) is a full backward
viscosity solution of $\partial_t w + \min\{\varepsilon_2, \mathcal{H}(t, x, \nabla_x w) +
\varepsilon_2\} = 0$ on any open subregion `I ×ˢ Ω` where `\overline{V} < g`. -/
theorem upperValueFun_isBackwardHJSolutionOn_min_of_lt {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))}
    {D : Set (EuclideanSpace ℝ (Fin l))}
    {g : EuclideanSpace ℝ (Fin m) → ℝ}
    {t₀ T C₁ C₂ C_g : ℝ} (haut : IsAutonomousGame f)
    (hf : IsGameDynamics f U D t₀ T C₁ C₂) (hg : IsTargetCost g C_g)
    {ε₂ : ℝ} (hε₂ : 0 ≤ ε₂) {I : Set ℝ} {Ω : Set (EuclideanSpace ℝ (Fin m))}
    (hIΩ : IsOpen (I ×ˢ Ω)) (hI : I ⊆ Ioo t₀ T)
    (hlt : ∀ t ∈ I, ∀ x ∈ Ω, upperValueFun f U D g ε₂ t T x < g x) :
    TauCeti.PDE.IsBackwardHJSolutionOn
      (fun t x _ p ↦ min ε₂ (hamiltonian f U D t x p + ε₂))
      I Ω (fun t x ↦ upperValueFun f U D g ε₂ t T x) := by
  rw [TauCeti.PDE.isBackwardHJSolutionOn_iff]
  refine ⟨(upperValueFun_isBackwardHJSubsolutionOn_min haut hf hg hε₂).mono hIΩ hI (subset_univ _),
    ?_⟩
  have heq_fun : (fun t x ↦ upperValueFun f U D g ε₂ t T x) =
      fun t x ↦ valueFun f U D g ε₂ t T x := by
    ext t x; exact upperValueFun_def f U D g ε₂ t T x
  have hlt' : ∀ t ∈ I, ∀ x ∈ Ω, valueFun f U D g ε₂ t T x < g x := fun t ht x hx ↦ by
    simpa only [upperValueFun_def] using hlt t ht x hx
  have hsup := valueFun_isBackwardHJSupersolutionOn_add_of_lt hf hg ε₂ hIΩ hI hlt'
  rw [TauCeti.PDE.isBackwardHJSupersolutionOn_iff] at hsup
  rw [heq_fun, TauCeti.PDE.isBackwardHJSupersolutionOn_iff]
  intro t x₀ φ hφ htouch
  have hineq := hsup t x₀ φ hφ htouch
  rw [add_min]
  exact (min_le_right _ _).trans (by linarith)

/-- For `0 ≤ ε₂`, `lowerValueFun` (`\underline{V}`) is a global backward viscosity supersolution
of $\partial_t w + \min\{-\varepsilon_2, \mathcal{H}(t, x, \nabla_x w) - \varepsilon_2\} = 0$ on
`(t₀, T) × ℝ^m` (valid half of `\label{theorem_viscosity_sol_hjiPde}`). -/
theorem lowerValueFun_isBackwardHJSupersolutionOn_min {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))}
    {D : Set (EuclideanSpace ℝ (Fin l))}
    {g : EuclideanSpace ℝ (Fin m) → ℝ}
    {t₀ T C₁ C₂ C_g : ℝ} (hf : IsGameDynamics f U D t₀ T C₁ C₂) (hg : IsTargetCost g C_g)
    {ε₂ : ℝ} (hε₂ : 0 ≤ ε₂) :
    TauCeti.PDE.IsBackwardHJSupersolutionOn
      (fun t x _ p ↦ min (-ε₂) (hamiltonian f U D t x p - ε₂))
      (Ioo t₀ T) Set.univ (fun t x ↦ lowerValueFun f U D g ε₂ t T x) := by
  have heq_fun : (fun t x ↦ lowerValueFun f U D g ε₂ t T x) =
      fun t x ↦ valueFun f U D g (-ε₂) t T x := by
    ext t x; exact lowerValueFun_def f U D g ε₂ t T x
  rw [heq_fun, TauCeti.PDE.isBackwardHJSupersolutionOn_iff]
  intro t x₀ φ hφ htouch
  have ht := (TauCeti.PDE.touchesEvoFromBelowOn_iff.mp htouch).1
  have hobs := valueFun_le_target hf hg (-ε₂) (Ioo_subset_Icc_self ht) x₀
  rcases eq_or_lt_of_le hobs with heq_g | hlt_g
  · have hdt := deriv_time_eq_zero_of_touches_below_eq_target hf hg (-ε₂) ht heq_g htouch
    rw [hdt, zero_add]
    exact (min_le_left _ _).trans (by linarith)
  · have hH := valueFun_supersol_at_lt hf hg (-ε₂) ht hlt_g hφ htouch
    rw [add_min]
    exact (min_le_right _ _).trans (by linarith)

end AutonomousAndMinPDE

end Papers.arxiv_2503_23912
