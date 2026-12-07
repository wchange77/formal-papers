module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bowen Yi, Leyan Fang, Romeo Ortega, "On the
   solvability of parameter estimation-based observers for nonlinear systems",
   arXiv:2603.09076 (v2), https://arxiv.org/abs/2603.09076. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Papers.arxiv_2603_09076.Appendix
public import Papers.arxiv_2603_09076.Defs
public import Papers.arxiv_2603_09076.LeftInvertibility
public import Papers.arxiv_2603_09076.ObservabilityMap
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2603_09076.VariationalImmersion

/-!
# Global Identifiability of Parameter Estimation-Based Observers

Formalization of Proposition 3 (`prop:global_id`) and Remark R5 (`subsec42`) in Sections 4.1–4.2
of `arXiv:2603.09076` (v2) under standard Lean axioms, localized to local ODE flows `IsFlowOn` and
combining homotopy stability of the observability map `𝒪_k`, finite-horizon generic injectivity
and variational immersion of the PEBO transformation `φ(·, t)`, and the least-squares cost
functional with dynamic extension `ζ`.

## Main declarations

- `prop3_peboTransform_injectiveImmersion_local`: local-in-time generic compact injective
  immersion of `realPeboTransform lam h H X (·, τ)` on `closure 𝒳` for `τ ∈ [t_c, t_c + δ]`
  under a local flow `IsFlowOn f X U J_loc` (`closure 𝒳 ⊆ U`, `[0, t_c] ⊆ J_loc`).
- `exists_leftInverseOn_of_injOn`: existence of a time-indexed left inverse `φL` from pointwise
  injectivity on `𝒳` over a time set `I`.
- `prop3_global_identifiability`: Proposition 3 (`prop:global_id`) establishing generic left
  invertibility on `[tStar, ∞)`, global identifiability of the PEBO regressor on
  `Θ(t) = ⋂_{τ ∈ [t_c, t]} Ω_τ` for every `t > t_c > max {t₀, tStar}`, and unique global
  minimality of the cost functional `J(θ̂)` at `θ = φ(X(x₀, 0; t₀), t₀) - ζ(t₀)` on bounded open
  `𝒳` (`x₀ ∈ 𝒳`) for local flows `IsFlowOn f X 𝒳 J` (`[0, ∞) ⊆ J`) and `IsFlowOn f X U J_loc`
  (`closure 𝒳 ⊆ U`, `[0, t_c] ⊆ J_loc`), for any left inverse `φL`.
- `prop3_global_identifiability_closure`: closure-distinguishable variant of Proposition 3 on
  bounded open `𝒳` (`x₀ ∈ 𝒳`) under a local flow `IsFlowOn f X U J` (`closure 𝒳 ⊆ U`,
  `[0, ∞) ⊆ J`), strengthening generic injectivity to `closure 𝒳` for all `τ ≥ tStar` without
  continuity of `φL`.
- `prop3_local_horizon_without_assumption2`: local-horizon variant without Assumption 2 on bounded
  open `𝒳` (`x₀ ∈ 𝒳`) under `IsFlowOn f X 𝒳 J` and `IsFlowOn f X U J_loc`, showing compact
  injective immersion, global identifiability, and unique global cost minimality on
  `t ∈ (t_c, t_c + δ]` without continuity of `φL`.
- `feasibleParamInter_antitone`, `remark_omega_unconstrained_identifiability`,
  `remark_omega_unconstrained_identifiability_univ`, `remark_omega_unconstrained_cost_minimizer`,
  `remark_omega_unconstrained_cost_minimizer_univ`: formalization of Remark R5 (`subsec42`) on
  cumulative feasible-set monotonicity, finite-sample global identifiability on an extended domain
  (and on all of `Z`), and least-squares minimization.

## Source correspondence

Corresponds to Sections 4.1–4.2 (`prop:global_id`, Eqs. (16)–(17), Remark R5 / `subsec42`) and
Appendix A of `arXiv:2603.09076` (v2).

## Formalization notes

The `hH : ContDiff ℝ 2` hypothesis retained on `prop3_peboTransform_injectiveImmersion_local` and
the `prop3_*` global identifiability theorems is the Case-1 sharp repair of the Appendix A
`[BERAND, Thm 3]` variational immersion step: the literal `ContDiff ℝ 1 H` relaxation is refuted by
`ImmersionCounterexample.prop3_peboTransform_injectiveImmersion_local_C1_counterexample` in
`ImmersionCounterexample.lean`, whereas `ContDiff ℝ 2 H` suffices for all `prop3_*` results.
-/

public section

namespace Papers.arxiv_2603_09076

open MeasureTheory Set Filter Topology
open scoped ContDiff Interval

private lemma one_le_succ_contDiff (k : ℕ) : (1 : ℕ∞ω) ≤ (k + 1 : ℕ∞ω) := by
  simp

/-! ### Part 1: Local Generic Injective Immersion and Left Inverse Existence -/

section LocalImmersion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- If the observability map is a compact injective immersion on the closure of a bounded state
set `𝒳` at `t_c > 0` and `X` is a local flow on `U × J_loc` (`U` open containing `closure 𝒳`,
`J_loc` open convex containing `[0, t_c]`), then there exist `δ > 0` and a zero-measure set `ℰ₀`
such that `realPeboTransform lam h H X (·, τ)` is a compact injective immersion on `closure 𝒳`
for `lam ∈ openLeftHalfPlane (n + 1) \ ℰ₀` and `τ ∈ [t_c, t_c + δ]`.

Note: `hH : ContDiff ℝ 2` is the Case-1 sharp repair of the Appendix A `[BERAND, Thm 3]`
variational immersion step, which is refuted for `ContDiff ℝ 1 H` by
`ImmersionCounterexample.prop3_peboTransform_injectiveImmersion_local_C1_counterexample` in
`ImmersionCounterexample.lean`. -/
theorem prop3_peboTransform_injectiveImmersion_local
    {n p k : ℕ} (hdim : Module.finrank ℝ E ≤ n) (hk : 1 ≤ k)
    {f : E → ℝ → E} {h : E → EuclideanSpace ℝ (Fin p)}
    {H : EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin p)}
    {X : E → ℝ → ℝ → E} {𝒳 : Set E} {t_c : ℝ}
    (ht_c : 0 < t_c)
    (hf : ContDiff ℝ (k + 1) (fun q : E × ℝ ↦ f q.1 q.2))
    (hh : ContDiff ℝ (k + 1) h)
    (hH : ContDiff ℝ 2 (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦ H q.1 q.2))
    {U : Set E} {J_loc : Set ℝ} (hU_open : IsOpen U) (h𝒳_cl : closure 𝒳 ⊆ U)
    (hJ_loc_open : IsOpen J_loc) (hJ_loc_conv : Convex ℝ J_loc)
    (hJ_loc_sub : Set.Icc (0 : ℝ) t_c ⊆ J_loc) (hX_loc : IsFlowOn f X U J_loc)
    (h𝒳 : Bornology.IsBounded 𝒳)
    (hH_diffeo : IsDiffeoOutput H)
    (hO_imm : IsCompactInjectiveImmersion (closure 𝒳) (fun y ↦ observabilityMap f h k y t_c)) :
    ∃ δ > (0 : ℝ), ∃ ℰ₀ : Set (Fin (n + 1) → ℂ), volume ℰ₀ = 0 ∧
      ∀ lam ∈ openLeftHalfPlane (n + 1) \ ℰ₀, ∀ τ ∈ Icc t_c (t_c + δ),
        IsCompactInjectiveImmersion (closure 𝒳) (fun y ↦ realPeboTransform lam h H X y τ) := by
  obtain ⟨ε, hε, hO_stab⟩ := isCompactInjectiveImmersion_homotopy_stable
    h𝒳.isCompact_closure (observabilityMap_contDiff hf hh) hO_imm
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hJ_loc_open t_c (hJ_loc_sub ⟨ht_c.le, le_rfl⟩)
  set δ : ℝ := min (ε / 2) (r / 2)
  have hδ : 0 < δ := lt_min (half_pos hε) (half_pos hr)
  have h0 : (0 : ℝ) ∈ J_loc := hJ_loc_sub ⟨le_rfl, ht_c.le⟩
  have hIcc_J : Icc t_c (t_c + δ) ⊆ J_loc := by
    intro τ hτ
    refine hball ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hτ.1)]
    have hδr : δ ≤ r / 2 := min_le_right (ε / 2) (r / 2)
    linarith [hτ.2, hδr, hr]
  have hO_Icc : ∀ τ ∈ Icc t_c (t_c + δ),
      IsCompactInjectiveImmersion (closure 𝒳) (fun y ↦ observabilityMap f h k y τ) := by
    intro τ hτ
    refine hO_stab τ ?_
    rw [abs_of_nonneg (sub_nonneg.2 hτ.1)]
    have hδε : δ ≤ ε / 2 := min_le_left (ε / 2) (r / 2)
    linarith [hτ.2, hδε, hε]
  have hk2 : (2 : ℕ∞ω) ≤ (k + 1 : ℕ∞ω) := by
    have h2 : ((2 : ℕ) : ℕ∞ω) ≤ ((k + 1 : ℕ) : ℕ∞ω) := by exact_mod_cast (by omega : 2 ≤ k + 1)
    simpa [Nat.cast_add, Nat.cast_one] using h2
  have hf2 : ContDiff ℝ 2 (fun q : E × ℝ ↦ f q.1 q.2) := hf.of_le hk2
  have hh2 : ContDiff ℝ 2 h := hh.of_le hk2
  have hf1 : ContDiff ℝ 1 (fun q : E × ℝ ↦ f q.1 q.2) := hf.of_le (one_le_succ_contDiff k)
  have hh1 : ContDiff ℝ 1 h := hh.of_le (one_le_succ_contDiff k)
  have hH1 : ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦ H q.1 q.2) :=
    hH.of_le (by norm_num)
  obtain ⟨ℰ₁, hℰ₁, hinj⟩ := realPeboTransform_injective_of_set hdim (closure 𝒳)
    (Icc t_c (t_c + δ)) (fun τ hτ ↦ lt_of_lt_of_le ht_c hτ.1) hf1 hh1 hH1
    hU_open hJ_loc_open hJ_loc_conv h0 hX_loc h𝒳_cl hIcc_J
    (fun _ hs ↦ hH_diffeo.injective hs)
    (fun τ hτ xₐ hxₐ x_b hx_b heq ↦
      (isCompactInjectiveImmersion_iff.1 (hO_Icc τ hτ)).1 hxₐ hx_b
        (observabilityMap_eq_of_outputEvolution_eq_on_Icc hf hh hX_loc
          (hJ_loc_conv.ordConnected.out h0 (hIcc_J hτ)) (h𝒳_cl hxₐ) (h𝒳_cl hx_b)
          (lt_of_lt_of_le ht_c hτ.1) heq))
  obtain ⟨ℰ₂, hℰ₂, himm⟩ := variational_realPeboTransform_immersion_of_set hdim
    (closure 𝒳 ×ˢ Icc t_c (t_c + δ)) (fun q hq ↦ lt_of_lt_of_le ht_c hq.2.1)
    hf2 hh2 hH hU_open hJ_loc_open hJ_loc_conv h0 hX_loc (prod_mono h𝒳_cl hIcc_J) hH_diffeo
    (fun q hq δx hvar ↦
      (isCompactInjectiveImmersion_iff.1 (hO_Icc q.2 hq.2)).2 q.1 hq.1
        ((fderiv_observabilityMap_eq_zero_of_variational_eq_zero hf hh hU_open hJ_loc_open
          hJ_loc_conv hX_loc (h𝒳_cl hq.1) h0 (hIcc_J hq.2) (lt_of_lt_of_le ht_c hq.2.1) hvar).trans
          (map_zero _).symm))
  refine ⟨δ, hδ, ℰ₁ ∪ ℰ₂, measure_union_null hℰ₁ hℰ₂, fun lam hlam τ hτ ↦ ?_⟩
  have hlam1 : lam ∈ openLeftHalfPlane (n + 1) \ ℰ₁ :=
    ⟨hlam.1, fun hmem ↦ hlam.2 (Or.inl hmem)⟩
  have hlam2 : lam ∈ openLeftHalfPlane (n + 1) \ ℰ₂ :=
    ⟨hlam.1, fun hmem ↦ hlam.2 (Or.inr hmem)⟩
  rw [isCompactInjectiveImmersion_iff]
  exact ⟨hinj lam hlam1 τ hτ, fun y hy ↦ himm lam hlam2 (y, τ) ⟨hy, hτ⟩⟩

end LocalImmersion

/-- Pointwise injectivity of a time-indexed family `φ(·, τ)` on a state set `𝒳` over a time set
`I` guarantees the existence of a time-indexed left inverse `φL` on `𝒳 × I`. -/
theorem exists_leftInverseOn_of_injOn {E Z : Type*} [Nonempty E]
    {φ : E → ℝ → Z} {𝒳 : Set E} {I : Set ℝ}
    (hinj : ∀ τ ∈ I, Set.InjOn (fun x ↦ φ x τ) 𝒳) :
    ∃ φL : Z → ℝ → E, IsLeftInverseOn φ φL 𝒳 I := by
  classical
  refine ⟨fun z τ ↦ Function.invFunOn (fun x ↦ φ x τ) 𝒳 z, ?_⟩
  rw [isLeftInverseOn_iff]
  intro τ hτ x hx
  have hex : ∃ y ∈ 𝒳, φ y τ = φ x τ := ⟨x, hx, rfl⟩
  exact hinj τ hτ (Function.invFunOn_mem hex) hx (Function.invFunOn_eq hex)

/-! ### Part 2: Global Identifiability and Cost Minimization -/

section GlobalIdentifiability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- `C¹` regularity on `𝒳 ×ˢ J` and PEBO PDE solvability of `realPeboTransform` deduced from
`C^(k+1)` dynamics/output, `C²` auxiliary output `H`, and a local flow `IsFlowOn f X 𝒳 J` with
`[0, ∞) ⊆ J`. -/
private lemma prop3_realPebo_contDiff_and_pde
    {n p k : ℕ} {f : E → ℝ → E} {h : E → EuclideanSpace ℝ (Fin p)}
    {H : EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin p)}
    {X : E → ℝ → ℝ → E} {𝒳 : Set E} {J : Set ℝ}
    (hf : ContDiff ℝ (k + 1) (fun q : E × ℝ ↦ f q.1 q.2))
    (hh : ContDiff ℝ (k + 1) h)
    (hH : ContDiff ℝ 2 (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦ H q.1 q.2))
    (h𝒳_open : IsOpen 𝒳) (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J)
    (hJ_nonneg : Set.Ici (0 : ℝ) ⊆ J) (hX : IsFlowOn f X 𝒳 J) (lam : Fin (n + 1) → ℂ) :
    ContDiffOn ℝ 1 (fun q : E × ℝ ↦ realPeboTransform lam h H X q.1 q.2) (𝒳 ×ˢ J) ∧
      SolvesPeboPDE f h (realPeboBeta lam H) (realPeboTransform lam h H X) 𝒳 := by
  have hf1 : ContDiff ℝ 1 (fun q : E × ℝ ↦ f q.1 q.2) := hf.of_le (one_le_succ_contDiff k)
  have hh1 : ContDiff ℝ 1 h := hh.of_le (one_le_succ_contDiff k)
  have hH1 : ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦ H q.1 q.2) :=
    hH.of_le (by norm_num)
  have h0 : (0 : ℝ) ∈ J := hJ_nonneg le_rfl
  exact ⟨realPeboTransform_contDiff (k := 0) hf1 hh1 hH1 h𝒳_open hJ_open hJ_conv h0 hX lam,
    realPeboTransform_solvesPeboPDE hf1 hh1 hH1 h𝒳_open hJ_open hJ_conv hJ_nonneg hX lam⟩

/-- Generic global identifiability and unique global least-squares minimization for the real PEBO
transformation on a bounded open set `𝒳` (`x₀ ∈ 𝒳`) under local flows `IsFlowOn f X 𝒳 J`
(`[0, ∞) ⊆ J`) and `IsFlowOn f X U J_loc` (`closure 𝒳 ⊆ U`, `[0, t_c] ⊆ J_loc`), backward
distinguishability on `𝒳`, output diffeomorphism, dynamic extension from `t₀ ≥ 0`, and compact
injective immersion of the observability map at `t_c > max t₀ tStar`.

Note: `hH : ContDiff ℝ 2` is the Case-1 sharp repair of the Appendix A `[BERAND, Thm 3]`
variational immersion step (refuted for `ContDiff ℝ 1 H` by
`ImmersionCounterexample.prop3_peboTransform_injectiveImmersion_local_C1_counterexample` in
`ImmersionCounterexample.lean`). -/
theorem prop3_global_identifiability
    {n p k : ℕ} (hdim : Module.finrank ℝ E ≤ n) (hk : 1 ≤ k)
    {f : E → ℝ → E} {h : E → EuclideanSpace ℝ (Fin p)}
    {H : EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin p)}
    {X : E → ℝ → ℝ → E} {𝒳 : Set E} {x₀ : E} {t₀ tStar t_c : ℝ}
    (ht₀ : 0 ≤ t₀) (ht₀_lt : t₀ < t_c) (htStar : 0 < tStar) (htStar_lt : tStar < t_c)
    (hf : ContDiff ℝ (k + 1) (fun q : E × ℝ ↦ f q.1 q.2))
    (hh : ContDiff ℝ (k + 1) h)
    (hH : ContDiff ℝ 2 (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦ H q.1 q.2))
    (h𝒳_open : IsOpen 𝒳) (h𝒳 : Bornology.IsBounded 𝒳) (hx₀ : x₀ ∈ 𝒳)
    {J : Set ℝ} (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J)
    (hJ_nonneg : Set.Ici (0 : ℝ) ⊆ J) (hX : IsFlowOn f X 𝒳 J)
    {U : Set E} {J_loc : Set ℝ} (hU_open : IsOpen U) (h𝒳_cl : closure 𝒳 ⊆ U)
    (hJ_loc_open : IsOpen J_loc) (hJ_loc_conv : Convex ℝ J_loc)
    (hJ_loc_sub : Set.Icc (0 : ℝ) t_c ⊆ J_loc) (hX_loc : IsFlowOn f X U J_loc)
    (hfb : IsForwardBoundedIn X 𝒳 x₀)
    (hbd : IsBackwardDistinguishable h X 𝒳 tStar)
    (hH_diffeo : IsDiffeoOutput H)
    (hO_imm : IsCompactInjectiveImmersion (closure 𝒳) (fun y ↦ observabilityMap f h k y t_c)) :
    ∃ ℰ : Set (Fin (n + 1) → ℂ), volume ℰ = 0 ∧
      ∀ lam ∈ openLeftHalfPlane (n + 1) \ ℰ,
        let φ := realPeboTransform lam h H X
        let β := realPeboBeta lam H
        (∀ τ ≥ tStar, Set.InjOn (fun y ↦ φ y τ) 𝒳) ∧
        ∀ t > t_c, ∀ φL : EuclideanSpace ℝ ((Fin p × Fin (n + 1)) × Fin 2) → ℝ → E,
          IsLeftInverseOn φ φL 𝒳 (Icc t_c t) →
          ∀ ζ : ℝ → EuclideanSpace ℝ ((Fin p × Fin (n + 1)) × Fin 2),
            IsDynamicExtensionFrom β (fun τ ↦ h (X x₀ 0 τ)) ζ t₀ →
            let θ := φ (X x₀ 0 t₀) t₀ - ζ t₀
            let Θ := feasibleParamInter φ 𝒳 ζ t_c t
            IsGloballyIdentifiableOnAt (peboRegressor h φL ζ) Θ θ (Icc t_c t) ∧
            θ ∈ Θ ∧
            peboCost h φL (fun τ ↦ h (X x₀ 0 τ)) ζ t_c t θ = 0 ∧
            ∀ θ_hat ∈ Θ,
              0 ≤ peboCost h φL (fun τ ↦ h (X x₀ 0 τ)) ζ t_c t θ_hat ∧
              (peboCost h φL (fun τ ↦ h (X x₀ 0 τ)) ζ t_c t θ_hat = 0 ↔ θ_hat = θ) := by
  have ht_c : 0 < t_c := lt_trans htStar htStar_lt
  obtain ⟨ℰ_inj, hℰ_inj, hinj⟩ := prop2_realPeboTransform_injective hdim htStar
    (hf.of_le (one_le_succ_contDiff k)) (hh.of_le (one_le_succ_contDiff k))
    (hH.of_le (by norm_num)) h𝒳_open hJ_open hJ_conv hJ_nonneg hX hbd hH_diffeo
  obtain ⟨δ, hδ, ℰ₀, hℰ₀, himm⟩ :=
    prop3_peboTransform_injectiveImmersion_local hdim hk ht_c hf hh hH
      hU_open h𝒳_cl hJ_loc_open hJ_loc_conv hJ_loc_sub hX_loc h𝒳 hH_diffeo hO_imm
  refine ⟨ℰ_inj ∪ ℰ₀, measure_union_null hℰ_inj hℰ₀, fun lam hlam ↦ ?_⟩
  have hlam_inj : lam ∈ openLeftHalfPlane (n + 1) \ ℰ_inj :=
    ⟨hlam.1, fun hmem ↦ hlam.2 (Or.inl hmem)⟩
  have hlam_imm : lam ∈ openLeftHalfPlane (n + 1) \ ℰ₀ :=
    ⟨hlam.1, fun hmem ↦ hlam.2 (Or.inr hmem)⟩
  obtain ⟨hφ_cd, hφ_pde⟩ := prop3_realPebo_contDiff_and_pde hf hh hH
    h𝒳_open hJ_open hJ_conv hJ_nonneg hX lam
  refine ⟨hinj lam hlam_inj, fun t ht φL hφL ζ hζ ↦ ?_⟩
  set t₂ : ℝ := min t (t_c + δ)
  have ht₂ : t_c < t₂ := lt_min ht (by linarith)
  have ht₂t : t₂ ≤ t := min_le_left t (t_c + δ)
  have hφ_imm : ∀ τ ∈ Icc t_c t₂,
      IsCompactInjectiveImmersion (closure 𝒳) (fun y ↦ realPeboTransform lam h H X y τ) :=
    fun τ hτ ↦ himm lam hlam_imm τ ⟨hτ.1, hτ.2.trans (min_le_right t (t_c + δ))⟩
  exact ⟨global_identifiable_of_peboPDE_and_obs_from hf hh h𝒳_open hJ_open hJ_conv hJ_nonneg hX
      h𝒳 hx₀ hfb hφ_cd hφ_pde hζ ht₀ ht₀_lt.le ht₂ ht₂t hφ_imm hO_imm hφL,
    peboCost_unique_minimizer_of_open_from hf hh h𝒳_open hJ_open hJ_conv hJ_nonneg hX
      h𝒳 hx₀ hfb hφ_cd hφ_pde hζ ht₀ ht₀_lt.le ht₂ ht₂t hφ_imm hO_imm hφL⟩

/-- Closure-distinguishable variant of generic global identifiability and unique least-squares
minimization on bounded open `𝒳` (`x₀ ∈ 𝒳`) for a local flow `IsFlowOn f X U J` (`closure 𝒳 ⊆ U`,
`[0, ∞) ⊆ J`): when backward distinguishability holds on `closure 𝒳`, generic injectivity holds on
`closure 𝒳` for all `τ ≥ tStar` and uniqueness of the global cost minimizer requires no continuity
hypothesis on the left inverse `φL`.

Note: `hH : ContDiff ℝ 2` is the Case-1 sharp repair of the Appendix A `[BERAND, Thm 3]`
variational immersion step (refuted for `ContDiff ℝ 1 H` by
`ImmersionCounterexample.prop3_peboTransform_injectiveImmersion_local_C1_counterexample` in
`ImmersionCounterexample.lean`). -/
theorem prop3_global_identifiability_closure
    {n p k : ℕ} (hdim : Module.finrank ℝ E ≤ n) (hk : 1 ≤ k)
    {f : E → ℝ → E} {h : E → EuclideanSpace ℝ (Fin p)}
    {H : EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin p)}
    {X : E → ℝ → ℝ → E} {𝒳 : Set E} {x₀ : E} {tStar t_c : ℝ}
    (htStar : 0 < tStar) (htStar_le : tStar ≤ t_c)
    (hf : ContDiff ℝ (k + 1) (fun q : E × ℝ ↦ f q.1 q.2))
    (hh : ContDiff ℝ (k + 1) h)
    (hH : ContDiff ℝ 2 (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦ H q.1 q.2))
    {U : Set E} {J : Set ℝ}
    (h𝒳_open : IsOpen 𝒳) (h𝒳 : Bornology.IsBounded 𝒳) (hx₀ : x₀ ∈ 𝒳)
    (hU_open : IsOpen U) (h𝒳_cl : closure 𝒳 ⊆ U)
    (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J) (hJ_nonneg : Set.Ici (0 : ℝ) ⊆ J)
    (hX : IsFlowOn f X U J)
    (hfb : IsForwardBoundedIn X 𝒳 x₀)
    (hbd : IsBackwardDistinguishable h X (closure 𝒳) tStar)
    (hH_diffeo : IsDiffeoOutput H)
    (hO_imm : IsCompactInjectiveImmersion (closure 𝒳) (fun y ↦ observabilityMap f h k y t_c)) :
    ∃ ℰ : Set (Fin (n + 1) → ℂ), volume ℰ = 0 ∧
      ∀ lam ∈ openLeftHalfPlane (n + 1) \ ℰ,
        let φ := realPeboTransform lam h H X
        let β := realPeboBeta lam H
        (∀ τ ≥ tStar, Set.InjOn (fun y ↦ φ y τ) (closure 𝒳)) ∧
        ∀ t > t_c, ∀ (φL) (ζ),
          IsLeftInverseOn φ φL 𝒳 (Icc t_c t) →
          IsDynamicExtension β (fun τ ↦ h (X x₀ 0 τ)) ζ →
          let θ := φ x₀ 0 - ζ 0
          IsGloballyIdentifiableOnAt (peboRegressor h φL ζ)
            (feasibleParamInter φ 𝒳 ζ t_c t) θ (Icc t_c t) ∧
          θ ∈ feasibleParamInter φ 𝒳 ζ t_c t ∧
          peboCost h φL (fun τ ↦ h (X x₀ 0 τ)) ζ t_c t θ = 0 ∧
          ∀ θ_hat ∈ feasibleParamInter φ 𝒳 ζ t_c t,
            0 ≤ peboCost h φL (fun τ ↦ h (X x₀ 0 τ)) ζ t_c t θ_hat ∧
            (peboCost h φL (fun τ ↦ h (X x₀ 0 τ)) ζ t_c t θ_hat = 0 ↔ θ_hat = θ) := by
  have ht_c : 0 < t_c := lt_of_lt_of_le htStar htStar_le
  have h0 : (0 : ℝ) ∈ J := hJ_nonneg le_rfl
  have hIci_tStar : Set.Ici tStar ⊆ J := fun _ hτ ↦ hJ_nonneg (le_trans htStar.le hτ)
  have hIcc_tc : Set.Icc (0 : ℝ) t_c ⊆ J := fun _ hτ ↦ hJ_nonneg hτ.1
  have hX_𝒳 : IsFlowOn f X 𝒳 J := hX.mono (subset_trans subset_closure h𝒳_cl) Subset.rfl
  obtain ⟨ℰ_inj, hℰ_inj, hinj⟩ := realPeboTransform_injective_of_set hdim (closure 𝒳)
    (Set.Ici tStar) (fun τ hτ ↦ lt_of_lt_of_le htStar hτ)
    (hf.of_le (one_le_succ_contDiff k)) (hh.of_le (one_le_succ_contDiff k))
    (hH.of_le (by norm_num)) hU_open hJ_open hJ_conv h0 hX h𝒳_cl hIci_tStar
    (fun _ hs ↦ hH_diffeo.injective hs)
    (fun τ hτ xₐ hxₐ x_b hx_b heq ↦
      (isBackwardDistinguishable_iff.1 hbd) τ hτ xₐ hxₐ x_b hx_b fun s hs ↦
        heq s ⟨le_trans (sub_nonneg.2 hτ) hs.1, hs.2⟩)
  obtain ⟨δ, hδ, ℰ₀, hℰ₀, himm⟩ :=
    prop3_peboTransform_injectiveImmersion_local hdim hk ht_c hf hh hH
      hU_open h𝒳_cl hJ_open hJ_conv hIcc_tc hX h𝒳 hH_diffeo hO_imm
  refine ⟨ℰ_inj ∪ ℰ₀, measure_union_null hℰ_inj hℰ₀, fun lam hlam ↦ ?_⟩
  have hlam_inj : lam ∈ openLeftHalfPlane (n + 1) \ ℰ_inj :=
    ⟨hlam.1, fun hmem ↦ hlam.2 (Or.inl hmem)⟩
  have hlam_imm : lam ∈ openLeftHalfPlane (n + 1) \ ℰ₀ :=
    ⟨hlam.1, fun hmem ↦ hlam.2 (Or.inr hmem)⟩
  obtain ⟨hφ_cd, hφ_pde⟩ := prop3_realPebo_contDiff_and_pde hf hh hH
    h𝒳_open hJ_open hJ_conv hJ_nonneg hX_𝒳 lam
  refine ⟨hinj lam hlam_inj, fun t ht φL ζ hφL hζ ↦ ?_⟩
  have hφ_imm : ∀ τ ∈ Icc t_c (min t (t_c + δ)),
      IsCompactInjectiveImmersion (closure 𝒳) (fun y ↦ realPeboTransform lam h H X y τ) :=
    fun τ hτ ↦ himm lam hlam_imm τ ⟨hτ.1, hτ.2.trans (min_le_right t (t_c + δ))⟩
  exact ⟨global_identifiable_of_peboPDE_and_obs hf hh h𝒳_open hJ_open hJ_conv hJ_nonneg hX_𝒳
      h𝒳 hx₀ hfb hφ_cd hφ_pde hζ ht_c.le (lt_min ht (by linarith)) (min_le_left t (t_c + δ))
      hφ_imm hO_imm hφL,
    peboCost_unique_minimizer_of_injOn hf hh h𝒳_open hJ_open hJ_conv hJ_nonneg hX_𝒳
      h𝒳 hx₀ hfb hφ_cd hφ_pde hζ ht_c.le (lt_min ht (by linarith)) (min_le_left t (t_c + δ))
      hφ_imm hO_imm hφL⟩

/-- Local-horizon identifiability without backward distinguishability on bounded open `𝒳`
(`x₀ ∈ 𝒳`) under local flows `IsFlowOn f X 𝒳 J` (`[0, ∞) ⊆ J`) and `IsFlowOn f X U J_loc`
(`closure 𝒳 ⊆ U`, `[0, t_c] ⊆ J_loc`): compact injective immersion of the observability map at
`t_c > 0` alone guarantees `δ > 0` and a zero-measure exceptional set such that, for all
`t ∈ (t_c, t_c + δ]`, `realPeboTransform` is a compact injective immersion on `closure 𝒳`
throughout `[t_c, t]`, the regressor is globally identifiable on the feasible intersection, and the
cost functional has a unique global minimizer at `φ(x₀, 0) - ζ(0)` with no continuity hypothesis on
`φL`.

Note: `hH : ContDiff ℝ 2` is the Case-1 sharp repair of the Appendix A `[BERAND, Thm 3]`
variational immersion step (refuted for `ContDiff ℝ 1 H` by
`ImmersionCounterexample.prop3_peboTransform_injectiveImmersion_local_C1_counterexample` in
`ImmersionCounterexample.lean`). -/
theorem prop3_local_horizon_without_assumption2
    {n p k : ℕ} (hdim : Module.finrank ℝ E ≤ n) (hk : 1 ≤ k)
    {f : E → ℝ → E} {h : E → EuclideanSpace ℝ (Fin p)}
    {H : EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin p)}
    {X : E → ℝ → ℝ → E} {𝒳 : Set E} {x₀ : E} {t_c : ℝ}
    (ht_c : 0 < t_c)
    (hf : ContDiff ℝ (k + 1) (fun q : E × ℝ ↦ f q.1 q.2))
    (hh : ContDiff ℝ (k + 1) h)
    (hH : ContDiff ℝ 2 (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦ H q.1 q.2))
    (h𝒳_open : IsOpen 𝒳) (h𝒳 : Bornology.IsBounded 𝒳) (hx₀ : x₀ ∈ 𝒳)
    {J : Set ℝ} (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J)
    (hJ_nonneg : Set.Ici (0 : ℝ) ⊆ J) (hX : IsFlowOn f X 𝒳 J)
    {U : Set E} {J_loc : Set ℝ} (hU_open : IsOpen U) (h𝒳_cl : closure 𝒳 ⊆ U)
    (hJ_loc_open : IsOpen J_loc) (hJ_loc_conv : Convex ℝ J_loc)
    (hJ_loc_sub : Set.Icc (0 : ℝ) t_c ⊆ J_loc) (hX_loc : IsFlowOn f X U J_loc)
    (hfb : IsForwardBoundedIn X 𝒳 x₀)
    (hH_diffeo : IsDiffeoOutput H)
    (hO_imm : IsCompactInjectiveImmersion (closure 𝒳) (fun y ↦ observabilityMap f h k y t_c)) :
    ∃ δ > (0 : ℝ), ∃ ℰ₀ : Set (Fin (n + 1) → ℂ), volume ℰ₀ = 0 ∧
      ∀ lam ∈ openLeftHalfPlane (n + 1) \ ℰ₀,
        let φ := realPeboTransform lam h H X
        let β := realPeboBeta lam H
        ∀ t ∈ Ioc t_c (t_c + δ),
          (∀ τ ∈ Icc t_c t, IsCompactInjectiveImmersion (closure 𝒳) (fun y ↦ φ y τ)) ∧
          ∀ (φL) (ζ),
            IsLeftInverseOn φ φL 𝒳 (Icc t_c t) →
            IsDynamicExtension β (fun τ ↦ h (X x₀ 0 τ)) ζ →
            let θ := φ x₀ 0 - ζ 0
            IsGloballyIdentifiableOnAt (peboRegressor h φL ζ)
              (feasibleParamInter φ 𝒳 ζ t_c t) θ (Icc t_c t) ∧
            θ ∈ feasibleParamInter φ 𝒳 ζ t_c t ∧
            peboCost h φL (fun τ ↦ h (X x₀ 0 τ)) ζ t_c t θ = 0 ∧
            ∀ θ_hat ∈ feasibleParamInter φ 𝒳 ζ t_c t,
              0 ≤ peboCost h φL (fun τ ↦ h (X x₀ 0 τ)) ζ t_c t θ_hat ∧
              (peboCost h φL (fun τ ↦ h (X x₀ 0 τ)) ζ t_c t θ_hat = 0 ↔ θ_hat = θ) := by
  obtain ⟨δ, hδ, ℰ₀, hℰ₀, himm⟩ :=
    prop3_peboTransform_injectiveImmersion_local hdim hk ht_c hf hh hH
      hU_open h𝒳_cl hJ_loc_open hJ_loc_conv hJ_loc_sub hX_loc h𝒳 hH_diffeo hO_imm
  refine ⟨δ, hδ, ℰ₀, hℰ₀, fun lam hlam t ht ↦ ?_⟩
  obtain ⟨hφ_cd, hφ_pde⟩ := prop3_realPebo_contDiff_and_pde hf hh hH
    h𝒳_open hJ_open hJ_conv hJ_nonneg hX lam
  have hφ_imm : ∀ τ ∈ Icc t_c t,
      IsCompactInjectiveImmersion (closure 𝒳) (fun y ↦ realPeboTransform lam h H X y τ) :=
    fun τ hτ ↦ himm lam hlam τ ⟨hτ.1, hτ.2.trans ht.2⟩
  refine ⟨hφ_imm, fun φL ζ hφL hζ ↦ ?_⟩
  exact ⟨global_identifiable_of_peboPDE_and_obs hf hh h𝒳_open hJ_open hJ_conv hJ_nonneg hX
      h𝒳 hx₀ hfb hφ_cd hφ_pde hζ ht_c.le ht.1 le_rfl hφ_imm hO_imm hφL,
    peboCost_unique_minimizer_of_injOn hf hh h𝒳_open hJ_open hJ_conv hJ_nonneg hX
      h𝒳 hx₀ hfb hφ_cd hφ_pde hζ ht_c.le ht.1 le_rfl hφ_imm hO_imm hφL⟩

end GlobalIdentifiability

/-! ### Part 3: Feasible-Set Monotonicity and Extended-Domain Identifiability (Remark R5) -/

section UnconstrainedIdentifiability

/-- Cumulative feasible parameter set monotonicity: `Θ(t₂) ⊆ Θ(t₁)` whenever `t₁ ≤ t₂`
(in particular for `t_c ≤ t₁ ≤ t₂`). -/
theorem feasibleParamInter_antitone {E Z : Type*} [Add Z]
    {φ : E → ℝ → Z} {𝒳 : Set E} {ζ : ℝ → Z} {t_c t₁ t₂ : ℝ} (h12 : t₁ ≤ t₂) :
    feasibleParamInter φ 𝒳 ζ t_c t₂ ⊆ feasibleParamInter φ 𝒳 ζ t_c t₁ := by
  intro θ hθ
  rw [mem_feasibleParamInter_iff] at hθ ⊢
  exact fun τ hτ ↦ hθ τ ⟨hτ.1, hτ.2.trans h12⟩

/-- A continuous nonnegative function on `[a, b]` (`a < b`) with zero interval integral vanishes
identically on `[a, b]`. -/
private lemma eq_zero_on_Icc_of_integral_eq_zero {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn g (Icc a b)) (hnn : ∀ τ ∈ Icc a b, 0 ≤ g τ)
    (hint : ∫ τ in a..b, g τ = 0) :
    ∀ τ ∈ Icc a b, g τ = 0 := by
  intro c hc
  by_contra hne
  have hpos : 0 < g c := lt_of_le_of_ne (hnn c hc) (Ne.symm hne)
  have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hab
    continuousOn_const hcont (fun x hx ↦ hnn x ⟨hx.1.le, hx.2⟩) ⟨c, hc, hpos⟩
  rw [intervalIntegral.integral_zero, hint] at hlt
  exact lt_irrefl 0 hlt

/-- Finite-sample identifiability on a domain of interest `S`: if the stacked evaluation
`θ̂ ↦ (j ↦ h(φL(ζ(τ_j) + θ̂, τ_j)))` at finitely many instants `τ_j ∈ [t_c, t]` is injective on `S`,
then the PEBO regressor `peboRegressor h φL ζ` is globally identifiable on `S` over `[t_c, t]` at
every `θ ∈ S`. -/
theorem remark_omega_unconstrained_identifiability
    {E F Z : Type*} [Add Z]
    {ℓ : ℕ} {h : E → F} {φL : Z → ℝ → E} {ζ : ℝ → Z}
    {S : Set Z} {θ : Z} {t_c t : ℝ} {τ_sample : Fin ℓ → ℝ}
    (hθ : θ ∈ S)
    (hτ_mem : ∀ j : Fin ℓ, τ_sample j ∈ Icc t_c t)
    (hg_inj : Set.InjOn
      (fun θ_hat : Z ↦ fun j : Fin ℓ ↦ h (φL (ζ (τ_sample j) + θ_hat) (τ_sample j))) S) :
    IsGloballyIdentifiableOnAt (peboRegressor h φL ζ) S θ (Icc t_c t) := by
  rw [isGloballyIdentifiableOnAt_iff]
  intro θ_hat hθ_hat hreg
  exact hg_inj hθ hθ_hat (funext fun j ↦ by
    simpa only [peboRegressor_apply] using (hreg (τ_sample j) (hτ_mem j)).symm)

/-- Unconstrained finite-sample identifiability over the full parameter space `Z`: if the stacked
evaluation `θ̂ ↦ (j ↦ h(φL(ζ(τ_j) + θ̂, τ_j)))` at finitely many instants `τ_j ∈ [t_c, t]` is
globally injective on `Z`, then `peboRegressor h φL ζ` is globally identifiable at every `θ : Z`
over `[t_c, t]`. -/
theorem remark_omega_unconstrained_identifiability_univ
    {E F Z : Type*} [Add Z]
    {ℓ : ℕ} {h : E → F} {φL : Z → ℝ → E} {ζ : ℝ → Z}
    {θ : Z} {t_c t : ℝ} {τ_sample : Fin ℓ → ℝ}
    (hτ_mem : ∀ j : Fin ℓ, τ_sample j ∈ Icc t_c t)
    (hg_inj : Function.Injective
      (fun θ_hat : Z ↦ fun j : Fin ℓ ↦ h (φL (ζ (τ_sample j) + θ_hat) (τ_sample j)))) :
    IsGloballyIdentifiableAt (peboRegressor h φL ζ) θ (Icc t_c t) := by
  rw [isGloballyIdentifiableAt_iff]
  intro θ_hat hreg
  exact (isGloballyIdentifiableOnAt_iff.1
    (remark_omega_unconstrained_identifiability (mem_univ θ) hτ_mem hg_inj.injOn))
    θ_hat (mem_univ θ_hat) hreg

/-- Least-squares minimization on an extended optimization domain `S`: under finite-sample
injectivity of `θ̂ ↦ (j ↦ h(φL(ζ(τ_j) + θ̂, τ_j)))` on `S` at instants `τ_j ∈ [t_c, t]` (`t_c < t`),
if `y` agrees with `peboRegressor h φL ζ θ` on `[t_c, t]` for `θ ∈ S` and `τ ↦ h(φL(ζ(τ) + θ̂, τ))`
is continuous on `[t_c, t]` for all `θ̂ ∈ S`, then `θ` is the unique global minimizer of `peboCost`
on `S` with minimum value `0`. -/
theorem remark_omega_unconstrained_cost_minimizer
    {E F Z : Type*} [NormedAddCommGroup F] [Add Z]
    {ℓ : ℕ} {h : E → F} {φL : Z → ℝ → E} {y : ℝ → F} {ζ : ℝ → Z}
    {S : Set Z} {θ : Z} {t_c t : ℝ} {τ_sample : Fin ℓ → ℝ}
    (ht : t_c < t) (hθ : θ ∈ S)
    (hy : ∀ τ ∈ Icc t_c t, y τ = peboRegressor h φL ζ θ τ)
    (hcont : ∀ θ_hat ∈ S, ContinuousOn (fun τ ↦ h (φL (ζ τ + θ_hat) τ)) (Icc t_c t))
    (hτ_mem : ∀ j : Fin ℓ, τ_sample j ∈ Icc t_c t)
    (hg_inj : Set.InjOn
      (fun θ_hat : Z ↦ fun j : Fin ℓ ↦ h (φL (ζ (τ_sample j) + θ_hat) (τ_sample j))) S) :
    peboCost h φL y ζ t_c t θ = 0 ∧
    ∀ θ_hat ∈ S,
      0 ≤ peboCost h φL y ζ t_c t θ_hat ∧
      (peboCost h φL y ζ t_c t θ_hat = 0 ↔ θ_hat = θ) := by
  have hJ0 : peboCost h φL y ζ t_c t θ = 0 := by
    rw [peboCost_apply]
    have hcongr : ∀ τ ∈ uIcc t_c t, ‖y τ - h (φL (ζ τ + θ) τ)‖ ^ 2 = 0 := by
      intro τ hτ
      rw [uIcc_of_le ht.le] at hτ
      rw [hy τ hτ, peboRegressor_apply, sub_self, norm_zero, sq, mul_zero]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
  have hy_cont : ContinuousOn y (Icc t_c t) :=
    (hcont θ hθ).congr fun τ hτ ↦ by rw [hy τ hτ, peboRegressor_apply]
  refine ⟨hJ0, fun θ_hat hθ_hat ↦ ⟨?_, ⟨fun hJ_hat ↦ ?_, fun hEq ↦ hEq ▸ hJ0⟩⟩⟩
  · rw [peboCost_apply]
    exact intervalIntegral.integral_nonneg ht.le fun _ _ ↦ sq_nonneg _
  · have hres_cont : ContinuousOn (fun τ ↦ ‖y τ - h (φL (ζ τ + θ_hat) τ)‖ ^ 2) (Icc t_c t) :=
      ((hy_cont.sub (hcont θ_hat hθ_hat)).norm).pow 2
    have hzero : ∀ τ ∈ Icc t_c t, ‖y τ - h (φL (ζ τ + θ_hat) τ)‖ ^ 2 = 0 :=
      eq_zero_on_Icc_of_integral_eq_zero ht hres_cont (fun _ _ ↦ sq_nonneg _)
        (by simpa [peboCost_apply] using hJ_hat)
    have hid := remark_omega_unconstrained_identifiability hθ hτ_mem hg_inj
    refine ((isGloballyIdentifiableOnAt_iff.1 hid) θ_hat hθ_hat fun τ hτ ↦ ?_).symm
    have h0 : ‖y τ - h (φL (ζ τ + θ_hat) τ)‖ = 0 := sq_eq_zero_iff.1 (hzero τ hτ)
    have hy_eq := hy τ hτ
    simp only [peboRegressor_apply] at hy_eq ⊢
    exact (sub_eq_zero.1 (norm_eq_zero.1 h0)).symm.trans hy_eq

/-- Unconstrained least-squares minimization over the full parameter space `Z`: if
`θ̂ ↦ (j ↦ h(φL(ζ(τ_j) + θ̂, τ_j)))` is globally injective on `Z` at instants `τ_j ∈ [t_c, t]`
(`t_c < t`), `y` agrees with `peboRegressor h φL ζ θ` on `[t_c, t]`, and
`τ ↦ h(φL(ζ(τ) + θ̂, τ))` is continuous on `[t_c, t]` for all `θ̂ : Z`, then `θ` is the unique
global minimizer of `peboCost` over `Z`. -/
theorem remark_omega_unconstrained_cost_minimizer_univ
    {E F Z : Type*} [NormedAddCommGroup F] [Add Z]
    {ℓ : ℕ} {h : E → F} {φL : Z → ℝ → E} {y : ℝ → F} {ζ : ℝ → Z}
    {θ : Z} {t_c t : ℝ} {τ_sample : Fin ℓ → ℝ}
    (ht : t_c < t)
    (hy : ∀ τ ∈ Icc t_c t, y τ = peboRegressor h φL ζ θ τ)
    (hcont : ∀ θ_hat : Z, ContinuousOn (fun τ ↦ h (φL (ζ τ + θ_hat) τ)) (Icc t_c t))
    (hτ_mem : ∀ j : Fin ℓ, τ_sample j ∈ Icc t_c t)
    (hg_inj : Function.Injective
      (fun θ_hat : Z ↦ fun j : Fin ℓ ↦ h (φL (ζ (τ_sample j) + θ_hat) (τ_sample j)))) :
    peboCost h φL y ζ t_c t θ = 0 ∧
    ∀ θ_hat : Z,
      0 ≤ peboCost h φL y ζ t_c t θ_hat ∧
      (peboCost h φL y ζ t_c t θ_hat = 0 ↔ θ_hat = θ) := by
  have hmain := remark_omega_unconstrained_cost_minimizer ht (mem_univ θ) hy
    (fun θ_hat _ ↦ hcont θ_hat) hτ_mem hg_inj.injOn
  exact ⟨hmain.1, fun θ_hat ↦ hmain.2 θ_hat (mem_univ θ_hat)⟩

end UnconstrainedIdentifiability

end Papers.arxiv_2603_09076

end
