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
public import Papers.arxiv_2103_16537.ValueFunctionMaximizer
public import Papers.arxiv_2103_16537.ValueFunctionProperties
public import Papers.arxiv_2103_16537.SchemeFrameworkCore
public import Papers.arxiv_2103_16537.SchemeFrameworkDu
public import Papers.arxiv_2103_16537.ViscosityHJBEquiv

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# HJB Viscosity Existence, Comparison Principle, and Uniqueness Repair

Formalisation of viscosity existence for `valueFunction`, semicontinuous smooth and viscosity
comparison principles, and the sharp uniqueness repair of Theorem 2 (`thm:hjb`) for compact and
hyperbolic direction sets in Section 3.2 of `arXiv:2103.16537` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2103_16537.valueFunction_isHJBViscositySolution`: viscosity existence for
  `valueFunction` on every compact admissible direction set.
* `Papers.arxiv_2103_16537.hjb_comparisonPrinciple_smooth`,
  `hjb_comparisonPrinciple_smooth_posSub`, `hjb_comparisonPrinciple`: semicontinuous smooth and
  viscosity comparison principles on $[0, 1]^2$, including the positive-locus subsolution variant.
* `Papers.arxiv_2103_16537.valueFunction_unique_viscositySolution`,
  `valueFunction_unique_viscositySolution_hyperbolic`: sharp uniqueness repair of `thm:hjb` for
  compact and hyperbolic direction sets.

## Source correspondence & formalization notes

* `chapters/value.tex`: Section 3.2 (lines 37–119), `\label{eq:hjb}`.
* `Papers/arxiv_2103_16537/README.md#formalization-notes`: refutation (`ViscosityHJBEquiv`) and
  sharp repair of `\label{thm:hjb}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_16537

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal Gradient NNReal

private lemma mem_hjbDomain_eventually_of_tendsto {α : Type*} {l : Filter α}
    {g : α → EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ hjbDomain)
    (hg : Tendsto g l (𝓝 x)) (hg_box : ∀ᶠ y in l, g y ∈ box01) :
    ∀ᶠ y in l, g y ∈ hjbDomain := by
  have hx' := mem_hjbDomain_iff.mp hx
  have h0 := ((continuous_apply_fin2 0).tendsto x |>.comp hg).eventually (Ioi_mem_nhds hx'.1.1)
  have h1 := ((continuous_apply_fin2 1).tendsto x |>.comp hg).eventually (Ioi_mem_nhds hx'.2.1)
  filter_upwards [hg_box, h0, h1] with y hy hy0 hy1
  have hy' := mem_box01_iff.mp hy
  exact mem_hjbDomain_iff.mpr ⟨⟨hy0, hy'.1.2⟩, ⟨hy1, hy'.2.2⟩⟩

/-! ### Section 4: Viscosity Existence, Comparison Principle, and Uniqueness Repair -/

/-- Viscosity existence: for every compact admissible direction set $A$ and continuous
non-negative cost $f$ on $[0, 1]^2$, `valueFunction f` is a viscosity solution. -/
theorem valueFunction_isHJBViscositySolution {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : IsCompactDirectionSet A) {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContinuousOn f box01) (hf_nonneg : ∀ z ∈ box01, 0 ≤ f z) :
    IsHJBViscositySolution A f (valueFunction f) := by
  have hS2 := isCompactDirectionSet_lpDirectionSphere (r := 2) one_le_two
  have hsup_u : IsHJBSupersolution A f (valueFunction f) := by
    simpa [one_mul] using isHJBSupersolution_of_subset_nonnegQuadrant
      (isAdmissibleDirectionSet_iff.mp (isCompactDirectionSet_iff.mp hA).1).1
      hf hf_nonneg (c := 1) le_rfl
  refine isHJBViscositySolution_iff.mpr ⟨continuousOn_valueFunction hf hf_nonneg,
    fun t ht ↦ valueFunction_vec2_zero_and_zero f ht, ?_, hsup_u⟩
  rw [isHJBSubsolution_iff]; intro x hx φ hφ htouch
  rcases TauCeti.PDE.touchesFromAboveOn_iff.mp htouch with ⟨hx_hjb, hφ_eq, htouch_ev⟩
  have hx_box := hjbDomain_subset_box01 hx_hjb; have hx_dom := mem_hjbDomain_iff.mp hx_hjb
  obtain ⟨γ, hγ, hlip0, hlip1, hspeed, hopt⟩ := exists_constL1Speed_maximizer_valueFunction
    hf hf_nonneg hx_box (by linarith [hx_dom.1.1, hx_dom.2.1])
  rcases isAdmissiblePathTo_iff.mp hγ with ⟨hac, _, hγ1, _⟩
  have ht1_lim : Tendsto (fun h : ℝ ↦ 1 - h) (𝓝[>] 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mono_left nhdsWithin_le_nhds)
  have htend_γ : Tendsto (fun h : ℝ ↦ γ (1 - h)) (𝓝[>] 0) (𝓝 x) := by
    have ht1 : Tendsto (fun h : ℝ ↦ 1 - h) (𝓝[>] 0) (𝓝[Set.Icc (0 : ℝ) 1] 1) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht1_lim
        (by filter_upwards [eventually_mem_set.mpr (Ioo_mem_nhdsGT zero_lt_one)] with h hh
            exact ⟨by linarith [hh.2], by linarith [hh.1]⟩)
    have hc := ((by simpa [uIcc_of_le zero_le_one] using hac.continuousOn :
      ContinuousOn γ (Set.Icc 0 1)) 1 ⟨zero_le_one, le_rfl⟩).tendsto.comp ht1
    rwa [hγ1] at hc
  have htouch_ray : ∀ᶠ h in 𝓝[>] 0, valueFunction f (γ (1 - h)) ≤ φ (γ (1 - h)) :=
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend_γ
      (mem_hjbDomain_eventually_of_tendsto hx_hjb htend_γ
        (by filter_upwards [eventually_mem_set.mpr (Ioo_mem_nhdsGT zero_lt_one)] with h hh
            exact (hγ.mem_box01_of_mem_Icc ⟨zero_lt_one, le_rfl⟩ hx_box (s := 1 - h)
              ⟨by linarith [hh.2], by linarith [hh.1]⟩).1))).eventually htouch_ev
  have hlo := (hasGradientAt_iff_hasFDerivAt.mp
    (hφ.differentiableAt one_ne_zero).hasGradientAt).isLittleO
  have hstep : ∀ k : ℕ, ∃ α : EuclideanSpace ℝ (Fin 2),
      α ∈ nonnegQuadrant ∧ ‖α‖ ≤ 2 * Real.sqrt 2 ∧ α 0 + α 1 = x 0 + x 1 ∧
      -((1 / ((k : ℝ) + 1)) * (2 * Real.sqrt 2)) ≤
        -⟪∇ φ x, α⟫_ℝ + (f x + 1 / ((k : ℝ) + 1)) * Real.sqrt (α 0 * α 1) := fun k ↦ by
    set η : ℝ := 1 / ((k : ℝ) + 1); have hη : 0 < η := one_div_pos.mpr (Nat.cast_add_one_pos k)
    obtain ⟨r, hr, hball_f⟩ := Metric.continuousWithinAt_iff.mp (hf x hx_box) η hη
    have hlo_ev : ∀ᶠ y in 𝓝 x, ‖φ y - φ x - ⟪∇ φ x, y - x⟫_ℝ‖ ≤ η * ‖y - x‖ :=
      (hlo.bound hη).mono fun y hy ↦ by simpa [InnerProductSpace.toDual_apply_apply] using hy
    obtain ⟨h, hh01, htouch_h, hlo_h, hr_h⟩ :=
      ((eventually_mem_set.mpr (Ioo_mem_nhdsGT zero_lt_one)).and
        (htouch_ray.and ((htend_γ.eventually hlo_ev).and
          (htend_γ.eventually (Metric.ball_mem_nhds x hr))))).exists
    set α : EuclideanSpace ℝ (Fin 2) := h⁻¹ • (x - γ (1 - h))
    have h1h_mem : 1 - h ∈ unitInterval01 :=
      mem_unitInterval01_iff.mpr ⟨by linarith [hh01.2], by linarith [hh01.1]⟩
    have h1_mem : (1 : ℝ) ∈ unitInterval01 := mem_unitInterval01_iff.mpr ⟨zero_le_one, le_rfl⟩
    have hle_c : CoordLe (γ (1 - h)) x := by
      simpa [hγ1] using hγ.coordLe h1h_mem h1_mem (by linarith [hh01.1])
    have hα_nn : α ∈ nonnegQuadrant := by
      have hc := coordLe_iff.mp hle_c; rw [mem_nonnegQuadrant_iff]
      exact ⟨by simp [α, mul_nonneg (inv_nonneg.mpr hh01.1.le) (sub_nonneg.mpr hc.1)],
        by simp [α, mul_nonneg (inv_nonneg.mpr hh01.1.le) (sub_nonneg.mpr hc.2)]⟩
    have hα_le2 : α 0 ≤ 2 ∧ α 1 ≤ 2 := by
      have hd0 := lipschitzOnWith_iff_dist_le_mul.mp hlip0 1 h1_mem (1 - h) h1h_mem
      have hd1 := lipschitzOnWith_iff_dist_le_mul.mp hlip1 1 h1_mem (1 - h) h1h_mem
      rw [hγ1, Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (coordLe_iff.mp hle_c).1),
        show (1 : ℝ) - (1 - h) = h by ring, abs_of_pos hh01.1] at hd0
      rw [hγ1, Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (coordLe_iff.mp hle_c).2),
        show (1 : ℝ) - (1 - h) = h by ring, abs_of_pos hh01.1] at hd1
      simp only [α, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, ← div_eq_inv_mul,
        div_le_iff₀ hh01.1]
      exact ⟨by exact_mod_cast hd0, by exact_mod_cast hd1⟩
    have hα_sum : α 0 + α 1 = x 0 + x 1 := by
      simp only [α, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      have hsp := hspeed (1 - h) h1h_mem
      rw [← mul_add, show x 0 - γ (1 - h) 0 + (x 1 - γ (1 - h) 1) = h * (x 0 + x 1) by linarith,
        inv_mul_cancel_left₀ hh01.1.ne']
    have hα_norm_le : ‖α‖ ≤ 2 * Real.sqrt 2 := by
      rw [norm_eq_sqrt_fin2]; have hα_nn' := mem_nonnegQuadrant_iff.mp hα_nn
      have hsq : α 0 ^ 2 + α 1 ^ 2 ≤ (2 * Real.sqrt 2) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; nlinarith [hα_nn'.1, hα_nn'.2, hα_le2.1, hα_le2.2]
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
    have hact_eq : valueFunction f x - valueFunction f (γ (1 - h)) =
        pathActionOn f (1 - h) 1 γ := by
      have h1 := valueFunction_eq_pathActionOn_of_optimal hf hx_box hγ
        (by rwa [variationalObjective_def]) h1_mem
      have h2 := valueFunction_eq_pathActionOn_of_optimal hf hx_box hγ
        (by rwa [variationalObjective_def]) h1h_mem
      have hadj := pathActionOn_add_adjacent hf hγ ⟨zero_lt_one, le_rfl⟩ hx_box
        (a := 0) (b := 1 - h) (c := 1) le_rfl (by linarith [hh01.2]) (by linarith [hh01.1]) le_rfl
      rw [hγ1] at h1; linarith
    have hx_eq : x - γ (1 - h) = h • α := (smul_inv_smul₀ hh01.1.ne' _).symm
    have hcs : pathActionOn f (1 - h) 1 γ ≤ (f x + η) * (h * Real.sqrt (α 0 * α 1)) := by
      have hf_on : ∀ s ∈ Set.Icc (1 - h) 1, f (γ s) ≤ f x + η := fun s hs ↦ by
        have hs01 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hs.1, hh01.2], hs.2⟩
        have hdist_le : dist (γ s) x ≤ dist (γ (1 - h)) x := by
          rw [dist_eq_norm, dist_eq_norm, norm_eq_sqrt_fin2, norm_eq_sqrt_fin2]
          have hc_s := coordLe_iff.mp (hγ.coordLe (mem_unitInterval01_iff.mpr hs01) h1_mem hs.2)
          have hc_1h := coordLe_iff.mp (hγ.coordLe h1h_mem (mem_unitInterval01_iff.mpr hs01) hs.1)
          rw [hγ1] at hc_s
          refine Real.sqrt_le_sqrt (add_le_add ?_ ?_) <;> simp only [PiLp.sub_apply] <;>
            nlinarith [hc_s.1, hc_1h.1, hc_s.2, hc_1h.2]
        have hclose := hball_f (hγ.mem_box01_of_mem_Icc ⟨zero_lt_one, le_rfl⟩ hx_box hs01).1
          (hdist_le.trans_lt hr_h)
        rw [Real.dist_eq] at hclose; linarith [(abs_lt.mp hclose).2]
      have hcs0 := pathActionOn_le_mul_sqrt hf hγ ⟨zero_lt_one, le_rfl⟩ hx_box
        (a := 1 - h) (b := 1) (M := f x + η) (by linarith [hh01.2]) (by linarith [hh01.1]) le_rfl
        (add_nonneg (hf_nonneg x hx_box) hη.le) hf_on
      rw [hγ1] at hcs0
      have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hx_eq
      have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hx_eq
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at h0 h1
      rwa [h0, h1, show (h * α 0) * (h * α 1) = h ^ 2 * (α 0 * α 1) by ring,
        Real.sqrt_mul (sq_nonneg h), Real.sqrt_sq hh01.1.le] at hcs0
    have hlo_bound : ⟪∇ φ x, x - γ (1 - h)⟫_ℝ - η * ‖x - γ (1 - h)‖ ≤ φ x - φ (γ (1 - h)) := by
      rw [Real.norm_eq_abs] at hlo_h; have h1 := (abs_le.mp hlo_h).2
      rw [show γ (1 - h) - x = -(x - γ (1 - h)) by abel, inner_neg_right, norm_neg] at h1; linarith
    rw [hx_eq, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hh01.1.le] at hlo_bound
    have hdiv := le_of_mul_le_mul_left (show h * (⟪∇ φ x, α⟫_ℝ - η * ‖α‖) ≤
      h * ((f x + η) * Real.sqrt (α 0 * α 1)) by linarith) hh01.1
    exact ⟨α, hα_nn, hα_norm_le, hα_sum, by nlinarith [mul_le_mul_of_nonneg_left hα_norm_le hη.le]⟩
  choose αSeq hα_nn hα_norm hα_sum hα_ineq using hstep
  set S : Set (EuclideanSpace ℝ (Fin 2)) :=
    closedBall 0 (2 * Real.sqrt 2) ∩ nonnegQuadrant ∩ {a | a 0 + a 1 = x 0 + x 1}
  have hS_comp : IsCompact S := ((isCompact_closedBall 0 (2 * Real.sqrt 2)).inter_right
    (nonnegQuadrant_def ▸
      ((isClosed_le continuous_const (continuous_apply_fin2 0)).inter
        (isClosed_le continuous_const (continuous_apply_fin2 1))))).inter_right
    (isClosed_eq ((continuous_apply_fin2 0).add (continuous_apply_fin2 1)) continuous_const)
  obtain ⟨αStar, hαStar, sub, hsub_mono, hsub_tend⟩ := hS_comp.tendsto_subseq fun k ↦
    ⟨⟨mem_closedBall_zero_iff.mpr (hα_norm k), hα_nn k⟩, hα_sum k⟩
  have hinv : Tendsto (fun j ↦ 1 / ((sub j : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hsub_mono.tendsto_atTop
  have hlim_rhs : Tendsto (fun j ↦ -⟪∇ φ x, αSeq (sub j)⟫_ℝ +
      (f x + 1 / ((sub j : ℝ) + 1)) * Real.sqrt (αSeq (sub j) 0 * αSeq (sub j) 1)) atTop
      (𝓝 (-⟪∇ φ x, αStar⟫_ℝ + f x * Real.sqrt (αStar 0 * αStar 1))) := by
    have h := ((tendsto_const_nhds (x := ∇ φ x)).inner hsub_tend).neg.add
      (((tendsto_const_nhds (x := f x)).add hinv).mul ((Real.continuous_sqrt.tendsto _).comp
        ((((continuous_apply_fin2 0).tendsto _).comp hsub_tend).mul
          (((continuous_apply_fin2 1).tendsto _).comp hsub_tend))))
    rwa [add_zero] at h
  have hterm_star : 0 ≤ hamiltonianTerm f x (∇ φ x) αStar := by
    rw [hamiltonianTerm_def]
    exact le_of_tendsto_of_tendsto
      (by simpa using (hinv.mul (tendsto_const_nhds (x := 2 * Real.sqrt 2))).neg)
      hlim_rhs (Filter.Eventually.of_forall fun j ↦ hα_ineq (sub j))
  have hαStar_ne : αStar ≠ 0 := fun h0 ↦ by
    have hsum := hαStar.2; rw [mem_ofPred_eq, h0] at hsum
    simp only [PiLp.zero_apply, add_zero] at hsum; linarith [hx_dom.1.1, hx_dom.2.1]
  have hβ_nn : 0 ≤ hamiltonianTerm f x (∇ φ x) (‖αStar‖⁻¹ • αStar) := by
    rw [hamiltonianTerm_smul f x (∇ φ x) αStar (inv_nonneg.mpr (norm_nonneg αStar))]
    exact mul_nonneg (inv_nonneg.mpr (norm_nonneg αStar)) hterm_star
  exact (hamiltonianEReal_nonneg_iff_of_isCompactDirectionSet hA hS2 f x (∇ φ x)).1.mpr
    (by rw [hamiltonianEReal_def]
        exact (EReal.coe_le_coe_iff.mpr hβ_nn).trans
          (le_iSup₂_of_le _ (unit_smul_mem_lpDirectionSphere hαStar.1.2 hαStar_ne) le_rfl))

private theorem hjb_comparisonPrinciple_smooth_aux {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : IsCompactDirectionSet A) {f u₁ u₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContinuousOn f box01) (hu₁ : UpperSemicontinuousOn u₁ box01)
    (hu₂ : LowerSemicontinuousOn u₂ box01) (hbd : ∀ z ∈ inflowBoundary, u₁ z ≤ u₂ z)
    (Q : EuclideanSpace ℝ (Fin 2) → Prop) (hQ : ∀ x ∈ box01, ∀ y ∈ box01, 0 < u₁ x - u₂ y → Q x)
    (hsub : ∀ x ∈ hjbDomain, Q x → ∀ φ : EuclideanSpace ℝ (Fin 2) → ℝ,
      ContDiff ℝ ⊤ φ → TauCeti.PDE.TouchesFromAboveOn hjbDomain u₁ φ x →
        (0 : EReal) ≤ hamiltonianEReal A f x (∇ φ x))
    (hsup : ∀ x ∈ hjbDomain, ∀ φ : EuclideanSpace ℝ (Fin 2) → ℝ,
      ContDiff ℝ ⊤ φ → TauCeti.PDE.TouchesFromBelowOn hjbDomain u₂ φ x →
        hamiltonianEReal A f x (∇ φ x) ≤ 0) :
    ∀ x ∈ box01, u₁ x ≤ u₂ x := by
  by_contra! hnot; obtain ⟨x₀, hx₀, _⟩ := hnot
  have hne_box : box01.Nonempty := ⟨0, by simp [mem_box01_iff]⟩
  have hne_prod : (box01 ×ˢ box01).Nonempty := ⟨(0, 0), by simp [mem_box01_iff]⟩
  obtain ⟨xmax, hxmax_mem, hxmax⟩ :=
    (by simpa [sub_eq_add_neg] using hu₁.add hu₂.neg :
      UpperSemicontinuousOn (fun z ↦ u₁ z - u₂ z) box01).exists_isMaxOn hne_box isCompact_box01
  set M₀ : ℝ := u₁ xmax - u₂ xmax
  have hM₀_pos : 0 < M₀ := by have := hxmax hx₀; dsimp [M₀] at *; linarith
  obtain ⟨xtop, _, hxtop⟩ := hu₁.exists_isMaxOn hne_box isCompact_box01
  obtain ⟨ybot, _, hybot⟩ := hu₂.neg.exists_isMaxOn hne_box isCompact_box01
  set B : ℝ := u₁ xtop - u₂ ybot; set δ : ℝ := min 1 (M₀ / 8)
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδ_le_M : δ ≤ M₀ / 8 := min_le_right _ _
  have hx₀'_val : (u₁ xmax - δ * (xmax 0 + xmax 1)) - u₂ xmax ≥ 3 * M₀ / 4 := by
    have hmx := mem_box01_iff.mp hxmax_mem; nlinarith [hmx.1.2, hmx.2.2]
  have hu₁_tilde : UpperSemicontinuousOn (fun z ↦ u₁ z - δ * (z 0 + z 1)) box01 := by
    have hc : Continuous fun z : EuclideanSpace ℝ (Fin 2) ↦ -(δ * (z 0 + z 1)) :=
      (continuous_const.mul ((continuous_apply_fin2 0).add (continuous_apply_fin2 1))).neg
    simpa [sub_eq_add_neg] using hu₁.add hc.continuousOn.upperSemicontinuousOn
  have hex_max : ∀ k : ℕ, ∃ p ∈ box01 ×ˢ box01, ∀ q ∈ box01 ×ˢ box01,
      (u₁ q.1 - δ * (q.1 0 + q.1 1)) - u₂ q.2 - ((k : ℝ) / 2) * ‖q.1 - q.2‖ ^ 2 ≤
        (u₁ p.1 - δ * (p.1 0 + p.1 1)) - u₂ p.2 - ((k : ℝ) / 2) * ‖p.1 - p.2‖ ^ 2 := fun k ↦ by
    have h1 := hu₁_tilde.comp (continuous_fst.continuousOn (s := box01 ×ˢ box01)) fun _ hp ↦ hp.1
    have h2 := hu₂.neg.comp (continuous_snd.continuousOn (s := box01 ×ˢ box01)) fun _ hp ↦ hp.2
    have h3 : Continuous fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        -(((k : ℝ) / 2) * ‖p.1 - p.2‖ ^ 2) :=
      (continuous_const.mul ((continuous_fst.sub continuous_snd).norm.pow 2)).neg
    exact (by simpa [sub_eq_add_neg, add_assoc] using
      (h1.add h2).add h3.continuousOn.upperSemicontinuousOn :
      UpperSemicontinuousOn (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        (u₁ p.1 - δ * (p.1 0 + p.1 1)) - u₂ p.2 - ((k : ℝ) / 2) * ‖p.1 - p.2‖ ^ 2)
        (box01 ×ˢ box01)).exists_isMaxOn hne_prod (isCompact_box01.prod isCompact_box01)
  choose pSeq hpSeq hpMax using hex_max
  set xSeq : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ (pSeq k).1
  set ySeq : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ (pSeq k).2
  have hxy_ge : ∀ k : ℕ, 3 * M₀ / 4 ≤ (u₁ (xSeq k) - δ * (xSeq k 0 + xSeq k 1)) - u₂ (ySeq k) -
      ((k : ℝ) / 2) * ‖xSeq k - ySeq k‖ ^ 2 := fun k ↦ by
    have hkm := hpMax k (xmax, xmax) ⟨hxmax_mem, hxmax_mem⟩
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, sub_zero] at hkm
    exact hx₀'_val.trans hkm
  have hxy_diff_pos : ∀ k : ℕ, 3 * M₀ / 4 ≤ u₁ (xSeq k) - u₂ (ySeq k) := fun k ↦ by
    have hmem := mem_box01_iff.mp (hpSeq k).1
    have h1 : 0 ≤ δ * (xSeq k 0 + xSeq k 1) := mul_nonneg hδ.le (by linarith [hmem.1.1, hmem.2.1])
    have h2 : 0 ≤ ((k : ℝ) / 2) * ‖xSeq k - ySeq k‖ ^ 2 := by positivity
    linarith [hxy_ge k]
  have hdist_tend : Tendsto (fun k ↦ ‖xSeq k - ySeq k‖) atTop (𝓝 0) := by
    have hpen_le : ∀ k : ℕ, ((k : ℝ) / 2) * ‖xSeq k - ySeq k‖ ^ 2 ≤ B := fun k ↦ by
      have h1 : u₁ (xSeq k) ≤ u₁ xtop := hxtop (hpSeq k).1
      have h2 : -u₂ (ySeq k) ≤ -u₂ ybot := hybot (hpSeq k).2
      have hmem := mem_box01_iff.mp (hpSeq k).1
      have h3 : 0 ≤ δ * (xSeq k 0 + xSeq k 1) := mul_nonneg hδ.le (by linarith [hmem.1.1, hmem.2.1])
      linarith [hxy_ge k]
    have hsq_tend : Tendsto (fun k : ℕ ↦ ‖xSeq k - ySeq k‖ ^ 2) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        ((tendsto_const_nhds (x := 2 * B)).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) ?_
      filter_upwards [eventually_ge_atTop 1] with k hk
      rw [le_div_iff₀ (Nat.cast_pos.mpr hk)]; linarith [hpen_le k]
    have hrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tend; rw [Real.sqrt_zero] at hrt
    exact hrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
  obtain ⟨xStar, hxStar, φ, hφ_mono, hx_tend⟩ :=
    isCompact_box01.tendsto_subseq fun k ↦ (hpSeq k).1
  have hy_tend : Tendsto (fun j ↦ ySeq (φ j)) atTop (𝓝 xStar) := by
    have h := hx_tend.sub
      ((tendsto_zero_iff_norm_tendsto_zero.mpr hdist_tend).comp hφ_mono.tendsto_atTop)
    rw [sub_zero] at h; exact h.congr fun j ↦ by dsimp only [xSeq, ySeq, Function.comp_apply]; abel
  have htx : Tendsto (fun j ↦ xSeq (φ j)) atTop (𝓝[box01] xStar) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx_tend
      (Filter.Eventually.of_forall fun j ↦ (hpSeq (φ j)).1)
  have hty : Tendsto (fun j ↦ ySeq (φ j)) atTop (𝓝[box01] xStar) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hy_tend
      (Filter.Eventually.of_forall fun j ↦ (hpSeq (φ j)).2)
  have hstar_gap : 3 * M₀ / 4 ≤ u₁ xStar - u₂ xStar := by
    by_contra! hlt
    set η : ℝ := (3 * M₀ / 4 - (u₁ xStar - u₂ xStar)) / 2
    have hη : 0 < η := by dsimp [η]; linarith
    obtain ⟨j, hj1, hj2⟩ := ((htx.eventually (hu₁ xStar hxStar (u₁ xStar + η) (by linarith))).and
      (hty.eventually (hu₂ xStar hxStar (u₂ xStar - η) (by linarith)))).exists
    have hη_eq : 2 * η = 3 * M₀ / 4 - (u₁ xStar - u₂ xStar) := by dsimp [η]; ring
    linarith [hxy_diff_pos (φ j)]
  have hxStar_dom : xStar ∈ hjbDomain := by
    have hnot_bd : xStar ∉ inflowBoundary := fun hmem ↦ by linarith [hbd xStar hmem]
    rw [mem_inflowBoundary_iff, not_and_or, not_or] at hnot_bd
    rcases hnot_bd with hnot_box | ⟨h0_ne, h1_ne⟩
    · exact absurd hxStar hnot_box
    · have hbx := mem_box01_iff.mp hxStar
      exact mem_hjbDomain_iff.mpr ⟨⟨lt_of_le_of_ne hbx.1.1 (Ne.symm h0_ne), hbx.1.2⟩,
        ⟨lt_of_le_of_ne hbx.2.1 (Ne.symm h1_ne), hbx.2.2⟩⟩
  rcases (isAdmissibleDirectionSet_iff.mp (isCompactDirectionSet_iff.mp hA).1).2.2 with
    ⟨c₀, hc₀, hnorm_lb⟩
  have hf_small_ev :
      ∀ᶠ j in atTop, |f (xSeq (φ j)) - f (ySeq (φ j))| * dirMaxGeomMean A < δ * c₀ := by
    have hf_diff : Tendsto (fun j ↦ |f (xSeq (φ j)) - f (ySeq (φ j))|) atTop (𝓝 0) := by
      simpa [sub_self, abs_zero] using
        (((hf xStar hxStar).tendsto.comp htx).sub ((hf xStar hxStar).tendsto.comp hty)).abs
    have hmul := hf_diff.mul (tendsto_const_nhds (x := dirMaxGeomMean A))
    rw [zero_mul] at hmul; exact hmul.eventually (Iio_mem_nhds (mul_pos hδ hc₀))
  obtain ⟨j, hxj, hyj, hfj⟩ := ((mem_hjbDomain_eventually_of_tendsto hxStar_dom hx_tend
    (Filter.Eventually.of_forall fun j ↦ (hpSeq (φ j)).1)).and
    ((mem_hjbDomain_eventually_of_tendsto hxStar_dom hy_tend
      (Filter.Eventually.of_forall fun j ↦ (hpSeq (φ j)).2)).and hf_small_ev)).exists
  set k : ℕ := φ j; set xk : EuclideanSpace ℝ (Fin 2) := xSeq k
  set yk : EuclideanSpace ℝ (Fin 2) := ySeq k
  let φ₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦
    u₁ xk + δ * (z 0 - xk 0 + (z 1 - xk 1)) + ((k : ℝ) / 2) * (‖z - yk‖ ^ 2 - ‖xk - yk‖ ^ 2)
  let φ₂ : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦
    u₂ yk - ((k : ℝ) / 2) * (‖xk - w‖ ^ 2 - ‖xk - yk‖ ^ 2)
  have hsq_cd : ∀ y : EuclideanSpace ℝ (Fin 2), ContDiff ℝ ⊤ (fun z ↦ ‖z - y‖ ^ 2) := fun y ↦ by
    have hs : ContDiff ℝ ⊤ (fun z : EuclideanSpace ℝ (Fin 2) ↦ z - y) :=
      contDiff_id.sub contDiff_const
    simpa [real_inner_self_eq_norm_sq] using hs.inner ℝ hs
  have hφ₁_cd : ContDiff ℝ ⊤ φ₁ := by
    rw [show φ₁ = fun z ↦ u₁ xk + δ * ((coordCLM 0 z - xk 0) + (coordCLM 1 z - xk 1)) +
        ((k : ℝ) / 2) * (‖z - yk‖ ^ 2 - ‖xk - yk‖ ^ 2) from
      by ext z; simp only [φ₁, coordCLM_apply]]
    exact (contDiff_const.add (contDiff_const.mul
      (((coordCLM 0).contDiff.sub contDiff_const).add
        ((coordCLM 1).contDiff.sub contDiff_const)))).add
      (contDiff_const.mul ((hsq_cd yk).sub contDiff_const))
  have hφ₂_cd : ContDiff ℝ ⊤ φ₂ := by
    rw [show φ₂ = fun w ↦ u₂ yk - ((k : ℝ) / 2) * (‖w - xk‖ ^ 2 - ‖xk - yk‖ ^ 2) from by
      ext w; simp only [φ₂, norm_sub_rev]]
    exact contDiff_const.sub (contDiff_const.mul ((hsq_cd xk).sub contDiff_const))
  have hφ₁_touch : TauCeti.PDE.TouchesFromAboveOn hjbDomain u₁ φ₁ xk :=
    TauCeti.PDE.touchesFromAboveOn_iff.mpr ⟨hxj, by simp [φ₁],
      eventually_nhdsWithin_of_forall fun z hz ↦ by
        have hmax := hpMax k (z, yk) ⟨hjbDomain_subset_box01 hz, (hpSeq k).2⟩
        dsimp [φ₁] at *; linarith⟩
  have hφ₂_touch : TauCeti.PDE.TouchesFromBelowOn hjbDomain u₂ φ₂ yk :=
    TauCeti.PDE.touchesFromBelowOn_iff.mpr ⟨hyj, by simp [φ₂],
      eventually_nhdsWithin_of_forall fun w hw ↦ by
        have hmax := hpMax k (xk, w) ⟨(hpSeq k).1, hjbDomain_subset_box01 hw⟩
        dsimp [φ₂] at *; linarith⟩
  have hgrad₁ : ∇ φ₁ xk = δ • vec2 1 1 + (k : ℝ) • (xk - yk) := by
    let g₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦
      ⟪δ • vec2 1 1, z⟫_ℝ + (u₁ xk - δ * (xk 0 + xk 1) - ((k : ℝ) / 2) * ‖xk - yk‖ ^ 2)
    let g₂ : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ ((k : ℝ) / 2) • ‖z - yk‖ ^ 2
    have hφ₁_eq : φ₁ = g₁ + g₂ := by
      ext z; simp only [φ₁, g₁, g₂, Pi.add_apply, smul_eq_mul, real_inner_smul_left,
        inner_eq_sum_fin2, vec2_zero_apply, vec2_one_apply]; ring
    have hg₁_diff : DifferentiableAt ℝ g₁ xk :=
      (innerSL ℝ (δ • vec2 1 1)).differentiableAt.add (differentiableAt_const _)
    have hg₂_grad : ∇ g₂ xk = (k : ℝ) • (xk - yk) := by
      change ∇ (((k : ℝ) / 2) • fun z ↦ ‖z - yk‖ ^ 2) xk = _
      rw [TauCeti.gradient_const_smul, TauCeti.gradient_norm_sq_sub, conj_trivial, smul_smul,
        show ((k : ℝ) / 2) * 2 = k by ring]
    rw [hφ₁_eq, TauCeti.gradient_add hg₁_diff (((hsq_cd yk).const_smul ((k : ℝ) / 2)).differentiable
      (by simp) xk), gradient_inner_add_const, hg₂_grad]
  have hgrad₂ : ∇ φ₂ yk = (k : ℝ) • (xk - yk) := by
    let g₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ u₂ yk + ((k : ℝ) / 2) * ‖xk - yk‖ ^ 2
    let g₂ : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ ((k : ℝ) / 2) • ‖w - xk‖ ^ 2
    have hφ₂_eq : φ₂ = g₀ - g₂ := by
      ext w; simp only [φ₂, g₀, g₂, Pi.sub_apply, smul_eq_mul, norm_sub_rev]; ring
    have hg₂_grad : ∇ g₂ yk = -((k : ℝ) • (xk - yk)) := by
      change ∇ (((k : ℝ) / 2) • fun w ↦ ‖w - xk‖ ^ 2) yk = _
      rw [TauCeti.gradient_const_smul, TauCeti.gradient_norm_sq_sub, conj_trivial, smul_smul,
        show ((k : ℝ) / 2) * 2 = k by ring, ← neg_sub, smul_neg]
    rw [hφ₂_eq, TauCeti.gradient_sub (differentiableAt_const _)
      (((hsq_cd xk).const_smul ((k : ℝ) / 2)).differentiable (by simp) yk),
      (hasGradientAt_const yk _).gradient, hg₂_grad, zero_sub, neg_neg]
  have hsub_k := hsub xk hxj (hQ xk (hpSeq k).1 yk (hpSeq k).2 (by linarith [hxy_diff_pos k]))
    φ₁ hφ₁_cd hφ₁_touch
  have hsup_k := hsup yk hyj φ₂ hφ₂_cd hφ₂_touch
  rw [hamiltonianEReal_eq_coe_hamiltonian hA, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hsub_k
  obtain ⟨α, hα, hsup_att⟩ := exists_max_hamiltonian hA f xk (∇ φ₁ xk)
  rw [hsup_att, hamiltonianTerm_def, hgrad₁, inner_add_left, real_inner_smul_left,
    show ⟪vec2 1 1, α⟫_ℝ = α 0 + α 1 by rw [inner_eq_sum_fin2]; simp] at hsub_k
  have hsup_α : hamiltonianTerm f yk (∇ φ₂ yk) α ≤ 0 := by
    rw [hamiltonianEReal_def] at hsup_k
    exact EReal.coe_le_coe_iff.mp ((le_iSup₂_of_le α hα le_rfl).trans hsup_k)
  rw [hamiltonianTerm_def, hgrad₂] at hsup_α
  have hα_nn := mem_nonnegQuadrant_iff.mp
    ((isAdmissibleDirectionSet_iff.mp (isCompactDirectionSet_iff.mp hA).1).1 hα)
  have hsum_ge_norm : ‖α‖ ≤ α 0 + α 1 := by
    rw [norm_eq_sqrt_fin2]
    exact (Real.sqrt_le_sqrt (by nlinarith [hα_nn.1, hα_nn.2])).trans_eq
      (Real.sqrt_sq (by linarith [hα_nn.1, hα_nn.2]))
  have hleft : δ * c₀ ≤ δ * (α 0 + α 1) :=
    mul_le_mul_of_nonneg_left ((hnorm_lb α hα).trans hsum_ge_norm) hδ.le
  have hright : (f xk - f yk) * Real.sqrt (α 0 * α 1) ≤ |f xk - f yk| * dirMaxGeomMean A :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.sqrt_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (sqrt_mul_le_dirMaxGeomMean hA hα) (abs_nonneg _))
  linarith

/-- Smooth test-function comparison principle on $[0, 1]^2$ for any compact admissible direction
set $A$. -/
theorem hjb_comparisonPrinciple_smooth {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : IsCompactDirectionSet A) {f u₁ u₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContinuousOn f box01) (hu₁ : UpperSemicontinuousOn u₁ box01)
    (hu₂ : LowerSemicontinuousOn u₂ box01) (hbd : ∀ z ∈ inflowBoundary, u₁ z ≤ u₂ z)
    (hsub : ∀ x ∈ hjbDomain, ∀ φ : EuclideanSpace ℝ (Fin 2) → ℝ,
      ContDiff ℝ ⊤ φ → TauCeti.PDE.TouchesFromAboveOn hjbDomain u₁ φ x →
        (0 : EReal) ≤ hamiltonianEReal A f x (∇ φ x))
    (hsup : ∀ x ∈ hjbDomain, ∀ φ : EuclideanSpace ℝ (Fin 2) → ℝ,
      ContDiff ℝ ⊤ φ → TauCeti.PDE.TouchesFromBelowOn hjbDomain u₂ φ x →
        hamiltonianEReal A f x (∇ φ x) ≤ 0) :
    ∀ x ∈ box01, u₁ x ≤ u₂ x :=
  hjb_comparisonPrinciple_smooth_aux hA hf hu₁ hu₂ hbd (fun _ ↦ True) (fun _ _ _ _ _ ↦ trivial)
    (fun x hx _ φ hφ ht ↦ hsub x hx φ hφ ht) hsup

/-- Positive-locus smooth test-function comparison principle on $[0, 1]^2$: the subsolution
inequality on $u_1$ is only required where $u_1(x) > 0$, provided $u_2 \ge 0$ on $[0, 1]^2$. -/
theorem hjb_comparisonPrinciple_smooth_posSub {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : IsCompactDirectionSet A) {f u₁ u₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContinuousOn f box01) (hu₁ : UpperSemicontinuousOn u₁ box01)
    (hu₂ : LowerSemicontinuousOn u₂ box01) (hu₂_nn : ∀ z ∈ box01, 0 ≤ u₂ z)
    (hbd : ∀ z ∈ inflowBoundary, u₁ z ≤ u₂ z)
    (hsub : ∀ x ∈ hjbDomain, 0 < u₁ x → ∀ φ : EuclideanSpace ℝ (Fin 2) → ℝ,
      ContDiff ℝ ⊤ φ → TauCeti.PDE.TouchesFromAboveOn hjbDomain u₁ φ x →
        (0 : EReal) ≤ hamiltonianEReal A f x (∇ φ x))
    (hsup : ∀ x ∈ hjbDomain, ∀ φ : EuclideanSpace ℝ (Fin 2) → ℝ,
      ContDiff ℝ ⊤ φ → TauCeti.PDE.TouchesFromBelowOn hjbDomain u₂ φ x →
        hamiltonianEReal A f x (∇ φ x) ≤ 0) :
    ∀ x ∈ box01, u₁ x ≤ u₂ x :=
  hjb_comparisonPrinciple_smooth_aux hA hf hu₁ hu₂ hbd (fun x ↦ 0 < u₁ x)
    (fun _ _ y hy hpos ↦ by linarith [hu₂_nn y hy]) hsub hsup

/-- Viscosity comparison principle on $[0, 1]^2$ for any compact admissible direction set $A$. -/
theorem hjb_comparisonPrinciple {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : IsCompactDirectionSet A) {f u₁ u₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContinuousOn f box01) (hu₁ : UpperSemicontinuousOn u₁ box01)
    (hu₂ : LowerSemicontinuousOn u₂ box01) (hbd : ∀ z ∈ inflowBoundary, u₁ z ≤ u₂ z)
    (hsub : IsHJBSubsolution A f u₁) (hsup : IsHJBSupersolution A f u₂) :
    ∀ x ∈ box01, u₁ x ≤ u₂ x := by
  rw [isHJBSubsolution_iff] at hsub; rw [isHJBSupersolution_iff] at hsup
  exact hjb_comparisonPrinciple_smooth hA hf hu₁ hu₂ hbd
    (fun x hx φ hφ ht ↦ hsub x hx φ (hφ.of_le le_top).contDiffAt ht)
    (fun x hx φ hφ ht ↦ hsup x hx φ (hφ.of_le le_top).contDiffAt ht)

private lemma inflowBoundary_eq_union :
    inflowBoundary =
      (fun t ↦ vec2 0 t) '' unitInterval01 ∪ (fun t ↦ vec2 t 0) '' unitInterval01 := by
  ext z
  simp only [mem_inflowBoundary_iff, mem_box01_iff, Set.mem_union, Set.mem_image,
    mem_unitInterval01_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨⟨hz00, hz01⟩, ⟨hz10, hz11⟩⟩, hz0 | hz1⟩
    · exact Or.inl ⟨z 1, ⟨hz10, hz11⟩, by have h := vec2_eta z; rw [hz0] at h; exact h⟩
    · exact Or.inr ⟨z 0, ⟨hz00, hz01⟩, by have h := vec2_eta z; rw [hz1] at h; exact h⟩
  · rintro (⟨t, ⟨ht0, ht1⟩, rfl⟩ | ⟨t, ⟨ht0, ht1⟩, rfl⟩)
    · exact ⟨⟨⟨by simp, by simp⟩, ⟨by simp [ht0], by simp [ht1]⟩⟩, Or.inl (by simp)⟩
    · exact ⟨⟨⟨by simp [ht0], by simp [ht1]⟩, ⟨by simp, by simp⟩⟩, Or.inr (by simp)⟩

/-- Sharp repair of Theorem 2: for any compact admissible direction set $A$
and continuous non-negative $f$ on $[0, 1]^2$, `valueFunction f` is the unique viscosity
solution on $[0, 1]^2$. -/
theorem valueFunction_unique_viscositySolution {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : IsCompactDirectionSet A) {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContinuousOn f box01) (hf_nonneg : ∀ z ∈ box01, 0 ≤ f z)
    {w : EuclideanSpace ℝ (Fin 2) → ℝ} (hw : IsHJBViscositySolution A f w) :
    ∀ x ∈ box01, w x = valueFunction f x := by
  have hu := valueFunction_isHJBViscositySolution hA hf hf_nonneg
  rcases isHJBViscositySolution_iff.mp hw with ⟨hw_cont, hw_bd, hw_sub, hw_sup⟩
  rcases isHJBViscositySolution_iff.mp hu with ⟨hu_cont, hu_bd, hu_sub, hu_sup⟩
  have hbd_eq : ∀ z ∈ inflowBoundary, w z = valueFunction f z := fun z hz ↦ by
    rw [inflowBoundary_eq_union] at hz
    rcases hz with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    · rw [(hw_bd t ht).1, (hu_bd t ht).1]
    · rw [(hw_bd t ht).2, (hu_bd t ht).2]
  exact fun x hx ↦ le_antisymm
    (hjb_comparisonPrinciple hA hf hw_cont.upperSemicontinuousOn hu_cont.lowerSemicontinuousOn
      (fun z hz ↦ (hbd_eq z hz).le) hw_sub hu_sup x hx)
    (hjb_comparisonPrinciple hA hf hu_cont.upperSemicontinuousOn hw_cont.lowerSemicontinuousOn
      (fun z hz ↦ (hbd_eq z hz).ge) hu_sub hw_sup x hx)

/-- Existence and uniqueness of the viscosity solution for the unbounded hyperbolic direction
set `hyperbolicDirectionSet c` ($c > 0$). -/
theorem valueFunction_unique_viscositySolution_hyperbolic {c : ℝ} (hc : 0 < c)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContinuousOn f box01)
    (hf_nonneg : ∀ z ∈ box01, 0 ≤ f z) :
    IsHJBViscositySolution (hyperbolicDirectionSet c) f (valueFunction f) ∧
      ∀ w : EuclideanSpace ℝ (Fin 2) → ℝ,
        IsHJBViscositySolution (hyperbolicDirectionSet c) f w →
          ∀ x ∈ box01, w x = valueFunction f x := by
  have hS2 := isCompactDirectionSet_lpDirectionSphere (r := 2) one_le_two
  have heq : ∀ w : EuclideanSpace ℝ (Fin 2) → ℝ,
      IsHJBViscositySolution (hyperbolicDirectionSet c) f w ↔
        IsHJBViscositySolution (lpDirectionSphere 2 1) f w := fun w ↦ by
    simp only [isHJBViscositySolution_iff, isHJBSubsolution_iff, isHJBSupersolution_iff]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr ?_ ?_ <;>
      exact forall₂_congr fun x hx ↦ forall₃_congr fun φ _ _ ↦ by
        first
        | exact (hamiltonianEReal_hyperbolic_sign_equiv hc f
            (hf_nonneg x (hjbDomain_subset_box01 hx)) (∇ φ x)).1
        | exact (hamiltonianEReal_hyperbolic_sign_equiv hc f
            (hf_nonneg x (hjbDomain_subset_box01 hx)) (∇ φ x)).2
  refine ⟨(heq (valueFunction f)).mpr (valueFunction_isHJBViscositySolution hS2 hf hf_nonneg),
    fun w hw ↦ valueFunction_unique_viscositySolution hS2 hf hf_nonneg ((heq w).mp hw)⟩

end Papers.arxiv_2103_16537
