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

public import Papers.arxiv_2103_16537.SchemeFrameworkCore

import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Compact Direction Sets and Monotone $Du$-Based HJB Schemes

Admissibility and compactness of positive-quadrant $\ell^r$ direction spheres $A_r(1)$ for
$1 \le r \le \infty$, together with existence, uniqueness, stability, inflow boundary attainment,
and viscosity subsolution/supersolution consistency for $Du$-based monotone HJB schemes.

## Main declarations

* `Papers.arxiv_2103_16537.lpDirectionSphere_bounds`,
  `isCompactDirectionSet_lpDirectionSphere`: coordinate bounds $0 \le \alpha_i \le 1$,
  $1 \le \alpha_1 + \alpha_2$, and `IsCompactDirectionSet` for `lpDirectionSphere r 1` ($1 \le r$).
* `Papers.arxiv_2103_16537.IsCausalInterpFamily.isValidInterpFamily`,
  `duSchemeOp_eq_zero_iff`: causal-to-valid implication and algebraic equivalence between the
  residual equation $S_h = 0$ and the explicit fixed-point form.
* `Papers.arxiv_2103_16537.exists_unique_duSchemeSolution_of_causal`,
  `exists_duSchemeSolution_eventually_of_valid`, `duScheme_inflowBoundary_zero`,
  `duScheme_upperHalfRelaxed_subsolution`, `duScheme_lowerHalfRelaxed_supersolution`: causal DAG
  and non-causal Knaster–Tarski existence, uniform $L^\infty$ stability, inflow boundary
  attainment, and Barles–Souganidis half-relaxed viscosity consistency.

## Source correspondence

* `chapters/value.tex`: `\label{asm:a}`, `\label{asm:acompact}`.
* `chapters/dphjb.tex`: `\label{sec:schemeu}`, `\label{se:proposed}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_16537

open Filter InnerProductSpace Metric Set Topology
open scoped ENNReal Gradient NNReal

/-! ### Section 1: Compact Direction Sets and $\ell^r$ Unit Spheres -/

theorem IsAdmissibleDirectionSet.nonempty {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : IsAdmissibleDirectionSet A) : A.Nonempty := by
  rw [isAdmissibleDirectionSet_iff] at hA
  by_contra h_empty
  rw [Set.not_nonempty_iff_eq_empty] at h_empty
  have hcone : coneSet A = ∅ := by ext y; simp [h_empty]
  have hcl : closedCone A = ∅ := by rw [closedCone_def, hcone, closure_empty]
  have hmem : vec2 1 1 ∈ nonnegQuadrant := by simp
  rw [← hA.2.1, hcl] at hmem
  exact Set.notMem_empty _ hmem

theorem IsCompactDirectionSet.nonempty {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : IsCompactDirectionSet A) : A.Nonempty :=
  (isCompactDirectionSet_iff.mp hA).1.nonempty

theorem IsCompactDirectionSet.exists_norm_le {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : IsCompactDirectionSet A) : ∃ R > 0, ∀ α ∈ A, ‖α‖ ≤ R := by
  obtain ⟨R₀, hR₀⟩ := (isCompactDirectionSet_iff.mp hA).2.isBounded.exists_pos_norm_le
  exact ⟨R₀, hR₀.1, hR₀.2⟩

/-- Maximum geometric-mean factor $A_{\max} = \sup_{\alpha \in A} \sqrt{\alpha_1 \alpha_2}$. -/
def dirMaxGeomMean (A : Set (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  sSup ((fun α : EuclideanSpace ℝ (Fin 2) ↦ Real.sqrt (α 0 * α 1)) '' A)

/-- Definitional unfolding of `dirMaxGeomMean`. -/
theorem dirMaxGeomMean_def (A : Set (EuclideanSpace ℝ (Fin 2))) :
    dirMaxGeomMean A =
      sSup ((fun α : EuclideanSpace ℝ (Fin 2) ↦ Real.sqrt (α 0 * α 1)) '' A) := by rfl

theorem sqrt_mul_le_norm_fin2 (α : EuclideanSpace ℝ (Fin 2)) :
    Real.sqrt (α 0 * α 1) ≤ ‖α‖ := by
  by_cases h : 0 ≤ α 0 * α 1
  · rw [norm_eq_sqrt_fin2]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (α 0 - α 1)])
  · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge h)]
    exact norm_nonneg α

theorem sqrt_mul_le_dirMaxGeomMean {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : IsCompactDirectionSet A) {α : EuclideanSpace ℝ (Fin 2)} (hα : α ∈ A) :
    Real.sqrt (α 0 * α 1) ≤ dirMaxGeomMean A := by
  rw [dirMaxGeomMean_def]
  obtain ⟨R, _, hR⟩ := hA.exists_norm_le
  exact le_csSup ⟨R, by rintro _ ⟨β, hβ, rfl⟩; exact (sqrt_mul_le_norm_fin2 β).trans (hR β hβ)⟩
    ⟨α, hα, rfl⟩

theorem dirMaxGeomMean_nonneg {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : IsCompactDirectionSet A) : 0 ≤ dirMaxGeomMean A := by
  obtain ⟨α, hα⟩ := hA.nonempty
  exact (Real.sqrt_nonneg _).trans (sqrt_mul_le_dirMaxGeomMean hA hα)

/-- On compact admissible direction sets, the extended-real and real Hamiltonians coincide. -/
theorem hamiltonianEReal_eq_coe_hamiltonian {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : IsCompactDirectionSet A) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x p : EuclideanSpace ℝ (Fin 2)) :
    hamiltonianEReal A f x p = (hamiltonian A f x p : EReal) := by
  rw [hamiltonianEReal_def, hamiltonian_def]
  have hcont : Continuous (hamiltonianTerm f x p) := by
    have heq : hamiltonianTerm f x p =
        fun α ↦ -⟪p, α⟫_ℝ + f x * Real.sqrt (α 0 * α 1) := funext (hamiltonianTerm_def f x p)
    rw [heq]
    exact ((continuous_const.inner continuous_id).neg).add
      (continuous_const.mul (Real.continuous_sqrt.comp
        ((continuous_apply_fin2 0).mul (continuous_apply_fin2 1))))
  obtain ⟨α₀, hα₀, hmax⟩ :=
    (isCompactDirectionSet_iff.mp hA).2.exists_isMaxOn hA.nonempty hcont.continuousOn
  have hsup : sSup (hamiltonianTerm f x p '' A) = hamiltonianTerm f x p α₀ :=
    le_antisymm (csSup_le (hA.nonempty.image _) (by rintro _ ⟨α, hα, rfl⟩; exact hmax hα))
      (le_csSup ⟨hamiltonianTerm f x p α₀, by rintro _ ⟨α, hα, rfl⟩; exact hmax hα⟩
        ⟨α₀, hα₀, rfl⟩)
  rw [hsup]
  exact le_antisymm (iSup₂_le fun α hα ↦ EReal.coe_le_coe_iff.mpr (hmax hα))
    (le_iSup₂_of_le α₀ hα₀ le_rfl)

/-- Coordinate bounds $0 \le \alpha_i \le 1$ and $1 \le \alpha_1 + \alpha_2$ on
`lpDirectionSphere r 1` for every $1 \le r \le \infty$. -/
theorem lpDirectionSphere_bounds {r : ℝ≥0∞} (hr : 1 ≤ r)
    {α : EuclideanSpace ℝ (Fin 2)} (hα : α ∈ lpDirectionSphere r 1) :
    0 ≤ α 0 ∧ α 0 ≤ 1 ∧ 0 ≤ α 1 ∧ α 1 ≤ 1 ∧ 1 ≤ α 0 + α 1 := by
  rw [mem_lpDirectionSphere_iff, mem_nonnegQuadrant_iff] at hα
  rcases hα with ⟨⟨h0, h1⟩, hnorm⟩
  by_cases htop : r = ⊤
  · subst htop
    rw [PiLp.norm_eq_ciSup] at hnorm
    have hbdd : BddAbove (Set.range fun i : Fin 2 ↦ ‖(WithLp.toLp ⊤ (WithLp.ofLp α)) i‖) :=
      Set.finite_range _ |>.bddAbove
    have ha0 : α 0 ≤ 1 := by
      have := (le_ciSup hbdd (0 : Fin 2)).trans_eq hnorm
      simpa [Real.norm_eq_abs, abs_of_nonneg h0] using this
    have ha1 : α 1 ≤ 1 := by
      have := (le_ciSup hbdd (1 : Fin 2)).trans_eq hnorm
      simpa [Real.norm_eq_abs, abs_of_nonneg h1] using this
    have hsum : 1 ≤ α 0 + α 1 := by
      have hle_max : (⨆ i : Fin 2, ‖(WithLp.toLp ⊤ (WithLp.ofLp α)) i‖) ≤ max (α 0) (α 1) :=
        ciSup_le fun i ↦ by
          fin_cases i <;> simp [Real.norm_eq_abs, abs_of_nonneg h0, abs_of_nonneg h1]
      rw [hnorm] at hle_max
      rcases le_max_iff.mp hle_max with h | h <;> linarith
    exact ⟨h0, ha0, h1, ha1, hsum⟩
  · have hp1 : 1 ≤ r.toReal := by simpa using ENNReal.toReal_mono htop hr
    have hp0 : 0 < r.toReal := zero_lt_one.trans_le hp1
    rw [PiLp.norm_eq_sum hp0, Fin.sum_univ_two] at hnorm
    change (‖α 0‖ ^ r.toReal + ‖α 1‖ ^ r.toReal) ^ (1 / r.toReal) = 1 at hnorm
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h0, abs_of_nonneg h1] at hnorm
    have hsum_p : α 0 ^ r.toReal + α 1 ^ r.toReal = 1 := by
      have := congrArg (fun z : ℝ ↦ z ^ r.toReal) hnorm
      rwa [one_div, Real.rpow_inv_rpow (by positivity) hp0.ne', Real.one_rpow] at this
    have ha0 : α 0 ≤ 1 := by
      by_contra! hgt
      have : 1 < α 0 ^ r.toReal := Real.one_lt_rpow hgt hp0
      linarith [Real.rpow_nonneg h1 r.toReal]
    have ha1 : α 1 ≤ 1 := by
      by_contra! hgt
      have : 1 < α 1 ^ r.toReal := Real.one_lt_rpow hgt hp0
      linarith [Real.rpow_nonneg h0 r.toReal]
    have hp_le0 : α 0 ^ r.toReal ≤ α 0 := by
      simpa using Real.rpow_le_rpow_of_exponent_ge' h0 ha0 zero_le_one hp1
    have hp_le1 : α 1 ^ r.toReal ≤ α 1 := by
      simpa using Real.rpow_le_rpow_of_exponent_ge' h1 ha1 zero_le_one hp1
    exact ⟨h0, ha0, h1, ha1, by linarith⟩

private theorem isCompact_box01_du : IsCompact box01 := by
  have heq : box01 = (fun p : ℝ × ℝ ↦ vec2 p.1 p.2) '' (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
    ext x
    simp only [mem_box01_iff, Set.mem_image, Set.mem_prod, Set.mem_Icc]
    exact ⟨fun hx ↦ ⟨(x 0, x 1), hx, vec2_eta x⟩,
      by rintro ⟨⟨a, b⟩, hab, rfl⟩; simpa using hab⟩
  rw [heq]
  have hcont : Continuous (fun p : ℝ × ℝ ↦ vec2 p.1 p.2) := by
    rw [show (fun p : ℝ × ℝ ↦ vec2 p.1 p.2) =
      fun p : ℝ × ℝ ↦ p.1 • vec2 1 0 + p.2 • vec2 0 1 by
        ext p i; fin_cases i <;> simp [vec2_def]]
    exact (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)
  exact (isCompact_Icc.prod isCompact_Icc).image hcont

/-- Every positive-quadrant $\ell^r$ unit sphere ($1 \le r \le \infty$) is a compact admissible
direction set. -/
theorem isCompactDirectionSet_lpDirectionSphere {r : ℝ≥0∞} (hr : 1 ≤ r) :
    IsCompactDirectionSet (lpDirectionSphere r 1) := by
  have hsub_box : lpDirectionSphere r 1 ⊆ box01 := fun α hα ↦ by
    obtain ⟨h0, ha0, h1, ha1, _⟩ := lpDirectionSphere_bounds hr hα
    exact mem_box01_iff.mpr ⟨⟨h0, ha0⟩, ⟨h1, ha1⟩⟩
  have hnorm_cont : Continuous (fun α : EuclideanSpace ℝ (Fin 2) ↦
      ‖WithLp.toLp r (WithLp.ofLp α)‖) := by
    by_cases htop : r = ⊤
    · subst htop
      have heq : (fun α : EuclideanSpace ℝ (Fin 2) ↦ ‖WithLp.toLp ⊤ (WithLp.ofLp α)‖) =
          fun α ↦ max |α 0| |α 1| := by
        ext α
        rw [PiLp.norm_eq_ciSup]
        have hbdd : BddAbove (Set.range fun i : Fin 2 ↦ ‖(WithLp.toLp ⊤ (WithLp.ofLp α)) i‖) :=
          Set.finite_range _ |>.bddAbove
        refine le_antisymm (ciSup_le fun i ↦ by fin_cases i <;> simp [Real.norm_eq_abs]) ?_
        exact max_le (by simpa [Real.norm_eq_abs] using le_ciSup hbdd (0 : Fin 2))
          (by simpa [Real.norm_eq_abs] using le_ciSup hbdd (1 : Fin 2))
      rw [heq]
      exact ((continuous_apply_fin2 0).abs).max ((continuous_apply_fin2 1).abs)
    · have hp1 : 1 ≤ r.toReal := by simpa using ENNReal.toReal_mono htop hr
      have hp0 : 0 < r.toReal := zero_lt_one.trans_le hp1
      have heq : (fun α : EuclideanSpace ℝ (Fin 2) ↦ ‖WithLp.toLp r (WithLp.ofLp α)‖) =
          fun α ↦ (|α 0| ^ r.toReal + |α 1| ^ r.toReal) ^ (1 / r.toReal) := by
        ext α
        rw [PiLp.norm_eq_sum hp0, Fin.sum_univ_two]
        simp [Real.norm_eq_abs]
      rw [heq]
      exact ((((continuous_apply_fin2 0).abs).rpow_const fun _ ↦ Or.inr hp0.le).add
        (((continuous_apply_fin2 1).abs).rpow_const fun _ ↦ Or.inr hp0.le)).rpow_const
          fun _ ↦ Or.inr (by positivity)
  have hclosed_nn : IsClosed nonnegQuadrant := by
    rw [nonnegQuadrant_def]
    exact (isClosed_le continuous_const (continuous_apply_fin2 0)).inter
      (isClosed_le continuous_const (continuous_apply_fin2 1))
  have hclosed : IsClosed (lpDirectionSphere r 1) := by
    rw [lpDirectionSphere_def]
    exact hclosed_nn.inter (isClosed_eq hnorm_cont continuous_const)
  have he1 : vec2 1 0 ∈ lpDirectionSphere r 1 := by
    rw [mem_lpDirectionSphere_iff, mem_nonnegQuadrant_iff]
    refine ⟨by simp, ?_⟩
    by_cases htop : r = ⊤
    · subst htop
      rw [PiLp.norm_eq_ciSup]
      refine le_antisymm (ciSup_le fun i ↦ by fin_cases i <;> simp) ?_
      have hbdd : BddAbove
          (Set.range fun i : Fin 2 ↦ ‖(WithLp.toLp ⊤ (WithLp.ofLp (vec2 1 0))) i‖) :=
        Set.finite_range _ |>.bddAbove
      simpa using le_ciSup hbdd (0 : Fin 2)
    · have hp1 : 1 ≤ r.toReal := by simpa using ENNReal.toReal_mono htop hr
      have hp0 : 0 < r.toReal := zero_lt_one.trans_le hp1
      rw [PiLp.norm_eq_sum hp0, Fin.sum_univ_two]
      simp [Real.zero_rpow hp0.ne']
  rw [isCompactDirectionSet_iff, isAdmissibleDirectionSet_iff]
  refine ⟨⟨fun _ h ↦ (mem_lpDirectionSphere_iff.mp h).1, ?_, 1 / 2, by norm_num, fun α hα ↦ ?_⟩,
    isCompact_box01_du.of_isClosed_subset hclosed hsub_box⟩
  · rw [closedCone_def]
    refine le_antisymm (closure_minimal ?_ hclosed_nn) fun y hy ↦ subset_closure ?_
    · intro z hz
      rw [mem_coneSet_iff] at hz
      rcases hz with ⟨c, α, hc, hα, rfl⟩
      have hnn := mem_nonnegQuadrant_iff.mp (mem_lpDirectionSphere_iff.mp hα).1
      exact mem_nonnegQuadrant_iff.mpr
        ⟨by simp [mul_nonneg hc hnn.1], by simp [mul_nonneg hc hnn.2]⟩
    · rw [mem_coneSet_iff]
      by_cases hy0 : y = 0
      · exact ⟨0, vec2 1 0, le_rfl, he1, by simp [hy0]⟩
      · let yLp := WithLp.toLp r (WithLp.ofLp y)
        let c := ‖yLp‖
        have hyLp_ne : yLp ≠ 0 := fun h ↦ hy0 (by
          ext i; exact congrFun (congrArg WithLp.ofLp h) i)
        have : Fact (1 ≤ r) := ⟨hr⟩
        have hc_pos : 0 < c := norm_pos_iff.mpr hyLp_ne
        refine ⟨c, c⁻¹ • y, hc_pos.le, ?_, (smul_inv_smul₀ hc_pos.ne' y).symm⟩
        rw [mem_lpDirectionSphere_iff, mem_nonnegQuadrant_iff]
        have hynn := mem_nonnegQuadrant_iff.mp hy
        refine ⟨⟨mul_nonneg (inv_nonneg.mpr hc_pos.le) hynn.1,
          mul_nonneg (inv_nonneg.mpr hc_pos.le) hynn.2⟩, ?_⟩
        have hsmul : WithLp.toLp r (WithLp.ofLp (c⁻¹ • y)) = c⁻¹ • yLp := rfl
        rw [hsmul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc_pos),
          inv_mul_cancel₀ hc_pos.ne']
  · obtain ⟨_, _, _, _, hsum⟩ := lpDirectionSphere_bounds hr hα
    have hsq : (1 / 2 : ℝ) ^ 2 ≤ ‖α‖ ^ 2 := by
      rw [norm_sq_eq_fin2]; nlinarith [sq_nonneg (α 0 - α 1)]
    nlinarith [norm_nonneg α]

/-! ### Section 2: Monotone $Du$-Based HJB Schemes -/

theorem IsCausalLocalisedInterp.isLocalisedInterp {A : Set (EuclideanSpace ℝ (Fin 2))}
    {g : InterpFamily} (h : IsCausalLocalisedInterp A g) : IsLocalisedInterp A g := by
  rw [isCausalLocalisedInterp_iff] at h
  rw [isLocalisedInterp_iff]
  obtain ⟨C, hC, hloc⟩ := h
  exact ⟨C, hC, fun N hN x hx α hα u v huv ↦ hloc N hN x hx α hα u v fun y hy _ _ hd ↦ huv y hy hd⟩

/-- Every causal approximation family satisfies `IsValidInterpFamily`. -/
theorem IsCausalInterpFamily.isValidInterpFamily {A : Set (EuclideanSpace ℝ (Fin 2))}
    {g : InterpFamily} (h : IsCausalInterpFamily A g) : IsValidInterpFamily A g := by
  rcases isCausalInterpFamily_iff.mp h with ⟨hm, hc, hcp, hs⟩
  exact isValidInterpFamily_iff.mpr ⟨hm, hc.isLocalisedInterp, hcp, hs⟩

theorem interp_bdd_of_grid01_bdd {A : Set (EuclideanSpace ℝ (Fin 2))} {g : InterpFamily}
    (hmono : IsMonotoneInterp A g) (hconst : IsConstPreservingInterp A g)
    {N : ℕ} (hN : 1 ≤ N) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ gridInterior N)
    {α : EuclideanSpace ℝ (Fin 2)} (hα : α ∈ A) {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {m M : ℝ} (hu : ∀ y ∈ grid01 N, m ≤ u y ∧ u y ≤ M) :
    m ≤ g N x α u ∧ g N x α u ≤ M :=
  ⟨(isConstPreservingInterp_iff.mp hconst N hN x hx α hα m).symm.trans_le
     (isMonotoneInterp_iff.mp hmono N hN x hx α hα _ u fun y hy ↦ (hu y hy).1),
   (isMonotoneInterp_iff.mp hmono N hN x hx α hα u _ fun y hy ↦ (hu y hy).2).trans_eq
     (isConstPreservingInterp_iff.mp hconst N hN x hx α hα M)⟩

theorem exists_grid01_bounds (N : ℕ) (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ∃ m M : ℝ, m ≤ M ∧ ∀ y ∈ grid01 N, m ≤ u y ∧ u y ≤ M := by
  classical
  have hfin := finite_grid01 N
  have hne : hfin.toFinset.Nonempty := hfin.toFinset_nonempty.mpr ⟨0, zero_mem_grid01 N⟩
  obtain ⟨ymin, hymin, hmin⟩ := hfin.toFinset.exists_min_image u hne
  obtain ⟨ymax, hymax, hmax⟩ := hfin.toFinset.exists_max_image u hne
  refine ⟨u ymin, u ymax, hmin ymax hymax, fun y hy ↦ ?_⟩
  exact ⟨hmin y (hfin.mem_toFinset.mpr hy), hmax y (hfin.mem_toFinset.mpr hy)⟩

theorem duSchemeRhs_bddAbove {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : IsCompactDirectionSet A) {g : InterpFamily} (hmono : IsMonotoneInterp A g)
    (hconst : IsConstPreservingInterp A g) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    {N : ℕ} (hN : 1 ≤ N) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ gridInterior N)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    BddAbove ((fun α ↦ g N x α u + gridStep N * f x * Real.sqrt (α 0 * α 1)) '' A) := by
  obtain ⟨m, M, _, hu⟩ := exists_grid01_bounds N u
  refine ⟨M + gridStep N * |f x| * dirMaxGeomMean A, ?_⟩
  rintro _ ⟨α, hα, rfl⟩
  have hg := (interp_bdd_of_grid01_bdd hmono hconst hN hx hα hu).2
  have hf_le : gridStep N * f x * Real.sqrt (α 0 * α 1) ≤
      gridStep N * |f x| * dirMaxGeomMean A := by
    calc gridStep N * f x * Real.sqrt (α 0 * α 1)
        ≤ gridStep N * |f x| * Real.sqrt (α 0 * α 1) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_abs_self (f x)) (gridStep_nonneg N))
            (Real.sqrt_nonneg _)
      _ ≤ gridStep N * |f x| * dirMaxGeomMean A :=
          mul_le_mul_of_nonneg_left (sqrt_mul_le_dirMaxGeomMean hA hα)
            (mul_nonneg (gridStep_nonneg N) (abs_nonneg _))
  linarith

theorem duSchemeRhs_mono {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : IsCompactDirectionSet A) {g : InterpFamily} (hmono : IsMonotoneInterp A g)
    (hconst : IsConstPreservingInterp A g) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    {N : ℕ} (hN : 1 ≤ N) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ gridInterior N)
    {u v : EuclideanSpace ℝ (Fin 2) → ℝ} (huv : ∀ y ∈ grid01 N, u y ≤ v y) :
    duSchemeRhs A f g N x u ≤ duSchemeRhs A f g N x v := by
  rw [duSchemeRhs_def, duSchemeRhs_def]
  refine csSup_le (hA.nonempty.image _) ?_
  rintro _ ⟨α, hα, rfl⟩
  dsimp only
  have hle_v : g N x α v + gridStep N * f x * Real.sqrt (α 0 * α 1) ≤
      sSup ((fun β ↦ g N x β v + gridStep N * f x * Real.sqrt (β 0 * β 1)) '' A) :=
    le_csSup (duSchemeRhs_bddAbove hA hmono hconst f hN hx v) ⟨α, hα, rfl⟩
  have h_uv := isMonotoneInterp_iff.mp hmono N hN x hx α hα u v huv
  linarith

/-- Exact identity $S_h(x, t, u) = (\mathrm{RHS}_h(x, u) - t) / h$ for $N \ge 1$. -/
theorem duSchemeOp_eq_div_sub {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : IsCompactDirectionSet A) {g : InterpFamily} (hmono : IsMonotoneInterp A g)
    (hconst : IsConstPreservingInterp A g) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    {N : ℕ} (hN : 1 ≤ N) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ gridInterior N)
    (t : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    duSchemeOp A f g N x t u = (duSchemeRhs A f g N x u - t) / gridStep N := by
  have hh : 0 < gridStep N := gridStep_pos hN
  have hbdd_rhs := duSchemeRhs_bddAbove hA hmono hconst f hN hx u
  rcases hbdd_rhs with ⟨B, hB⟩
  have hbdd_rhs' := duSchemeRhs_bddAbove hA hmono hconst f hN hx u
  have hbdd_op : BddAbove
      ((fun α ↦ (g N x α u - t) / gridStep N + f x * Real.sqrt (α 0 * α 1)) '' A) := by
    refine ⟨(B - t) / gridStep N, ?_⟩
    rintro _ ⟨α, hα, rfl⟩
    dsimp only
    have h1 : g N x α u + gridStep N * f x * Real.sqrt (α 0 * α 1) ≤ B := hB ⟨α, hα, rfl⟩
    have heq : (g N x α u - t) / gridStep N + f x * Real.sqrt (α 0 * α 1) =
        (g N x α u + gridStep N * f x * Real.sqrt (α 0 * α 1) - t) / gridStep N := by
      field_simp [hh.ne']; ring
    rw [heq]
    exact div_le_div_of_nonneg_right (by linarith) hh.le
  rw [duSchemeOp_def, duSchemeRhs_def]
  refine le_antisymm ?_ ?_
  · refine csSup_le (hA.nonempty.image _) ?_
    rintro _ ⟨α, hα, rfl⟩
    dsimp only
    have hle : g N x α u + gridStep N * f x * Real.sqrt (α 0 * α 1) ≤
        sSup ((fun β ↦ g N x β u + gridStep N * f x * Real.sqrt (β 0 * β 1)) '' A) :=
      le_csSup hbdd_rhs' ⟨α, hα, rfl⟩
    have heq : (g N x α u - t) / gridStep N + f x * Real.sqrt (α 0 * α 1) =
        (g N x α u + gridStep N * f x * Real.sqrt (α 0 * α 1) - t) / gridStep N := by
      field_simp [hh.ne']; ring
    rw [heq]
    exact div_le_div_of_nonneg_right (by linarith) hh.le
  · rw [div_le_iff₀ hh, sub_le_iff_le_add]
    refine csSup_le (hA.nonempty.image _) ?_
    rintro _ ⟨α, hα, rfl⟩
    dsimp only
    have hle : (g N x α u - t) / gridStep N + f x * Real.sqrt (α 0 * α 1) ≤
        sSup ((fun β ↦ (g N x β u - t) / gridStep N + f x * Real.sqrt (β 0 * β 1)) '' A) :=
      le_csSup hbdd_op ⟨α, hα, rfl⟩
    have heq : g N x α u + gridStep N * f x * Real.sqrt (α 0 * α 1) =
        ((g N x α u - t) / gridStep N + f x * Real.sqrt (α 0 * α 1)) * gridStep N + t := by
      field_simp [hh.ne']; ring
    rw [heq]
    nlinarith

/-- Equivalence between the $Du$-scheme residual equation $S_h(x, u(x), u) = 0$ and the explicit
update $u(x) = \mathrm{RHS}_h(x, u)$. -/
theorem duSchemeOp_eq_zero_iff {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : IsCompactDirectionSet A) {g : InterpFamily} (hmono : IsMonotoneInterp A g)
    (hconst : IsConstPreservingInterp A g) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    {N : ℕ} (hN : 1 ≤ N) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ gridInterior N)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    duSchemeOp A f g N x (u x) u = 0 ↔ u x = duSchemeRhs A f g N x u := by
  rw [duSchemeOp_eq_div_sub hA hmono hconst f hN hx (u x) u,
    div_eq_zero_iff, or_iff_left (gridStep_pos hN).ne', sub_eq_zero, eq_comm]

/-- Sum of integer grid indices $i + j$ via coordinate sum $(x_1 + x_2) N$ on `grid01 N`. -/
lemma grid_index_sum_lt_of_coordLe_ne {N : ℕ} (hN : 1 ≤ N)
    {i₁ j₁ i₂ j₂ : ℕ}
    (hle : CoordLe (vec2 ((i₁ : ℝ) * gridStep N) ((j₁ : ℝ) * gridStep N))
      (vec2 ((i₂ : ℝ) * gridStep N) ((j₂ : ℝ) * gridStep N)))
    (hne : vec2 ((i₁ : ℝ) * gridStep N) ((j₁ : ℝ) * gridStep N) ≠
      vec2 ((i₂ : ℝ) * gridStep N) ((j₂ : ℝ) * gridStep N)) :
    i₁ + j₁ < i₂ + j₂ := by
  have hh := gridStep_pos hN
  rw [coordLe_iff, vec2_zero_apply, vec2_one_apply, vec2_zero_apply, vec2_one_apply] at hle
  have hi : i₁ ≤ i₂ := by exact_mod_cast le_of_mul_le_mul_right hle.1 hh
  have hj : j₁ ≤ j₂ := by exact_mod_cast le_of_mul_le_mul_right hle.2 hh
  have hij_ne : ¬ (i₁ = i₂ ∧ j₁ = j₂) := fun ⟨h1, h2⟩ ↦ hne (by rw [h1, h2])
  omega

/-- Single-sweep operator updating active interior nodes by `duSchemeRhs` and clamping elsewhere. -/
def duSweepOp (A : Set (EuclideanSpace ℝ (Fin 2))) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (g : InterpFamily) (N : ℕ) (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  @ite ℝ (x ∈ gridInterior N) (Classical.propDecidable _) (duSchemeRhs A f g N x u) 0

/-- Definitional unfolding of `duSweepOp`. -/
theorem duSweepOp_def (A : Set (EuclideanSpace ℝ (Fin 2))) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (g : InterpFamily) (N : ℕ) (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    duSweepOp A f g N u x =
      @ite ℝ (x ∈ gridInterior N) (Classical.propDecidable _) (duSchemeRhs A f g N x u) 0 := by
  rfl

private lemma duSweepOp_of_mem {A : Set (EuclideanSpace ℝ (Fin 2))}
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {g : InterpFamily} {N : ℕ}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ gridInterior N) :
    duSweepOp A f g N u x = duSchemeRhs A f g N x u := by
  rw [duSweepOp_def]; split_ifs; rfl

private lemma duSweepOp_of_not_mem {A : Set (EuclideanSpace ℝ (Fin 2))}
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {g : InterpFamily} {N : ℕ}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ gridInterior N) :
    duSweepOp A f g N u x = 0 := by
  rw [duSweepOp_def]; split_ifs; rfl

private lemma causal_interp_congr_below {A : Set (EuclideanSpace ℝ (Fin 2))} {g : InterpFamily}
    (hcausal : IsCausalLocalisedInterp A g) {N s : ℕ} (hN : 1 ≤ N)
    {i j : ℕ} (hi1 : 1 ≤ i) (hiN : i ≤ N) (hj1 : 1 ≤ j) (hjN : j ≤ N) (hs : i + j ≤ s + 1)
    {α : EuclideanSpace ℝ (Fin 2)} (hα : α ∈ A) {u v : EuclideanSpace ℝ (Fin 2) → ℝ}
    (huv : ∀ i' j' : ℕ, i' ≤ N → j' ≤ N → i' + j' ≤ s →
      u (vec2 ((i' : ℝ) * gridStep N) ((j' : ℝ) * gridStep N)) =
        v (vec2 ((i' : ℝ) * gridStep N) ((j' : ℝ) * gridStep N))) :
    g N (vec2 ((i : ℝ) * gridStep N) ((j : ℝ) * gridStep N)) α u =
      g N (vec2 ((i : ℝ) * gridStep N) ((j : ℝ) * gridStep N)) α v := by
  rw [isCausalLocalisedInterp_iff] at hcausal
  obtain ⟨C, _, hloc⟩ := hcausal
  refine hloc N hN _ (mem_gridInterior_iff.mpr ⟨i, j, hi1, hiN, hj1, hjN, rfl⟩) α hα u v ?_
  intro y hy hle hne _
  rw [mem_grid01_iff] at hy
  rcases hy with ⟨i', j', hi'N, hj'N, rfl⟩
  have hlt := grid_index_sum_lt_of_coordLe_ne hN hle hne
  exact huv i' j' hi'N hj'N (by omega)

/-- Causal DAG existence, grid uniqueness, and uniform $L^\infty$ stability for the $Du$-scheme. -/
theorem exists_unique_duSchemeSolution_of_causal {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : IsCompactDirectionSet A) {g : InterpFamily} (hg : IsCausalInterpFamily A g)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {M_f : ℝ} (hM_f : 0 ≤ M_f)
    (hf : ∀ x ∈ box01, 0 ≤ f x ∧ f x ≤ M_f) {N : ℕ} (hN : 1 ≤ N) :
    (∃ u : EuclideanSpace ℝ (Fin 2) → ℝ,
      IsDuSchemeSolution A f g N u ∧
      ∀ y ∈ grid01 N, 0 ≤ u y ∧ u y ≤ 2 * M_f * dirMaxGeomMean A) ∧
    (∀ u₁ u₂ : EuclideanSpace ℝ (Fin 2) → ℝ,
      IsDuSchemeSolution A f g N u₁ → IsDuSchemeSolution A f g N u₂ →
        ∀ y ∈ grid01 N, u₁ y = u₂ y) := by
  classical
  rcases isCausalInterpFamily_iff.mp hg with ⟨hg_mono, hg_cloc, hg_const, _⟩
  have hstep_congr : ∀ (s : ℕ) (u v : EuclideanSpace ℝ (Fin 2) → ℝ),
      (∀ i' j' : ℕ, i' ≤ N → j' ≤ N → i' + j' ≤ s →
        u (vec2 ((i' : ℝ) * gridStep N) ((j' : ℝ) * gridStep N)) =
          v (vec2 ((i' : ℝ) * gridStep N) ((j' : ℝ) * gridStep N))) →
      ∀ i j : ℕ, i ≤ N → j ≤ N → i + j ≤ s + 1 →
        duSweepOp A f g N u (vec2 ((i : ℝ) * gridStep N) ((j : ℝ) * gridStep N)) =
          duSweepOp A f g N v (vec2 ((i : ℝ) * gridStep N) ((j : ℝ) * gridStep N)) := by
    intro s u v huv i j hi hj hij
    rw [duSweepOp_def, duSweepOp_def]
    split_ifs with hint
    · rw [mem_gridInterior_iff] at hint
      rcases hint with ⟨i₀, j₀, hi01, hi0N, hj01, hj0N, heq_pt⟩
      have hh := gridStep_pos hN
      have hi_eq : i₀ = i := by
        have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) heq_pt
        simp only [vec2_zero_apply] at this
        exact_mod_cast mul_right_cancel₀ hh.ne' this.symm
      have hj_eq : j₀ = j := by
        have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) heq_pt
        simp only [vec2_one_apply] at this
        exact_mod_cast mul_right_cancel₀ hh.ne' this.symm
      subst hi_eq hj_eq
      rw [duSchemeRhs_def, duSchemeRhs_def]
      congr 1; ext val; constructor <;>
      · rintro ⟨α, hα, rfl⟩
        refine ⟨α, hα, ?_⟩
        dsimp only
        rw [causal_interp_congr_below hg_cloc hN hi01 hi0N hj01 hj0N hij hα huv]
    · rfl
  let T := duSweepOp A f g N
  have hstab_iter : ∀ s : ℕ, ∀ i j : ℕ, i ≤ N → j ≤ N → i + j ≤ s →
      (T^[s + 1] 0) (vec2 ((i : ℝ) * gridStep N) ((j : ℝ) * gridStep N)) =
        (T^[s] 0) (vec2 ((i : ℝ) * gridStep N) ((j : ℝ) * gridStep N)) := by
    intro s
    induction s with
    | zero =>
        intro i j _ _ hij
        have hi0 : i = 0 := by omega
        have hj0 : j = 0 := by omega
        subst hi0 hj0
        have hnot : vec2 ((0 : ℕ) * gridStep N) ((0 : ℕ) * gridStep N) ∉ gridInterior N := by
          intro hm
          have hd := mem_hjbDomain_iff.mp (gridInterior_subset_hjbDomain hN hm)
          simp at hd
        rw [Function.iterate_one, Function.iterate_zero_apply, Pi.zero_apply]
        exact duSweepOp_of_not_mem hnot
    | succ s ih =>
        intro i j hi hj hij
        rw [Function.iterate_succ_apply' T (s + 1) 0, Function.iterate_succ_apply' T s 0]
        exact hstep_congr s (T (T^[s] 0)) (T^[s] 0)
          (fun i' j' hi' hj' hs' ↦ by
            rw [← Function.iterate_succ_apply' T s 0]
            exact ih i' j' hi' hj' hs') i j hi hj hij
  let u_N := T^[2 * N] 0
  have hu_sol : IsDuSchemeSolution A f g N u_N := by
    rw [isDuSchemeSolution_iff]
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have hnot : x ∉ gridInterior N :=
        Set.disjoint_left.mp (disjoint_gridBoundary_gridInterior hN) hx
      have hpos : 2 * N = (2 * N - 1) + 1 := by omega
      dsimp only [u_N]
      rw [hpos, Function.iterate_succ_apply']
      exact duSweepOp_of_not_mem hnot
    · have hx_g := gridInterior_subset_grid01 N hx
      rw [mem_grid01_iff] at hx_g
      rcases hx_g with ⟨i, j, hi, hj, rfl⟩
      have heq := hstab_iter (2 * N) i j hi hj (by omega)
      rw [Function.iterate_succ_apply'] at heq
      dsimp only [u_N, T] at heq ⊢
      rw [← heq, duSweepOp_of_mem hx]
  have huniq : ∀ u₁ u₂ : EuclideanSpace ℝ (Fin 2) → ℝ,
      IsDuSchemeSolution A f g N u₁ → IsDuSchemeSolution A f g N u₂ →
        ∀ y ∈ grid01 N, u₁ y = u₂ y := by
    intro u₁ u₂ h₁ h₂
    rw [isDuSchemeSolution_iff] at h₁ h₂
    have hind : ∀ s : ℕ, ∀ i j : ℕ, i ≤ N → j ≤ N → i + j ≤ s →
        u₁ (vec2 ((i : ℝ) * gridStep N) ((j : ℝ) * gridStep N)) =
          u₂ (vec2 ((i : ℝ) * gridStep N) ((j : ℝ) * gridStep N)) := by
      intro s
      induction s with
      | zero =>
          intro i j hi hj hij
          have hi0 : i = 0 := by omega
          have hj0 : j = 0 := by omega
          subst hi0 hj0
          have hbd0 : vec2 ((0 : ℕ) * gridStep N) ((0 : ℕ) * gridStep N) ∈ gridBoundary N := by
            rw [mem_gridBoundary_iff, mem_inflowBoundary_iff]
            exact ⟨mem_grid01_iff.mpr ⟨0, 0, hi, hj, rfl⟩,
              grid01_subset_box01 N (mem_grid01_iff.mpr ⟨0, 0, hi, hj, rfl⟩), Or.inl (by simp)⟩
          rw [h₁.1 _ hbd0, h₂.1 _ hbd0]
      | succ s ih =>
          intro i j hi hj hij
          set x := vec2 ((i : ℝ) * gridStep N) ((j : ℝ) * gridStep N)
          have hx_g : x ∈ grid01 N := mem_grid01_iff.mpr ⟨i, j, hi, hj, rfl⟩
          have hx_u : x ∈ gridBoundary N ∪ gridInterior N := by rwa [← grid01_eq_union N]
          rcases hx_u with hbd_x | hint_x
          · rw [h₁.1 x hbd_x, h₂.1 x hbd_x]
          · rw [h₁.2 x hint_x, h₂.2 x hint_x]
            have hsw := hstep_congr s u₁ u₂ ih i j hi hj hij
            rwa [show vec2 ((i : ℝ) * gridStep N) ((j : ℝ) * gridStep N) = x from rfl,
              duSweepOp_of_mem hint_x, duSweepOp_of_mem hint_x] at hsw
    intro y hy
    rw [mem_grid01_iff] at hy
    rcases hy with ⟨i, j, hi, hj, rfl⟩
    exact hind (2 * N) i j hi hj (by omega)
  have hbound : ∀ s : ℕ, ∀ i j : ℕ, i ≤ N → j ≤ N → i + j ≤ s →
      0 ≤ u_N (vec2 ((i : ℝ) * gridStep N) ((j : ℝ) * gridStep N)) ∧
        u_N (vec2 ((i : ℝ) * gridStep N) ((j : ℝ) * gridStep N)) ≤
          (s : ℝ) * gridStep N * M_f * dirMaxGeomMean A := by
    intro s
    induction s with
    | zero =>
        intro i j hi hj hij
        have hi0 : i = 0 := by omega
        have hj0 : j = 0 := by omega
        subst hi0 hj0
        have hbd0 : vec2 ((0 : ℕ) * gridStep N) ((0 : ℕ) * gridStep N) ∈ gridBoundary N := by
          rw [mem_gridBoundary_iff, mem_inflowBoundary_iff]
          exact ⟨mem_grid01_iff.mpr ⟨0, 0, hi, hj, rfl⟩,
            grid01_subset_box01 N (mem_grid01_iff.mpr ⟨0, 0, hi, hj, rfl⟩), Or.inl (by simp)⟩
        rw [(isDuSchemeSolution_iff.mp hu_sol).1 _ hbd0]
        simp
    | succ s ih =>
        intro i j hi hj hij
        set x := vec2 ((i : ℝ) * gridStep N) ((j : ℝ) * gridStep N)
        have hx_g : x ∈ grid01 N := mem_grid01_iff.mpr ⟨i, j, hi, hj, rfl⟩
        have hx_u : x ∈ gridBoundary N ∪ gridInterior N := by rwa [← grid01_eq_union N]
        have hB_nn : 0 ≤ (s : ℝ) * gridStep N * M_f * dirMaxGeomMean A :=
          mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg s) (gridStep_nonneg N)) hM_f)
            (dirMaxGeomMean_nonneg hA)
        have hstep_nn : 0 ≤ gridStep N * M_f * dirMaxGeomMean A :=
          mul_nonneg (mul_nonneg (gridStep_nonneg N) hM_f) (dirMaxGeomMean_nonneg hA)
        rcases hx_u with hbd_x | hint_x
        · rw [(isDuSchemeSolution_iff.mp hu_sol).1 x hbd_x]
          exact ⟨le_rfl, by push_cast; linarith⟩
        · rw [(isDuSchemeSolution_iff.mp hu_sol).2 x hint_x, duSchemeRhs_def]
          let w : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦
            if CoordLe y x ∧ y ≠ x then u_N y else 0
          have hw_eq : ∀ α ∈ A, g N x α u_N = g N x α w := by
            intro α hα
            obtain ⟨C, _, hloc⟩ := isCausalLocalisedInterp_iff.mp hg_cloc
            refine hloc N hN x hint_x α hα u_N w fun y _ hle hne _ ↦ ?_
            dsimp only [w]
            split_ifs with hc
            · rfl
            · exact absurd ⟨hle, hne⟩ hc
          have hw_bd : ∀ y ∈ grid01 N,
              0 ≤ w y ∧ w y ≤ (s : ℝ) * gridStep N * M_f * dirMaxGeomMean A := by
            intro y hy
            dsimp only [w]
            split_ifs with hc
            · rw [mem_grid01_iff] at hy
              rcases hy with ⟨i', j', hi', hj', rfl⟩
              have hlt := grid_index_sum_lt_of_coordLe_ne hN hc.1 hc.2
              exact ih i' j' hi' hj' (by omega)
            · exact ⟨le_rfl, hB_nn⟩
          have hf_x := hf x (grid01_subset_box01 N hx_g)
          obtain ⟨α₀, hα₀⟩ := hA.nonempty
          refine ⟨?_, csSup_le (hA.nonempty.image _) ?_⟩
          · have h0_le : 0 ≤ g N x α₀ u_N + gridStep N * f x * Real.sqrt (α₀ 0 * α₀ 1) := by
              rw [hw_eq α₀ hα₀]
              have hg0 := (interp_bdd_of_grid01_bdd hg_mono hg_const hN hint_x hα₀ hw_bd).1
              have hf0 : 0 ≤ gridStep N * f x * Real.sqrt (α₀ 0 * α₀ 1) :=
                mul_nonneg (mul_nonneg (gridStep_nonneg N) hf_x.1) (Real.sqrt_nonneg _)
              linarith
            exact h0_le.trans (le_csSup (duSchemeRhs_bddAbove hA hg_mono hg_const f hN hint_x u_N)
              ⟨α₀, hα₀, rfl⟩)
          · rintro _ ⟨α, hα, rfl⟩
            dsimp only
            rw [hw_eq α hα]
            have hg1 := (interp_bdd_of_grid01_bdd hg_mono hg_const hN hint_x hα hw_bd).2
            have hf1 : gridStep N * f x * Real.sqrt (α 0 * α 1) ≤
                gridStep N * M_f * dirMaxGeomMean A := by
              calc gridStep N * f x * Real.sqrt (α 0 * α 1)
                  ≤ gridStep N * M_f * Real.sqrt (α 0 * α 1) :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left hf_x.2 (gridStep_nonneg N)) (Real.sqrt_nonneg _)
                _ ≤ gridStep N * M_f * dirMaxGeomMean A :=
                    mul_le_mul_of_nonneg_left (sqrt_mul_le_dirMaxGeomMean hA hα)
                      (mul_nonneg (gridStep_nonneg N) hM_f)
            push_cast; linarith
  refine ⟨⟨u_N, hu_sol, fun y hy ↦ ?_⟩, huniq⟩
  rw [mem_grid01_iff] at hy
  rcases hy with ⟨i, j, hi, hj, rfl⟩
  have hb := hbound (2 * N) i j hi hj (by omega)
  refine ⟨hb.1, hb.2.trans_eq ?_⟩
  rw [Nat.cast_mul, Nat.cast_two, mul_assoc (2 : ℝ), mul_gridStep_self hN, mul_one]

/-- Smooth linear inflow barrier $\psi_\varepsilon(z) = K_\varepsilon z_1 + \varepsilon z_2$ with
$K_\varepsilon = M_f^2 / (2\varepsilon) + \varepsilon + 1$. -/
def duLinearBarrier (M_f ε : ℝ) (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (M_f ^ 2 / (2 * ε) + ε + 1) * z 0 + ε * z 1

/-- Definitional unfolding of `duLinearBarrier`. -/
theorem duLinearBarrier_def (M_f ε : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    duLinearBarrier M_f ε z = (M_f ^ 2 / (2 * ε) + ε + 1) * z 0 + ε * z 1 := by rfl

/-- Coordinate-swapped smooth linear inflow barrier
$\tilde{\psi}_\varepsilon(z) = \varepsilon z_1 + K_\varepsilon z_2$. -/
def duLinearBarrierSwap (M_f ε : ℝ) (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ε * z 0 + (M_f ^ 2 / (2 * ε) + ε + 1) * z 1

/-- Definitional unfolding of `duLinearBarrierSwap`. -/
theorem duLinearBarrierSwap_def (M_f ε : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    duLinearBarrierSwap M_f ε z = ε * z 0 + (M_f ^ 2 / (2 * ε) + ε + 1) * z 1 := by rfl

private lemma contDiff_duLinearBarrier (a b : ℝ) :
    ContDiff ℝ ⊤ (fun z : EuclideanSpace ℝ (Fin 2) ↦ a * z 0 + b * z 1) := by
  simpa only [coordCLM_apply] using
    (contDiff_const.mul (coordCLM 0).contDiff).add (contDiff_const.mul (coordCLM 1).contDiff)

private lemma weighted_am_gm_gap {M_f ε : ℝ} (_hM_f : 0 ≤ M_f) (hε : 0 < ε)
    {α : EuclideanSpace ℝ (Fin 2)} (hα_nn : α ∈ nonnegQuadrant) {c₀ : ℝ} (hc₀ : c₀ ≤ ‖α‖) :
    -(M_f ^ 2 / (2 * ε) + ε + 1) * α 0 - ε * α 1 + M_f * Real.sqrt (α 0 * α 1) ≤
      -(ε / 2) * c₀ := by
  rw [mem_nonnegQuadrant_iff] at hα_nn
  have hsum_ge : c₀ ≤ α 0 + α 1 := by
    refine hc₀.trans ?_
    rw [norm_eq_sqrt_fin2]
    exact (Real.sqrt_le_sqrt (show α 0 ^ 2 + α 1 ^ 2 ≤ (α 0 + α 1) ^ 2 by
      nlinarith [hα_nn.1, hα_nn.2])).trans_eq (Real.sqrt_sq (by linarith))
  have hamgm : M_f * Real.sqrt (α 0 * α 1) ≤ M_f ^ 2 / (2 * ε) * α 0 + ε / 2 * α 1 := by
    have hsq : 0 ≤ (M_f * Real.sqrt (α 0) - ε * Real.sqrt (α 1)) ^ 2 := sq_nonneg _
    have hexp : (M_f * Real.sqrt (α 0) - ε * Real.sqrt (α 1)) ^ 2 =
        M_f ^ 2 * α 0 + ε ^ 2 * α 1 - 2 * ε * (M_f * Real.sqrt (α 0 * α 1)) := by
      have hs0 : (Real.sqrt (α 0)) ^ 2 = α 0 := Real.sq_sqrt hα_nn.1
      have hs1 : (Real.sqrt (α 1)) ^ 2 = α 1 := Real.sq_sqrt hα_nn.2
      have hprod : Real.sqrt (α 0) * Real.sqrt (α 1) = Real.sqrt (α 0 * α 1) :=
        (Real.sqrt_mul hα_nn.1 (α 1)).symm
      calc (M_f * Real.sqrt (α 0) - ε * Real.sqrt (α 1)) ^ 2
          = M_f ^ 2 * (Real.sqrt (α 0)) ^ 2 + ε ^ 2 * (Real.sqrt (α 1)) ^ 2 -
              2 * ε * M_f * (Real.sqrt (α 0) * Real.sqrt (α 1)) := by ring
        _ = M_f ^ 2 * α 0 + ε ^ 2 * α 1 - 2 * ε * (M_f * Real.sqrt (α 0 * α 1)) := by
            rw [hs0, hs1, hprod]; ring
    have hdiv := div_le_div_of_nonneg_right
      (show 2 * ε * (M_f * Real.sqrt (α 0 * α 1)) ≤ M_f ^ 2 * α 0 + ε ^ 2 * α 1 by linarith)
      (by positivity : 0 ≤ 2 * ε)
    have h1 : 2 * ε * (M_f * Real.sqrt (α 0 * α 1)) / (2 * ε) = M_f * Real.sqrt (α 0 * α 1) := by
      field_simp [hε.ne']
    have h2 : (M_f ^ 2 * α 0 + ε ^ 2 * α 1) / (2 * ε) =
        M_f ^ 2 / (2 * ε) * α 0 + ε / 2 * α 1 := by
      field_simp [hε.ne']
    rwa [h1, h2] at hdiv
  nlinarith [hα_nn.1, hα_nn.2]

/-- Discrete supersolution inequality for `duLinearBarrier` on `gridInterior N` for large $N$,
uniformly over constant shifts $|\xi| \le L$. -/
theorem duSchemeRhs_duLinearBarrier_shift_eventually_le {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : IsCompactDirectionSet A) {g : InterpFamily} (hg : IsValidInterpFamily A g)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {M_f : ℝ} (hM_f : 0 ≤ M_f)
    (hf : ∀ x ∈ box01, |f x| ≤ M_f) {ε L : ℝ} (hε : 0 < ε) (hL : 0 < L) :
    ∀ᶠ N in atTop, ∀ x ∈ gridInterior N, ∀ ξ : ℝ, |ξ| ≤ L →
      duSchemeRhs A f g N x (fun z ↦ duLinearBarrier M_f ε z + ξ) <
        duLinearBarrier M_f ε x + ξ := by
  rcases isCompactDirectionSet_iff.mp hA with ⟨hA_adm, _⟩
  rcases isValidInterpFamily_iff.mp hg with ⟨_, _, _, hg_sup⟩
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := (isAdmissibleDirectionSet_iff.mp hA_adm).2.2
  have hψ_cd : ContDiff ℝ ⊤ (duLinearBarrier M_f ε) := by
    rw [show duLinearBarrier M_f ε = _ from funext (duLinearBarrier_def M_f ε)]
    exact contDiff_duLinearBarrier _ _
  obtain ⟨ω, hω_mod, hω_bd⟩ :=
    isSuperlinearInterp_iff.mp hg_sup (duLinearBarrier M_f ε) (hψ_cd.of_le le_top) L hL
  rw [isModulusOfContinuity_iff] at hω_mod
  have hω_lim : Tendsto (fun N ↦ ω (gridStep N)) atTop (𝓝 0) :=
    hω_mod.2.2.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      tendsto_gridStep_atTop ((eventually_ge_atTop 1).mono fun N hN ↦ gridStep_pos hN))
  filter_upwards [eventually_ge_atTop 1,
    hω_lim.eventually (Iio_mem_nhds (show 0 < ε * c₀ / 4 by positivity))] with N hN hωN x hx ξ hξ
  have hh := gridStep_pos hN
  have hx_box := grid01_subset_box01 N (gridInterior_subset_grid01 N hx)
  rw [duSchemeRhs_def]
  have hpos_gap : 0 < gridStep N * (ε * c₀ / 4) := by positivity
  refine (csSup_le (hA.nonempty.image _) ?_).trans_lt
    (show duLinearBarrier M_f ε x + ξ - gridStep N * (ε * c₀ / 4) <
      duLinearBarrier M_f ε x + ξ by linarith)
  rintro _ ⟨α, hα, rfl⟩
  have hsup := hω_bd N hN x hx α hα ξ hξ
  rw [abs_div, abs_of_pos hh, div_le_iff₀ hh] at hsup
  have hg_le : g N x α (fun z ↦ duLinearBarrier M_f ε z + ξ) ≤
      duLinearBarrier M_f ε (x - gridStep N • α) + ξ + ω (gridStep N) * gridStep N := by
    linarith [(abs_le.mp hsup).2]
  have hlin : duLinearBarrier M_f ε (x - gridStep N • α) =
      duLinearBarrier M_f ε x - gridStep N * ((M_f ^ 2 / (2 * ε) + ε + 1) * α 0 + ε * α 1) := by
    simp only [duLinearBarrier_def, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hgap := weighted_am_gm_gap hM_f hε ((isAdmissibleDirectionSet_iff.mp hA_adm).1 hα) (hc₀ α hα)
  have hf_le : f x * Real.sqrt (α 0 * α 1) ≤ M_f * Real.sqrt (α 0 * α 1) :=
    mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hf x hx_box)) (Real.sqrt_nonneg _)
  rw [hlin] at hg_le
  nlinarith

/-- Non-causal Knaster–Tarski existence: under `IsValidInterpFamily` alone (without causality),
for sufficiently large $N$ a grid solution $0 \le u_N \le \psi_1$ of `IsDuSchemeSolution` exists. -/
theorem exists_duSchemeSolution_eventually_of_valid {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : IsCompactDirectionSet A) {g : InterpFamily} (hg : IsValidInterpFamily A g)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {M_f : ℝ} (hM_f : 0 ≤ M_f)
    (hf : ∀ x ∈ box01, 0 ≤ f x ∧ f x ≤ M_f) :
    ∀ᶠ N in atTop, ∃ u : EuclideanSpace ℝ (Fin 2) → ℝ,
      IsDuSchemeSolution A f g N u ∧
      ∀ y ∈ grid01 N, 0 ≤ u y ∧ u y ≤ duLinearBarrier M_f 1 y := by
  classical
  rcases isValidInterpFamily_iff.mp hg with ⟨hg_mono, _, hg_const, _⟩
  have hf_abs : ∀ x ∈ box01, |f x| ≤ M_f := fun x hx ↦
    abs_le.mpr ⟨by linarith [(hf x hx).1], (hf x hx).2⟩
  filter_upwards [eventually_ge_atTop 1,
    duSchemeRhs_duLinearBarrier_shift_eventually_le hA hg hM_f hf_abs zero_lt_one zero_lt_one]
    with N hN hbar
  let ψ := duLinearBarrier M_f 1
  let ψ_top : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ if z ∈ gridInterior N then ψ z else 0
  have hψ_grid_nn : ∀ y ∈ grid01 N, 0 ≤ ψ y := fun y hy ↦ by
    have hb := mem_box01_iff.mp (grid01_subset_box01 N hy)
    dsimp only [ψ]; rw [duLinearBarrier_def]
    nlinarith [hb.1.1, hb.2.1, sq_nonneg M_f]
  have htop_nn : ∀ z, 0 ≤ ψ_top z := fun z ↦ by
    dsimp only [ψ_top]
    split_ifs with hz
    · exact hψ_grid_nn z (gridInterior_subset_grid01 N hz)
    · exact le_rfl
  have htop_le_ψ : ∀ y ∈ grid01 N, ψ_top y ≤ ψ y := fun y hy ↦ by
    dsimp only [ψ_top]
    split_ifs with hz
    · exact le_rfl
    · exact hψ_grid_nn y hy
  let T := duSweepOp A f g N
  have hT_mono : ∀ u v : EuclideanSpace ℝ (Fin 2) → ℝ,
      (∀ z, u z ≤ v z) → ∀ z, T u z ≤ T v z := fun u v huv z ↦ by
    dsimp only [T]; rw [duSweepOp_def, duSweepOp_def]
    split_ifs with hz
    · exact duSchemeRhs_mono hA hg_mono hg_const f hN hz fun y _ ↦ huv y
    · exact le_rfl
  have hT_zero : ∀ z, 0 ≤ T 0 z := fun z ↦ by
    dsimp only [T]; rw [duSweepOp_def]
    split_ifs with hz
    · obtain ⟨α₀, hα₀⟩ := hA.nonempty
      have h0 : 0 ≤ g N z α₀ 0 + gridStep N * f z * Real.sqrt (α₀ 0 * α₀ 1) := by
        rw [show (0 : EuclideanSpace ℝ (Fin 2) → ℝ) = fun _ ↦ 0 from rfl,
          isConstPreservingInterp_iff.mp hg_const N hN z hz α₀ hα₀ 0]
        have hfz := (hf z (grid01_subset_box01 N (gridInterior_subset_grid01 N hz))).1
        exact add_nonneg le_rfl (mul_nonneg (mul_nonneg (gridStep_nonneg N) hfz)
          (Real.sqrt_nonneg _))
      rw [duSchemeRhs_def]
      exact h0.trans (le_csSup (duSchemeRhs_bddAbove hA hg_mono hg_const f hN hz 0) ⟨α₀, hα₀, rfl⟩)
    · exact le_rfl
  have hT_top : ∀ z, T ψ_top z ≤ ψ_top z := fun z ↦ by
    dsimp only [T, ψ_top]; rw [duSweepOp_def]
    split_ifs with hz
    · refine (duSchemeRhs_mono hA hg_mono hg_const f hN hz htop_le_ψ).trans ?_
      have := hbar z hz 0 (by simp)
      simpa [ψ] using this.le
    · exact le_rfl
  let S : Set (EuclideanSpace ℝ (Fin 2) → ℝ) :=
    {u | (∀ z, 0 ≤ u z ∧ u z ≤ ψ_top z) ∧ ∀ z, T u z ≤ u z}
  have htop_mem : ψ_top ∈ S := ⟨fun z ↦ ⟨htop_nn z, le_rfl⟩, hT_top⟩
  let u_star : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ sInf ((fun u ↦ u z) '' S)
  have hne_z : ∀ z, ((fun u : EuclideanSpace ℝ (Fin 2) → ℝ ↦ u z) '' S).Nonempty :=
    fun z ↦ ⟨ψ_top z, ψ_top, htop_mem, rfl⟩
  have hbb_z : ∀ z, BddBelow ((fun u : EuclideanSpace ℝ (Fin 2) → ℝ ↦ u z) '' S) :=
    fun z ↦ ⟨0, by rintro _ ⟨u, hu, rfl⟩; exact (hu.1 z).1⟩
  have hustar_le : ∀ u ∈ S, ∀ z, u_star z ≤ u z :=
    fun u hu z ↦ csInf_le (hbb_z z) ⟨u, hu, rfl⟩
  have hustar_bd : ∀ z, 0 ≤ u_star z ∧ u_star z ≤ ψ_top z := fun z ↦
    ⟨le_csInf (hne_z z) (by rintro _ ⟨u, hu, rfl⟩; exact (hu.1 z).1), hustar_le ψ_top htop_mem z⟩
  have hT_ustar_le : ∀ z, T u_star z ≤ u_star z := fun z ↦
    le_csInf (hne_z z) (by
      rintro _ ⟨u, hu, rfl⟩
      exact (hT_mono u_star u (hustar_le u hu) z).trans (hu.2 z))
  have hT_ustar_mem : T u_star ∈ S :=
    ⟨fun z ↦ ⟨(hT_zero z).trans (hT_mono 0 u_star (fun w ↦ (hustar_bd w).1) z),
      (hT_ustar_le z).trans (hustar_bd z).2⟩, hT_mono (T u_star) u_star hT_ustar_le⟩
  have hfix : ∀ z, T u_star z = u_star z := fun z ↦
    le_antisymm (hT_ustar_le z) (hustar_le (T u_star) hT_ustar_mem z)
  refine ⟨u_star, isDuSchemeSolution_iff.mpr ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩, fun y hy ↦ ?_⟩
  · have hnot : x ∉ gridInterior N :=
      Set.disjoint_left.mp (disjoint_gridBoundary_gridInterior hN) hx
    have := hfix x
    simpa [T, duSweepOp_def, hnot] using this.symm
  · have := hfix x
    simpa [T, duSweepOp_def, hx] using this.symm
  · exact ⟨(hustar_bd y).1, (hustar_bd y).2.trans (htop_le_ψ y hy)⟩

private lemma duScheme_abs_le_barriers_eventually {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : IsCompactDirectionSet A) {g : InterpFamily} (hg : IsValidInterpFamily A g)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {M_f : ℝ} (hM_f : 0 ≤ M_f)
    (hf : ∀ x ∈ box01, |f x| ≤ M_f) {uSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ} {M : ℝ}
    (hbd : ∀ᶠ N in atTop, ∀ y ∈ grid01 N, |uSeq N y| ≤ M)
    (hsol : ∀ᶠ N in atTop, IsDuSchemeSolution A f g N (uSeq N)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ y ∈ grid01 N,
      |uSeq N y| ≤ duLinearBarrier M_f ε y ∧ |uSeq N y| ≤ duLinearBarrierSwap M_f ε y := by
  classical
  rcases isCompactDirectionSet_iff.mp hA with ⟨hA_adm, _⟩
  rcases isValidInterpFamily_iff.mp hg with ⟨hg_mono, _, hg_const, hg_sup⟩
  set K := M_f ^ 2 / (2 * ε) + ε + 1
  have hK_pos : 0 < K := by dsimp [K]; positivity
  set L := max M 0 + K + ε + 1
  have hL : 0 < L := by dsimp [L]; positivity
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := (isAdmissibleDirectionSet_iff.mp hA_adm).2.2
  have hlin1_cd : ContDiff ℝ ⊤ (duLinearBarrier M_f ε) := by
    rw [show duLinearBarrier M_f ε = _ from funext (duLinearBarrier_def M_f ε)]
    exact contDiff_duLinearBarrier _ _
  have hlin2_cd : ContDiff ℝ ⊤ (duLinearBarrierSwap M_f ε) := by
    rw [show duLinearBarrierSwap M_f ε = _ from funext (duLinearBarrierSwap_def M_f ε)]
    exact contDiff_duLinearBarrier _ _
  obtain ⟨ω₁, hω₁_m, hω₁⟩ :=
    isSuperlinearInterp_iff.mp hg_sup (duLinearBarrier M_f ε) (hlin1_cd.of_le le_top) L hL
  obtain ⟨ω₂, hω₂_m, hω₂⟩ := isSuperlinearInterp_iff.mp hg_sup
    (fun z ↦ -duLinearBarrier M_f ε z) (hlin1_cd.neg.of_le le_top) L hL
  obtain ⟨ω₃, hω₃_m, hω₃⟩ :=
    isSuperlinearInterp_iff.mp hg_sup (duLinearBarrierSwap M_f ε) (hlin2_cd.of_le le_top) L hL
  obtain ⟨ω₄, hω₄_m, hω₄⟩ := isSuperlinearInterp_iff.mp hg_sup
    (fun z ↦ -duLinearBarrierSwap M_f ε z) (hlin2_cd.neg.of_le le_top) L hL
  have htend (ω : ℝ → ℝ) (hm : IsModulusOfContinuity ω) :
      Tendsto (fun N ↦ ω (gridStep N)) atTop (𝓝 0) :=
    (isModulusOfContinuity_iff.mp hm).2.2.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        tendsto_gridStep_atTop ((eventually_ge_atTop 1).mono fun N hN ↦ gridStep_pos hN))
  have hgap_pos : 0 < ε * c₀ / 4 := by positivity
  filter_upwards [eventually_ge_atTop 1, hbd, hsol,
    (htend ω₁ hω₁_m).eventually (Iio_mem_nhds hgap_pos),
    (htend ω₂ hω₂_m).eventually (Iio_mem_nhds hgap_pos),
    (htend ω₃ hω₃_m).eventually (Iio_mem_nhds hgap_pos),
    (htend ω₄ hω₄_m).eventually (Iio_mem_nhds hgap_pos)]
    with N hN hbdN hsolN h1N h2N h3N h4N
  rw [isDuSchemeSolution_iff] at hsolN
  have hh := gridStep_pos hN
  have hprove_upper (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (ω : ℝ → ℝ)
      (hωN : ω (gridStep N) < ε * c₀ / 4)
      (hψ_nn : ∀ z ∈ grid01 N, 0 ≤ ψ z ∧ ψ z ≤ K + ε)
      (hψ_step : ∀ x ∈ gridInterior N, ∀ α ∈ A,
        ψ (x - gridStep N • α) - ψ x + gridStep N * M_f * Real.sqrt (α 0 * α 1) ≤
          -gridStep N * (ε * c₀ / 2))
      (hω_sup : ∀ x ∈ gridInterior N, ∀ α ∈ A, ∀ ξ : ℝ, |ξ| ≤ L →
        |(g N x α (fun z ↦ ψ z + ξ) - ψ (x - gridStep N • α) - ξ) / gridStep N| ≤
          ω (gridStep N)) :
      ∀ y ∈ grid01 N, uSeq N y ≤ ψ y := by
    by_contra! hbad
    obtain ⟨y₀, hy₀, hy₀_gt⟩ := hbad
    have hfin := finite_grid01 N
    obtain ⟨ystar, hystar_f, hmax⟩ := hfin.toFinset.exists_max_image (fun z ↦ uSeq N z - ψ z)
      (hfin.toFinset_nonempty.mpr ⟨y₀, hy₀⟩)
    have hystar := hfin.mem_toFinset.mp hystar_f
    set ξ := uSeq N ystar - ψ ystar
    have hξ_pos : 0 < ξ :=
      lt_of_lt_of_le (sub_pos.mpr hy₀_gt) (hmax y₀ (hfin.mem_toFinset.mpr hy₀))
    have hystar_int : ystar ∈ gridInterior N := by
      have hu : ystar ∈ gridBoundary N ∪ gridInterior N := by rwa [← grid01_eq_union N]
      rcases hu with hb | hi
      · exfalso
        dsimp only [ξ] at hξ_pos
        rw [hsolN.1 ystar hb] at hξ_pos
        linarith [(hψ_nn ystar hystar).1]
      · exact hi
    have hξ_L : |ξ| ≤ L := by
      rw [abs_of_pos hξ_pos]
      have hM_le : uSeq N ystar ≤ max M 0 :=
        (abs_le.mp (hbdN ystar hystar)).2.trans (le_max_left M 0)
      dsimp [ξ, L]; linarith [(hψ_nn ystar hystar).1, hK_pos]
    have hle_rhs : duSchemeRhs A f g N ystar (uSeq N) < ψ ystar + ξ := by
      rw [duSchemeRhs_def]
      have hpos_gap : 0 < gridStep N * (ε * c₀ / 4) := by positivity
      refine (csSup_le (hA.nonempty.image _) ?_).trans_lt
        (show ψ ystar + ξ - gridStep N * (ε * c₀ / 4) < ψ ystar + ξ by linarith)
      rintro _ ⟨α, hα, rfl⟩
      have hg_m : g N ystar α (uSeq N) ≤ g N ystar α (fun z ↦ ψ z + ξ) :=
        isMonotoneInterp_iff.mp hg_mono N hN ystar hystar_int α hα _ _ fun z hz ↦ by
          have := hmax z (hfin.mem_toFinset.mpr hz); dsimp [ξ] at this ⊢; linarith
      have hsup := hω_sup ystar hystar_int α hα ξ hξ_L
      rw [abs_div, abs_of_pos hh, div_le_iff₀ hh] at hsup
      have hf_abs_ystar := hf ystar (grid01_subset_box01 N hystar)
      have hf_le : gridStep N * f ystar * Real.sqrt (α 0 * α 1) ≤
          gridStep N * M_f * Real.sqrt (α 0 * α 1) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hf_abs_ystar) hh.le)
          (Real.sqrt_nonneg _)
      have hst := hψ_step ystar hystar_int α hα
      nlinarith [(abs_le.mp hsup).2]
    linarith [hsolN.2 ystar hystar_int]
  have hprove_lower (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (ω : ℝ → ℝ)
      (hωN : ω (gridStep N) < ε * c₀ / 4)
      (hψ_nn : ∀ z ∈ grid01 N, 0 ≤ ψ z ∧ ψ z ≤ K + ε)
      (hψ_step : ∀ x ∈ gridInterior N, ∀ α ∈ A,
        ψ (x - gridStep N • α) - ψ x + gridStep N * M_f * Real.sqrt (α 0 * α 1) ≤
          -gridStep N * (ε * c₀ / 2))
      (hω_sup : ∀ x ∈ gridInterior N, ∀ α ∈ A, ∀ ξ : ℝ, |ξ| ≤ L →
        |(g N x α (fun z ↦ -ψ z + ξ) - (-ψ (x - gridStep N • α)) - ξ) / gridStep N| ≤
          ω (gridStep N)) :
      ∀ y ∈ grid01 N, -ψ y ≤ uSeq N y := by
    by_contra! hbad
    obtain ⟨y₀, hy₀, hy₀_lt⟩ := hbad
    have hfin := finite_grid01 N
    obtain ⟨ystar, hystar_f, hmax⟩ := hfin.toFinset.exists_max_image (fun z ↦ -ψ z - uSeq N z)
      (hfin.toFinset_nonempty.mpr ⟨y₀, hy₀⟩)
    have hystar := hfin.mem_toFinset.mp hystar_f
    set ξ := -ψ ystar - uSeq N ystar
    have hξ_pos : 0 < ξ :=
      lt_of_lt_of_le (sub_pos.mpr hy₀_lt) (hmax y₀ (hfin.mem_toFinset.mpr hy₀))
    have hystar_int : ystar ∈ gridInterior N := by
      have hu : ystar ∈ gridBoundary N ∪ gridInterior N := by rwa [← grid01_eq_union N]
      rcases hu with hb | hi
      · exfalso
        dsimp only [ξ] at hξ_pos
        rw [hsolN.1 ystar hb] at hξ_pos
        linarith [(hψ_nn ystar hystar).1]
      · exact hi
    have hξ_L : |-ξ| ≤ L := by
      rw [abs_neg, abs_of_pos hξ_pos]
      have hM_ge : -max M 0 ≤ uSeq N ystar := by
        linarith [(abs_le.mp (hbdN ystar hystar)).1, le_max_left M 0]
      dsimp [ξ, L]; linarith [(hψ_nn ystar hystar).1, (hψ_nn ystar hystar).2]
    obtain ⟨α₀, hα₀⟩ := hA.nonempty
    have hg_m : g N ystar α₀ (fun z ↦ -ψ z + (-ξ)) ≤ g N ystar α₀ (uSeq N) :=
      isMonotoneInterp_iff.mp hg_mono N hN ystar hystar_int α₀ hα₀ _ _ fun z hz ↦ by
        have := hmax z (hfin.mem_toFinset.mpr hz); dsimp [ξ] at this ⊢; linarith
    have hsup := hω_sup ystar hystar_int α₀ hα₀ (-ξ) hξ_L
    rw [abs_div, abs_of_pos hh, div_le_iff₀ hh] at hsup
    have hf_ge : -gridStep N * M_f * Real.sqrt (α₀ 0 * α₀ 1) ≤
        gridStep N * f ystar * Real.sqrt (α₀ 0 * α₀ 1) := by
      have h1 : -M_f ≤ f ystar := by
        linarith [(abs_le.mp (hf ystar (grid01_subset_box01 N hystar))).1]
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hh.le)
        (Real.sqrt_nonneg (α₀ 0 * α₀ 1))
      linarith
    have hst := hψ_step ystar hystar_int α₀ hα₀
    have hrhs_ge : -ψ ystar - ξ < g N ystar α₀ (uSeq N) +
        gridStep N * f ystar * Real.sqrt (α₀ 0 * α₀ 1) := by
      nlinarith [(abs_le.mp hsup).1]
    have hle_sup := le_csSup (duSchemeRhs_bddAbove hA hg_mono hg_const f hN hystar_int (uSeq N))
      ⟨α₀, hα₀, rfl⟩
    rw [← duSchemeRhs_def, ← hsolN.2 ystar hystar_int] at hle_sup
    dsimp [ξ] at hrhs_ge; linarith
  have hnn1 : ∀ z ∈ grid01 N, 0 ≤ duLinearBarrier M_f ε z ∧ duLinearBarrier M_f ε z ≤ K + ε := by
    intro z hz; have hb := mem_box01_iff.mp (grid01_subset_box01 N hz)
    rw [duLinearBarrier_def]
    change 0 ≤ K * z 0 + ε * z 1 ∧ K * z 0 + ε * z 1 ≤ K + ε
    exact ⟨by nlinarith [hb.1.1, hb.2.1, hK_pos, hε], by nlinarith [hb.1.2, hb.2.2, hK_pos, hε]⟩
  have hnn2 : ∀ z ∈ grid01 N,
      0 ≤ duLinearBarrierSwap M_f ε z ∧ duLinearBarrierSwap M_f ε z ≤ K + ε := by
    intro z hz; have hb := mem_box01_iff.mp (grid01_subset_box01 N hz)
    rw [duLinearBarrierSwap_def]
    change 0 ≤ ε * z 0 + K * z 1 ∧ ε * z 0 + K * z 1 ≤ K + ε
    exact ⟨by nlinarith [hb.1.1, hb.2.1, hK_pos, hε], by nlinarith [hb.1.2, hb.2.2, hK_pos, hε]⟩
  have hst1 : ∀ x ∈ gridInterior N, ∀ α ∈ A,
      duLinearBarrier M_f ε (x - gridStep N • α) - duLinearBarrier M_f ε x +
        gridStep N * M_f * Real.sqrt (α 0 * α 1) ≤ -gridStep N * (ε * c₀ / 2) := by
    intro x _ α hα
    have hlin : duLinearBarrier M_f ε (x - gridStep N • α) - duLinearBarrier M_f ε x =
        -gridStep N * ((M_f ^ 2 / (2 * ε) + ε + 1) * α 0 + ε * α 1) := by
      simp only [duLinearBarrier_def, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hg1 :=
      weighted_am_gm_gap hM_f hε ((isAdmissibleDirectionSet_iff.mp hA_adm).1 hα) (hc₀ α hα)
    rw [hlin]; nlinarith
  have hst2 : ∀ x ∈ gridInterior N, ∀ α ∈ A,
      duLinearBarrierSwap M_f ε (x - gridStep N • α) - duLinearBarrierSwap M_f ε x +
        gridStep N * M_f * Real.sqrt (α 0 * α 1) ≤ -gridStep N * (ε * c₀ / 2) := by
    intro x _ α hα
    let α' := vec2 (α 1) (α 0)
    have hα'_nn : α' ∈ nonnegQuadrant := by
      have hnn := mem_nonnegQuadrant_iff.mp ((isAdmissibleDirectionSet_iff.mp hA_adm).1 hα)
      simp [α', hnn.1, hnn.2]
    have hα'_norm : c₀ ≤ ‖α'‖ := by
      refine (hc₀ α hα).trans_eq ?_
      rw [norm_eq_sqrt_fin2, norm_eq_sqrt_fin2]; simp [α', add_comm]
    have hg2 := weighted_am_gm_gap hM_f hε hα'_nn hα'_norm
    simp only [α', vec2_zero_apply, vec2_one_apply, mul_comm (α 1) (α 0)] at hg2
    have hlin : duLinearBarrierSwap M_f ε (x - gridStep N • α) - duLinearBarrierSwap M_f ε x =
        -gridStep N * (ε * α 0 + (M_f ^ 2 / (2 * ε) + ε + 1) * α 1) := by
      simp only [duLinearBarrierSwap_def, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hlin]; nlinarith
  intro y hy
  exact ⟨abs_le.mpr ⟨hprove_lower _ ω₂ h2N hnn1 hst1 (hω₂ N hN) y hy,
    hprove_upper _ ω₁ h1N hnn1 hst1 (hω₁ N hN) y hy⟩,
    abs_le.mpr ⟨hprove_lower _ ω₄ h4N hnn2 hst2 (hω₄ N hN) y hy,
    hprove_upper _ ω₃ h3N hnn2 hst2 (hω₃ N hN) y hy⟩⟩

/-- Every uniformly bounded sequence of $Du$-scheme solutions attains the zero Dirichlet boundary
condition $\overline{u} = \underline{u} = 0$ on `inflowBoundary`. -/
theorem duScheme_inflowBoundary_zero {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : IsCompactDirectionSet A) {g : InterpFamily} (hg : IsValidInterpFamily A g)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {M_f : ℝ} (hM_f : 0 ≤ M_f)
    (hf : ∀ x ∈ box01, |f x| ≤ M_f) {uSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ} {M : ℝ}
    (hbd : ∀ᶠ N in atTop, ∀ y ∈ grid01 N, |uSeq N y| ≤ M)
    (hsol : ∀ᶠ N in atTop, IsDuSchemeSolution A f g N (uSeq N))
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ inflowBoundary) :
    upperHalfRelaxed uSeq z = 0 ∧ lowerHalfRelaxed uSeq z = 0 := by
  rw [mem_inflowBoundary_iff] at hz
  have hup_le : upperHalfRelaxed uSeq z ≤ 0 := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    set ε := δ / 2; have hε : 0 < ε := half_pos hδ
    set K := M_f ^ 2 / (2 * ε) + ε + 1; have hK : 0 < K := by dsimp [K]; positivity
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
      (duScheme_abs_le_barriers_eventually hA hg hM_f hf hbd hsol hε)
    refine upperHalfRelaxed_le_of_eventually_le hz.1 hbd ⟨ε / K, div_pos hε hK, N₀,
      fun N hN y hy hdy ↦ ?_⟩
    have hy_box := mem_box01_iff.mp (grid01_subset_box01 N hy)
    rcases hz.2 with hz0 | hz1
    · have hy0 : y 0 < ε / K := by
        have := (abs_apply_le_norm_fin2 (y - z) 0).trans_lt (by simpa [dist_eq_norm] using hdy)
        rw [PiLp.sub_apply, hz0, sub_zero, abs_of_nonneg hy_box.1.1] at this; exact this
      have hb := (abs_le.mp (hN₀ N hN y hy).1).2
      rw [duLinearBarrier_def] at hb
      have hmul : K * y 0 ≤ ε := (mul_le_mul_of_nonneg_left hy0.le hK.le).trans_eq
        (mul_div_cancel₀ ε hK.ne')
      dsimp [K, ε] at *; nlinarith [hy_box.2.2]
    · have hy1 : y 1 < ε / K := by
        have := (abs_apply_le_norm_fin2 (y - z) 1).trans_lt (by simpa [dist_eq_norm] using hdy)
        rw [PiLp.sub_apply, hz1, sub_zero, abs_of_nonneg hy_box.2.1] at this; exact this
      have hb := (abs_le.mp (hN₀ N hN y hy).2).2
      rw [duLinearBarrierSwap_def] at hb
      have hmul : K * y 1 ≤ ε := (mul_le_mul_of_nonneg_left hy1.le hK.le).trans_eq
        (mul_div_cancel₀ ε hK.ne')
      dsimp [K, ε] at *; nlinarith [hy_box.1.2]
  have hlo_ge : 0 ≤ lowerHalfRelaxed uSeq z := by
    rw [lowerHalfRelaxed_apply, Left.nonneg_neg_iff]
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    set ε := δ / 2; have hε : 0 < ε := half_pos hδ
    set K := M_f ^ 2 / (2 * ε) + ε + 1; have hK : 0 < K := by dsimp [K]; positivity
    have hbd_neg : ∀ᶠ N in atTop, ∀ y ∈ grid01 N, |-uSeq N y| ≤ M :=
      hbd.mono fun N hN y hy ↦ by simpa [abs_neg] using hN y hy
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
      (duScheme_abs_le_barriers_eventually hA hg hM_f hf hbd hsol hε)
    refine upperHalfRelaxed_le_of_eventually_le hz.1 hbd_neg ⟨ε / K, div_pos hε hK, N₀,
      fun N hN y hy hdy ↦ ?_⟩
    have hy_box := mem_box01_iff.mp (grid01_subset_box01 N hy)
    rcases hz.2 with hz0 | hz1
    · have hy0 : y 0 < ε / K := by
        have := (abs_apply_le_norm_fin2 (y - z) 0).trans_lt (by simpa [dist_eq_norm] using hdy)
        rw [PiLp.sub_apply, hz0, sub_zero, abs_of_nonneg hy_box.1.1] at this; exact this
      have hb := (abs_le.mp (hN₀ N hN y hy).1).1
      rw [duLinearBarrier_def] at hb
      have hmul : K * y 0 ≤ ε := (mul_le_mul_of_nonneg_left hy0.le hK.le).trans_eq
        (mul_div_cancel₀ ε hK.ne')
      dsimp [K, ε] at *; nlinarith [hy_box.2.2]
    · have hy1 : y 1 < ε / K := by
        have := (abs_apply_le_norm_fin2 (y - z) 1).trans_lt (by simpa [dist_eq_norm] using hdy)
        rw [PiLp.sub_apply, hz1, sub_zero, abs_of_nonneg hy_box.2.1] at this; exact this
      have hb := (abs_le.mp (hN₀ N hN y hy).2).1
      rw [duLinearBarrierSwap_def] at hb
      have hmul : K * y 1 ≤ ε := (mul_le_mul_of_nonneg_left hy1.le hK.le).trans_eq
        (mul_div_cancel₀ ε hK.ne')
      dsimp [K, ε] at *; nlinarith [hy_box.1.2]
  have hord := lowerHalfRelaxed_le_upperHalfRelaxed hz.1 hbd
  exact ⟨by linarith, by linarith⟩

/-- Barles–Souganidis subsolution consistency: the upper half-relaxed limit of any uniformly
bounded sequence of $Du$-scheme solutions satisfies the smooth viscosity subsolution inequality on
$(0, 1]^2$. -/
theorem duScheme_upperHalfRelaxed_subsolution {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : IsCompactDirectionSet A) {g : InterpFamily} (hg : IsValidInterpFamily A g)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContinuousOn f box01)
    {uSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ} {M : ℝ}
    (hbd : ∀ᶠ N in atTop, ∀ y ∈ grid01 N, |uSeq N y| ≤ M)
    (hsol : ∀ᶠ N in atTop, IsDuSchemeSolution A f g N (uSeq N)) :
    ∀ x₀ ∈ hjbDomain, ∀ φ : EuclideanSpace ℝ (Fin 2) → ℝ,
      ContDiff ℝ ⊤ φ →
        TauCeti.PDE.TouchesFromAboveOn hjbDomain (upperHalfRelaxed uSeq) φ x₀ →
          (0 : EReal) ≤ hamiltonianEReal A f x₀ (∇ φ x₀) := by
  intro x₀ hx₀ φ hφ htouch
  rcases isCompactDirectionSet_iff.mp hA with ⟨_, hA_comp⟩
  rcases isValidInterpFamily_iff.mp hg with ⟨hg_mono, hg_loc, _, hg_sup⟩
  obtain ⟨hψ_cd, hψ_strict, hψ_grad⟩ := strictTouchesFromAbove_add_norm_sq hφ htouch
  let ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ φ y + ‖y - x₀‖ ^ 2
  obtain ⟨r, NSeq, ySeq, hr, hN_mono, hy_mem, hy_tend, hξ_tend, hmax⟩ :=
    exists_gridInterior_max_seq_of_strictTouchesFromAbove hbd (hψ_cd.continuous) hψ_strict
  obtain ⟨C, hC, hloc⟩ := isLocalisedInterp_iff.mp hg_loc
  obtain ⟨ω, hω_m, hω_bd⟩ :=
    isSuperlinearInterp_iff.mp hg_sup ψ (hψ_cd.of_le le_top) 1 zero_lt_one
  let ξSeq : ℕ → ℝ := fun k ↦ uSeq (NSeq k) (ySeq k) - ψ (ySeq k)
  let hSeq : ℕ → ℝ := fun k ↦ gridStep (NSeq k)
  have hh_pos : ∀ k, 0 < hSeq k := fun k ↦ gridStep_pos (hy_mem k).1
  have hh_tend : Tendsto hSeq atTop (𝓝 0) := tendsto_gridStep_atTop.comp hN_mono.tendsto_atTop
  have hCh_tend : Tendsto (fun k ↦ C * hSeq k) atTop (𝓝 0) := by
    simpa using hh_tend.const_mul C
  have hω_tend : Tendsto (fun k ↦ ω (hSeq k)) atTop (𝓝 0) :=
    (isModulusOfContinuity_iff.mp hω_m).2.2.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hh_tend
        (Filter.Eventually.of_forall hh_pos))
  have hev_k : ∀ᶠ k in atTop, IsDuSchemeSolution A f g (NSeq k) (uSeq (NSeq k)) ∧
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
          ω (hSeq (m + k₀)) + f (ySeq (m + k₀)) * Real.sqrt (α 0 * α 1) := by
    intro m
    let k := m + k₀
    rcases hk₀ k (Nat.le_add_left k₀ m) with ⟨hsol_k, hdy_k, hCh_k, hξ_k⟩
    have hy_int := (hy_mem k).2.1
    have h1N := (hy_mem k).1
    have hrhs_eq := (isDuSchemeSolution_iff.mp hsol_k).2 (ySeq k) hy_int
    have hlt_sup : duSchemeRhs A f g (NSeq k) (ySeq k) (uSeq (NSeq k)) - (hSeq k) ^ 2 <
        duSchemeRhs A f g (NSeq k) (ySeq k) (uSeq (NSeq k)) := by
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
          hSeq k * f (ySeq k) * Real.sqrt (α 0 * α 1) := by
      linarith [(abs_le.mp hsup).2]
    refine ⟨α, hα, ?_⟩
    have hdiv := div_le_div_of_nonneg_right
      (show -((hSeq k) ^ 2) ≤ (ψ (ySeq k - hSeq k • α) - ψ (ySeq k)) +
          ω (hSeq k) * hSeq k + hSeq k * f (ySeq k) * Real.sqrt (α 0 * α 1) by linarith)
      (hh_pos k).le
    have h1 : -((hSeq k) ^ 2) / hSeq k = -hSeq k := by field_simp [(hh_pos k).ne']
    have h2 : ((ψ (ySeq k - hSeq k • α) - ψ (ySeq k)) +
        ω (hSeq k) * hSeq k + hSeq k * f (ySeq k) * Real.sqrt (α 0 * α 1)) / hSeq k =
        (ψ (ySeq k - hSeq k • α) - ψ (ySeq k)) / hSeq k + ω (hSeq k) +
          f (ySeq k) * Real.sqrt (α 0 * α 1) := by field_simp [(hh_pos k).ne']
    rwa [h1, h2] at hdiv
  choose αSeq hα_mem hα_ineq using hex_α
  obtain ⟨α_star, hα_star, φ_sub, hφ_mono, hα_sub⟩ := hA_comp.tendsto_subseq hα_mem
  let idx : ℕ → ℕ := fun j ↦ φ_sub j + k₀
  have hidx_tend : Tendsto idx atTop atTop :=
    (tendsto_add_atTop_nat k₀).comp hφ_mono.tendsto_atTop
  have hquot_tend := tendsto_backward_diff_quotient hψ_cd (hy_tend.comp hidx_tend) hα_sub
    (hh_tend.comp hidx_tend) (fun j ↦ hh_pos (idx j))
  have hf_tend : Tendsto (fun j ↦ f (ySeq (idx j))) atTop (𝓝 (f x₀)) :=
    (hf x₀ (hjbDomain_subset_box01 hx₀)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hy_tend.comp hidx_tend)
        (Filter.Eventually.of_forall fun j ↦
          grid01_subset_box01 _ (gridInterior_subset_grid01 _ (hy_mem (idx j)).2.1)))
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

/-- Barles–Souganidis supersolution consistency: the lower half-relaxed limit of any uniformly
bounded sequence of $Du$-scheme solutions satisfies the smooth viscosity supersolution inequality
on $(0, 1]^2$. -/
theorem duScheme_lowerHalfRelaxed_supersolution {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : IsCompactDirectionSet A) {g : InterpFamily} (hg : IsValidInterpFamily A g)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContinuousOn f box01)
    {uSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ} {M : ℝ}
    (hbd : ∀ᶠ N in atTop, ∀ y ∈ grid01 N, |uSeq N y| ≤ M)
    (hsol : ∀ᶠ N in atTop, IsDuSchemeSolution A f g N (uSeq N)) :
    ∀ x₀ ∈ hjbDomain, ∀ φ : EuclideanSpace ℝ (Fin 2) → ℝ,
      ContDiff ℝ ⊤ φ →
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
    strictTouchesFromAbove_add_norm_sq hφ.neg htouch_neg
  let ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ φ y - ‖y - x₀‖ ^ 2
  have hψ_cd : ContDiff ℝ ⊤ ψ := by
    have heq : ψ = -(fun y ↦ -φ y + ‖y - x₀‖ ^ 2) := by ext y; simp [ψ]; ring
    rw [heq]; exact hψ_neg_cd.neg
  have hψ_grad : ∇ ψ x₀ = ∇ φ x₀ := by
    have heq : ψ = -(fun y ↦ -φ y + ‖y - x₀‖ ^ 2) := by ext y; simp [ψ]; ring
    have hneg_fn : (fun x ↦ -φ x) = -φ := rfl
    rw [heq, TauCeti.gradient_neg, hψ_neg_grad, hneg_fn, TauCeti.gradient_neg, neg_neg]
  obtain ⟨r, NSeq, ySeq, hr, hN_mono, hy_mem, hy_tend, hξ_neg_tend, hmax_neg⟩ :=
    exists_gridInterior_max_seq_of_strictTouchesFromAbove hbd_neg hψ_neg_cd.continuous hψ_strict
  obtain ⟨C, hC, hloc⟩ := isLocalisedInterp_iff.mp hg_loc
  obtain ⟨ω, hω_m, hω_bd⟩ :=
    isSuperlinearInterp_iff.mp hg_sup ψ (hψ_cd.of_le le_top) 1 zero_lt_one
  let ξSeq : ℕ → ℝ := fun k ↦ uSeq (NSeq k) (ySeq k) - ψ (ySeq k)
  let hSeq : ℕ → ℝ := fun k ↦ gridStep (NSeq k)
  have hh_pos : ∀ k, 0 < hSeq k := fun k ↦ gridStep_pos (hy_mem k).1
  have hh_tend : Tendsto hSeq atTop (𝓝 0) := tendsto_gridStep_atTop.comp hN_mono.tendsto_atTop
  have hCh_tend : Tendsto (fun k ↦ C * hSeq k) atTop (𝓝 0) := by
    simpa using hh_tend.const_mul C
  have hξ_tend : Tendsto ξSeq atTop (𝓝 0) := by
    have heq : ξSeq = fun k ↦ -((-uSeq (NSeq k) (ySeq k)) - (-φ (ySeq k) + ‖ySeq k - x₀‖ ^ 2)) :=
      by ext k; dsimp [ξSeq, ψ]; ring
    rw [heq]; simpa using hξ_neg_tend.neg
  have hω_tend : Tendsto (fun k ↦ ω (hSeq k)) atTop (𝓝 0) :=
    (isModulusOfContinuity_iff.mp hω_m).2.2.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hh_tend
        (Filter.Eventually.of_forall hh_pos))
  rw [hamiltonianEReal_def]
  refine iSup₂_le fun α hα ↦ EReal.coe_le_coe_iff.mpr ?_
  have hev : ∀ᶠ k in atTop,
      (ψ (ySeq k - hSeq k • α) - ψ (ySeq k)) / hSeq k - ω (hSeq k) +
        f (ySeq k) * Real.sqrt (α 0 * α 1) ≤ 0 := by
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
        hSeq k * f (ySeq k) * Real.sqrt (α 0 * α 1) ≤ uSeq (NSeq k) (ySeq k) := by
      have := le_csSup (duSchemeRhs_bddAbove hA hg_mono hg_const f h1N hy_int (uSeq (NSeq k)))
        ⟨α, hα, rfl⟩
      rwa [← duSchemeRhs_def, ← (isDuSchemeSolution_iff.mp hsol_k).2 (ySeq k) hy_int] at this
    have hu_yk : uSeq (NSeq k) (ySeq k) = ψ (ySeq k) + ξSeq k := by dsimp [ξSeq]; ring
    rw [hu_yk, hg_loc_eq] at hrhs_le
    have hcomb : (ψ (ySeq k - hSeq k • α) - ψ (ySeq k)) - ω (hSeq k) * hSeq k +
        hSeq k * f (ySeq k) * Real.sqrt (α 0 * α 1) ≤ 0 := by
      linarith [(abs_le.mp hsup).1]
    have hdiv := div_le_div_of_nonneg_right hcomb (hh_pos k).le
    have heq_div : ((ψ (ySeq k - hSeq k • α) - ψ (ySeq k)) - ω (hSeq k) * hSeq k +
        hSeq k * f (ySeq k) * Real.sqrt (α 0 * α 1)) / hSeq k =
        (ψ (ySeq k - hSeq k • α) - ψ (ySeq k)) / hSeq k - ω (hSeq k) +
          f (ySeq k) * Real.sqrt (α 0 * α 1) := by field_simp [(hh_pos k).ne']
    rwa [heq_div, zero_div] at hdiv
  have hquot_tend := tendsto_backward_diff_quotient (αSeq := fun _ ↦ α) hψ_cd hy_tend
    (tendsto_const_nhds (x := α)) hh_tend hh_pos
  have hf_tend : Tendsto (fun k ↦ f (ySeq k)) atTop (𝓝 (f x₀)) :=
    (hf x₀ (hjbDomain_subset_box01 hx₀)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hy_tend
        (Filter.Eventually.of_forall fun k ↦
          grid01_subset_box01 _ (gridInterior_subset_grid01 _ (hy_mem k).2.1)))
  have hlhs_tend := (hquot_tend.sub hω_tend).add (hf_tend.mul_const (Real.sqrt (α 0 * α 1)))
  have hlim := le_of_tendsto hlhs_tend hev
  rw [hamiltonianTerm_def, ← hψ_grad]
  linarith

end Papers.arxiv_2103_16537
