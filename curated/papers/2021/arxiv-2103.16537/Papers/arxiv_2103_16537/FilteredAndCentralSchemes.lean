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
public import Papers.arxiv_2103_16537.SchemeFrameworkCore
public import Papers.arxiv_2103_16537.SchemeFrameworkDu
public import Papers.arxiv_2103_16537.SchemeFrameworkQuad
public import Papers.arxiv_2103_16537.ProposedSchemesPart1
public import Papers.arxiv_2103_16537.ProposedSchemes

/-!
# Filtered and Second-Order Central-Difference Schemes

Higher-order filtered residual operator $S_h^f$, $A$-independent second-order cell-centre central
difference schemes `(eq:scheme2nd)` and `(eq:scheme22nd)` (Section 5.3 of `arXiv:2103.16537`),
optimal-direction attainment on $A_1(1)$, and counterexamples to the published `(eq:scheme22nd)`
centre approximation and `α*` formulas.

## Main declarations

* `Papers.arxiv_2103_16537.filteredSchemeOp`, `abs_filteredSchemeOp_sub_le`,
  `filteredSchemeOp_eq_zero_of_eq_zero`, `filteredSchemeOp_eq_sm_of_gt`: filtered scheme operator,
  monotone fallback stability, and implementation rule.
* `Papers.arxiv_2103_16537.cellHalfInterpMinus`, `cellHalfInterpPlus`,
  `cellHalfInterp_barycentric`: half-step cell linear interpolations and barycentric identities.
* `Papers.arxiv_2103_16537.centralDiffDuResidual`, `centralDiffDuResidual_sSup_eq_zero_iff`,
  `centralDiffDuResidual_lp1_opt`, `centralDiffDu_alphaPaper_not_optimal`: $A$-independence and
  attainment for the central-difference $Du$ scheme `(eq:scheme2nd)`.
* `Papers.arxiv_2103_16537.centralDiffVResidual`, `centralDiffVResidual_sSup_eq_zero_iff`,
  `centralDiff2ndQuad_identity`, `centralDiffVResidual_lp1_opt`,
  `centralDiff2nd_centerApprox_erratum`, `centralDiff2nd_alphaPaper_not_optimal`:
  $A$-independence, quadratic equivalence, attainment, and Section 5.3 erratum counterexamples for
  `(eq:scheme22nd)`.

## Source correspondence & formalization notes

* `chapters/dphjb.tex`: Section 5.3.
* `Papers/arxiv_2103_16537/README.md#formalization-notes`: counterexamples to
  $2u(\bm x) \approx u_0^1 + u_1^0$ and the published $\bm\alpha^*$ expressions in Section 5.3.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_16537

open Filter InnerProductSpace Metric Set Topology
open scoped ENNReal Gradient NNReal

/-! ### Section 4: Filtered and Second-Order Central-Difference Schemes -/

/-- Filtered HJB residual operator $S_h^f$ selecting the higher-order scheme $S_a$ when
$|S_a - S_m| \le k \sqrt{h}$ and falling back to the monotone scheme $S_m$ otherwise. -/
def filteredSchemeOp (Sa Sm k h : ℝ) : ℝ :=
  if |Sa - Sm| ≤ k * Real.sqrt h then Sa else Sm

/-- Definitional unfolding of `filteredSchemeOp`. -/
theorem filteredSchemeOp_def (Sa Sm k h : ℝ) :
    filteredSchemeOp Sa Sm k h = if |Sa - Sm| ≤ k * Real.sqrt h then Sa else Sm := by rfl

/-- Stability bound $|S_h^f - S_h^m| \le k \sqrt{h}$ for the filtered scheme. -/
theorem abs_filteredSchemeOp_sub_le {Sa Sm k h : ℝ} (hk : 0 ≤ k) :
    |filteredSchemeOp Sa Sm k h - Sm| ≤ k * Real.sqrt h := by
  rw [filteredSchemeOp_def]
  split_ifs with hc
  · exact hc
  · rw [sub_self, abs_zero]; exact mul_nonneg hk (Real.sqrt_nonneg h)

/-- Implementation rule for solving $S_h^f = 0$: when $S_h^a = 0$ and $|S_h^m| \le k \sqrt{h}$,
the filtered residual vanishes. -/
theorem filteredSchemeOp_eq_zero_of_eq_zero {Sa Sm k h : ℝ} (ha : Sa = 0)
    (hm : |Sm| ≤ k * Real.sqrt h) :
    filteredSchemeOp Sa Sm k h = 0 := by
  rw [filteredSchemeOp_def, ha, zero_sub, abs_neg, ite_eq_left_iff]
  intro hnot; exact absurd hm hnot

/-- Fallback rule for `filteredSchemeOp`: when $S_h^a = 0$ and $|S_h^m| > k \sqrt{h}$, the
filtered scheme evaluates to $S_h^m$. -/
theorem filteredSchemeOp_eq_sm_of_gt {Sa Sm k h : ℝ} (ha : Sa = 0)
    (hm : k * Real.sqrt h < |Sm|) :
    filteredSchemeOp Sa Sm k h = Sm := by
  rw [filteredSchemeOp_def, ha, zero_sub, abs_neg, ite_eq_right_iff]
  intro hle; exact absurd hle hm.not_ge

/-- Backward half-step linear cell interpolation $g_{h/2}(\bm x, \bm\alpha, u)$ through
$(u_0^0, u_1^0, u_0^1)$ centred at $\bm x - \frac{h}{2}\bm\alpha$. -/
def cellHalfInterpMinus (u00 u01 u10 : ℝ) (α : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (α 0 + α 1) / 2 * u00 + (1 - α 0) / 2 * u10 + (1 - α 1) / 2 * u01

/-- Definitional unfolding of `cellHalfInterpMinus`. -/
theorem cellHalfInterpMinus_def (u00 u01 u10 : ℝ) (α : EuclideanSpace ℝ (Fin 2)) :
    cellHalfInterpMinus u00 u01 u10 α =
      (α 0 + α 1) / 2 * u00 + (1 - α 0) / 2 * u10 + (1 - α 1) / 2 * u01 := by rfl

@[simp]
theorem cellHalfInterpMinus_apply (u00 u01 u10 : ℝ) (α : EuclideanSpace ℝ (Fin 2)) :
    cellHalfInterpMinus u00 u01 u10 α =
      (α 0 + α 1) / 2 * u00 + (1 - α 0) / 2 * u10 + (1 - α 1) / 2 * u01 := by rfl

/-- Forward half-step linear cell interpolation $g_{h/2}(\bm x, -\bm\alpha, u)$ through
$(u_1^1, u_1^0, u_0^1)$ centred at $\bm x + \frac{h}{2}\bm\alpha$. -/
def cellHalfInterpPlus (u01 u10 u11 : ℝ) (α : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (α 0 + α 1) / 2 * u11 + (1 - α 1) / 2 * u10 + (1 - α 0) / 2 * u01

/-- Definitional unfolding of `cellHalfInterpPlus`. -/
theorem cellHalfInterpPlus_def (u01 u10 u11 : ℝ) (α : EuclideanSpace ℝ (Fin 2)) :
    cellHalfInterpPlus u01 u10 u11 α =
      (α 0 + α 1) / 2 * u11 + (1 - α 1) / 2 * u10 + (1 - α 0) / 2 * u01 := by rfl

@[simp]
theorem cellHalfInterpPlus_apply (u01 u10 u11 : ℝ) (α : EuclideanSpace ℝ (Fin 2)) :
    cellHalfInterpPlus u01 u10 u11 α =
      (α 0 + α 1) / 2 * u11 + (1 - α 1) / 2 * u10 + (1 - α 0) / 2 * u01 := by rfl

/-- Barycentric affine reconstruction of the forward and backward half-step evaluation points
$\bm x \mp \frac{h}{2}\bm\alpha$ from the four cell corners around cell centre $\bm x$. -/
theorem cellHalfInterp_barycentric (x α : EuclideanSpace ℝ (Fin 2)) (h : ℝ) :
    ((α 0 + α 1) / 2) • (x - vec2 (h / 2) (h / 2)) +
      ((1 - α 0) / 2) • (x + vec2 (h / 2) (-(h / 2))) +
      ((1 - α 1) / 2) • (x + vec2 (-(h / 2)) (h / 2)) = x - (h / 2) • α ∧
    ((α 0 + α 1) / 2) • (x + vec2 (h / 2) (h / 2)) +
      ((1 - α 1) / 2) • (x + vec2 (h / 2) (-(h / 2))) +
      ((1 - α 0) / 2) • (x + vec2 (-(h / 2)) (h / 2)) = x + (h / 2) • α := by
  constructor <;>
  · ext i; fin_cases i <;>
      simp [vec2_def, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

private lemma continuous_homogeneousOp (q₁ q₂ c : ℝ) :
    Continuous (fun α : EuclideanSpace ℝ (Fin 2) ↦
      -(q₁ * α 0 + q₂ * α 1) + c * Real.sqrt (α 0 * α 1)) :=
  (((continuous_const.mul (continuous_apply_fin2 0)).add
    (continuous_const.mul (continuous_apply_fin2 1))).neg).add
    (continuous_const.mul (Real.continuous_sqrt.comp
      ((continuous_apply_fin2 0).mul (continuous_apply_fin2 1))))

private lemma sSup_div_pos_eq_zero_iff {A : Set (EuclideanSpace ℝ (Fin 2))} (hAne : A.Nonempty)
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : BddAbove (F '' A)) {d : ℝ} (hd : 0 < d) :
    sSup ((fun α ↦ F α / d) '' A) = 0 ↔ sSup (F '' A) = 0 := by
  have hbdd : BddAbove ((fun α ↦ F α / d) '' A) := by
    obtain ⟨M, hM⟩ := hF
    exact ⟨M / d, by
      rintro _ ⟨α, hα, rfl⟩; exact div_le_div_of_nonneg_right (hM ⟨α, hα, rfl⟩) hd.le⟩
  have heq : sSup ((fun α ↦ F α / d) '' A) = sSup (F '' A) / d := by
    refine le_antisymm (csSup_le (hAne.image _) ?_) ?_
    · rintro _ ⟨α, hα, rfl⟩; exact div_le_div_of_nonneg_right (le_csSup hF ⟨α, hα, rfl⟩) hd.le
    · rw [div_le_iff₀ hd]
      refine csSup_le (hAne.image _) ?_
      rintro _ ⟨α, hα, rfl⟩
      have hle := le_csSup hbdd ⟨α, hα, rfl⟩; dsimp only at hle
      exact (div_le_iff₀ hd).mp hle
  rw [heq, div_eq_zero_iff]
  exact ⟨fun h ↦ h.resolve_right hd.ne', fun h ↦ Or.inl h⟩

private lemma homogeneous_op_sSup_eq_zero_iff {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : IsCompactDirectionSet A) (q₁ q₂ : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    sSup ((fun α : EuclideanSpace ℝ (Fin 2) ↦
      -(q₁ * α 0 + q₂ * α 1) + c * Real.sqrt (α 0 * α 1)) '' A) = 0 ↔
      0 ≤ q₁ ∧ 0 ≤ q₂ ∧ 4 * q₁ * q₂ = c ^ 2 := by
  let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun α ↦
    -(q₁ * α 0 + q₂ * α 1) + c * Real.sqrt (α 0 * α 1)
  have hF_cont : Continuous F := continuous_homogeneousOp q₁ q₂ c
  have hF_hom : ∀ (t : ℝ) (α : EuclideanSpace ℝ (Fin 2)),
      0 ≤ t → 0 ≤ α 0 → 0 ≤ α 1 → F (t • α) = t * F α := fun t α ht _ _ ↦ by
    dsimp only [F]; simp only [PiLp.smul_apply, smul_eq_mul]
    rw [show (t * α 0) * (t * α 1) = t ^ 2 * (α 0 * α 1) by ring,
      Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]; ring
  have hA_adm := (isCompactDirectionSet_iff.mp hA).1
  have hA_comp := (isCompactDirectionSet_iff.mp hA).2
  have hA_ne := hA.nonempty
  have hA_sub := (isAdmissibleDirectionSet_iff.mp hA_adm).1
  have hA_cone := (isAdmissibleDirectionSet_iff.mp hA_adm).2.1
  obtain ⟨r, hr_pos, hr_bd⟩ := (isAdmissibleDirectionSet_iff.mp hA_adm).2.2
  obtain ⟨R, hR_pos, hR_bd⟩ := hA.exists_norm_le
  have hF_bdd : BddAbove (F '' A) := (hA_comp.image hF_cont).bddAbove
  constructor
  · intro hsup
    have hle0 : ∀ α ∈ A, F α ≤ 0 := fun α hα ↦ hsup ▸ le_csSup hF_bdd ⟨α, hα, rfl⟩
    have hcone_le0 : ∀ z ∈ nonnegQuadrant, F z ≤ 0 := by
      rw [← hA_cone, closedCone_def]
      refine closure_minimal ?_ (isClosed_le hF_cont continuous_const)
      intro z hz; rw [mem_coneSet_iff] at hz; rcases hz with ⟨t, α, ht, hα, rfl⟩
      obtain ⟨ha0, ha1⟩ := mem_nonnegQuadrant_iff.mp (hA_sub hα)
      change F (t • α) ≤ 0; rw [hF_hom t α ht ha0 ha1]
      exact mul_nonpos_of_nonneg_of_nonpos ht (hle0 α hα)
    have hq1 : 0 ≤ q₁ := by
      have h := hcone_le0 (vec2 1 0) (by simp); dsimp [F] at h; simpa using h
    have hq2 : 0 ≤ q₂ := by
      have h := hcone_le0 (vec2 0 1) (by simp); dsimp [F] at h; simpa using h
    have hc_le : c ^ 2 ≤ 4 * q₁ * q₂ := by
      by_cases hq1_0 : q₁ = 0
      · have hc0 : c = 0 := by
          by_contra hc_ne
          have hc_pos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc_ne)
          set s := ((q₂ + 1) / c) ^ 2
          have h := hcone_le0 (vec2 s 1)
            (mem_nonnegQuadrant_iff.mpr ⟨by rw [vec2_zero_apply]; dsimp [s]; positivity,
              by rw [vec2_one_apply]; norm_num⟩)
          dsimp [F] at h
          simp only [vec2_zero_apply, vec2_one_apply, mul_one, hq1_0, zero_mul, zero_add] at h
          rw [Real.sqrt_sq (by positivity), mul_div_cancel₀ _ hc_pos.ne'] at h; linarith
        rw [hq1_0, hc0]; norm_num
      · by_cases hq2_0 : q₂ = 0
        · have hc0 : c = 0 := by
            by_contra hc_ne
            have hc_pos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc_ne)
            set s := ((q₁ + 1) / c) ^ 2
            have h := hcone_le0 (vec2 1 s)
              (mem_nonnegQuadrant_iff.mpr ⟨by rw [vec2_zero_apply]; norm_num,
                by rw [vec2_one_apply]; dsimp [s]; positivity⟩)
            dsimp [F] at h
            simp only [vec2_zero_apply, vec2_one_apply, mul_one, one_mul, hq2_0, zero_mul,
              add_zero] at h
            rw [Real.sqrt_sq (by positivity), mul_div_cancel₀ _ hc_pos.ne'] at h; linarith
          rw [hq2_0, hc0]; norm_num
        · have hq1_pos : 0 < q₁ := lt_of_le_of_ne hq1 (Ne.symm hq1_0)
          have hq2_pos : 0 < q₂ := lt_of_le_of_ne hq2 (Ne.symm hq2_0)
          have h := hcone_le0 (vec2 q₂ q₁)
            (mem_nonnegQuadrant_iff.mpr ⟨by simp [hq2], by simp [hq1]⟩)
          dsimp [F] at h; simp only [vec2_zero_apply, vec2_one_apply] at h
          have hle_sr : c * Real.sqrt (q₂ * q₁) ≤ 2 * q₁ * q₂ := by linarith
          have hsq := mul_self_le_mul_self (by positivity) hle_sr
          rw [← pow_two, ← pow_two, mul_pow, Real.sq_sqrt (mul_nonneg hq2 hq1)] at hsq
          have : (c ^ 2 - 4 * q₁ * q₂) * (q₁ * q₂) ≤ 0 := by linarith
          nlinarith [mul_pos hq1_pos hq2_pos]
    have h4_le : 4 * q₁ * q₂ ≤ c ^ 2 := by
      obtain ⟨α₀, hα₀, hmax⟩ := hA_comp.exists_isMaxOn hA_ne hF_cont.continuousOn
      have hmax_eq : F α₀ = 0 := by
        rw [← hsup]
        exact le_antisymm (le_csSup hF_bdd ⟨α₀, hα₀, rfl⟩)
          (csSup_le (hA_ne.image _) (by rintro _ ⟨α, hα, rfl⟩; exact hmax hα))
      obtain ⟨ha0, ha1⟩ := mem_nonnegQuadrant_iff.mp (hA_sub hα₀)
      by_cases ha0_0 : α₀ 0 = 0
      · have ha1_pos : 0 < α₀ 1 := by
          by_contra! ha1_le
          have ha1_0 : α₀ 1 = 0 := le_antisymm ha1_le ha1
          have hn : ‖α₀‖ = 0 := by rw [norm_eq_sqrt_fin2, ha0_0, ha1_0]; norm_num
          linarith [hr_bd α₀ hα₀]
        have hF0 : -q₂ * α₀ 1 = 0 := by
          dsimp [F] at hmax_eq; rw [ha0_0] at hmax_eq; simpa using hmax_eq
        have hq2_0 : q₂ = 0 := by nlinarith
        rw [hq2_0]; simp [sq_nonneg c]
      · by_cases ha1_0 : α₀ 1 = 0
        · have ha0_pos : 0 < α₀ 0 := lt_of_le_of_ne ha0 (Ne.symm ha0_0)
          have hF0 : -q₁ * α₀ 0 = 0 := by
            dsimp [F] at hmax_eq; rw [ha1_0] at hmax_eq; simpa using hmax_eq
          have hq1_0 : q₁ = 0 := by nlinarith
          rw [hq1_0]; simp [sq_nonneg c]
        · have ha0_pos : 0 < α₀ 0 := lt_of_le_of_ne ha0 (Ne.symm ha0_0)
          have ha1_pos : 0 < α₀ 1 := lt_of_le_of_ne ha1 (Ne.symm ha1_0)
          have heq : q₁ * α₀ 0 + q₂ * α₀ 1 = c * Real.sqrt (α₀ 0 * α₀ 1) := by
            dsimp [F] at hmax_eq; linarith
          have hsq := congrArg (· ^ 2) heq
          rw [mul_pow, Real.sq_sqrt (mul_nonneg ha0 ha1)] at hsq
          have hineq : (4 * q₁ * q₂ - c ^ 2) * (α₀ 0 * α₀ 1) ≤ 0 := by
            nlinarith [sq_nonneg (q₁ * α₀ 0 - q₂ * α₀ 1)]
          nlinarith [mul_pos ha0_pos ha1_pos]
    exact ⟨hq1, hq2, le_antisymm h4_le hc_le⟩
  · rintro ⟨hq1, hq2, h4eq⟩
    have hle0 : ∀ α ∈ A, F α ≤ 0 := fun α hα ↦ by
      obtain ⟨ha0, ha1⟩ := mem_nonnegQuadrant_iff.mp (hA_sub hα)
      have hsq : (c * Real.sqrt (α 0 * α 1)) ^ 2 ≤ (q₁ * α 0 + q₂ * α 1) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg ha0 ha1), ← h4eq]
        nlinarith [sq_nonneg (q₁ * α 0 - q₂ * α 1)]
      have hlin : c * Real.sqrt (α 0 * α 1) ≤ q₁ * α 0 + q₂ * α 1 := by
        nlinarith [mul_nonneg hc (Real.sqrt_nonneg (α 0 * α 1)),
          add_nonneg (mul_nonneg hq1 ha0) (mul_nonneg hq2 ha1)]
      dsimp [F]; linarith
    refine le_antisymm (csSup_le (hA_ne.image _) (by rintro _ ⟨α, hα, rfl⟩; exact hle0 α hα)) ?_
    by_contra! hlt
    set s := sSup (F '' A)
    by_cases hq_zero : q₁ = 0 ∧ q₂ = 0
    · have hc0 : c = 0 := sq_eq_zero_iff.mp (by rw [← h4eq, hq_zero.1, hq_zero.2]; ring)
      obtain ⟨α₀, hα₀⟩ := hA_ne
      have hF0 : F α₀ = 0 := by dsimp [F]; rw [hq_zero.1, hq_zero.2, hc0]; ring
      linarith [hF0 ▸ le_csSup hF_bdd ⟨α₀, hα₀, rfl⟩]
    · set y₀ := vec2 q₂ q₁
      have hy0_ne : y₀ ≠ 0 := fun h ↦ hq_zero
        ⟨by have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h; simpa [y₀] using this,
         by have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h; simpa [y₀] using this⟩
      have hy0_norm : 0 < ‖y₀‖ := norm_pos_iff.mpr hy0_ne
      have hFy0 : F y₀ = 0 := by
        dsimp [F, y₀]; simp only [vec2_zero_apply, vec2_one_apply]
        rw [show q₂ * q₁ = (c / 2) ^ 2 by linarith, Real.sqrt_sq (by linarith)]; linarith
      have hcone_le : ∀ z ∈ nonnegQuadrant, F z ≤ (‖z‖ / R) * s := by
        rw [← hA_cone, closedCone_def]
        refine closure_minimal ?_
          (isClosed_le hF_cont ((continuous_norm.div_const R).mul continuous_const))
        intro z hz; rw [mem_coneSet_iff] at hz; rcases hz with ⟨t, α, ht, hα, rfl⟩
        obtain ⟨ha0, ha1⟩ := mem_nonnegQuadrant_iff.mp (hA_sub hα)
        have hnorm_le : ‖t • α‖ ≤ t * R := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
          exact mul_le_mul_of_nonneg_left (hR_bd α hα) ht
        have ht_ge : ‖t • α‖ / R ≤ t := (div_le_iff₀ hR_pos).mpr hnorm_le
        have hFa : F α ≤ s := le_csSup hF_bdd ⟨α, hα, rfl⟩
        change F (t • α) ≤ _; rw [hF_hom t α ht ha0 ha1]
        calc t * F α ≤ t * s := mul_le_mul_of_nonneg_left hFa ht
          _ ≤ (‖t • α‖ / R) * s := mul_le_mul_of_nonpos_right ht_ge hlt.le
      have hy0_le := hcone_le y₀ (mem_nonnegQuadrant_iff.mpr ⟨by simp [y₀, hq2], by simp [y₀, hq1]⟩)
      rw [hFy0] at hy0_le
      linarith [mul_neg_of_pos_of_neg (div_pos hy0_norm hR_pos) hlt]

/-- Pointwise residual expression for the central-difference $Du$ scheme `(eq:scheme2nd)`. -/
def centralDiffDuResidual (u00 u01 u10 u11 h f : ℝ)
    (α : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (cellHalfInterpMinus u00 u01 u10 α - cellHalfInterpPlus u01 u10 u11 α) / h +
    f * Real.sqrt (α 0 * α 1)

/-- Definitional unfolding of `centralDiffDuResidual`. -/
theorem centralDiffDuResidual_def (u00 u01 u10 u11 h f : ℝ) (α : EuclideanSpace ℝ (Fin 2)) :
    centralDiffDuResidual u00 u01 u10 u11 h f α =
      (cellHalfInterpMinus u00 u01 u10 α - cellHalfInterpPlus u01 u10 u11 α) / h +
        f * Real.sqrt (α 0 * α 1) := by rfl

private lemma centralDiffDuResidual_eq_div (u00 u01 u10 u11 : ℝ) {h : ℝ} (hh : h ≠ 0) (f : ℝ)
    (α : EuclideanSpace ℝ (Fin 2)) :
    centralDiffDuResidual u00 u01 u10 u11 h f α =
      (-(((u11 - u00) - (u01 - u10)) / 2 * α 0 + ((u11 - u00) + (u01 - u10)) / 2 * α 1) +
        (h * f) * Real.sqrt (α 0 * α 1)) / h := by
  rw [centralDiffDuResidual_def, cellHalfInterpMinus_apply, cellHalfInterpPlus_apply]
  field_simp [hh]; ring

/-- $A$-independence of the central-difference $Du$ scheme `(eq:scheme2nd)`: for EVERY compact
admissible direction set $A$, $\sup_{\alpha \in A} S_h^a = 0$ if and only if
$u_1^1 = u_0^0 + \sqrt{(u_0^1 - u_1^0)^2 + (h f)^2}$. -/
theorem centralDiffDuResidual_sSup_eq_zero_iff {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : IsCompactDirectionSet A) (u00 u01 u10 u11 : ℝ) {h f : ℝ} (hh : 0 < h) (hf : 0 ≤ f) :
    sSup (centralDiffDuResidual u00 u01 u10 u11 h f '' A) = 0 ↔
      u11 = u00 + Real.sqrt ((u01 - u10) ^ 2 + (h * f) ^ 2) := by
  set q₁ := ((u11 - u00) - (u01 - u10)) / 2
  set q₂ := ((u11 - u00) + (u01 - u10)) / 2
  let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun α ↦
    -(q₁ * α 0 + q₂ * α 1) + (h * f) * Real.sqrt (α 0 * α 1)
  have hF_cont : Continuous F := continuous_homogeneousOp q₁ q₂ (h * f)
  have hF_bdd : BddAbove (F '' A) := ((isCompactDirectionSet_iff.mp hA).2.image hF_cont).bddAbove
  have himg : centralDiffDuResidual u00 u01 u10 u11 h f '' A = (fun α ↦ F α / h) '' A := by
    congr 1; ext α
    exact centralDiffDuResidual_eq_div u00 u01 u10 u11 hh.ne' f α
  rw [himg, sSup_div_pos_eq_zero_iff hA.nonempty hF_bdd hh,
    homogeneous_op_sSup_eq_zero_iff hA q₁ q₂ (mul_nonneg hh.le hf)]
  constructor
  · rintro ⟨hq1, hq2, h4⟩
    have hsum : 0 ≤ u11 - u00 := by dsimp [q₁, q₂] at hq1 hq2; linarith
    have hsq : (u11 - u00) ^ 2 = (u01 - u10) ^ 2 + (h * f) ^ 2 := by
      have : 4 * q₁ * q₂ = (u11 - u00) ^ 2 - (u01 - u10) ^ 2 := by dsimp [q₁, q₂]; ring
      linarith
    have := congrArg Real.sqrt hsq
    rw [Real.sqrt_sq hsum] at this
    linarith
  · intro hu11
    have hdiff : u11 - u00 = Real.sqrt ((u01 - u10) ^ 2 + (h * f) ^ 2) := by linarith
    have hsq : (u11 - u00) ^ 2 = (u01 - u10) ^ 2 + (h * f) ^ 2 := by
      rw [hdiff, Real.sq_sqrt (by positivity)]
    have hab : |u01 - u10| ≤ u11 - u00 := by
      rw [← Real.sqrt_sq_eq_abs, hdiff]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (h * f)])
    obtain ⟨h1, h2⟩ := abs_le.mp hab
    exact ⟨by dsimp [q₁]; linarith, by dsimp [q₂]; linarith,
      by dsimp [q₁, q₂]; linarith⟩

/-- On $A_1(1)$, the optimal direction `u1AlphaOpt u01 u10 (h * f)` attains the zero supremum of
`centralDiffDuResidual`. -/
theorem centralDiffDuResidual_lp1_opt {u00 u01 u10 u11 h f : ℝ} (hh : 0 < h) (hf : 0 ≤ f)
    (hu11 : u11 = u00 + Real.sqrt ((u01 - u10) ^ 2 + (h * f) ^ 2)) :
    u1AlphaOpt u01 u10 (h * f) ∈ lpDirectionSphere 1 1 ∧
      centralDiffDuResidual u00 u01 u10 u11 h f (u1AlphaOpt u01 u10 (h * f)) = 0 := by
  refine ⟨u1AlphaOpt_mem_lpDirectionSphere u01 u10 (h * f), ?_⟩
  set d := Real.sqrt ((u01 - u10) ^ 2 + (h * f) ^ 2) with hd_def
  rw [centralDiffDuResidual_eq_div u00 u01 u10 u11 hh.ne' f, u1AlphaOpt_zero_apply,
    u1AlphaOpt_one_apply, ← hd_def]
  have hu : u11 - u00 = d := by linarith
  rw [hu]
  by_cases hd0 : d = 0
  · have hhf0 : h * f = 0 := by
      have hsqd := congrArg (· ^ 2) hd0
      rw [Real.sq_sqrt (by positivity), zero_pow two_ne_zero] at hsqd
      nlinarith [sq_nonneg (u01 - u10), sq_nonneg (h * f)]
    have hud0 : u01 = u10 := sub_eq_zero.mp (by
      have hsqd := congrArg (· ^ 2) hd0
      rw [Real.sq_sqrt (by positivity), zero_pow two_ne_zero] at hsqd
      nlinarith [sq_nonneg (u01 - u10), sq_nonneg (h * f)])
    rw [hd0, hhf0, hud0]; simp
  · have hd_pos : 0 < d := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hd0)
    have hd_sq : d ^ 2 = (u01 - u10) ^ 2 + (h * f) ^ 2 := Real.sq_sqrt (by positivity)
    have h1 : (1 / 2 * (1 + (u01 - u10) / d)) * (1 / 2 * (1 - (u01 - u10) / d)) =
        (d ^ 2 - (u01 - u10) ^ 2) / (4 * d ^ 2) := by field_simp [hd_pos.ne']; ring
    have hprod : (1 / 2 * (1 + (u01 - u10) / d)) * (1 / 2 * (1 - (u01 - u10) / d)) =
        (h * f / (2 * d)) ^ 2 := by
      rw [h1, show d ^ 2 - (u01 - u10) ^ 2 = (h * f) ^ 2 by linarith [hd_sq]]; ring
    rw [hprod, Real.sqrt_sq (div_nonneg (mul_nonneg hh.le hf) (by positivity))]
    have hnum : -((d - (u01 - u10)) / 2 * (1 / 2 * (1 + (u01 - u10) / d)) +
        (d + (u01 - u10)) / 2 * (1 / 2 * (1 - (u01 - u10) / d))) +
        h * f * (h * f / (2 * d)) = 0 := by
      field_simp [hd_pos.ne']; linarith [hd_sq]
    rw [hnum, zero_div]

/-- Erratum witness for `α*` in `(eq:scheme2nd)`: at
`(u00, u01, u10, u11, h, f) = (0, 4, 1, 5, 1, 4)`,
the supremum over every compact admissible `A` is `0`, whereas `u1AlphaPaper 4 1 4 ∈ A_1(1)` gives
a strictly negative residual. -/
theorem centralDiffDu_alphaPaper_not_optimal :
    u1AlphaPaper 4 1 4 ∈ lpDirectionSphere 1 1 ∧
    centralDiffDuResidual 0 4 1 5 1 4 (u1AlphaPaper 4 1 4) < 0 ∧
    ∀ A : Set (EuclideanSpace ℝ (Fin 2)), IsCompactDirectionSet A →
      sSup (centralDiffDuResidual 0 4 1 5 1 4 '' A) = 0 := by
  have hmem : u1AlphaPaper 4 1 4 ∈ lpDirectionSphere 1 1 := by
    rw [mem_lpDirectionSphere_iff, mem_nonnegQuadrant_iff, PiLp.norm_eq_of_L1, Fin.sum_univ_two]
    simp only [u1AlphaPaper_def, vec2_zero_apply, vec2_one_apply, Real.norm_eq_abs]; norm_num
  refine ⟨hmem, ?_, fun A hA ↦ ?_⟩
  · rw [centralDiffDuResidual_def, cellHalfInterpMinus_apply, cellHalfInterpPlus_apply,
      u1AlphaPaper_def]
    simp only [vec2_zero_apply, vec2_one_apply]
    have hsr : Real.sqrt ((1 / 2 * (1 + (4 - 1 : ℝ) / ((4 - 1) ^ 2 + 4 ^ 2))) *
        (1 / 2 * (1 - (4 - 1) / ((4 - 1) ^ 2 + 4 ^ 2)))) < 50 / 100 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  · exact (centralDiffDuResidual_sSup_eq_zero_iff hA 0 4 1 5 one_pos (by norm_num)).mpr (by
      rw [show ((4 - 1 : ℝ) ^ 2 + (1 * 4) ^ 2) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num)

/-- Pointwise residual expression for the central-difference $D(u^2)$ scheme `(eq:scheme22nd)`
using linear cell interpolation of $v = u^2$ as in `(eq:g2)`. -/
def centralDiffVResidual (v00 v01 v10 v11 ucenter h f : ℝ)
    (α : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (cellHalfInterpMinus v00 v01 v10 α - cellHalfInterpPlus v01 v10 v11 α) / (2 * ucenter * h) +
    f * Real.sqrt (α 0 * α 1)

/-- Definitional unfolding of `centralDiffVResidual`. -/
theorem centralDiffVResidual_def (v00 v01 v10 v11 ucenter h f : ℝ)
    (α : EuclideanSpace ℝ (Fin 2)) :
    centralDiffVResidual v00 v01 v10 v11 ucenter h f α =
      (cellHalfInterpMinus v00 v01 v10 α - cellHalfInterpPlus v01 v10 v11 α) /
        (2 * ucenter * h) + f * Real.sqrt (α 0 * α 1) := by rfl

private lemma centralDiffVResidual_eq_div (v00 v01 v10 v11 ucenter h f : ℝ) (huc : ucenter ≠ 0)
    (hh : h ≠ 0) (α : EuclideanSpace ℝ (Fin 2)) :
    centralDiffVResidual v00 v01 v10 v11 ucenter h f α =
      (-(((v11 - v00) - (v01 - v10)) / 2 * α 0 + ((v11 - v00) + (v01 - v10)) / 2 * α 1) +
        (2 * ucenter * h * f) * Real.sqrt (α 0 * α 1)) / (2 * ucenter * h) := by
  rw [centralDiffVResidual_def, cellHalfInterpMinus_apply, cellHalfInterpPlus_apply]
  field_simp [huc, hh]; ring

/-- $A$-independence of the central-difference $D(u^2)$ scheme `(eq:scheme22nd)`: for EVERY compact
admissible direction set $A$, $\sup_{\alpha \in A} S_h^a = 0$ if and only if
$v_1^1 = v_0^0 + \sqrt{(v_0^1 - v_1^0)^2 + (2 u_{\mathrm{center}} h f)^2}$. -/
theorem centralDiffVResidual_sSup_eq_zero_iff {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : IsCompactDirectionSet A) (v00 v01 v10 v11 : ℝ) {ucenter h f : ℝ}
    (huc : 0 < ucenter) (hh : 0 < h) (hf : 0 ≤ f) :
    sSup (centralDiffVResidual v00 v01 v10 v11 ucenter h f '' A) = 0 ↔
      v11 = v00 + Real.sqrt ((v01 - v10) ^ 2 + (2 * ucenter * h * f) ^ 2) := by
  set q₁ := ((v11 - v00) - (v01 - v10)) / 2
  set q₂ := ((v11 - v00) + (v01 - v10)) / 2
  let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun α ↦
    -(q₁ * α 0 + q₂ * α 1) + (2 * ucenter * h * f) * Real.sqrt (α 0 * α 1)
  have hF_cont : Continuous F := continuous_homogeneousOp q₁ q₂ (2 * ucenter * h * f)
  have hF_bdd : BddAbove (F '' A) := ((isCompactDirectionSet_iff.mp hA).2.image hF_cont).bddAbove
  have himg : centralDiffVResidual v00 v01 v10 v11 ucenter h f '' A =
      (fun α ↦ F α / (2 * ucenter * h)) '' A := by
    congr 1; ext α
    exact centralDiffVResidual_eq_div v00 v01 v10 v11 ucenter h f huc.ne' hh.ne' α
  rw [himg, sSup_div_pos_eq_zero_iff hA.nonempty hF_bdd (by positivity),
    homogeneous_op_sSup_eq_zero_iff hA q₁ q₂ (by positivity)]
  constructor
  · rintro ⟨hq1, hq2, h4⟩
    have hsum : 0 ≤ v11 - v00 := by dsimp [q₁, q₂] at hq1 hq2; linarith
    have hsq : (v11 - v00) ^ 2 = (v01 - v10) ^ 2 + (2 * ucenter * h * f) ^ 2 := by
      have : 4 * q₁ * q₂ = (v11 - v00) ^ 2 - (v01 - v10) ^ 2 := by dsimp [q₁, q₂]; ring
      linarith
    have := congrArg Real.sqrt hsq
    rw [Real.sqrt_sq hsum] at this
    linarith
  · intro hv11
    have hdiff : v11 - v00 = Real.sqrt ((v01 - v10) ^ 2 + (2 * ucenter * h * f) ^ 2) := by
      linarith
    have hsq : (v11 - v00) ^ 2 = (v01 - v10) ^ 2 + (2 * ucenter * h * f) ^ 2 := by
      rw [hdiff, Real.sq_sqrt (by positivity)]
    have hab : |v01 - v10| ≤ v11 - v00 := by
      rw [← Real.sqrt_sq_eq_abs, hdiff]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (2 * ucenter * h * f)])
    obtain ⟨h1, h2⟩ := abs_le.mp hab
    exact ⟨by dsimp [q₁]; linarith, by dsimp [q₂]; linarith, by dsimp [q₁, q₂]; linarith⟩

/-- Equivalence showing that the published formula for `(eq:scheme22nd)` is the positive root of
the quadratic arising from the four-corner bilinear average
$4 u_{\mathrm{center}}^2 = v_0^0 + v_0^1 + v_1^0 + v_1^1$. -/
theorem centralDiff2ndQuad_identity {v00 v01 v10 v11 ucenter hf : ℝ}
    (hv00 : 0 ≤ v00) (hv01 : 0 ≤ v01) (hv10 : 0 ≤ v10) (huc : 0 < ucenter)
    (havg : 4 * ucenter ^ 2 = v00 + v01 + v10 + v11) :
    v11 = v00 + Real.sqrt ((v01 - v10) ^ 2 + (2 * ucenter * hf) ^ 2) ↔
      v11 = v00 + 1 / 2 * hf ^ 2 +
        Real.sqrt ((v01 - v10) ^ 2 + (2 * v00 + v01 + v10) * hf ^ 2 + 1 / 4 * hf ^ 4) := by
  set D := (v01 - v10) ^ 2 + (2 * v00 + v01 + v10) * hf ^ 2 + 1 / 4 * hf ^ 4
  have hD : 0 ≤ D := by
    have h1 : 0 ≤ (2 * v00 + v01 + v10) * hf ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    positivity
  have h4uc : (2 * ucenter * hf) ^ 2 = (v00 + v01 + v10 + v11) * hf ^ 2 := by
    calc (2 * ucenter * hf) ^ 2 = (4 * ucenter ^ 2) * hf ^ 2 := by ring
      _ = (v00 + v01 + v10 + v11) * hf ^ 2 := by rw [havg]
  constructor
  · intro hv11
    have hdiff : v11 - v00 = Real.sqrt ((v01 - v10) ^ 2 + (2 * ucenter * hf) ^ 2) := by linarith
    have hv_nn : 0 ≤ v11 - v00 := hdiff ▸ Real.sqrt_nonneg _
    have hquad : (v11 - v00) ^ 2 - (v01 - v10) ^ 2 = (v00 + v01 + v10 + v11) * hf ^ 2 := by
      rw [hdiff, Real.sq_sqrt (by positivity), h4uc]; ring
    have hfac : (v11 - (v00 + 1 / 2 * hf ^ 2)) ^ 2 = D := by
      dsimp [D]; linarith
    have hge_half : 1 / 2 * hf ^ 2 ≤ Real.sqrt D := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 / 2 * hf ^ 2)]
      refine Real.sqrt_le_sqrt ?_
      have h1 : 0 ≤ (2 * v00 + v01 + v10) * hf ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
      dsimp [D]; linarith [sq_nonneg (v01 - v10)]
    have hpm : v11 - (v00 + 1 / 2 * hf ^ 2) = Real.sqrt D ∨
        v11 - (v00 + 1 / 2 * hf ^ 2) = -Real.sqrt D := by
      have h2 : (v11 - (v00 + 1 / 2 * hf ^ 2) - Real.sqrt D) *
          (v11 - (v00 + 1 / 2 * hf ^ 2) + Real.sqrt D) = 0 := by
        calc _ = (v11 - (v00 + 1 / 2 * hf ^ 2)) ^ 2 - (Real.sqrt D) ^ 2 := by ring
          _ = D - D := by rw [hfac, Real.sq_sqrt hD]
          _ = 0 := sub_self D
      rcases mul_eq_zero.mp h2 with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    rcases hpm with h | h
    · linarith
    · have hS_eq : Real.sqrt D = 1 / 2 * hf ^ 2 := by linarith
      have hv_eq : v11 = v00 := by linarith
      have hD_sq : D = 1 / 4 * hf ^ 4 := by
        have h2 := congrArg (· ^ 2) hS_eq
        rw [Real.sq_sqrt hD] at h2; linarith
      by_cases hhf0 : hf = 0
      · have hsr0 : Real.sqrt D = 0 := by rw [hS_eq, hhf0]; norm_num
        linarith
      · have hhf2 : 0 < hf ^ 2 := sq_pos_of_ne_zero hhf0
        have hzero_sum : (2 * v00 + v01 + v10) * hf ^ 2 = 0 := by
          dsimp [D] at hD_sq; nlinarith [sq_nonneg (v01 - v10)]
        have h20 : 2 * v00 + v01 + v10 = 0 := (mul_eq_zero.mp hzero_sum).resolve_right hhf2.ne'
        have hv00_0 : v00 = 0 := by linarith
        have hv01_0 : v01 = 0 := by linarith
        have hv10_0 : v10 = 0 := by linarith
        have hv11_0 : v11 = 0 := by linarith
        exfalso; nlinarith [sq_pos_of_pos huc]
  · intro hv11
    have hnn : 0 ≤ v11 - v00 := by linarith [sq_nonneg hf, Real.sqrt_nonneg D]
    have hfac : (v11 - (v00 + 1 / 2 * hf ^ 2)) ^ 2 = D := by
      rw [show v11 - (v00 + 1 / 2 * hf ^ 2) = Real.sqrt D by linarith, Real.sq_sqrt hD]
    have hquad : (v11 - v00) ^ 2 = (v01 - v10) ^ 2 + (2 * ucenter * hf) ^ 2 := by
      rw [h4uc]; dsimp [D] at hfac; linarith
    have := congrArg Real.sqrt hquad
    rw [Real.sqrt_sq hnn] at this; linarith

/-- On $A_1(1)$, the direction `u1AlphaOpt v01 v10 (2 * ucenter * h * f)` attains the zero
supremum of `centralDiffVResidual`. -/
theorem centralDiffVResidual_lp1_opt {v00 v01 v10 v11 ucenter h f : ℝ}
    (huc : 0 < ucenter) (hh : 0 < h) (hf : 0 ≤ f)
    (hv11 : v11 = v00 + Real.sqrt ((v01 - v10) ^ 2 + (2 * ucenter * h * f) ^ 2)) :
    u1AlphaOpt v01 v10 (2 * ucenter * h * f) ∈ lpDirectionSphere 1 1 ∧
      centralDiffVResidual v00 v01 v10 v11 ucenter h f
        (u1AlphaOpt v01 v10 (2 * ucenter * h * f)) = 0 := by
  refine ⟨u1AlphaOpt_mem_lpDirectionSphere v01 v10 (2 * ucenter * h * f), ?_⟩
  set c := 2 * ucenter * h * f
  set d := Real.sqrt ((v01 - v10) ^ 2 + c ^ 2) with hd_def
  rw [centralDiffVResidual_eq_div v00 v01 v10 v11 ucenter h f huc.ne' hh.ne',
    u1AlphaOpt_zero_apply, u1AlphaOpt_one_apply, ← hd_def]
  have hv : v11 - v00 = d := by linarith
  rw [hv]
  by_cases hd0 : d = 0
  · have hc0 : c = 0 := by
      have hsqd := congrArg (· ^ 2) hd0
      rw [Real.sq_sqrt (by positivity), zero_pow two_ne_zero] at hsqd
      nlinarith [sq_nonneg (v01 - v10), sq_nonneg c]
    have hv01_eq : v01 = v10 := sub_eq_zero.mp (by
      have hsqd := congrArg (· ^ 2) hd0
      rw [Real.sq_sqrt (by positivity), zero_pow two_ne_zero] at hsqd
      nlinarith [sq_nonneg (v01 - v10), sq_nonneg c])
    have hc_val : 2 * ucenter * h * f = 0 := hc0
    rw [hd0, hc_val, hv01_eq]; simp
  · have hd_pos : 0 < d := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hd0)
    have hd_sq : d ^ 2 = (v01 - v10) ^ 2 + c ^ 2 := Real.sq_sqrt (by positivity)
    have h1 : (1 / 2 * (1 + (v01 - v10) / d)) * (1 / 2 * (1 - (v01 - v10) / d)) =
        (d ^ 2 - (v01 - v10) ^ 2) / (4 * d ^ 2) := by field_simp [hd_pos.ne']; ring
    have hprod : (1 / 2 * (1 + (v01 - v10) / d)) * (1 / 2 * (1 - (v01 - v10) / d)) =
        (c / (2 * d)) ^ 2 := by
      rw [h1, show d ^ 2 - (v01 - v10) ^ 2 = c ^ 2 by linarith [hd_sq]]; ring
    rw [hprod, Real.sqrt_sq (div_nonneg (by dsimp [c]; positivity) (by positivity))]
    have hnum : -((d - (v01 - v10)) / 2 * (1 / 2 * (1 + (v01 - v10) / d)) +
        (d + (v01 - v10)) / 2 * (1 / 2 * (1 - (v01 - v10) / d))) +
        2 * ucenter * h * f * (c / (2 * d)) = 0 := by
      change -((d - (v01 - v10)) / 2 * (1 / 2 * (1 + (v01 - v10) / d)) +
          (d + (v01 - v10)) / 2 * (1 / 2 * (1 - (v01 - v10) / d))) +
          c * (c / (2 * d)) = 0
      field_simp [hd_pos.ne']; linarith [hd_sq]
    rw [hnum, zero_div]

/-- Erratum witness for the centre-value approximation in `(eq:scheme22nd)`: at
$(u_0^0, u_0^1, u_1^0, h, f) = (0, 3, 2, 1, 2)$, the published update formula evaluates to
$v_1^1 = 11$ (matching $4 u_{\mathrm{center}}^2 = v_0^0 + v_0^1 + v_1^0 + v_1^1 = 24$), whereas
the paper's stated approximation $2 u(\bm x) = u_0^1 + u_1^0 = 5$ gives $4 u_{\mathrm{center}}^2
= 25 \ne 24$ and yields the distinct value $\sqrt{125} \ne 11$. -/
theorem centralDiff2nd_centerApprox_erratum :
    let v00 : ℝ := 0 ^ 2
    let v01 : ℝ := 3 ^ 2
    let v10 : ℝ := 2 ^ 2
    let hf : ℝ := 1 * 2
    let v11Published := v00 + 1 / 2 * hf ^ 2 +
      Real.sqrt ((v01 - v10) ^ 2 + (2 * v00 + v01 + v10) * hf ^ 2 + 1 / 4 * hf ^ 4)
    let ucenterPaper : ℝ := (3 + 2) / 2
    v11Published = 11 ∧
    v00 + v01 + v10 + v11Published = 24 ∧
    4 * ucenterPaper ^ 2 = 25 ∧
    v00 + Real.sqrt ((v01 - v10) ^ 2 + (2 * ucenterPaper * hf) ^ 2) ≠ v11Published := by
  intro v00 v01 v10 hf v11Published ucenterPaper
  have hpub : v11Published = 11 := by
    dsimp [v11Published, v00, v01, v10, hf]
    rw [show ((3 ^ 2 - 2 ^ 2 : ℝ) ^ 2 + (2 * 0 ^ 2 + 3 ^ 2 + 2 ^ 2) * (1 * 2) ^ 2 +
      1 / 4 * (1 * 2) ^ 4) = 9 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  refine ⟨hpub, by rw [hpub]; dsimp [v00, v01, v10]; norm_num,
    by dsimp [ucenterPaper]; norm_num, ?_⟩
  rw [hpub]
  intro heq
  have hsr : Real.sqrt ((v01 - v10) ^ 2 + (2 * ucenterPaper * hf) ^ 2) = 11 := by
    dsimp [v00] at heq; linarith
  have hsq := congrArg (· ^ 2) hsr
  rw [Real.sq_sqrt (by positivity)] at hsq
  dsimp [v01, v10, ucenterPaper, hf] at hsq
  norm_num at hsq

/-- Erratum witness for `α*` in `(eq:scheme22nd)`: at $(u_0^0, u_0^1, u_1^0, v_1^1, h, f) =
(0, 3, 2, 11, 1, 2)$ with $u_{\mathrm{center}} = \sqrt{6}$, `v1AlphaPaper 9 4 2 11 2` is in
$A_1(1)$ and yields a strictly negative residual while $\sup_{\alpha \in A} S_h^a = 0$ for every
compact admissible $A$. -/
theorem centralDiff2nd_alphaPaper_not_optimal :
    v1AlphaPaper 9 4 2 11 2 ∈ lpDirectionSphere 1 1 ∧
    centralDiffVResidual 0 9 4 11 (Real.sqrt 6) 1 2 (v1AlphaPaper 9 4 2 11 2) < 0 ∧
    ∀ A : Set (EuclideanSpace ℝ (Fin 2)), IsCompactDirectionSet A →
      sSup (centralDiffVResidual 0 9 4 11 (Real.sqrt 6) 1 2 '' A) = 0 := by
  have hmem : v1AlphaPaper 9 4 2 11 2 ∈ lpDirectionSphere 1 1 := by
    rw [mem_lpDirectionSphere_iff, mem_nonnegQuadrant_iff, PiLp.norm_eq_of_L1, Fin.sum_univ_two]
    simp only [v1AlphaPaper_def, vec2_zero_apply, vec2_one_apply, Real.norm_eq_abs]; norm_num
  refine ⟨hmem, ?_, fun A hA ↦ ?_⟩
  · have hα_eq : v1AlphaPaper 9 4 2 11 2 = vec2 (104 / 201) (97 / 201) := by
      ext i; fin_cases i <;> simp [v1AlphaPaper_def] <;> norm_num
    rw [centralDiffVResidual_def, hα_eq, cellHalfInterpMinus_apply, cellHalfInterpPlus_apply]
    simp only [vec2_zero_apply, vec2_one_apply]
    have hval : (104 / 201 + 97 / 201 : ℝ) / 2 * 0 + (1 - 104 / 201) / 2 * 4 +
        (1 - 97 / 201) / 2 * 9 -
        ((104 / 201 + 97 / 201) / 2 * 11 + (1 - 97 / 201) / 2 * 4 +
          (1 - 104 / 201) / 2 * 9) = -2176 / 402 := by norm_num
    rw [hval]
    have hnum_lt : -2176 / 402 + 2 * (2 * Real.sqrt 6 * 1) *
        Real.sqrt (104 / 201 * (97 / 201)) < 0 := by
      have hsr6 : Real.sqrt 6 < 25 / 10 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
      have hsrp : Real.sqrt (104 / 201 * (97 / 201)) < 1 / 2 :=
        (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
      nlinarith [Real.sqrt_nonneg 6, Real.sqrt_nonneg (104 / 201 * (97 / 201))]
    have hden_pos : 0 < 2 * Real.sqrt 6 * 1 := by positivity
    have hdiv : (-2176 / 402 + 2 * (2 * Real.sqrt 6 * 1) *
        Real.sqrt (104 / 201 * (97 / 201))) / (2 * Real.sqrt 6 * 1) < 0 :=
      div_neg_of_neg_of_pos hnum_lt hden_pos
    convert hdiv using 1; field_simp [hden_pos.ne']
  · refine (centralDiffVResidual_sSup_eq_zero_iff hA 0 9 4 11
      (Real.sqrt_pos.mpr (by norm_num)) one_pos (by norm_num)).mpr ?_
    rw [show (9 - 4 : ℝ) ^ 2 + (2 * Real.sqrt 6 * 1 * 2) ^ 2 = 11 ^ 2 by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num

end Papers.arxiv_2103_16537
