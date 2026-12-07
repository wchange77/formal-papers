module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu Haotian, Xinquan Shao, Liu Shuai,
   "Simple Verification and Implementation of Observer Error Dynamics Linearization: A Pascal's
   Triangle--Hessian Matrix Criterion", arXiv:2608.18804 (v1), https://arxiv.org/abs/2608.18804.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18804.MultiOutputPoincare

/-!
# Local Multi-Output FMS Decomposition via Shifted Section

Establishes the ball-local multi-output FMS decomposition
(`exists_local_multi_fms_decomposition_of_pascalHessian`) on arbitrary open balls
`Metric.ball x₀ ρ ⊆ ℝ^{ω v}` (not necessarily intersecting `{x | x_i = 0 for i % v ≠ 0}`).
This serves as the multi-output counterpart to `exists_local_fms_decomposition_of_pascalHessian`
for Theorem 3 (`thm:PHm`), Theorem 4 analogue, and Appendix C (`app3`) of `arXiv:2608.18804v1`.

## Main declarations

- `Papers.arxiv_2608_18804.exists_local_multi_fms_decomposition_of_pascalHessian`: local smooth
  FMS decomposition `p_k(x) = ∑ r, D^r B_{k, r}(y)` on `Metric.ball x₀ ρ` under
  `SatisfiesMultiPascalHessian ω v hv p (Metric.ball x₀ ρ)`.

## Source correspondence

- `FMCF_arXiv.tex` §4 (`thm:PHm`, `lem:D-multi`) and Appendix C (`app3`).
-/

public section

namespace Papers.arxiv_2608_18804

open scoped Matrix Topology

private lemma contDiff_coord_fin_loc {n : ℕ} (i : Fin n) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : Fin n → ℝ ↦ x i) :=
  contDiff_pi.mp contDiff_id i

private lemma contDiffOn_partialCoord_loc {n : ℕ} {g : (Fin n → ℝ) → ℝ} {U : Set (Fin n → ℝ)}
    (hU : IsOpen U) (hg : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g U) (i : Fin n) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (partialCoord i g) U := by
  have hfun : partialCoord i g = fun x ↦ fderiv ℝ g x (Pi.single i 1) :=
    funext fun x ↦ partialCoord_def i g x
  rw [hfun]
  exact (hg.fderiv_of_isOpen hU le_rfl).clm_apply contDiffOn_const

private lemma contDiffOn_iterMultiTotalDeriv_loc (ω v m : ℕ) (hv : 0 < v)
    {U_y : Set (Fin ω → ℝ)} (hUy : IsOpen U_y) {F : (Fin ω → ℝ) → ℝ}
    (hF : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F U_y) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (iterMultiTotalDeriv ω v m (fun w ↦ F (multiOutputProj ω v hv w)))
      (multiOutputProj ω v hv ⁻¹' U_y) := by
  intro x hx
  obtain ⟨ρ, hρ, hball⟩ := Metric.nhds_basis_ball.mem_iff.mp (hUy.mem_nhds hx)
  obtain ⟨F_ext, hF_ext, hF_eq⟩ :=
    exists_smooth_extension_from_ball (multiOutputProj ω v hv x) hρ (hF.mono hball)
  have hpre : multiOutputProj ω v hv ⁻¹' Metric.ball (multiOutputProj ω v hv x) (ρ / 4) ∈ 𝓝 x :=
    (contDiff_multiOutputProj ω v hv).continuous.continuousAt.preimage_mem_nhds
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity)))
  have hev : (fun w ↦ F (multiOutputProj ω v hv w)) =ᶠ[𝓝 x]
      fun w ↦ F_ext (multiOutputProj ω v hv w) := by
    filter_upwards [hpre] with w hw
    exact (hF_eq (multiOutputProj ω v hv w) hw).symm
  have hiter_ev :
      iterMultiTotalDeriv ω v m (fun w ↦ F (multiOutputProj ω v hv w)) =ᶠ[𝓝 x]
      iterMultiTotalDeriv ω v m (fun w ↦ F_ext (multiOutputProj ω v hv w)) :=
    iterMultiTotalDeriv_congr_eventuallyEq m hev
  have hsmooth := (contDiff_iterMultiTotalDeriv ω v m
    (hF_ext.comp (contDiff_multiOutputProj ω v hv))).contDiffAt (x := x)
  exact (hsmooth.congr_of_eventuallyEq hiter_ev).contDiffWithinAt

/-! ### Shifted Multi-Output Section and Local FMS Decomposition -/

private def shiftedMultiSectionEmbed (ω v : ℕ) (hv : 0 < v)
    (x₀ : Fin (ω * v) → ℝ) (y : Fin ω → ℝ) : Fin (ω * v) → ℝ :=
  fun i ↦ if i.val % v = 0 then y ⟨i.val / v, (Nat.div_lt_iff_lt_mul hv).mpr i.isLt⟩ else x₀ i

private lemma shiftedMultiSectionEmbed_blockStart {ω v : ℕ} (hv : 0 < v)
    (x₀ : Fin (ω * v) → ℝ) (y : Fin ω → ℝ) (a : Fin ω) :
    shiftedMultiSectionEmbed ω v hv x₀ y ⟨v * a.val, block_start_lt hv a.isLt⟩ = y a := by
  unfold shiftedMultiSectionEmbed
  simp [Nat.mul_mod_right, Nat.mul_div_cancel_left a.val hv]

private lemma multiOutputProj_shiftedMultiSectionEmbed {ω v : ℕ} (hv : 0 < v)
    (x₀ : Fin (ω * v) → ℝ) (y : Fin ω → ℝ) :
    multiOutputProj ω v hv (shiftedMultiSectionEmbed ω v hv x₀ y) = y := by
  ext a
  rw [multiOutputProj_apply, shiftedMultiSectionEmbed_blockStart]

private lemma multiOutputProj_mem_ball_loc {ω v : ℕ} (hv : 0 < v)
    {x₀ x : Fin (ω * v) → ℝ} {ρ : ℝ} (hρ : 0 < ρ) (hx : x ∈ Metric.ball x₀ ρ) :
    multiOutputProj ω v hv x ∈ Metric.ball (multiOutputProj ω v hv x₀) ρ := by
  rw [Metric.mem_ball, dist_pi_lt_iff hρ] at hx ⊢
  intro a
  rw [multiOutputProj_apply, multiOutputProj_apply]
  exact hx ⟨v * a.val, block_start_lt hv a.isLt⟩

private lemma contDiff_shiftedMultiSectionEmbed (ω v : ℕ) (hv : 0 < v) (x₀ : Fin (ω * v) → ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (shiftedMultiSectionEmbed ω v hv x₀) := by
  rw [contDiff_pi]
  intro i
  by_cases hmod : i.val % v = 0
  · have hfun : (fun y ↦ shiftedMultiSectionEmbed ω v hv x₀ y i) =
        fun y ↦ y ⟨i.val / v, (Nat.div_lt_iff_lt_mul hv).mpr i.isLt⟩ := by
      ext y; unfold shiftedMultiSectionEmbed; simp [hmod]
    rw [hfun]; exact contDiff_coord_fin_loc _
  · have hfun : (fun y ↦ shiftedMultiSectionEmbed ω v hv x₀ y i) = fun _ ↦ x₀ i := by
      ext y; unfold shiftedMultiSectionEmbed; simp [hmod]
    rw [hfun]; exact contDiff_const

private lemma shiftedMultiSectionEmbed_mem_ball {ω v : ℕ} (hv : 0 < v)
    {x₀ : Fin (ω * v) → ℝ} {ρ : ℝ} (hρ : 0 < ρ) {y : Fin ω → ℝ}
    (hy : y ∈ Metric.ball (multiOutputProj ω v hv x₀) ρ) :
    shiftedMultiSectionEmbed ω v hv x₀ y ∈ Metric.ball x₀ ρ := by
  rw [Metric.mem_ball, dist_pi_lt_iff hρ] at hy ⊢
  intro i
  unfold shiftedMultiSectionEmbed
  split_ifs with hmod
  · simpa [multiOutputProj_apply, Real.dist_eq, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)]
      using hy ⟨i.val / v, (Nat.div_lt_iff_lt_mul hv).mpr i.isLt⟩
  · simpa using hρ

private lemma partialCoord_comp_shiftedMultiSectionEmbed {ω v : ℕ} (hv : 0 < v)
    {x₀ : Fin (ω * v) → ℝ} {g : (Fin (ω * v) → ℝ) → ℝ} {y : Fin ω → ℝ}
    (hg : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g (shiftedMultiSectionEmbed ω v hv x₀ y))
    (i : Fin ω) :
    partialCoord i (fun w ↦ g (shiftedMultiSectionEmbed ω v hv x₀ w)) y =
      partialCoord ⟨v * i.val, block_start_lt hv i.isLt⟩ g
        (shiftedMultiSectionEmbed ω v hv x₀ y) := by
  rw [partialCoord_def, partialCoord_def]
  have hd : HasDerivAt
      (fun t : ℝ ↦ g (shiftedMultiSectionEmbed ω v hv x₀ (y + t • Pi.single i 1)))
      (fderiv ℝ (fun w ↦ g (shiftedMultiSectionEmbed ω v hv x₀ w)) y (Pi.single i 1)) 0 := by
    have hcomp0 : HasFDerivAt (fun w ↦ g (shiftedMultiSectionEmbed ω v hv x₀ w))
        (fderiv ℝ (fun w ↦ g (shiftedMultiSectionEmbed ω v hv x₀ w)) y)
        (y + (0 : ℝ) • Pi.single i 1) := by
      rw [zero_smul, add_zero]
      exact ((hg.comp y (contDiff_shiftedMultiSectionEmbed ω v hv x₀).contDiffAt).differentiableAt
        (by simp)).hasFDerivAt
    have hline : HasDerivAt (fun t : ℝ ↦ y + t • Pi.single i 1) (Pi.single i 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i 1)).const_add y
    exact hcomp0.comp_hasDerivAt 0 hline
  have hembed : ∀ t : ℝ, shiftedMultiSectionEmbed ω v hv x₀ (y + t • Pi.single i 1) =
      shiftedMultiSectionEmbed ω v hv x₀ y +
        t • Pi.single ⟨v * i.val, block_start_lt hv i.isLt⟩ 1 := by
    intro t; ext q
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    unfold shiftedMultiSectionEmbed
    rw [Pi.single_apply]
    split_ifs with hmod hq1 hq2
    · have hdiv : (⟨q.val / v, (Nat.div_lt_iff_lt_mul hv).mpr q.isLt⟩ : Fin ω) = i := by
        ext; have hval : q.val = v * i.val := congrArg Fin.val hq1
        dsimp; rw [hval, Nat.mul_div_cancel_left i.val hv]
      rw [hdiv]; simp [Pi.add_apply, Pi.smul_apply]
    · have hne : (⟨q.val / v, (Nat.div_lt_iff_lt_mul hv).mpr q.isLt⟩ : Fin ω) ≠ i := by
        intro hdiv; apply hq1; ext
        exact (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)).symm.trans
          (congrArg (v * ·) (congrArg Fin.val hdiv))
      simp [Pi.add_apply, Pi.smul_apply, hne]
    · exfalso; apply hmod
      rw [congrArg Fin.val hq2]; exact Nat.mul_mod_right v i.val
    · ring
  have hd2 : HasDerivAt
      (fun t : ℝ ↦ g (shiftedMultiSectionEmbed ω v hv x₀ (y + t • Pi.single i 1)))
      (fderiv ℝ g (shiftedMultiSectionEmbed ω v hv x₀ y)
        (Pi.single ⟨v * i.val, block_start_lt hv i.isLt⟩ 1)) 0 := by
    have hfn : (fun t : ℝ ↦ g (shiftedMultiSectionEmbed ω v hv x₀ (y + t • Pi.single i 1))) =
        fun t ↦ g (shiftedMultiSectionEmbed ω v hv x₀ y +
          t • Pi.single ⟨v * i.val, block_start_lt hv i.isLt⟩ 1) :=
      funext fun t ↦ by rw [hembed t]
    rw [hfn]
    have hcomp0 : HasFDerivAt g (fderiv ℝ g (shiftedMultiSectionEmbed ω v hv x₀ y))
        (shiftedMultiSectionEmbed ω v hv x₀ y +
          (0 : ℝ) • Pi.single ⟨v * i.val, block_start_lt hv i.isLt⟩ 1) := by
      rw [zero_smul, add_zero]; exact (hg.differentiableAt (by simp)).hasFDerivAt
    have hline : HasDerivAt
        (fun t : ℝ ↦ shiftedMultiSectionEmbed ω v hv x₀ y +
          t • Pi.single ⟨v * i.val, block_start_lt hv i.isLt⟩ 1)
        (Pi.single ⟨v * i.val, block_start_lt hv i.isLt⟩ 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
        (Pi.single ⟨v * i.val, block_start_lt hv i.isLt⟩ 1)).const_add
        (shiftedMultiSectionEmbed ω v hv x₀ y)
    exact hcomp0.comp_hasDerivAt 0 hline
  exact hd.unique hd2

private lemma secondPartialCoord_sub_local {n : ℕ} {g₁ g₂ : (Fin n → ℝ) → ℝ} {U : Set (Fin n → ℝ)}
    (hU : IsOpen U) (hg₁ : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g₁ U)
    (hg₂ : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g₂ U) {x : Fin n → ℝ} (hx : x ∈ U)
    (i j : Fin n) :
    secondPartialCoord i j (fun y ↦ g₁ y - g₂ y) x =
      secondPartialCoord i j g₁ x - secondPartialCoord i j g₂ x := by
  have hev : partialCoord j (fun y ↦ g₁ y - g₂ y) =ᶠ[𝓝 x]
      fun y ↦ partialCoord j g₁ y - partialCoord j g₂ y := by
    filter_upwards [hU.mem_nhds hx] with y hy
    rw [partialCoord_def, partialCoord_def, partialCoord_def]
    change fderiv ℝ (g₁ - g₂) y (Pi.single j 1) = _
    rw [fderiv_sub ((hg₁.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp))
      ((hg₂.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)), sub_apply]
  have hd1 :=
    ((contDiffOn_partialCoord_loc hU hg₁ j).contDiffAt (hU.mem_nhds hx)).differentiableAt
      (by simp)
  have hd2 :=
    ((contDiffOn_partialCoord_loc hU hg₂ j).contDiffAt (hU.mem_nhds hx)).differentiableAt
      (by simp)
  rw [secondPartialCoord_def, partialCoord_def, hev.fderiv_eq, secondPartialCoord_def,
    secondPartialCoord_def, partialCoord_def, partialCoord_def]
  change fderiv ℝ (partialCoord j g₁ - partialCoord j g₂) x (Pi.single i 1) = _
  rw [fderiv_sub hd1 hd2, sub_apply]

private lemma satisfiesMultiPascalHessian_fms_local (ω v : ℕ) (hv : 0 < v)
    {U_y : Set (Fin ω → ℝ)} {Ω : Set (Fin (ω * v) → ℝ)} (hΩ : IsOpen Ω)
    (himg : multiOutputProj ω v hv '' Ω ⊆ U_y)
    {B : Fin ω → Fin v → (Fin ω → ℝ) → ℝ}
    (hB : ∀ k r, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (B k r) U_y) :
    SatisfiesMultiPascalHessian ω v hv
      (fun k x ↦ ∑ r : Fin v,
        iterMultiTotalDeriv ω v r.val (fun w ↦ B k r (multiOutputProj ω v hv w)) x) Ω := by
  refine satisfiesMultiPascalHessian_of_fms ω v hv ?_ hΩ
  rw [isFullyMeasuredMultiOutput_def]
  exact ⟨B, fun k r ↦ (hB k r).mono himg, fun _ _ _ ↦ rfl⟩

private lemma secondPartialCoord_comm_local {n : ℕ} {g : (Fin n → ℝ) → ℝ} {U : Set (Fin n → ℝ)}
    (hU : IsOpen U) (hg : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g U) {x : Fin n → ℝ} (hx : x ∈ U)
    (i j : Fin n) :
    secondPartialCoord i j g x = secondPartialCoord j i g x := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.nhds_basis_ball.mem_iff.mp (hU.mem_nhds hx)
  obtain ⟨g_ext, hg_ext, hg_eq⟩ := exists_smooth_extension_from_ball x hρ (hg.mono hball)
  have h2eq : ∀ a b : Fin n, secondPartialCoord a b g x = secondPartialCoord a b g_ext x := by
    intro a b
    have hev_b : partialCoord b g =ᶠ[𝓝 x] partialCoord b g_ext := by
      filter_upwards [Metric.isOpen_ball.mem_nhds
        (Metric.mem_ball_self (by positivity : 0 < ρ / 4))] with w hw
      have hw_eq : g =ᶠ[𝓝 w] g_ext := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hw] with u hu; exact (hg_eq u hu).symm
      rw [partialCoord_def, partialCoord_def, hw_eq.fderiv_eq]
    rw [secondPartialCoord_def, secondPartialCoord_def, partialCoord_def, partialCoord_def,
      hev_b.fderiv_eq]
  rw [h2eq, partialCoord_comm hg_ext, ← h2eq]

private lemma exists_shiftedMultiStep (ω v : ℕ) (hv : 0 < v) (hω : 0 < ω)
    {x₀ : Fin (ω * v) → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    {pk : (Fin (ω * v) → ℝ) → ℝ} (hpk : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) pk)
    (hph_k : ∀ x ∈ Metric.ball x₀ ρ, ∀ i j : Fin (ω * v),
      if h : i.val % v + j.val % v < v then
        secondPartialCoord i j pk x =
          (Nat.choose (i.val % v + j.val % v) (i.val % v) : ℝ) *
            secondPartialCoord ⟨v * (i.val / v), block_start_lt hv
                ((Nat.div_lt_iff_lt_mul hv).mpr i.isLt)⟩
              ⟨v * (j.val / v) + (i.val % v + j.val % v),
                block_offset_lt ((Nat.div_lt_iff_lt_mul hv).mpr j.isLt) h⟩ pk x
      else secondPartialCoord i j pk x = 0)
    (d : ℕ) :
    ∃ Bstep : Fin v → (Fin ω → ℝ) → ℝ,
      (∀ m : Fin v, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Bstep m)
        (Metric.ball (multiOutputProj ω v hv x₀) ρ)) ∧
      (∀ (m : Fin v), 0 < m.val → v - 1 - d ≤ m.val →
        ∀ (j : Fin ω) (y : Fin ω → ℝ), y ∈ Metric.ball (multiOutputProj ω v hv x₀) ρ →
          partialCoord j (Bstep m) y =
            partialCoord ⟨v * j.val + m.val, block_offset_lt j.isLt m.isLt⟩ pk
              (shiftedMultiSectionEmbed ω v hv x₀ y) -
            ∑ t ∈ Finset.univ.filter (fun t : Fin v ↦ m.val < t.val),
              (Nat.choose t.val m.val : ℝ) *
                iterMultiTotalDeriv ω v (t.val - m.val)
                  (fun w ↦ partialCoord j (Bstep t) (multiOutputProj ω v hv w))
                  (shiftedMultiSectionEmbed ω v hv x₀ y)) := by
  let y₀ : Fin ω → ℝ := multiOutputProj ω v hv x₀
  let Uy : Set (Fin ω → ℝ) := Metric.ball y₀ ρ
  let Ω : Set (Fin (ω * v) → ℝ) := Metric.ball x₀ ρ
  let k₀ : Fin ω := ⟨0, hω⟩
  have himg : multiOutputProj ω v hv '' Ω ⊆ Uy := by
    rintro _ ⟨x, hx, rfl⟩
    exact multiOutputProj_mem_ball_loc hv hρ hx
  induction d with
  | zero =>
    let m₀ : Fin v := ⟨v - 1, Nat.sub_lt hv Nat.one_pos⟩
    have hm₀_eq : ∀ m : Fin v, v - 1 - 0 ≤ m.val → m = m₀ := fun m hm ↦ by
      ext; have := m.isLt; dsimp [m₀]; omega
    by_cases hv1 : 1 < v
    · let H : Fin ω → (Fin ω → ℝ) → ℝ := fun j y ↦
        partialCoord ⟨v * j.val + m₀.val, block_offset_lt j.isLt m₀.isLt⟩ pk
          (shiftedMultiSectionEmbed ω v hv x₀ y)
      have hH_smooth : ∀ j, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (H j) Uy := fun j ↦
        (contDiff_partialCoord hpk _).comp (contDiff_shiftedMultiSectionEmbed ω v hv x₀)
          |>.contDiffOn
      have hH_curl : ∀ i j : Fin ω, ∀ y ∈ Uy, partialCoord i (H j) y = partialCoord j (H i) y := by
        intro i j y hy
        have hy_mem := shiftedMultiSectionEmbed_mem_ball hv hρ hy
        have hpk_j := (contDiff_partialCoord hpk
          ⟨v * j.val + m₀.val, block_offset_lt j.isLt m₀.isLt⟩).contDiffAt
          (x := shiftedMultiSectionEmbed ω v hv x₀ y)
        have hpk_i := (contDiff_partialCoord hpk
          ⟨v * i.val + m₀.val, block_offset_lt i.isLt m₀.isLt⟩).contDiffAt
          (x := shiftedMultiSectionEmbed ω v hv x₀ y)
        rw [partialCoord_comp_shiftedMultiSectionEmbed hv hpk_j i,
          partialCoord_comp_shiftedMultiSectionEmbed hv hpk_i j,
          ← secondPartialCoord_def, ← secondPartialCoord_def, partialCoord_comm hpk]
        have hph_ij := hph_k (shiftedMultiSectionEmbed ω v hv x₀ y) hy_mem
          ⟨v * j.val + m₀.val, block_offset_lt j.isLt m₀.isLt⟩
          ⟨v * i.val, block_start_lt hv i.isLt⟩
        dsimp only at hph_ij
        have hmod1 : (v * j.val + m₀.val) % v = m₀.val := block_mod_eq j.val m₀.isLt
        have hmod2 : (v * i.val) % v = 0 := Nat.mul_mod_right v i.val
        have hdiv1 : (v * j.val + m₀.val) / v = j.val := block_div_eq hv m₀.isLt
        have hdiv2 : (v * i.val) / v = i.val := Nat.mul_div_cancel_left i.val hv
        have hm0_lt : m₀.val < v := m₀.isLt
        simp only [hmod1, hmod2, add_zero, hm0_lt, ↓reduceDIte, hdiv1, hdiv2,
          Nat.choose_self, Nat.cast_one, one_mul] at hph_ij
        exact hph_ij
      obtain ⟨F, hF_smooth, hF_grad⟩ := exists_gradient_ball_of_curlFree y₀ hρ hH_smooth hH_curl
      refine ⟨fun m ↦ if m = m₀ then F else fun _ ↦ 0, ?_, ?_⟩
      · intro m; dsimp only; split_ifs
        · exact hF_smooth
        · exact contDiffOn_const
      · intro m _hm_pos hm_ge j y hy
        have hm_eq := hm₀_eq m hm_ge
        subst hm_eq
        simp only [↓reduceIte]
        rw [hF_grad j y hy]
        dsimp [H]
        have hzero : (∑ t ∈ Finset.univ.filter (fun t : Fin v ↦ m₀.val < t.val),
            (Nat.choose t.val m₀.val : ℝ) *
              iterMultiTotalDeriv ω v (t.val - m₀.val)
                (fun w ↦ partialCoord j (if t = m₀ then F else fun _ ↦ 0)
                  (multiOutputProj ω v hv w))
                (shiftedMultiSectionEmbed ω v hv x₀ y)) = 0 :=
          Finset.sum_eq_zero fun t ht ↦ by
            exfalso; have hlt := (Finset.mem_filter.mp ht).2; have := t.isLt
            dsimp [m₀] at hlt; omega
        rw [hzero, sub_zero]
    · refine ⟨fun _ _ ↦ 0, fun _ ↦ contDiffOn_const, fun m hm_pos hm_ge _ _ _ ↦ ?_⟩
      exfalso; have := m.isLt; omega
  | succ d ih =>
    obtain ⟨Bprev, hBprev_smooth, hBprev_grad⟩ := ih
    let mNew : ℕ := v - 1 - (d + 1)
    by_cases hm_cond : mNew < v ∧ 0 < mNew
    · let m₁ : Fin v := ⟨mNew, hm_cond.1⟩
      let H : Fin ω → (Fin ω → ℝ) → ℝ := fun j y ↦
        partialCoord ⟨v * j.val + m₁.val, block_offset_lt j.isLt m₁.isLt⟩ pk
          (shiftedMultiSectionEmbed ω v hv x₀ y) -
        ∑ t ∈ Finset.univ.filter (fun t : Fin v ↦ m₁.val < t.val),
          (Nat.choose t.val m₁.val : ℝ) *
            iterMultiTotalDeriv ω v (t.val - m₁.val)
              (fun w ↦ partialCoord j (Bprev t) (multiOutputProj ω v hv w))
              (shiftedMultiSectionEmbed ω v hv x₀ y)
      let Bfull : Fin ω → Fin v → (Fin ω → ℝ) → ℝ := fun _ t ↦
        if m₁.val < t.val then Bprev t else fun _ ↦ 0
      have hBfull_smooth : ∀ k' t, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Bfull k' t) Uy := by
        intro _ t; dsimp [Bfull]; split_ifs
        · exact hBprev_smooth t
        · exact contDiffOn_const
      let q : (Fin (ω * v) → ℝ) → ℝ := fun z ↦
        pk z - ∑ t : Fin v, iterMultiTotalDeriv ω v t.val
          (fun w ↦ Bfull k₀ t (multiOutputProj ω v hv w)) z
      have hq_smooth : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q Ω := by
        refine hpk.contDiffOn.sub (ContDiffOn.sum fun t _ ↦ ?_)
        exact (contDiffOn_iterMultiTotalDeriv_loc ω v t.val hv Metric.isOpen_ball
          (hBfull_smooth k₀ t)).mono fun z hz ↦ himg ⟨z, hz, rfl⟩
      have hq_PH : ∀ z ∈ Ω, ∀ a b : Fin (ω * v),
          if h : a.val % v + b.val % v < v then
            secondPartialCoord a b q z =
              (Nat.choose (a.val % v + b.val % v) (a.val % v) : ℝ) *
                secondPartialCoord ⟨v * (a.val / v), block_start_lt hv
                    ((Nat.div_lt_iff_lt_mul hv).mpr a.isLt)⟩
                  ⟨v * (b.val / v) + (a.val % v + b.val % v),
                    block_offset_lt ((Nat.div_lt_iff_lt_mul hv).mpr b.isLt) h⟩ q z
          else secondPartialCoord a b q z = 0 := by
        have hsum_PH := satisfiesMultiPascalHessian_fms_local ω v hv
          Metric.isOpen_ball himg hBfull_smooth
        rw [satisfiesMultiPascalHessian_def] at hsum_PH
        intro z hz a b
        have h1 := hph_k z hz a b
        have h2 := hsum_PH k₀ z hz a b
        dsimp only at h1 h2 ⊢
        have hsum_smooth : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
            (fun z ↦ ∑ t : Fin v, iterMultiTotalDeriv ω v t.val
              (fun w ↦ Bfull k₀ t (multiOutputProj ω v hv w)) z) Ω :=
          ContDiffOn.sum fun t _ ↦
            (contDiffOn_iterMultiTotalDeriv_loc ω v t.val hv Metric.isOpen_ball
              (hBfull_smooth k₀ t)).mono fun u hu ↦ himg ⟨u, hu, rfl⟩
        split_ifs at h1 h2 ⊢ with h
        · rw [secondPartialCoord_sub_local Metric.isOpen_ball hpk.contDiffOn hsum_smooth hz,
            secondPartialCoord_sub_local Metric.isOpen_ball hpk.contDiffOn hsum_smooth hz,
            h1, h2, ← mul_sub]
        · rw [secondPartialCoord_sub_local Metric.isOpen_ball hpk.contDiffOn hsum_smooth hz,
            h1, h2, sub_self]
      have hH_eq_q : ∀ (j : Fin ω) (z : Fin (ω * v) → ℝ), z ∈ Ω →
          partialCoord ⟨v * j.val + m₁.val, block_offset_lt j.isLt m₁.isLt⟩ q z =
            partialCoord ⟨v * j.val + m₁.val, block_offset_lt j.isLt m₁.isLt⟩ pk z -
            ∑ t ∈ Finset.univ.filter (fun t : Fin v ↦ m₁.val < t.val),
              (Nat.choose t.val m₁.val : ℝ) *
                iterMultiTotalDeriv ω v (t.val - m₁.val)
                  (fun w ↦ partialCoord j (Bprev t) (multiOutputProj ω v hv w)) z := by
        intro j z hz
        let idx : Fin (ω * v) := ⟨v * j.val + m₁.val, block_offset_lt j.isLt m₁.isLt⟩
        have hz_img : multiOutputProj ω v hv z ∈ Uy := himg ⟨z, hz, rfl⟩
        have hp_fd := (hpk.contDiffAt.differentiableAt (by simp)).hasFDerivAt (x := z)
        have hterm_at : ∀ t : Fin v, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
            (iterMultiTotalDeriv ω v t.val
              (fun u ↦ Bfull k₀ t (multiOutputProj ω v hv u))) z := fun t ↦
          ((contDiffOn_iterMultiTotalDeriv_loc ω v t.val hv Metric.isOpen_ball
            (hBfull_smooth k₀ t)).contDiffAt
            ((contDiff_multiOutputProj ω v hv).continuous.continuousAt.preimage_mem_nhds
              (Metric.isOpen_ball.mem_nhds hz_img)))
        have hsum_fd : HasFDerivAt
            (fun w ↦ ∑ t : Fin v, iterMultiTotalDeriv ω v t.val
              (fun u ↦ Bfull k₀ t (multiOutputProj ω v hv u)) w)
            (∑ t : Fin v, fderiv ℝ (iterMultiTotalDeriv ω v t.val
              (fun u ↦ Bfull k₀ t (multiOutputProj ω v hv u))) z) z :=
          HasFDerivAt.fun_sum fun t _ ↦ ((hterm_at t).differentiableAt (by simp)).hasFDerivAt
        rw [partialCoord_def]
        change fderiv ℝ (fun w ↦ pk w - ∑ t : Fin v, iterMultiTotalDeriv ω v t.val
          (fun u ↦ Bfull k₀ t (multiOutputProj ω v hv u)) w) z (Pi.single idx 1) = _
        rw [(hp_fd.fun_sub hsum_fd).fderiv, sub_apply, sum_apply, ← partialCoord_def]
        congr 1
        have hterm_eq : ∀ t : Fin v,
            fderiv ℝ (iterMultiTotalDeriv ω v t.val
              (fun u ↦ Bfull k₀ t (multiOutputProj ω v hv u))) z (Pi.single idx 1) =
            if m₁.val < t.val then
              (Nat.choose t.val m₁.val : ℝ) *
                iterMultiTotalDeriv ω v (t.val - m₁.val)
                  (fun w ↦ partialCoord j (Bprev t) (multiOutputProj ω v hv w)) z
            else 0 := by
          intro t
          rw [← partialCoord_def, partialCoord_iterMultiTotalDeriv_on ω v hv t.val
            Metric.isOpen_ball (hBfull_smooth k₀ t) idx hz_img]
          have hmod : idx.val % v = m₁.val := block_mod_eq j.val m₁.isLt
          have hdiv : (⟨idx.val / v, (Nat.div_lt_iff_lt_mul hv).mpr idx.isLt⟩ : Fin ω) = j :=
            Fin.ext (block_div_eq hv m₁.isLt)
          rw [hmod, hdiv]
          by_cases hlt : m₁.val < t.val
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h,
              ite_eq_left_iff.mpr fun h ↦ absurd (le_of_lt hlt) h]
            congr 1
            have hpre : multiOutputProj ω v hv ⁻¹' Metric.ball y₀ ρ ∈ 𝓝 z :=
              (contDiff_multiOutputProj ω v hv).continuous.continuousAt.preimage_mem_nhds
                (Metric.isOpen_ball.mem_nhds hz_img)
            have hev_p : (fun w ↦ partialCoord j (Bfull k₀ t)
                  (multiOutputProj ω v hv w)) =ᶠ[𝓝 z]
                fun w ↦ partialCoord j (Bprev t) (multiOutputProj ω v hv w) := by
              filter_upwards [hpre] with w hw
              have hev_w : Bfull k₀ t =ᶠ[𝓝 (multiOutputProj ω v hv w)] Bprev t := by
                filter_upwards [Metric.isOpen_ball.mem_nhds hw] with _ _
                dsimp [Bfull]; simp [hlt]
              rw [partialCoord_def, partialCoord_def, hev_w.fderiv_eq]
            exact (iterMultiTotalDeriv_congr_eventuallyEq (t.val - m₁.val) hev_p).eq_of_nhds
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt]
            split_ifs with hle
            · have hpre : multiOutputProj ω v hv ⁻¹' Metric.ball y₀ ρ ∈ 𝓝 z :=
                (contDiff_multiOutputProj ω v hv).continuous.continuousAt.preimage_mem_nhds
                  (Metric.isOpen_ball.mem_nhds hz_img)
              have hev0 : (fun w ↦ partialCoord j (Bfull k₀ t)
                    (multiOutputProj ω v hv w)) =ᶠ[𝓝 z] fun _ ↦ 0 := by
                filter_upwards [hpre] with w hw
                have hev_w : Bfull k₀ t =ᶠ[𝓝 (multiOutputProj ω v hv w)] fun _ ↦ 0 := by
                  filter_upwards [Metric.isOpen_ball.mem_nhds hw] with _ _
                  dsimp [Bfull]; simp [hlt]
                rw [partialCoord_def, hev_w.fderiv_eq, fderiv_const_apply]; simp
              rw [(iterMultiTotalDeriv_congr_eventuallyEq (t.val - m₁.val) hev0).eq_of_nhds]
              have hzero : iterMultiTotalDeriv ω v (t.val - m₁.val)
                  (fun _ : Fin (ω * v) → ℝ ↦ (0 : ℝ)) z = 0 := by
                induction (t.val - m₁.val) with
                | zero => simp
                | succ k ihk =>
                  rw [iterMultiTotalDeriv_succ, multiTotalDerivOp_def]
                  refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
                  have hev_zero : iterMultiTotalDeriv ω v k (fun _ : Fin (ω * v) → ℝ ↦ (0 : ℝ)) =
                      fun _ ↦ 0 := by
                    clear ihk
                    induction k with
                    | zero => ext; simp
                    | succ r ihr =>
                      ext w; rw [iterMultiTotalDeriv_succ, ihr, multiTotalDerivOp_def]
                      refine Finset.sum_eq_zero fun a' _ ↦ Finset.sum_eq_zero fun l' _ ↦ ?_
                      rw [partialCoord_def, fderiv_const_apply]; simp
                  rw [hev_zero, partialCoord_def, fderiv_const_apply]; simp
              rw [hzero, mul_zero]
            · rfl
        simp_rw [hterm_eq, Finset.sum_filter]
      have hH_smooth : ∀ j, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (H j) Uy := by
        intro j
        refine ((contDiff_partialCoord hpk _).comp
          (contDiff_shiftedMultiSectionEmbed ω v hv x₀)).contDiffOn.sub ?_
        refine ContDiffOn.sum fun t _ ↦ contDiffOn_const.mul ?_
        refine (contDiffOn_iterMultiTotalDeriv_loc ω v (t.val - m₁.val) hv Metric.isOpen_ball
          (contDiffOn_partialCoord_loc Metric.isOpen_ball (hBprev_smooth t) j)).comp
          (contDiff_shiftedMultiSectionEmbed ω v hv x₀).contDiffOn fun y hy ↦ ?_
        rw [Set.mem_preimage, multiOutputProj_shiftedMultiSectionEmbed]; exact hy
      have hH_curl : ∀ i j : Fin ω, ∀ y ∈ Uy, partialCoord i (H j) y = partialCoord j (H i) y := by
        intro i j y hy
        have hy_mem := shiftedMultiSectionEmbed_mem_ball hv hρ hy
        let idx_j : Fin (ω * v) := ⟨v * j.val + m₁.val, block_offset_lt j.isLt m₁.isLt⟩
        let idx_i : Fin (ω * v) := ⟨v * i.val + m₁.val, block_offset_lt i.isLt m₁.isLt⟩
        have hH_q : ∀ (a : Fin ω), H a =ᶠ[𝓝 y]
            fun w ↦ partialCoord ⟨v * a.val + m₁.val, block_offset_lt a.isLt m₁.isLt⟩ q
              (shiftedMultiSectionEmbed ω v hv x₀ w) := by
          intro a
          filter_upwards [Metric.isOpen_ball.mem_nhds hy] with w hw
          exact (hH_eq_q a _ (shiftedMultiSectionEmbed_mem_ball hv hρ hw)).symm
        rw [partialCoord_def, (hH_q j).fderiv_eq (𝕜 := ℝ), ← partialCoord_def,
          partialCoord_comp_shiftedMultiSectionEmbed hv
            ((contDiffOn_partialCoord_loc Metric.isOpen_ball hq_smooth idx_j).contDiffAt
              (Metric.isOpen_ball.mem_nhds hy_mem)) i]
        conv_rhs => rw [partialCoord_def, (hH_q i).fderiv_eq (𝕜 := ℝ), ← partialCoord_def]
        rw [partialCoord_comp_shiftedMultiSectionEmbed hv
          ((contDiffOn_partialCoord_loc Metric.isOpen_ball hq_smooth idx_i).contDiffAt
            (Metric.isOpen_ball.mem_nhds hy_mem)) j]
        rw [← secondPartialCoord_def, ← secondPartialCoord_def,
          secondPartialCoord_comm_local Metric.isOpen_ball hq_smooth hy_mem]
        have hph_ij := hq_PH _ hy_mem idx_j ⟨v * i.val, block_start_lt hv i.isLt⟩
        dsimp only at hph_ij
        have hmod1 : idx_j.val % v = m₁.val := block_mod_eq j.val m₁.isLt
        have hmod2 : (v * i.val) % v = 0 := Nat.mul_mod_right v i.val
        have hdiv1 : idx_j.val / v = j.val := block_div_eq hv m₁.isLt
        have hdiv2 : (v * i.val) / v = i.val := Nat.mul_div_cancel_left i.val hv
        have hm1_lt : m₁.val < v := m₁.isLt
        simp only [idx_j, hmod1, hmod2, add_zero, hm1_lt, ↓reduceDIte, hdiv1, hdiv2,
          Nat.choose_self, Nat.cast_one, one_mul] at hph_ij
        exact hph_ij
      obtain ⟨F, hF_smooth, hF_grad⟩ := exists_gradient_ball_of_curlFree y₀ hρ hH_smooth hH_curl
      refine ⟨fun m ↦ if m = m₁ then F else Bprev m, ?_, ?_⟩
      · intro m; dsimp only; split_ifs
        · exact hF_smooth
        · exact hBprev_smooth m
      · intro m hm_pos hm_ge j y hy
        have hstep_gt : ∀ t : Fin v, m.val < t.val →
            (if t = m₁ then F else Bprev t) = Bprev t := fun t hmt ↦ by
          have hne : t ≠ m₁ := fun h ↦ by subst h; dsimp [m₁, mNew] at hm_ge hmt; omega
          simp [hne]
        by_cases hm_eq : m = m₁
        · subst hm_eq; simp only [↓reduceIte]; rw [hF_grad j y hy]
          dsimp [H]; congr 1
          refine Finset.sum_congr rfl fun t ht ↦ ?_
          rw [hstep_gt t (Finset.mem_filter.mp ht).2]
        · have hm_old : v - 1 - d ≤ m.val := by
            have hne : m.val ≠ mNew := fun h ↦ hm_eq (Fin.ext h)
            dsimp [mNew] at hm_ge hne; omega
          simp only [hm_eq, ↓reduceIte]
          rw [hBprev_grad m hm_pos hm_old j y hy]
          congr 1
          refine Finset.sum_congr rfl fun t ht ↦ ?_
          rw [hstep_gt t (Finset.mem_filter.mp ht).2]
    · refine ⟨Bprev, hBprev_smooth, fun m hm_pos hm_ge j y hy ↦ ?_⟩
      have hm_old : v - 1 - d ≤ m.val := by
        have hm_not : ¬ mNew < v ∨ ¬ 0 < mNew := by tauto
        rcases hm_not with h | h
        · have := m.isLt; dsimp [mNew] at h; omega
        · have hm0 : mNew = 0 := by omega
          dsimp [mNew] at hm0; omega
      exact hBprev_grad m hm_pos hm_old j y hy

private lemma eq_on_shiftedMultiSection_of_partialCoord_pos_zero {ω v : ℕ} (hv : 0 < v)
    {x₀ : Fin (ω * v) → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    {g : (Fin (ω * v) → ℝ) → ℝ} (hg : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g (Metric.ball x₀ ρ))
    (hderiv : ∀ y ∈ Metric.ball x₀ ρ, ∀ i : Fin (ω * v), 0 < i.val % v → partialCoord i g y = 0)
    {x : Fin (ω * v) → ℝ} (hx : x ∈ Metric.ball x₀ ρ) :
    g x = g (shiftedMultiSectionEmbed ω v hv x₀ (multiOutputProj ω v hv x)) := by
  let xSec : Fin (ω * v) → ℝ := shiftedMultiSectionEmbed ω v hv x₀ (multiOutputProj ω v hv x)
  have hxSec : xSec ∈ Metric.ball x₀ ρ :=
    shiftedMultiSectionEmbed_mem_ball hv hρ (multiOutputProj_mem_ball_loc hv hρ hx)
  let γ : ℝ → Fin (ω * v) → ℝ := fun t ↦ xSec + t • (x - xSec)
  let φ : ℝ → ℝ := fun t ↦ g (γ t)
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Metric.ball x₀ ρ := fun t ht ↦ by
    simpa [γ] using (convex_ball x₀ ρ).add_smul_sub_mem hxSec hx ht
  have hderiv_φ : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ 0 t := by
    intro t ht
    have hline : HasDerivAt γ (x - xSec) t := by
      simpa [γ] using ((hasDerivAt_id t).smul_const (x - xSec)).const_add xSec
    have hg_at := (hg.contDiffAt (Metric.isOpen_ball.mem_nhds (hγ_mem t ht))).differentiableAt
      (by simp)
    have hd := hg_at.hasFDerivAt.comp_hasDerivAt t hline
    have hsum : x - xSec = ∑ i : Fin (ω * v), (x i - xSec i) • Pi.single i (1 : ℝ) := by
      ext m; simp [Finset.sum_apply, Pi.single_apply]
    have hval0 : fderiv ℝ g (γ t) (x - xSec) = 0 := by
      rw [hsum, map_sum]; refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul, ← partialCoord_def]
      by_cases hmod : i.val % v = 0
      · let a : Fin ω := ⟨i.val / v, (Nat.div_lt_iff_lt_mul hv).mpr i.isLt⟩
        have hi_eq : i = ⟨v * a.val, block_start_lt hv a.isLt⟩ := by
          ext; exact (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)).symm
        have hdiff0 : x i - xSec i = 0 := by
          dsimp [xSec]
          rw [hi_eq, shiftedMultiSectionEmbed_blockStart, multiOutputProj_apply, sub_self]
        rw [hdiff0, zero_mul]
      · rw [hderiv (γ t) (hγ_mem t ht) i (Nat.pos_of_ne_zero hmod), mul_zero]
    rwa [hval0] at hd
  have hconst := (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
    (fun t ht ↦ (hderiv_φ t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by
      rw [fderivWithin_eq_fderiv (uniqueDiffOn_Icc zero_lt_one t ht)
        (hderiv_φ t ht).differentiableAt]
      ext; simp [(hderiv_φ t ht).deriv])
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  have h1 : φ 1 = g x := by simp [φ, γ]
  have h0 : φ 0 = g xSec := by simp [φ, γ]
  rw [← h1, ← hconst, h0]

/-- **Local Multi-Output FMS Decomposition (`thm:PHm`)**: on any open ball `Metric.ball x₀ ρ`
(without requiring `0` or the standard section `{x | x_i = 0 for i % v ≠ 0}` to meet the ball),
if `p` satisfies `SatisfiesMultiPascalHessian ω v hv p (Metric.ball x₀ ρ)`, then there exist smooth
functions `B : Fin ω → Fin v → (Fin ω → ℝ) → ℝ` on `Metric.ball (multiOutputProj ω v hv x₀) ρ`
realizing `p_k(x) = ∑ r, D^r B_{k, r}(y)` on `Metric.ball x₀ ρ`. -/
theorem exists_local_multi_fms_decomposition_of_pascalHessian (ω v : ℕ) (hv : 0 < v)
    {x₀ : Fin (ω * v) → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    {p : Fin ω → (Fin (ω * v) → ℝ) → ℝ}
    (hp : ∀ k, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (p k))
    (hph : SatisfiesMultiPascalHessian ω v hv p (Metric.ball x₀ ρ)) :
    ∃ B : Fin ω → Fin v → (Fin ω → ℝ) → ℝ,
      (∀ k r, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (B k r)
        (Metric.ball (multiOutputProj ω v hv x₀) ρ)) ∧
      ∀ k, ∀ x ∈ Metric.ball x₀ ρ,
        p k x = ∑ r : Fin v,
          iterMultiTotalDeriv ω v r.val (fun w ↦ B k r (multiOutputProj ω v hv w)) x := by
  by_cases hω : 0 < ω
  · let y₀ : Fin ω → ℝ := multiOutputProj ω v hv x₀
    let Uy : Set (Fin ω → ℝ) := Metric.ball y₀ ρ
    let Ω : Set (Fin (ω * v) → ℝ) := Metric.ball x₀ ρ
    have himg : multiOutputProj ω v hv '' Ω ⊆ Uy := by
      rintro _ ⟨x, hx, rfl⟩
      exact multiOutputProj_mem_ball_loc hv hρ hx
    rw [satisfiesMultiPascalHessian_def] at hph
    have hstep_all : ∀ k : Fin ω, ∃ Bstep : Fin v → (Fin ω → ℝ) → ℝ,
        (∀ m : Fin v, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Bstep m) Uy) ∧
        (∀ (m : Fin v) (hm_pos : 0 < m.val) (j : Fin ω) (y : Fin ω → ℝ), y ∈ Uy →
          partialCoord j (Bstep m) y =
            partialCoord ⟨v * j.val + m.val, block_offset_lt j.isLt m.isLt⟩ (p k)
              (shiftedMultiSectionEmbed ω v hv x₀ y) -
            ∑ t ∈ Finset.univ.filter (fun t : Fin v ↦ m.val < t.val),
              (Nat.choose t.val m.val : ℝ) *
                iterMultiTotalDeriv ω v (t.val - m.val)
                  (fun w ↦ partialCoord j (Bstep t) (multiOutputProj ω v hv w))
                  (shiftedMultiSectionEmbed ω v hv x₀ y)) := by
      intro k
      obtain ⟨Bstep, hBs_smooth, hBs_grad⟩ :=
        exists_shiftedMultiStep ω v hv hω hρ (hp k) (fun x hx i j ↦ hph k x hx i j) (v - 1)
      refine ⟨Bstep, hBs_smooth, fun m hm_pos j y hy ↦ hBs_grad m hm_pos (by omega) j y hy⟩
    choose Bstep hBstep_smooth hBstep_grad using hstep_all
    let B : Fin ω → Fin v → (Fin ω → ℝ) → ℝ := fun k m y ↦
      if m.val = 0 then
        p k (shiftedMultiSectionEmbed ω v hv x₀ y) -
          ∑ t ∈ Finset.univ.erase ⟨0, hv⟩,
            iterMultiTotalDeriv ω v t.val
              (fun w ↦ Bstep k t (multiOutputProj ω v hv w))
              (shiftedMultiSectionEmbed ω v hv x₀ y)
      else Bstep k m y
    have hB_smooth : ∀ k m, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (B k m) Uy := by
      intro k m; dsimp [B]; split_ifs
      · refine ((hp k).comp (contDiff_shiftedMultiSectionEmbed ω v hv x₀)).contDiffOn.sub ?_
        refine ContDiffOn.sum fun t _ ↦ ?_
        refine (contDiffOn_iterMultiTotalDeriv_loc ω v t.val hv Metric.isOpen_ball
          (hBstep_smooth k t)).comp (contDiff_shiftedMultiSectionEmbed ω v hv x₀).contDiffOn
          fun y hy ↦ ?_
        rw [Set.mem_preimage, multiOutputProj_shiftedMultiSectionEmbed]; exact hy
      · exact hBstep_smooth k m
    have hB_pos_eq : ∀ k (m : Fin v), 0 < m.val → B k m = Bstep k m := by
      intro k m hm; ext y; dsimp [B]; simp [Nat.ne_of_gt hm]
    refine ⟨B, hB_smooth, fun k x hx ↦ ?_⟩
    let q : (Fin (ω * v) → ℝ) → ℝ := fun z ↦
      p k z - ∑ r : Fin v, iterMultiTotalDeriv ω v r.val
        (fun w ↦ B k r (multiOutputProj ω v hv w)) z
    have hq_smooth : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q Ω := by
      refine (hp k).contDiffOn.sub (ContDiffOn.sum fun r _ ↦ ?_)
      exact (contDiffOn_iterMultiTotalDeriv_loc ω v r.val hv Metric.isOpen_ball
        (hB_smooth k r)).mono fun z hz ↦ himg ⟨z, hz, rfl⟩
    have hq_PH : ∀ z ∈ Ω, ∀ a b : Fin (ω * v),
        if h : a.val % v + b.val % v < v then
          secondPartialCoord a b q z =
            (Nat.choose (a.val % v + b.val % v) (a.val % v) : ℝ) *
              secondPartialCoord ⟨v * (a.val / v), block_start_lt hv
                  ((Nat.div_lt_iff_lt_mul hv).mpr a.isLt)⟩
                ⟨v * (b.val / v) + (a.val % v + b.val % v),
                  block_offset_lt ((Nat.div_lt_iff_lt_mul hv).mpr b.isLt) h⟩ q z
        else secondPartialCoord a b q z = 0 := by
      have hsum_PH := satisfiesMultiPascalHessian_fms_local ω v hv
        Metric.isOpen_ball himg hB_smooth
      rw [satisfiesMultiPascalHessian_def] at hsum_PH
      intro z hz a b
      have h1 := hph k z hz a b
      have h2 := hsum_PH k z hz a b
      dsimp only at h1 h2 ⊢
      have hsum_smooth : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
          (fun z ↦ ∑ r : Fin v,
            iterMultiTotalDeriv ω v r.val (fun w ↦ B k r (multiOutputProj ω v hv w)) z) Ω :=
        ContDiffOn.sum fun r _ ↦
          (contDiffOn_iterMultiTotalDeriv_loc ω v r.val hv Metric.isOpen_ball
            (hB_smooth k r)).mono fun u hu ↦ himg ⟨u, hu, rfl⟩
      split_ifs at h1 h2 ⊢ with h
      · rw [secondPartialCoord_sub_local Metric.isOpen_ball (hp k).contDiffOn hsum_smooth hz,
          secondPartialCoord_sub_local Metric.isOpen_ball (hp k).contDiffOn hsum_smooth hz,
          h1, h2, ← mul_sub]
      · rw [secondPartialCoord_sub_local Metric.isOpen_ball (hp k).contDiffOn hsum_smooth hz,
          h1, h2, sub_self]
    have hq_sec : ∀ y ∈ Uy, q (shiftedMultiSectionEmbed ω v hv x₀ y) = 0 := by
      intro y _
      dsimp [q]
      rw [← Finset.add_sum_erase Finset.univ
        (fun r : Fin v ↦ iterMultiTotalDeriv ω v r.val
          (fun w ↦ B k r (multiOutputProj ω v hv w)) (shiftedMultiSectionEmbed ω v hv x₀ y))
        (Finset.mem_univ ⟨0, hv⟩), iterMultiTotalDeriv_zero,
        multiOutputProj_shiftedMultiSectionEmbed]
      have h0_eval : B k ⟨0, hv⟩ y =
          p k (shiftedMultiSectionEmbed ω v hv x₀ y) -
            ∑ t ∈ Finset.univ.erase ⟨0, hv⟩,
              iterMultiTotalDeriv ω v t.val (fun w ↦ Bstep k t (multiOutputProj ω v hv w))
                (shiftedMultiSectionEmbed ω v hv x₀ y) := by
        simp [B]
      have htail_eq :
          ∑ t ∈ Finset.univ.erase ⟨0, hv⟩,
            iterMultiTotalDeriv ω v t.val (fun w ↦ B k t (multiOutputProj ω v hv w))
              (shiftedMultiSectionEmbed ω v hv x₀ y) =
          ∑ t ∈ Finset.univ.erase ⟨0, hv⟩,
            iterMultiTotalDeriv ω v t.val (fun w ↦ Bstep k t (multiOutputProj ω v hv w))
              (shiftedMultiSectionEmbed ω v hv x₀ y) := by
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        have ht_pos : 0 < t.val := by
          have hne : t ≠ ⟨0, hv⟩ := (Finset.mem_erase.mp ht).1
          have hval : t.val ≠ 0 := fun h0 ↦ hne (Fin.ext h0); omega
        rw [hB_pos_eq k t ht_pos]
      rw [h0_eval, htail_eq]; ring
    have hq_sec_deriv : ∀ (j : Fin ω) (m : Fin v) (hm_pos : 0 < m.val) (y : Fin ω → ℝ), y ∈ Uy →
        partialCoord ⟨v * j.val + m.val, block_offset_lt j.isLt m.isLt⟩ q
          (shiftedMultiSectionEmbed ω v hv x₀ y) = 0 := by
      intro j m hm_pos y hy
      let idx : Fin (ω * v) := ⟨v * j.val + m.val, block_offset_lt j.isLt m.isLt⟩
      let z := shiftedMultiSectionEmbed ω v hv x₀ y
      have hz_img : multiOutputProj ω v hv z ∈ Uy := by
        rwa [multiOutputProj_shiftedMultiSectionEmbed]
      have hp_fd := ((hp k).contDiffAt.differentiableAt (by simp)).hasFDerivAt (x := z)
      have hterm_at : ∀ t : Fin v, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
          (iterMultiTotalDeriv ω v t.val (fun w ↦ B k t (multiOutputProj ω v hv w))) z := fun t ↦
        (contDiffOn_iterMultiTotalDeriv_loc ω v t.val hv Metric.isOpen_ball
          (hB_smooth k t)).contDiffAt
          ((contDiff_multiOutputProj ω v hv).continuous.continuousAt.preimage_mem_nhds
            (Metric.isOpen_ball.mem_nhds hz_img))
      have hsum_fd : HasFDerivAt
          (fun w ↦ ∑ t : Fin v, iterMultiTotalDeriv ω v t.val
            (fun u ↦ B k t (multiOutputProj ω v hv u)) w)
          (∑ t : Fin v, fderiv ℝ (iterMultiTotalDeriv ω v t.val
            (fun u ↦ B k t (multiOutputProj ω v hv u))) z) z :=
        HasFDerivAt.fun_sum fun t _ ↦ ((hterm_at t).differentiableAt (by simp)).hasFDerivAt
      rw [partialCoord_def]
      change fderiv ℝ (fun w ↦ p k w - ∑ t : Fin v, iterMultiTotalDeriv ω v t.val
        (fun u ↦ B k t (multiOutputProj ω v hv u)) w) z (Pi.single idx 1) = 0
      rw [(hp_fd.fun_sub hsum_fd).fderiv, sub_apply, sum_apply, ← partialCoord_def]
      have hsplit :
          ∑ t : Fin v, fderiv ℝ (iterMultiTotalDeriv ω v t.val
            (fun u ↦ B k t (multiOutputProj ω v hv u))) z (Pi.single idx 1) =
          partialCoord idx (iterMultiTotalDeriv ω v m.val
            (fun u ↦ B k m (multiOutputProj ω v hv u))) z +
          ∑ t ∈ Finset.univ.filter (fun t : Fin v ↦ m.val < t.val),
            partialCoord idx (iterMultiTotalDeriv ω v t.val
              (fun u ↦ B k t (multiOutputProj ω v hv u))) z := by
        simp_rw [← partialCoord_def]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m)]
        congr 1
        refine (Finset.sum_subset (s₁ := Finset.univ.filter (fun t : Fin v ↦ m.val < t.val))
          (s₂ := Finset.univ.erase m)
          (fun t ht ↦ Finset.mem_erase.mpr ⟨fun heq ↦ by
            have := (Finset.mem_filter.mp ht).2; subst heq; omega, Finset.mem_univ t⟩)
          fun t ht hnot ↦ ?_).symm
        have hne : t ≠ m := (Finset.mem_erase.mp ht).1
        have hlt : t.val < m.val := by
          have h1 : t.val ≠ m.val := fun h ↦ hne (Fin.ext h)
          have h2 : ¬ m.val < t.val := fun h ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ t, h⟩)
          omega
        rw [partialCoord_iterMultiTotalDeriv_on ω v hv t.val Metric.isOpen_ball (hB_smooth k t)
          idx hz_img, block_mod_eq j.val m.isLt]
        simp [Nat.not_le.mpr hlt]
      have hidx_mod : idx.val % v = m.val := block_mod_eq j.val m.isLt
      have hidx_div : (⟨idx.val / v, (Nat.div_lt_iff_lt_mul hv).mpr idx.isLt⟩ : Fin ω) = j :=
        Fin.ext (block_div_eq (a := j.val) hv m.isLt)
      rw [hsplit, partialCoord_iterMultiTotalDeriv_on ω v hv m.val Metric.isOpen_ball
        (hB_smooth k m) idx hz_img, hidx_mod, hidx_div]
      simp only [le_refl, ↓reduceIte, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self,
        iterMultiTotalDeriv_zero, hB_pos_eq k m hm_pos]
      have htail_match :
          ∑ t ∈ Finset.univ.filter (fun t : Fin v ↦ m.val < t.val),
            partialCoord idx (iterMultiTotalDeriv ω v t.val
              (fun u ↦ B k t (multiOutputProj ω v hv u))) z =
          ∑ t ∈ Finset.univ.filter (fun t : Fin v ↦ m.val < t.val),
            (Nat.choose t.val m.val : ℝ) *
              iterMultiTotalDeriv ω v (t.val - m.val)
                (fun w ↦ partialCoord j (Bstep k t) (multiOutputProj ω v hv w)) z := by
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        have hmt : m.val < t.val := (Finset.mem_filter.mp ht).2
        rw [partialCoord_iterMultiTotalDeriv_on ω v hv t.val Metric.isOpen_ball (hB_smooth k t)
          idx hz_img, hidx_mod, hidx_div]
        simp only [le_of_lt hmt, ↓reduceIte]
        congr 1
        have hev_b : (fun w ↦ partialCoord j (B k t) (multiOutputProj ω v hv w)) =ᶠ[𝓝 z]
            fun w ↦ partialCoord j (Bstep k t) (multiOutputProj ω v hv w) := by
          filter_upwards with w
          rw [hB_pos_eq k t (by omega)]
        exact (iterMultiTotalDeriv_congr_eventuallyEq (t.val - m.val) hev_b).eq_of_nhds
      rw [htail_match]
      dsimp only [z]
      rw [multiOutputProj_shiftedMultiSectionEmbed, hBstep_grad k m hm_pos j y hy]
      dsimp only [idx]
      ring
    have hq_ind : ∀ (d : ℕ) (i : Fin ω) (m : Fin v), 0 < m.val → v - 1 - d ≤ m.val →
        ∀ z ∈ Ω, partialCoord ⟨v * i.val + m.val, block_offset_lt i.isLt m.isLt⟩ q z = 0 := by
      intro d; induction d with
      | zero =>
        intro i m hm_pos _hm_ge z hz
        let idx : Fin (ω * v) := ⟨v * i.val + m.val, block_offset_lt i.isLt m.isLt⟩
        have hsec_zero : ∀ w ∈ Ω, ∀ j : Fin (ω * v), 0 < j.val % v →
            partialCoord j (partialCoord idx q) w = 0 := by
          intro w hw j hj_pos
          rw [← secondPartialCoord_def,
            secondPartialCoord_comm_local Metric.isOpen_ball hq_smooth hw]
          have hPH_w := hq_PH w hw idx j
          have hnot : ¬ idx.val % v + j.val % v < v := by
            rw [block_mod_eq i.val m.isLt]; omega
          simp only [hnot, ↓reduceDIte] at hPH_w
          exact hPH_w
        rw [eq_on_shiftedMultiSection_of_partialCoord_pos_zero hv hρ
          (contDiffOn_partialCoord_loc Metric.isOpen_ball hq_smooth idx) hsec_zero hz]
        exact hq_sec_deriv i m hm_pos (multiOutputProj ω v hv z) (himg ⟨z, hz, rfl⟩)
      | succ d ih =>
        intro i m hm_pos hm_ge z hz
        by_cases hm_old : v - 1 - d ≤ m.val
        · exact ih i m hm_pos hm_old z hz
        · let idx : Fin (ω * v) := ⟨v * i.val + m.val, block_offset_lt i.isLt m.isLt⟩
          have hsec_zero : ∀ w ∈ Ω, ∀ j : Fin (ω * v), 0 < j.val % v →
              partialCoord j (partialCoord idx q) w = 0 := by
            intro w hw j hj_pos
            rw [← secondPartialCoord_def,
              secondPartialCoord_comm_local Metric.isOpen_ball hq_smooth hw]
            have hPH_w := hq_PH w hw idx j
            split_ifs at hPH_w ⊢ with hsum
            · have hmod_idx : idx.val % v = m.val := block_mod_eq i.val m.isLt
              let m₁ : Fin v := ⟨idx.val % v + j.val % v, hsum⟩
              let b₁ : Fin ω := ⟨j.val / v, (Nat.div_lt_iff_lt_mul hv).mpr j.isLt⟩
              have hev_sum : partialCoord ⟨v * b₁.val + m₁.val, block_offset_lt b₁.isLt m₁.isLt⟩ q
                  =ᶠ[𝓝 w] fun _ ↦ (0 : ℝ) := by
                filter_upwards [Metric.isOpen_ball.mem_nhds hw] with u hu
                exact ih b₁ m₁ (by dsimp [m₁]; omega) (by dsimp [m₁]; rw [hmod_idx] at *; omega)
                  u hu
              have hsec0 : secondPartialCoord
                  ⟨v * (idx.val / v), block_start_lt hv ((Nat.div_lt_iff_lt_mul hv).mpr idx.isLt)⟩
                  ⟨v * b₁.val + m₁.val, block_offset_lt b₁.isLt m₁.isLt⟩ q w = 0 := by
                rw [secondPartialCoord_def, partialCoord_def, hev_sum.fderiv_eq, fderiv_const_apply]
                simp
              have hb₁_eq : ⟨v * b₁.val + m₁.val, block_offset_lt b₁.isLt m₁.isLt⟩ =
                  (⟨v * (j.val / v) + (idx.val % v + j.val % v),
                    block_offset_lt ((Nat.div_lt_iff_lt_mul hv).mpr j.isLt) hsum⟩ :
                    Fin (ω * v)) := by
                ext; rfl
              rw [hPH_w, ← hb₁_eq, hsec0, mul_zero]
            · exact hPH_w
          rw [eq_on_shiftedMultiSection_of_partialCoord_pos_zero hv hρ
            (contDiffOn_partialCoord_loc Metric.isOpen_ball hq_smooth idx) hsec_zero hz]
          exact hq_sec_deriv i m hm_pos (multiOutputProj ω v hv z) (himg ⟨z, hz, rfl⟩)
    have hq0 : q x = 0 := by
      rw [eq_on_shiftedMultiSection_of_partialCoord_pos_zero hv hρ hq_smooth ?_ hx]
      · exact hq_sec (multiOutputProj ω v hv x) (himg ⟨x, hx, rfl⟩)
      · intro z hz idx hmod_pos
        let i : Fin ω := ⟨idx.val / v, (Nat.div_lt_iff_lt_mul hv).mpr idx.isLt⟩
        let m : Fin v := ⟨idx.val % v, Nat.mod_lt idx.val hv⟩
        have hidx_eq : idx = ⟨v * i.val + m.val, block_offset_lt i.isLt m.isLt⟩ := by
          ext; exact (Nat.div_add_mod idx.val v).symm
        rw [hidx_eq]
        exact hq_ind (v - 1) i m hmod_pos (by omega) z hz
    exact sub_eq_zero.mp hq0
  · have hω0 : ω = 0 := by omega
    subst hω0
    exact ⟨fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k⟩

end Papers.arxiv_2608_18804
