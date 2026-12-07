module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Służalec, Marcin Łoś, Askold Vilkha,
   Maciej Paszyński, "Python library supporting Discrete Variational Formulations and training
   solutions with Collocation-based Robust Variational Physics Informed Neural Networks
   (DVF-CRVPINN)", arXiv:2604.15398 (v1), https://arxiv.org/abs/2604.15398v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_15398.DiscreteDivImage
import Papers.arxiv_2604_15398.DiscreteBoundaryLifting
import Papers.arxiv_2604_15398.DiscreteBoundaryLayerAssembly
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Mesh-Uniform Discrete Babuška–Aziz Inequality and Divergence Lifting

This module establishes the mesh-uniform discrete inf-sup theory for the velocity–pressure
divergence pair $(V_h, P_h)$ on the $2\mathrm{D}$ uniform collocation grid $\Omega_h$:

1. Elimination of right- and top-edge pressure values via `edgeLift` (`DiscreteBoundaryLifting`)
   for $N \ge 2$, reducing any $p \in P_h$ to a zero-mean interior pressure $q_1 \in P_h$
   vanishing on $\partial\Omega_h$ with $\|q_1\|_h \le 3 \|p\|_h$.
2. Exact divergence lifting for $N \in \{1, 2, 3\}$ together with the spectral discrete Neumann
   Poisson velocity potential and four-edge boundary-layer curl correctors
   `interiorSpectralLift` (`DiscreteBoundaryLayerAssembly`) for $N \ge 4$, yielding the
   mesh-uniform right-inverse bound $\|\bm{v}_h\|_{V_h} \le 4000000 \|q_h\|_h$.
3. Proof of bounded divergence lifting (`exists_divH_eq_and_gradNorm_le`), unique orthogonal
   complement lifting onto $(\ker \mathrm{div}_h)^\perp$
   (`existsUnique_divH_ortho_and_gradNorm_le`), and the mesh-uniform discrete Babuška–Aziz
   inf-sup inequality with explicit constant $\beta = 1 / 4000000 > 0$
   (`babuskaAziz_infSup_explicit`, `exists_discreteBabuskaAziz_const`).

## Main declarations

* `Papers.arxiv_2604_15398.babuskaAziz_infSup_explicit`,
  `Papers.arxiv_2604_15398.exists_discreteBabuskaAziz_const`: mesh-uniform discrete
  Babuška–Aziz inequality (`lem:babuska-aziz`).
* `Papers.arxiv_2604_15398.exists_divH_eq_and_gradNorm_le`,
  `Papers.arxiv_2604_15398.existsUnique_divH_ortho_and_gradNorm_le`: bounded velocity lifting of
  prescribed discrete divergence in $P_h$ and its unique lift in $(\ker \mathrm{div}_h)^\perp$
  (`lem:div-bound`).

## Source correspondence

Corresponds to Section 3 (`paper.tex`, `arXiv:2604.15398v1`):
* `\label{lem:babuska-aziz}`: `babuskaAziz_infSup_explicit`, `exists_discreteBabuskaAziz_const`.
* `\label{lem:div-bound}`: `exists_divH_eq_and_gradNorm_le`,
  `existsUnique_divH_ortho_and_gradNorm_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators RealInnerProductSpace
open NumericalAnalysis

namespace Papers.arxiv_2604_15398

/-! ### 1. Interior Pressure Reduction for $N \ge 2$ -/

private def interiorReducedPressure {N : ℕ} [NeZero N] (hN : 2 ≤ N) (p : Ph N) : Ph N :=
  ⟨p.val - divH N (edgeLift hN p),
    Submodule.sub_mem _ p.mem (divH_mem_PhSubmodule _)⟩

private lemma interiorReducedPressure_eq_zero_of_bd {N : ℕ} [NeZero N] (hN : 2 ≤ N) (p : Ph N)
    {pt : GridPoint N} (hpt : isBoundaryPoint pt) :
    (interiorReducedPressure hN p).val pt = 0 := by
  dsimp only [interiorReducedPressure]
  rw [DiscreteL2Space.sub_apply]
  have hpt' := hpt
  rw [isBoundaryPoint_iff] at hpt'
  rcases hpt' with hi0 | hiN | hj0 | hjN
  · rw [p.mem.1 pt (Or.inl hi0), (divH_mem_PhSubmodule _).1 pt (Or.inl hi0), sub_self]
  · by_cases hj0' : pt.2.1 = 0
    · rw [p.mem.1 pt (Or.inr (Or.inl hj0')),
        (divH_mem_PhSubmodule _).1 pt (Or.inr (Or.inl hj0')), sub_self]
    · by_cases hjN' : pt.2.1 = N
      · rw [p.mem.1 pt (Or.inr (Or.inr ⟨hiN, hjN'⟩)),
          (divH_mem_PhSubmodule _).1 pt (Or.inr (Or.inr ⟨hiN, hjN'⟩)), sub_self]
      · rw [divH_edgeLift_boundary hN p hpt, sub_self]
  · rw [p.mem.1 pt (Or.inr (Or.inl hj0)),
      (divH_mem_PhSubmodule _).1 pt (Or.inr (Or.inl hj0)), sub_self]
  · by_cases hi0' : pt.1.1 = 0
    · rw [p.mem.1 pt (Or.inl hi0'), (divH_mem_PhSubmodule _).1 pt (Or.inl hi0'), sub_self]
    · by_cases hiN' : pt.1.1 = N
      · rw [p.mem.1 pt (Or.inr (Or.inr ⟨hiN', hjN⟩)),
          (divH_mem_PhSubmodule _).1 pt (Or.inr (Or.inr ⟨hiN', hjN⟩)), sub_self]
      · rw [divH_edgeLift_boundary hN p hpt, sub_self]

private lemma norm_interiorReducedPressure_le {N : ℕ} [NeZero N] (hN : 2 ≤ N) (p : Ph N) :
    ‖interiorReducedPressure hN p‖ ≤ 3 * ‖p‖ := by
  have hdiv : ‖divH N (edgeLift hN p)‖ ≤ 2 * ‖p‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity)]
    have h4 := norm_divH_edgeLift_sq_le hN p
    nlinarith [sq_nonneg ‖p‖]
  rw [Ph.norm_eq]
  change ‖p.val - divH N (edgeLift hN p)‖ ≤ 3 * ‖p‖
  calc ‖p.val - divH N (edgeLift hN p)‖
      ≤ ‖p.val‖ + ‖divH N (edgeLift hN p)‖ := norm_sub_le _ _
    _ = ‖p‖ + ‖divH N (edgeLift hN p)‖ := by rw [← Ph.norm_eq p]
    _ ≤ 3 * ‖p‖ := by linarith

/-! ### 2. Mesh-Uniform Divergence Lifting and Discrete Babuška–Aziz Inequality -/

/-- Bounded velocity right inverse (`lem:div-bound`, `paper.tex:664-675`): for every $N \ge 1$ and
every discrete pressure $q_h \in P_h$, there exists $\bm{v}_h \in V_h$ satisfying
$\mathrm{div}_h \bm{v}_h = q_h$ and $\|\bm{v}_h\|_{V_h} \le \beta^{-1} \|q_h\|_h$ with
mesh-independent constant $\beta^{-1} = 4000000$. -/
theorem exists_divH_eq_and_gradNorm_le {N : ℕ} [NeZero N] (q : Ph N) :
    ∃ v : Vh N, divH N v = q.val ∧ ‖v‖ ≤ (1 / 4000000 : ℝ)⁻¹ * ‖q‖ := by
  by_cases hN4 : 4 ≤ N
  · let u_edge := edgeLift (by omega : 2 ≤ N) q
    let q₁ := interiorReducedPressure (by omega : 2 ≤ N) q
    let u_int := interiorSpectralLift hN4 q₁
    have hq₁_bd : ∀ pt : GridPoint N, isBoundaryPoint pt → q₁.val pt = 0 :=
      fun _ hpt ↦ interiorReducedPressure_eq_zero_of_bd (by omega) q hpt
    refine ⟨u_edge + u_int, ?_, ?_⟩
    · rw [map_add, divH_interiorSpectralLift hN4 q₁ hq₁_bd]
      dsimp only [q₁, interiorReducedPressure]
      exact add_sub_cancel _ _
    · have hedge_le : ‖u_edge‖ ≤ (5 / 2 : ℝ) * ‖q‖ := by
        rw [← sq_le_sq₀ (norm_nonneg _) (by positivity)]
        have h6 := norm_edgeLift_sq_le (by omega : 2 ≤ N) q
        nlinarith [sq_nonneg ‖q‖]
      have hq₁_le : ‖q₁‖ ≤ 3 * ‖q‖ := norm_interiorReducedPressure_le (by omega) q
      have hint_le : ‖u_int‖ ≤ 1300000 * ‖q₁‖ := norm_interiorSpectralLift_le hN4 q₁ hq₁_bd
      calc ‖u_edge + u_int‖ ≤ ‖u_edge‖ + ‖u_int‖ := norm_add_le _ _
        _ ≤ (5 / 2 : ℝ) * ‖q‖ + 1300000 * (3 * ‖q‖) := by linarith [norm_nonneg q]
        _ ≤ (1 / 4000000 : ℝ)⁻¹ * ‖q‖ := by norm_num; linarith [norm_nonneg q]
  · have hN_cases : N = 1 ∨ N = 2 ∨ N = 3 := by
      have hne := NeZero.ne N
      omega
    rcases hN_cases with rfl | rfl | rfl
    · have hq0 : q = 0 := Ph_eq_zero_of_N_eq_one q
      refine ⟨0, ?_, ?_⟩
      · simp [hq0]
      · simp [hq0]
    · refine ⟨edgeLift (by omega : 2 ≤ 2) q, divH_edgeLift_eq_of_N_eq_two q, ?_⟩
      have hedge_le : ‖edgeLift (by omega : 2 ≤ 2) q‖ ≤ (5 / 2 : ℝ) * ‖q‖ := by
        rw [← sq_le_sq₀ (norm_nonneg _) (by positivity)]
        have h6 := norm_edgeLift_sq_le (by omega : 2 ≤ 2) q
        nlinarith [sq_nonneg ‖q‖]
      calc ‖edgeLift (by omega : 2 ≤ 2) q‖ ≤ (5 / 2 : ℝ) * ‖q‖ := hedge_le
        _ ≤ (1 / 4000000 : ℝ)⁻¹ * ‖q‖ := by norm_num; linarith [norm_nonneg q]
    · obtain ⟨v, hv_div, hv_norm⟩ := exists_divH_eq_of_N_eq_three q
      refine ⟨v, hv_div, hv_norm.trans ?_⟩
      norm_num
      linarith [norm_nonneg q]

/-- Orthogonal-complement divergence lifting (`lem:div-bound`, `paper.tex:677-728`): for every
$N \ge 1$ and $q_h \in P_h$, there exists a unique $\bm{v}_h \in (\ker \mathrm{div}_h)^\perp$
satisfying $\mathrm{div}_h \bm{v}_h = q_h$, and it obeys
$\|\bm{v}_h\|_{V_h} \le 4000000 \|q_h\|_h$. -/
theorem existsUnique_divH_ortho_and_gradNorm_le {N : ℕ} [NeZero N] (q : Ph N) :
    (∃! v : Vh N, v ∈ (LinearMap.ker (divH N))ᗮ ∧ divH N v = q.val) ∧
      ∀ v : Vh N, v ∈ (LinearMap.ker (divH N))ᗮ → divH N v = q.val →
        ‖v‖ ≤ (1 / 4000000 : ℝ)⁻¹ * ‖q‖ := by
  let K : Submodule ℝ (Vh N) := LinearMap.ker (divH N)
  have : CompleteSpace K := FiniteDimensional.completeSpace ℝ K
  have : K.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace K
  obtain ⟨v₀, hv₀_div, hv₀_norm⟩ := exists_divH_eq_and_gradNorm_le q
  let v : Vh N := v₀ - K.starProjection v₀
  have hv_mem : v ∈ Kᗮ := Submodule.sub_starProjection_mem_orthogonal v₀
  have hv_div : divH N v = q.val := by
    have hk : divH N (K.starProjection v₀) = 0 :=
      LinearMap.mem_ker.mp (Submodule.starProjection_apply_mem K v₀)
    dsimp only [v]
    rw [map_sub, hv₀_div, hk, sub_zero]
  have hv_norm : ‖v‖ ≤ (1 / 4000000 : ℝ)⁻¹ * ‖q‖ := by
    have hv_eq : v = Kᗮ.starProjection v₀ := (Submodule.starProjection_orthogonal_val v₀).symm
    rw [hv_eq]
    exact (Submodule.norm_starProjection_apply_le Kᗮ v₀).trans hv₀_norm
  have hv_uniq : ∀ w : Vh N, w ∈ Kᗮ → divH N w = q.val → w = v := by
    intro w hw_mem hw_div
    have hdiff_ker : w - v ∈ K := by
      rw [LinearMap.mem_ker, map_sub, hw_div, hv_div, sub_self]
    have hdiff_orth : w - v ∈ Kᗮ := Kᗮ.sub_mem hw_mem hv_mem
    have hinner0 : ⟪w - v, w - v⟫ = 0 :=
      (Submodule.mem_orthogonal K (w - v)).mp hdiff_orth _ hdiff_ker
    rw [inner_self_eq_zero, sub_eq_zero] at hinner0
    exact hinner0
  refine ⟨⟨v, ⟨hv_mem, hv_div⟩, fun w hw ↦ hv_uniq w hw.1 hw.2⟩, fun w hw_mem hw_div ↦ ?_⟩
  rw [hv_uniq w hw_mem hw_div]
  exact hv_norm

private lemma divH_sup_bddAbove {N : ℕ} [NeZero N] (p : Ph N) :
    BddAbove {r : ℝ | ∃ u : Vh N, u ≠ 0 ∧ r = ⟪divH N u, p.val⟫ / ‖u‖} := by
  refine ⟨2 * ‖p‖, ?_⟩
  rintro r ⟨u, hu0, rfl⟩
  have hunorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  rw [div_le_iff₀ hunorm_pos]
  have hcs := abs_real_inner_le_norm (divH N u) p.val
  have h1 : ⟪divH N u, p.val⟫ ≤ ‖divH N u‖ * ‖p.val‖ := (abs_le.mp hcs).2
  have hdiv_sq : ‖divH N u‖ ^ 2 ≤ 4 * ‖u‖ ^ 2 := by
    rw [divH_apply, ← real_inner_self_eq_norm_sq, real_inner_add_add_self,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      ← norm_diffXPos_eq_norm_diffXNeg, ← norm_diffYPos_eq_norm_diffYNeg,
      Vh.norm_sq_eq, norm_D0h_eq_gradNorm, norm_D0h_eq_gradNorm, gradNorm_sq, gradNorm_sq,
      gradInner_self_eq_norm_sq, gradInner_self_eq_norm_sq]
    have habs : 2 * ⟪diffXNeg N u.x.val, diffYNeg N u.y.val⟫ ≤
        ‖diffXNeg N u.x.val‖ ^ 2 + ‖diffYNeg N u.y.val‖ ^ 2 := by
      have hcs2 := (abs_le.mp (abs_real_inner_le_norm (diffXNeg N u.x.val) (diffYNeg N u.y.val))).2
      nlinarith [sq_nonneg (‖diffXNeg N u.x.val‖ - ‖diffYNeg N u.y.val‖)]
    rw [← norm_diffXPos_eq_norm_diffXNeg, ← norm_diffYPos_eq_norm_diffYNeg] at habs
    have hnonneg1 : 0 ≤ ‖diffYPos N u.x.val‖ ^ 2 := sq_nonneg _
    have hnonneg2 : 0 ≤ ‖diffXPos N u.y.val‖ ^ 2 := sq_nonneg _
    nlinarith [sq_nonneg ‖diffXPos N u.x.val‖, sq_nonneg ‖diffYPos N u.y.val‖]
  have hdiv_le : ‖divH N u‖ ≤ 2 * ‖u‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity)]
    nlinarith [sq_nonneg ‖u‖]
  rw [← Ph.norm_eq p] at h1
  nlinarith [norm_nonneg p]

/-- Explicit mesh-uniform discrete Babuška–Aziz inf-sup inequality (`lem:babuska-aziz`,
`paper.tex:649-662`) with constant $\beta = 1 / 4000000 > 0$. -/
theorem babuskaAziz_infSup_explicit {N : ℕ} [NeZero N] (p : Ph N) :
    (1 / 4000000 : ℝ) * ‖p‖ ≤
      sSup {r : ℝ | ∃ u : Vh N, u ≠ 0 ∧ r = ⟪divH N u, p.val⟫ / ‖u‖} := by
  by_cases hp0 : p = 0
  · subst hp0
    simp only [norm_zero, mul_zero]
    by_cases hN2 : 2 ≤ N
    · let bumpVal : GridPoint N → ℝ := fun pt ↦
        if pt = (⟨1, by omega⟩, ⟨1, by omega⟩) then 1 else 0
      have hbump_mem : (⟨bumpVal⟩ : Dh N) ∈ D0hSubmodule N := by
        intro ⟨i, j⟩ hbd
        rw [isBoundaryPoint_iff] at hbd
        simp only [bumpVal, DiscreteL2Space.mk_apply]
        split_ifs with h
        · have hi := congrArg (fun q : GridPoint N ↦ q.1.1) h
          have hj := congrArg (fun q : GridPoint N ↦ q.2.1) h
          dsimp only at hi hj hbd
          omega
        · rfl
      let u₀ : Vh N := ⟨⟨⟨bumpVal⟩, hbump_mem⟩, 0⟩
      have hu₀_ne : u₀ ≠ 0 := by
        intro h
        have hval := congrArg (fun u : Vh N ↦ u.x.val (⟨1, by omega⟩, ⟨1, by omega⟩)) h
        simp [u₀, bumpVal] at hval
      refine le_csSup (divH_sup_bddAbove 0) ⟨u₀, hu₀_ne, ?_⟩
      simp
    · have hN1 : N = 1 := by have := NeZero.ne N; omega
      subst hN1
      have hempty : {r : ℝ | ∃ u : Vh 1, u ≠ 0 ∧ r = ⟪divH 1 u, (0 : Ph 1).val⟫ / ‖u‖} = ∅ := by
        ext r
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
        intro u hu0 _
        apply hu0
        ext1
        · ext ⟨i, j⟩
          have hbd : isBoundaryPoint (i, j) := by rw [isBoundaryPoint_iff]; omega
          exact u.x.mem (i, j) hbd
        · ext ⟨i, j⟩
          have hbd : isBoundaryPoint (i, j) := by rw [isBoundaryPoint_iff]; omega
          exact u.y.mem (i, j) hbd
      rw [hempty, Real.sSup_empty]
  · obtain ⟨v, hdiv_v, hv_norm⟩ := exists_divH_eq_and_gradNorm_le p
    have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp0
    have hv_ne : v ≠ 0 := by
      intro hv0
      apply hp0
      ext1
      rw [← hdiv_v, hv0, map_zero, Ph.val_zero]
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    have hmem : ⟪divH N v, p.val⟫ / ‖v‖ ∈
        {r : ℝ | ∃ u : Vh N, u ≠ 0 ∧ r = ⟪divH N u, p.val⟫ / ‖u‖} :=
      ⟨v, hv_ne, rfl⟩
    have hle_sup := le_csSup (divH_sup_bddAbove p) hmem
    rw [hdiv_v, real_inner_self_eq_norm_sq, ← Ph.norm_eq p] at hle_sup
    have hv_le : ‖v‖ ≤ 4000000 * ‖p‖ := by norm_num at hv_norm; exact hv_norm
    have hlower : (1 / 4000000 : ℝ) * ‖p‖ ≤ ‖p‖ ^ 2 / ‖v‖ := by
      rw [le_div_iff₀ hv_pos]
      nlinarith [sq_nonneg ‖p‖]
    exact hlower.trans hle_sup

/-- Mesh-uniform discrete Babuška–Aziz inf-sup inequality (`lem:babuska-aziz`,
`paper.tex:649-662`): there exists a mesh-independent constant $\beta > 0$ such that
$\sup_{\bm{u}_h \in V_h \setminus \{0\}}
  \frac{(\mathrm{div}_h \bm{u}_h, p_h)_h}{\|\bm{u}_h\|_{\nabla,h}} \ge \beta \|p_h\|_h$
for all $N \ge 1$ and all $p_h \in P_h$. -/
theorem exists_discreteBabuskaAziz_const :
    ∃ β : ℝ, 0 < β ∧ ∀ (N : ℕ) [NeZero N] (p : Ph N),
      β * ‖p‖ ≤ sSup {r : ℝ | ∃ u : Vh N, u ≠ 0 ∧ r = ⟪divH N u, p.val⟫ / ‖u‖} :=
  ⟨1 / 4000000, by norm_num, fun _ _ p ↦ babuskaAziz_infSup_explicit p⟩

end Papers.arxiv_2604_15398
