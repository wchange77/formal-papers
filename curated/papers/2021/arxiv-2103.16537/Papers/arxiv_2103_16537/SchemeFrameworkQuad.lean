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

public import Papers.arxiv_2103_16537.SchemeFrameworkDu

/-!
# Quadratic $D(u^2)$-Based Monotone HJB Schemes

Algebraic equivalence, causal DAG existence and uniqueness, pointwise domination over the $Du$-based
scheme, zero-region exactness, and inflow boundary vanishing for both $u$-interpolated and
$v = u^2$-interpolated $D(u^2)$-based HJB schemes.

## Main declarations

* `Papers.arxiv_2103_16537.duSqSchemeOp`, `duSqSchemeOp_eq_zero_iff`: quadratic residual operator
  and $-F(\alpha)^2 + G(\alpha)^2$ factorisation equivalence with `duSqSchemeRhs`.
* `Papers.arxiv_2103_16537.quadSqrtInterp`, `duSqSweepOp`,
  `exists_unique_duSqSchemeSolution_of_causal`, `exists_unique_duSqSchemeSolution_of_quadInterp`:
  causal DAG existence, uniqueness, and uniform $L^\infty$ bounds for both direct and
  $v = u^2$-interpolated $D(u^2)$ schemes.
* `Papers.arxiv_2103_16537.duSqScheme_ge_duScheme_of_causal`,
  `duSqScheme_eq_zero_of_forcing_zero_below`, `duSqScheme_inflowBoundary_zero`,
  `duSqScheme_quadInterp_inflowBoundary_zero`: comparison with the $Du$ scheme, exact zero-region
  vanishing, and inflow boundary attainment.

## Source correspondence

* `chapters/dphjb.tex`: `\label{sec:implicit}`, `\label{eq:g2}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_16537

open Filter InnerProductSpace Metric Set Topology
open scoped ENNReal Gradient NNReal

/-! ### Section 1: Quadratic Residual Equivalence and $v = u^2$ Square-Root Interpolation -/

/-- Quadratic $D(u^2)$-scheme residual operator
$S_h(x, t, u) = \sup_{\alpha \in A} ((g_h(x, \alpha, u)^2 - t^2) / (2 t h) +
f(x) \sqrt{\alpha_1 \alpha_2})$. -/
def duSqSchemeOp (A : Set (EuclideanSpace ℝ (Fin 2))) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (g : InterpFamily) (N : ℕ) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  sSup ((fun α ↦ ((g N x α u) ^ 2 - t ^ 2) / (2 * t * gridStep N) +
    f x * Real.sqrt (α 0 * α 1)) '' A)

/-- Definitional unfolding of `duSqSchemeOp`. -/
theorem duSqSchemeOp_def (A : Set (EuclideanSpace ℝ (Fin 2))) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (g : InterpFamily) (N : ℕ) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    duSqSchemeOp A f g N x t u =
      sSup ((fun α ↦ ((g N x α u) ^ 2 - t ^ 2) / (2 * t * gridStep N) +
        f x * Real.sqrt (α 0 * α 1)) '' A) := by rfl

/-- Square-root pullback $g_h(x, \alpha, u) = \sqrt{\max(G_h(x, \alpha, u^2), 0)}$ of an
interpolation family $G$ acting on $v = u^2$. -/
def quadSqrtInterp (G : InterpFamily) : InterpFamily :=
  fun N x α u ↦ Real.sqrt (max (G N x α (fun z ↦ (u z) ^ 2)) 0)

/-- Definitional unfolding of `quadSqrtInterp`. -/
theorem quadSqrtInterp_def (G : InterpFamily) (N : ℕ) (x α : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    quadSqrtInterp G N x α u = Real.sqrt (max (G N x α (fun z ↦ (u z) ^ 2)) 0) := by rfl

theorem quadSqrtInterp_nonneg (G : InterpFamily) (N : ℕ) (x α : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    0 ≤ quadSqrtInterp G N x α u := by
  rw [quadSqrtInterp_def]; exact Real.sqrt_nonneg _

theorem quadSqrtInterp_sq_of_nonneg {A : Set (EuclideanSpace ℝ (Fin 2))} {G : InterpFamily}
    (hmono : IsMonotoneInterp A G) (hconst : IsConstPreservingInterp A G)
    {N : ℕ} (hN : 1 ≤ N) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ gridInterior N)
    {α : EuclideanSpace ℝ (Fin 2)} (hα : α ∈ A) (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    (quadSqrtInterp G N x α u) ^ 2 = G N x α (fun z ↦ (u z) ^ 2) := by
  have hG_nn : 0 ≤ G N x α (fun z ↦ (u z) ^ 2) := by
    rw [← isConstPreservingInterp_iff.mp hconst N hN x hx α hα 0]
    exact isMonotoneInterp_iff.mp hmono N hN x hx α hα _ _ fun z _ ↦ sq_nonneg (u z)
  rw [quadSqrtInterp_def, max_eq_left hG_nn, Real.sq_sqrt hG_nn]

theorem quadSqrtInterp_mono_nonneg {A : Set (EuclideanSpace ℝ (Fin 2))} {G : InterpFamily}
    (hmono : IsMonotoneInterp A G) {N : ℕ} (hN : 1 ≤ N)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ gridInterior N)
    {α : EuclideanSpace ℝ (Fin 2)} (hα : α ∈ A)
    {u v : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : ∀ y ∈ grid01 N, 0 ≤ u y)
    (huv : ∀ y ∈ grid01 N, u y ≤ v y) :
    quadSqrtInterp G N x α u ≤ quadSqrtInterp G N x α v := by
  rw [quadSqrtInterp_def, quadSqrtInterp_def]
  refine Real.sqrt_le_sqrt (max_le_max_right 0 ?_)
  exact isMonotoneInterp_iff.mp hmono N hN x hx α hα _ _ fun y hy ↦ by
    nlinarith [hu y hy, huv y hy]

private lemma duSq_term_le_bound {h fx gval : ℝ} (hh : 0 ≤ h) (hfx : 0 ≤ fx)
    {α : EuclideanSpace ℝ (Fin 2)} {Amax : ℝ} (hAmax : Real.sqrt (α 0 * α 1) ≤ Amax)
    {M : ℝ} (hM : 0 ≤ M) (hg : |gval| ≤ M) :
    h * fx * Real.sqrt (α 0 * α 1) +
      Real.sqrt (h ^ 2 * fx ^ 2 * (α 0 * α 1) + gval ^ 2) ≤
      2 * h * fx * Amax + M := by
  have hs_nn : 0 ≤ Real.sqrt (α 0 * α 1) := Real.sqrt_nonneg _
  have h1 : h * fx * Real.sqrt (α 0 * α 1) ≤ h * fx * Amax :=
    mul_le_mul_of_nonneg_left hAmax (mul_nonneg hh hfx)
  have hsq_le : h ^ 2 * fx ^ 2 * (α 0 * α 1) + gval ^ 2 ≤ (h * fx * Amax + M) ^ 2 := by
    have hprod : α 0 * α 1 ≤ Amax ^ 2 := by
      by_cases h0 : 0 ≤ α 0 * α 1
      · calc α 0 * α 1 = (Real.sqrt (α 0 * α 1)) ^ 2 := (Real.sq_sqrt h0).symm
          _ ≤ Amax ^ 2 := by nlinarith [hs_nn, hAmax]
      · nlinarith [sq_nonneg Amax]
    have hg2 : gval ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs gval]; nlinarith [abs_nonneg gval, hg]
    have h12 : h ^ 2 * fx ^ 2 * (α 0 * α 1) ≤ (h * fx * Amax) ^ 2 := by
      have : h ^ 2 * fx ^ 2 * (α 0 * α 1) ≤ h ^ 2 * fx ^ 2 * Amax ^ 2 :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
      linarith
    have hAmax_nn : 0 ≤ Amax := hs_nn.trans hAmax
    nlinarith [mul_nonneg (mul_nonneg hh hfx) hAmax_nn, hM]
  have h2 : Real.sqrt (h ^ 2 * fx ^ 2 * (α 0 * α 1) + gval ^ 2) ≤ h * fx * Amax + M := by
    refine (Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq ?_)
    have hAmax_nn : 0 ≤ Amax := hs_nn.trans hAmax
    nlinarith [mul_nonneg (mul_nonneg hh hfx) hAmax_nn, hM]
  linarith

theorem duSqSchemeRhs_bddAbove_of_abs_le {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : IsCompactDirectionSet A) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    {g : InterpFamily} {N : ℕ} {x : EuclideanSpace ℝ (Fin 2)}
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hg : ∀ α ∈ A, |g N x α u| ≤ M) (hfx : 0 ≤ f x) :
    BddAbove ((fun α ↦ gridStep N * f x * Real.sqrt (α 0 * α 1) +
      Real.sqrt ((gridStep N) ^ 2 * (f x) ^ 2 * (α 0 * α 1) + (g N x α u) ^ 2)) '' A) := by
  refine ⟨2 * gridStep N * f x * dirMaxGeomMean A + M, ?_⟩
  rintro _ ⟨α, hα, rfl⟩
  exact duSq_term_le_bound (gridStep_nonneg N) hfx (sqrt_mul_le_dirMaxGeomMean hA hα) hM (hg α hα)

/-- Quadratic $-F(\alpha)^2 + G(\alpha)^2$ factorisation equivalence between the singular $D(u^2)$
residual equation `duSqSchemeOp A f g N x t u = 0` and the explicit positive-branch update
`t = duSqSchemeRhs A f g N x u` for $t > 0$, $f(x) \ge 0$, and uniformly bounded $g$. -/
theorem duSqSchemeOp_eq_zero_iff {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : IsCompactDirectionSet A) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    {g : InterpFamily} {N : ℕ} (hN : 1 ≤ N) {x : EuclideanSpace ℝ (Fin 2)}
    {t : ℝ} (ht : 0 < t) (hfx : 0 ≤ f x) (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    {M : ℝ} (hM : 0 ≤ M) (hg_bd : ∀ α ∈ A, |g N x α u| ≤ M) :
    duSqSchemeOp A f g N x t u = 0 ↔ t = duSqSchemeRhs A f g N x u := by
  have hh : 0 < gridStep N := gridStep_pos hN
  set h := gridStep N
  set fx := f x
  let G : EuclideanSpace ℝ (Fin 2) → ℝ := fun α ↦
    Real.sqrt (h ^ 2 * fx ^ 2 * (α 0 * α 1) + (g N x α u) ^ 2)
  let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun α ↦
    t - h * fx * Real.sqrt (α 0 * α 1)
  let R : EuclideanSpace ℝ (Fin 2) → ℝ := fun α ↦
    h * fx * Real.sqrt (α 0 * α 1) + G α
  let S : EuclideanSpace ℝ (Fin 2) → ℝ := fun α ↦
    ((g N x α u) ^ 2 - t ^ 2) / (2 * t * h) + fx * Real.sqrt (α 0 * α 1)
  have hfactor : ∀ α ∈ A, 2 * t * h * S α = (F α + G α) * (R α - t) := by
    intro α hα
    have hnn := mem_nonnegQuadrant_iff.mp ((isCompactDirectionSet_iff.mp hA).1 |>
      fun hadm ↦ (isAdmissibleDirectionSet_iff.mp hadm).1 hα)
    have hrad_nn : 0 ≤ h ^ 2 * fx ^ 2 * (α 0 * α 1) + (g N x α u) ^ 2 := by
      have : 0 ≤ α 0 * α 1 := mul_nonneg hnn.1 hnn.2
      positivity
    have hGsq : (G α) ^ 2 = h ^ 2 * fx ^ 2 * (α 0 * α 1) + (g N x α u) ^ 2 :=
      Real.sq_sqrt hrad_nn
    have hs_sq : (Real.sqrt (α 0 * α 1)) ^ 2 = α 0 * α 1 :=
      Real.sq_sqrt (mul_nonneg hnn.1 hnn.2)
    have hS_mul : 2 * t * h * S α = (g N x α u) ^ 2 - t ^ 2 +
        2 * t * h * fx * Real.sqrt (α 0 * α 1) := by
      dsimp only [S]; field_simp [ht.ne', hh.ne']
    rw [hS_mul]
    have hfg : (F α + G α) * (R α - t) = (G α) ^ 2 - (F α) ^ 2 := by
      dsimp only [F, R]; ring
    rw [hfg, hGsq]
    dsimp only [F]
    calc (g N x α u) ^ 2 - t ^ 2 + 2 * t * h * fx * Real.sqrt (α 0 * α 1)
        = h ^ 2 * fx ^ 2 * (Real.sqrt (α 0 * α 1)) ^ 2 + (g N x α u) ^ 2 -
            (t - h * fx * Real.sqrt (α 0 * α 1)) ^ 2 := by ring
      _ = h ^ 2 * fx ^ 2 * (α 0 * α 1) + (g N x α u) ^ 2 -
            (t - h * fx * Real.sqrt (α 0 * α 1)) ^ 2 := by rw [hs_sq]
  have hsum_pos : ∀ α ∈ A, t ≤ F α + G α := by
    intro α hα
    have hnn := mem_nonnegQuadrant_iff.mp ((isAdmissibleDirectionSet_iff.mp
      (isCompactDirectionSet_iff.mp hA).1).1 hα)
    have hG_ge : h * fx * Real.sqrt (α 0 * α 1) ≤ G α := by
      have h1 : (h * fx * Real.sqrt (α 0 * α 1)) ^ 2 ≤
          h ^ 2 * fx ^ 2 * (α 0 * α 1) + (g N x α u) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hnn.1 hnn.2)]
        linarith [sq_nonneg (g N x α u)]
      refine (Real.sqrt_sq (by positivity : 0 ≤ h * fx * Real.sqrt (α 0 * α 1))).symm.trans_le
        (Real.sqrt_le_sqrt h1)
    dsimp only [F]; linarith
  have hsum_bdd : ∃ K > 0, ∀ α ∈ A, F α + G α ≤ K := by
    refine ⟨t + 2 * h * fx * dirMaxGeomMean A + M + 1, by
      have := dirMaxGeomMean_nonneg hA; positivity, fun α hα ↦ ?_⟩
    have hR := duSq_term_le_bound hh.le hfx (sqrt_mul_le_dirMaxGeomMean hA hα) hM (hg_bd α hα)
    dsimp only [F, G]
    have hterm_nn : 0 ≤ h * fx * Real.sqrt (α 0 * α 1) := by positivity
    linarith
  obtain ⟨K, hK_pos, hK⟩ := hsum_bdd
  have hbdd_R : BddAbove (R '' A) :=
    duSqSchemeRhs_bddAbove_of_abs_le hA f u hM hg_bd hfx
  have hbdd_S : BddAbove (S '' A) := by
    refine ⟨((M ^ 2 - t ^ 2) / (2 * t * h)) + fx * dirMaxGeomMean A, ?_⟩
    rintro _ ⟨α, hα, rfl⟩
    dsimp only [S]
    have hg2 : (g N x α u) ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs (g N x α u)]; nlinarith [abs_nonneg (g N x α u), hg_bd α hα]
    have h1 : ((g N x α u) ^ 2 - t ^ 2) / (2 * t * h) ≤ (M ^ 2 - t ^ 2) / (2 * t * h) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have h2 : fx * Real.sqrt (α 0 * α 1) ≤ fx * dirMaxGeomMean A :=
      mul_le_mul_of_nonneg_left (sqrt_mul_le_dirMaxGeomMean hA hα) hfx
    linarith
  have hne_R : (R '' A).Nonempty := hA.nonempty.image R
  have hne_S : (S '' A).Nonempty := hA.nonempty.image S
  rw [duSqSchemeOp_def, duSqSchemeRhs_def]
  change sSup (S '' A) = 0 ↔ t = sSup (R '' A)
  constructor
  · intro hS0
    have hR_le : sSup (R '' A) ≤ t := by
      refine csSup_le hne_R ?_
      rintro _ ⟨α, hα, rfl⟩
      have hSle : S α ≤ 0 := hS0 ▸ le_csSup hbdd_S ⟨α, hα, rfl⟩
      have hmul : (F α + G α) * (R α - t) ≤ 0 := by
        rw [← hfactor α hα]
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hSle
      have hFG : 0 < F α + G α := ht.trans_le (hsum_pos α hα)
      nlinarith
    have ht_le : t ≤ sSup (R '' A) := by
      by_contra! hlt
      set δ := t - sSup (R '' A)
      have hδ : 0 < δ := sub_pos.mpr hlt
      have hS_neg : sSup (S '' A) ≤ -(t * δ) / (2 * t * h) := by
        refine csSup_le hne_S ?_
        rintro _ ⟨α, hα, rfl⟩
        have hRle : R α ≤ sSup (R '' A) := le_csSup hbdd_R ⟨α, hα, rfl⟩
        have hmul : 2 * t * h * S α ≤ -(t * δ) := by
          rw [hfactor α hα]
          have h1 : R α - t ≤ -δ := by dsimp [δ]; linarith
          nlinarith [hsum_pos α hα]
        rw [le_div_iff₀ (by positivity : 0 < 2 * t * h)]
        linarith
      have hneg : -(t * δ) / (2 * t * h) < 0 :=
        div_neg_of_neg_of_pos (by nlinarith) (by positivity)
      linarith
    exact le_antisymm ht_le hR_le
  · intro ht_eq
    have hS_le : sSup (S '' A) ≤ 0 := by
      refine csSup_le hne_S ?_
      rintro _ ⟨α, hα, rfl⟩
      have hRle : R α ≤ t := ht_eq ▸ le_csSup hbdd_R ⟨α, hα, rfl⟩
      have hmul : 2 * t * h * S α ≤ 0 := by
        rw [hfactor α hα]
        exact mul_nonpos_of_nonneg_of_nonpos (ht.le.trans (hsum_pos α hα)) (sub_nonpos.mpr hRle)
      nlinarith [mul_pos ht hh]
    have h0_le : 0 ≤ sSup (S '' A) := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hlt : t - (2 * t * h * ε / K) < sSup (R '' A) := by
        rw [← ht_eq]; linarith [div_pos (show 0 < 2 * t * h * ε by positivity) hK_pos]
      obtain ⟨_, ⟨α, hα, rfl⟩, hα_gt⟩ := exists_lt_of_lt_csSup hne_R hlt
      have hSle : S α ≤ sSup (S '' A) := le_csSup hbdd_S ⟨α, hα, rfl⟩
      have hmul : -(2 * t * h * ε) ≤ 2 * t * h * S α := by
        rw [hfactor α hα]
        by_cases hsign : R α - t ≤ 0
        · have h1 : -(2 * t * h * ε / K) ≤ R α - t := by linarith
          have h2 : K * (-(2 * t * h * ε / K)) ≤ K * (R α - t) :=
            mul_le_mul_of_nonneg_left h1 hK_pos.le
          have h3 : K * (-(2 * t * h * ε / K)) = -(2 * t * h * ε) := by
            field_simp [hK_pos.ne']
          have h4 : K * (R α - t) ≤ (F α + G α) * (R α - t) := by
            nlinarith [hK α hα]
          linarith
        · have hFG : 0 ≤ F α + G α := ht.le.trans (hsum_pos α hα)
          have hpos : 0 ≤ (F α + G α) * (R α - t) := mul_nonneg hFG (le_of_not_ge hsign)
          nlinarith [show 0 < 2 * t * h * ε by positivity]
      nlinarith [show 0 < 2 * t * h by positivity]
    exact le_antisymm hS_le h0_le

/-! ### Section 2: Causal DAG Existence, Uniqueness, Comparison, and Zero-Region Exactness -/

/-- Single-sweep update operator for the $D(u^2)$-based scheme. -/
def duSqSweepOp (A : Set (EuclideanSpace ℝ (Fin 2))) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (g : InterpFamily) (N : ℕ) (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  @ite ℝ (x ∈ gridInterior N) (Classical.propDecidable _) (duSqSchemeRhs A f g N x u) 0

/-- Definitional unfolding of `duSqSweepOp`. -/
theorem duSqSweepOp_def (A : Set (EuclideanSpace ℝ (Fin 2))) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (g : InterpFamily) (N : ℕ) (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    duSqSweepOp A f g N u x =
      @ite ℝ (x ∈ gridInterior N) (Classical.propDecidable _) (duSqSchemeRhs A f g N x u) 0 := by
  rfl

private lemma duSqSweepOp_of_mem {A : Set (EuclideanSpace ℝ (Fin 2))}
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {g : InterpFamily} {N : ℕ}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ gridInterior N) :
    duSqSweepOp A f g N u x = duSqSchemeRhs A f g N x u := by
  rw [duSqSweepOp_def]; split_ifs; rfl

private lemma duSqSweepOp_of_not_mem {A : Set (EuclideanSpace ℝ (Fin 2))}
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {g : InterpFamily} {N : ℕ}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ gridInterior N) :
    duSqSweepOp A f g N u x = 0 := by
  rw [duSqSweepOp_def]; split_ifs; rfl

private lemma mem_gridBoundary_of_add_le_zero {N i j : ℕ} (hi : i ≤ N) (hj : j ≤ N)
    (hij : i + j ≤ 0) :
    vec2 ((i : ℝ) * gridStep N) ((j : ℝ) * gridStep N) ∈ gridBoundary N := by
  have hi0 : i = 0 := by omega
  have hj0 : j = 0 := by omega
  subst hi0 hj0
  have hg : vec2 ((0 : ℕ) * gridStep N) ((0 : ℕ) * gridStep N) ∈ grid01 N :=
    mem_grid01_iff.mpr ⟨0, 0, hi, hj, rfl⟩
  exact mem_gridBoundary_iff.mpr ⟨hg, mem_inflowBoundary_iff.mpr
    ⟨grid01_subset_box01 N hg, Or.inl (by simp)⟩⟩

private lemma causal_duSq_engine {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : IsCompactDirectionSet A) {g : InterpFamily}
    (hg_cloc : IsCausalLocalisedInterp A g)
    (hg_bd : ∀ N ≥ 1, ∀ x ∈ gridInterior N, ∀ α ∈ A, ∀ u : EuclideanSpace ℝ (Fin 2) → ℝ,
      ∀ M ≥ 0, (∀ y ∈ grid01 N, 0 ≤ u y ∧ u y ≤ M) → 0 ≤ g N x α u ∧ g N x α u ≤ M)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {M_f : ℝ} (hM_f : 0 ≤ M_f)
    (hf : ∀ x ∈ box01, 0 ≤ f x ∧ f x ≤ M_f) {N : ℕ} (hN : 1 ≤ N) :
    (∃ u : EuclideanSpace ℝ (Fin 2) → ℝ,
      IsDuSqSchemeSolution A f g N u ∧
      ∀ y ∈ grid01 N, 0 ≤ u y ∧ u y ≤ 4 * M_f * dirMaxGeomMean A) ∧
    (∀ u₁ u₂ : EuclideanSpace ℝ (Fin 2) → ℝ,
      IsDuSqSchemeSolution A f g N u₁ → IsDuSqSchemeSolution A f g N u₂ →
        ∀ y ∈ grid01 N, u₁ y = u₂ y) := by
  classical
  have hstep_congr : ∀ (s : ℕ) (u v : EuclideanSpace ℝ (Fin 2) → ℝ),
      (∀ i' j' : ℕ, i' ≤ N → j' ≤ N → i' + j' ≤ s →
        u (vec2 ((i' : ℝ) * gridStep N) ((j' : ℝ) * gridStep N)) =
          v (vec2 ((i' : ℝ) * gridStep N) ((j' : ℝ) * gridStep N))) →
      ∀ i j : ℕ, i ≤ N → j ≤ N → i + j ≤ s + 1 →
        duSqSweepOp A f g N u (vec2 ((i : ℝ) * gridStep N) ((j : ℝ) * gridStep N)) =
          duSqSweepOp A f g N v (vec2 ((i : ℝ) * gridStep N) ((j : ℝ) * gridStep N)) := by
    intro s u v huv i j hi hj hij
    rw [duSqSweepOp_def, duSqSweepOp_def]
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
      rw [duSqSchemeRhs_def, duSqSchemeRhs_def]
      congr 1; ext val; constructor <;>
      · rintro ⟨α, hα, rfl⟩
        refine ⟨α, hα, ?_⟩
        obtain ⟨C, _, hloc⟩ := isCausalLocalisedInterp_iff.mp hg_cloc
        have hgeq : g N (vec2 ((i₀ : ℝ) * gridStep N) ((j₀ : ℝ) * gridStep N)) α u =
            g N (vec2 ((i₀ : ℝ) * gridStep N) ((j₀ : ℝ) * gridStep N)) α v :=
          hloc N hN _ (mem_gridInterior_iff.mpr ⟨i₀, j₀, hi01, hi0N, hj01, hj0N, rfl⟩) α hα u v
            fun y hy hle hne _ ↦ by
              rw [mem_grid01_iff] at hy
              rcases hy with ⟨i', j', hi'N, hj'N, rfl⟩
              have hlt := grid_index_sum_lt_of_coordLe_ne hN hle hne
              exact huv i' j' hi'N hj'N (by omega)
        dsimp only
        rw [hgeq]
    · rfl
  let T := duSqSweepOp A f g N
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
        exact duSqSweepOp_of_not_mem hnot
    | succ s ih =>
        intro i j hi hj hij
        rw [Function.iterate_succ_apply' T (s + 1) 0, Function.iterate_succ_apply' T s 0]
        exact hstep_congr s (T (T^[s] 0)) (T^[s] 0)
          (fun i' j' hi' hj' hs' ↦ by
            rw [← Function.iterate_succ_apply' T s 0]
            exact ih i' j' hi' hj' hs') i j hi hj hij
  let u_N := T^[2 * N] 0
  have hu_sol : IsDuSqSchemeSolution A f g N u_N := by
    rw [isDuSqSchemeSolution_iff]
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have hnot : x ∉ gridInterior N :=
        Set.disjoint_left.mp (disjoint_gridBoundary_gridInterior hN) hx
      have hpos : 2 * N = (2 * N - 1) + 1 := by omega
      dsimp only [u_N]
      rw [hpos, Function.iterate_succ_apply']
      exact duSqSweepOp_of_not_mem hnot
    · have hx_g := gridInterior_subset_grid01 N hx
      rw [mem_grid01_iff] at hx_g
      rcases hx_g with ⟨i, j, hi, hj, rfl⟩
      have heq := hstab_iter (2 * N) i j hi hj (by omega)
      rw [Function.iterate_succ_apply'] at heq
      dsimp only [u_N, T] at heq ⊢
      rw [← heq, duSqSweepOp_of_mem hx]
  have huniq : ∀ u₁ u₂ : EuclideanSpace ℝ (Fin 2) → ℝ,
      IsDuSqSchemeSolution A f g N u₁ → IsDuSqSchemeSolution A f g N u₂ →
        ∀ y ∈ grid01 N, u₁ y = u₂ y := by
    intro u₁ u₂ h₁ h₂
    rw [isDuSqSchemeSolution_iff] at h₁ h₂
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
              duSqSweepOp_of_mem hint_x, duSqSweepOp_of_mem hint_x] at hsw
    intro y hy
    rw [mem_grid01_iff] at hy
    rcases hy with ⟨i, j, hi, hj, rfl⟩
    exact hind (2 * N) i j hi hj (by omega)
  have hbound : ∀ s : ℕ, ∀ i j : ℕ, i ≤ N → j ≤ N → i + j ≤ s →
      0 ≤ u_N (vec2 ((i : ℝ) * gridStep N) ((j : ℝ) * gridStep N)) ∧
        u_N (vec2 ((i : ℝ) * gridStep N) ((j : ℝ) * gridStep N)) ≤
          2 * (s : ℝ) * gridStep N * M_f * dirMaxGeomMean A := by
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
        rw [(isDuSqSchemeSolution_iff.mp hu_sol).1 _ hbd0]
        simp
    | succ s ih =>
        intro i j hi hj hij
        set x := vec2 ((i : ℝ) * gridStep N) ((j : ℝ) * gridStep N)
        have hx_g : x ∈ grid01 N := mem_grid01_iff.mpr ⟨i, j, hi, hj, rfl⟩
        have hx_u : x ∈ gridBoundary N ∪ gridInterior N := by rwa [← grid01_eq_union N]
        set B := 2 * (s : ℝ) * gridStep N * M_f * dirMaxGeomMean A
        have hB_nn : 0 ≤ B := by
          have := dirMaxGeomMean_nonneg hA
          have := gridStep_nonneg N
          dsimp [B]; positivity
        have hstep_nn : 0 ≤ 2 * gridStep N * M_f * dirMaxGeomMean A := by
          have := dirMaxGeomMean_nonneg hA
          have := gridStep_nonneg N
          positivity
        rcases hx_u with hbd_x | hint_x
        · rw [(isDuSqSchemeSolution_iff.mp hu_sol).1 x hbd_x]
          exact ⟨le_rfl, by push_cast; dsimp [B] at hB_nn; linarith⟩
        · rw [(isDuSqSchemeSolution_iff.mp hu_sol).2 x hint_x, duSqSchemeRhs_def]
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
          have hw_bd : ∀ y ∈ grid01 N, 0 ≤ w y ∧ w y ≤ B := by
            intro y hy
            dsimp only [w]
            split_ifs with hc
            · rw [mem_grid01_iff] at hy
              rcases hy with ⟨i', j', hi', hj', rfl⟩
              have hlt := grid_index_sum_lt_of_coordLe_ne hN hc.1 hc.2
              exact ih i' j' hi' hj' (by omega)
            · exact ⟨le_rfl, hB_nn⟩
          have hf_x := hf x (grid01_subset_box01 N hx_g)
          have hg_abs : ∀ α ∈ A, |g N x α u_N| ≤ B := fun α hα ↦ by
            rw [hw_eq α hα]
            have hgb := hg_bd N hN x hint_x α hα w B hB_nn hw_bd
            rw [abs_of_nonneg hgb.1]; exact hgb.2
          obtain ⟨α₀, hα₀⟩ := hA.nonempty
          refine ⟨?_, csSup_le (hA.nonempty.image _) ?_⟩
          · have h0_le : 0 ≤ gridStep N * f x * Real.sqrt (α₀ 0 * α₀ 1) +
                Real.sqrt ((gridStep N) ^ 2 * (f x) ^ 2 * (α₀ 0 * α₀ 1) + (g N x α₀ u_N) ^ 2) :=
              add_nonneg (mul_nonneg (mul_nonneg (gridStep_nonneg N) hf_x.1) (Real.sqrt_nonneg _))
                (Real.sqrt_nonneg _)
            exact h0_le.trans (le_csSup
              (duSqSchemeRhs_bddAbove_of_abs_le hA f u_N hB_nn hg_abs hf_x.1) ⟨α₀, hα₀, rfl⟩)
          · rintro _ ⟨α, hα, rfl⟩
            dsimp only
            have hle := duSq_term_le_bound (gridStep_nonneg N) hf_x.1
              (sqrt_mul_le_dirMaxGeomMean hA hα) hB_nn (hg_abs α hα)
            have hf_le : 2 * gridStep N * f x * dirMaxGeomMean A ≤
                2 * gridStep N * M_f * dirMaxGeomMean A :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hf_x.2 (mul_nonneg zero_le_two (gridStep_nonneg N)))
                (dirMaxGeomMean_nonneg hA)
            push_cast; dsimp [B] at hle; linarith
  refine ⟨⟨u_N, hu_sol, fun y hy ↦ ?_⟩, huniq⟩
  rw [mem_grid01_iff] at hy
  rcases hy with ⟨i, j, hi, hj, rfl⟩
  have hb := hbound (2 * N) i j hi hj (by omega)
  refine ⟨hb.1, hb.2.trans_eq ?_⟩
  have h1 : 2 * ((2 * N : ℕ) : ℝ) * gridStep N = 4 := by
    rw [Nat.cast_mul, Nat.cast_two]
    calc 2 * (2 * (N : ℝ)) * gridStep N = 4 * ((N : ℝ) * gridStep N) := by ring
      _ = 4 * 1 := by rw [mul_gridStep_self hN]
      _ = 4 := mul_one 4
  calc 2 * ((2 * N : ℕ) : ℝ) * gridStep N * M_f * dirMaxGeomMean A
      = (2 * ((2 * N : ℕ) : ℝ) * gridStep N) * M_f * dirMaxGeomMean A := by ring
    _ = 4 * M_f * dirMaxGeomMean A := by rw [h1]

/-- Causal DAG existence, uniqueness, and uniform $L^\infty$ bound for the $u$-interpolated
$D(u^2)$-scheme. -/
theorem exists_unique_duSqSchemeSolution_of_causal {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : IsCompactDirectionSet A) {g : InterpFamily} (hg : IsCausalInterpFamily A g)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {M_f : ℝ} (hM_f : 0 ≤ M_f)
    (hf : ∀ x ∈ box01, 0 ≤ f x ∧ f x ≤ M_f) {N : ℕ} (hN : 1 ≤ N) :
    (∃ u : EuclideanSpace ℝ (Fin 2) → ℝ,
      IsDuSqSchemeSolution A f g N u ∧
      ∀ y ∈ grid01 N, 0 ≤ u y ∧ u y ≤ 4 * M_f * dirMaxGeomMean A) ∧
    (∀ u₁ u₂ : EuclideanSpace ℝ (Fin 2) → ℝ,
      IsDuSqSchemeSolution A f g N u₁ → IsDuSqSchemeSolution A f g N u₂ →
        ∀ y ∈ grid01 N, u₁ y = u₂ y) := by
  rcases isCausalInterpFamily_iff.mp hg with ⟨hg_mono, hg_cloc, hg_const, _⟩
  exact causal_duSq_engine hA hg_cloc
    (fun N hN x hx α hα u M _ hu ↦ interp_bdd_of_grid01_bdd hg_mono hg_const hN hx hα hu)
    hM_f hf hN

/-- Causal localisation transfers from $G$ on $v = u^2$ to `quadSqrtInterp G`. -/
theorem isCausalLocalisedInterp_quadSqrtInterp {A : Set (EuclideanSpace ℝ (Fin 2))}
    {G : InterpFamily} (hG : IsCausalLocalisedInterp A G) :
    IsCausalLocalisedInterp A (quadSqrtInterp G) := by
  obtain ⟨C, hC, hloc⟩ := isCausalLocalisedInterp_iff.mp hG
  refine isCausalLocalisedInterp_iff.mpr ⟨C, hC, fun N hN x hx α hα u v huv ↦ ?_⟩
  rw [quadSqrtInterp_def, quadSqrtInterp_def]
  congr 2
  exact hloc N hN x hx α hα _ _ fun y hy hle hne hd ↦ by rw [huv y hy hle hne hd]

/-- Causal DAG existence, uniqueness, and uniform $L^\infty$ bound for the $v = u^2$-interpolated
$D(u^2)$-scheme with `quadSqrtInterp G`. -/
theorem exists_unique_duSqSchemeSolution_of_quadInterp {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : IsCompactDirectionSet A) {G : InterpFamily} (hG : IsCausalInterpFamily A G)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {M_f : ℝ} (hM_f : 0 ≤ M_f)
    (hf : ∀ x ∈ box01, 0 ≤ f x ∧ f x ≤ M_f) {N : ℕ} (hN : 1 ≤ N) :
    (∃ u : EuclideanSpace ℝ (Fin 2) → ℝ,
      IsDuSqSchemeSolution A f (quadSqrtInterp G) N u ∧
      ∀ y ∈ grid01 N, 0 ≤ u y ∧ u y ≤ 4 * M_f * dirMaxGeomMean A) ∧
    (∀ u₁ u₂ : EuclideanSpace ℝ (Fin 2) → ℝ,
      IsDuSqSchemeSolution A f (quadSqrtInterp G) N u₁ →
      IsDuSqSchemeSolution A f (quadSqrtInterp G) N u₂ →
        ∀ y ∈ grid01 N, u₁ y = u₂ y) := by
  rcases isCausalInterpFamily_iff.mp hG with ⟨hG_mono, hG_cloc, hG_const, _⟩
  refine causal_duSq_engine hA (isCausalLocalisedInterp_quadSqrtInterp hG_cloc) ?_ hM_f hf hN
  intro N' hN' x hx α hα u M hM hu
  have hsq_bd : ∀ y ∈ grid01 N', 0 ≤ (u y) ^ 2 ∧ (u y) ^ 2 ≤ M ^ 2 := fun y hy ↦
    ⟨sq_nonneg (u y), by nlinarith [(hu y hy).1, (hu y hy).2]⟩
  have hGb := interp_bdd_of_grid01_bdd hG_mono hG_const hN' hx hα hsq_bd
  rw [quadSqrtInterp_def, max_eq_left hGb.1]
  exact ⟨Real.sqrt_nonneg _, (Real.sqrt_le_sqrt hGb.2).trans_eq (Real.sqrt_sq hM)⟩

/-- Pointwise comparison $\tilde{u}_N \le u_N$: every causal $D(u^2)$-scheme solution dominates the
corresponding causal $Du$-scheme solution on $[0, 1]_{1/N}^2$. -/
theorem duSqScheme_ge_duScheme_of_causal {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : IsCompactDirectionSet A) {g : InterpFamily} (hg : IsCausalInterpFamily A g)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ∀ x ∈ box01, 0 ≤ f x) {N : ℕ} (hN : 1 ≤ N)
    {uTilde u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hTilde : IsDuSchemeSolution A f g N uTilde)
    (hu : IsDuSqSchemeSolution A f g N u) :
    ∀ y ∈ grid01 N, uTilde y ≤ u y := by
  classical
  rcases isCausalInterpFamily_iff.mp hg with ⟨hg_mono, hg_cloc, hg_const, _⟩
  rw [isDuSchemeSolution_iff] at hTilde
  rw [isDuSqSchemeSolution_iff] at hu
  have hind : ∀ s : ℕ, ∀ i j : ℕ, i ≤ N → j ≤ N → i + j ≤ s →
      uTilde (vec2 ((i : ℝ) * gridStep N) ((j : ℝ) * gridStep N)) ≤
        u (vec2 ((i : ℝ) * gridStep N) ((j : ℝ) * gridStep N)) := by
    intro s
    induction s with
    | zero =>
        intro i j hi hj hij
        have hbd0 := mem_gridBoundary_of_add_le_zero hi hj hij
        rw [hTilde.1 _ hbd0, hu.1 _ hbd0]
    | succ s ih =>
        intro i j hi hj hij
        set x := vec2 ((i : ℝ) * gridStep N) ((j : ℝ) * gridStep N)
        have hx_g : x ∈ grid01 N := mem_grid01_iff.mpr ⟨i, j, hi, hj, rfl⟩
        have hx_u : x ∈ gridBoundary N ∪ gridInterior N := by rwa [← grid01_eq_union N]
        rcases hx_u with hbd_x | hint_x
        · rw [hTilde.1 x hbd_x, hu.1 x hbd_x]
        · rw [hTilde.2 x hint_x, hu.2 x hint_x, duSchemeRhs_def, duSqSchemeRhs_def]
          obtain ⟨m, M, _, hu_bd⟩ := exists_grid01_bounds N u
          have hg_abs : ∀ α ∈ A, |g N x α u| ≤ max |m| |M| := fun α hα ↦ by
            have hgb := interp_bdd_of_grid01_bdd hg_mono hg_const hN hint_x hα hu_bd
            exact abs_le.mpr ⟨by linarith [neg_abs_le m, le_max_left |m| |M|],
              hgb.2.trans ((le_abs_self M).trans (le_max_right |m| |M|))⟩
          have hfx := hf x (grid01_subset_box01 N hx_g)
          have hbdd_sq := duSqSchemeRhs_bddAbove_of_abs_le hA f u
            (le_trans (abs_nonneg m) (le_max_left |m| |M|)) hg_abs hfx
          refine csSup_le (hA.nonempty.image _) ?_
          rintro _ ⟨α, hα, rfl⟩
          dsimp only
          let w₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦
            if CoordLe y x ∧ y ≠ x then uTilde y else 0
          let w₂ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦
            if CoordLe y x ∧ y ≠ x then u y else 0
          obtain ⟨C, _, hloc⟩ := isCausalLocalisedInterp_iff.mp hg_cloc
          have hg1 : g N x α uTilde = g N x α w₁ := by
            refine hloc N hN x hint_x α hα uTilde w₁ fun y _ hle hne _ ↦ ?_
            dsimp only [w₁]; split_ifs with hc
            · rfl
            · exact absurd ⟨hle, hne⟩ hc
          have hg2 : g N x α u = g N x α w₂ := by
            refine hloc N hN x hint_x α hα u w₂ fun y _ hle hne _ ↦ ?_
            dsimp only [w₂]; split_ifs with hc
            · rfl
            · exact absurd ⟨hle, hne⟩ hc
          have hg_le : g N x α uTilde ≤ g N x α u := by
            rw [hg1, hg2]
            refine isMonotoneInterp_iff.mp hg_mono N hN x hint_x α hα w₁ w₂ fun y hy ↦ ?_
            dsimp only [w₁, w₂]
            split_ifs with hc
            · rw [mem_grid01_iff] at hy
              rcases hy with ⟨i', j', hi', hj', rfl⟩
              exact ih i' j' hi' hj'
                (by have := grid_index_sum_lt_of_coordLe_ne hN hc.1 hc.2; omega)
            · exact le_rfl
          have hsq_ge : g N x α u ≤
              Real.sqrt ((gridStep N) ^ 2 * (f x) ^ 2 * (α 0 * α 1) + (g N x α u) ^ 2) := by
            have hnn := mem_nonnegQuadrant_iff.mp ((isAdmissibleDirectionSet_iff.mp
              (isCompactDirectionSet_iff.mp hA).1).1 hα)
            have h1 : (g N x α u) ^ 2 ≤
                (gridStep N) ^ 2 * (f x) ^ 2 * (α 0 * α 1) + (g N x α u) ^ 2 := by
              have : 0 ≤ α 0 * α 1 := mul_nonneg hnn.1 hnn.2
              have : 0 ≤ (gridStep N) ^ 2 * (f x) ^ 2 * (α 0 * α 1) := by positivity
              linarith
            exact (le_abs_self _).trans
              ((Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt h1))
          have hterm : g N x α uTilde + gridStep N * f x * Real.sqrt (α 0 * α 1) ≤
              gridStep N * f x * Real.sqrt (α 0 * α 1) +
                Real.sqrt ((gridStep N) ^ 2 * (f x) ^ 2 * (α 0 * α 1) + (g N x α u) ^ 2) := by
            linarith
          exact hterm.trans (le_csSup hbdd_sq ⟨α, hα, rfl⟩)
  intro y hy
  rw [mem_grid01_iff] at hy
  rcases hy with ⟨i, j, hi, hj, rfl⟩
  exact hind (2 * N) i j hi hj (by omega)

/-- Exact zero-region vanishing for causal $D(u^2)$ schemes: if $f(y) = 0$ for all $y \le x$ in
$[0, 1]^2$, then $u_N(x) = 0$ (for both `IsCausalInterpFamily A g` and `quadSqrtInterp G`). -/
theorem duSqScheme_eq_zero_of_forcing_zero_below {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : IsCompactDirectionSet A) {g : InterpFamily}
    (hg_cloc : IsCausalLocalisedInterp A g)
    (hg_zero : ∀ N ≥ 1, ∀ x ∈ gridInterior N, ∀ α ∈ A, g N x α (fun _ ↦ 0) = 0)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {N : ℕ} (hN : 1 ≤ N)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : IsDuSqSchemeSolution A f g N u)
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hf0 : ∀ y ∈ box01, CoordLe y x₀ → f y = 0) :
    ∀ y ∈ grid01 N, CoordLe y x₀ → u y = 0 := by
  classical
  rw [isDuSqSchemeSolution_iff] at hu
  have hind : ∀ s : ℕ, ∀ i j : ℕ, i ≤ N → j ≤ N → i + j ≤ s →
      CoordLe (vec2 ((i : ℝ) * gridStep N) ((j : ℝ) * gridStep N)) x₀ →
        u (vec2 ((i : ℝ) * gridStep N) ((j : ℝ) * gridStep N)) = 0 := by
    intro s
    induction s with
    | zero =>
        intro i j hi hj hij _
        exact hu.1 _ (mem_gridBoundary_of_add_le_zero hi hj hij)
    | succ s ih =>
        intro i j hi hj hij hle_x0
        set x := vec2 ((i : ℝ) * gridStep N) ((j : ℝ) * gridStep N)
        have hx_g : x ∈ grid01 N := mem_grid01_iff.mpr ⟨i, j, hi, hj, rfl⟩
        have hx_u : x ∈ gridBoundary N ∪ gridInterior N := by rwa [← grid01_eq_union N]
        rcases hx_u with hbd_x | hint_x
        · exact hu.1 x hbd_x
        · rw [hu.2 x hint_x, duSqSchemeRhs_def]
          have hfx : f x = 0 := hf0 x (grid01_subset_box01 N hx_g) hle_x0
          obtain ⟨C, _, hloc⟩ := isCausalLocalisedInterp_iff.mp hg_cloc
          have hg0 : ∀ α ∈ A, g N x α u = 0 := fun α hα ↦ by
            have heq := hloc N hN x hint_x α hα u (fun _ ↦ 0) fun y hy hle hne _ ↦ by
              rw [mem_grid01_iff] at hy
              rcases hy with ⟨i', j', hi', hj', rfl⟩
              have hle_trans : CoordLe (vec2 ((i' : ℝ) * gridStep N) ((j' : ℝ) * gridStep N)) x₀ :=
                coordLe_iff.mpr ⟨(coordLe_iff.mp hle).1.trans (coordLe_iff.mp hle_x0).1,
                  (coordLe_iff.mp hle).2.trans (coordLe_iff.mp hle_x0).2⟩
              exact ih i' j' hi' hj'
                (by have := grid_index_sum_lt_of_coordLe_ne hN hle hne; omega) hle_trans
            rw [heq, hg_zero N hN x hint_x α hα]
          have himg : ((fun α ↦ gridStep N * f x * Real.sqrt (α 0 * α 1) +
              Real.sqrt ((gridStep N) ^ 2 * (f x) ^ 2 * (α 0 * α 1) + (g N x α u) ^ 2)) '' A) =
              {0} := by
            ext v; simp only [Set.mem_image, Set.mem_singleton_iff]
            constructor
            · rintro ⟨α, hα, rfl⟩; simp [hfx, hg0 α hα]
            · rintro rfl; obtain ⟨α₀, hα₀⟩ := hA.nonempty
              exact ⟨α₀, hα₀, by simp [hfx, hg0 α₀ hα₀]⟩
          rw [himg, csSup_singleton]
  intro y hy hle
  rw [mem_grid01_iff] at hy
  rcases hy with ⟨i, j, hi, hj, rfl⟩
  exact hind (2 * N) i j hi hj (by omega) hle

/-! ### Section 3: Inflow Boundary Vanishing -/

private lemma affine_fin2_props {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ContDiff ℝ ⊤ (fun w : EuclideanSpace ℝ (Fin 2) ↦ a * w 0 + b * w 1) ∧
    (∀ w ∈ box01, 0 ≤ a * w 0 + b * w 1 ∧ a * w 0 + b * w 1 ≤ a + b) ∧
    (∀ (x α : EuclideanSpace ℝ (Fin 2)) {h R_A : ℝ}, 0 ≤ h → ‖α‖ ≤ R_A →
      |(a * (x - h • α) 0 + b * (x - h • α) 1) - (a * x 0 + b * x 1)| ≤ h * (a + b) * R_A) := by
  refine ⟨?_, fun w hw ↦ ?_, fun x α {h R_A} hh hR ↦ ?_⟩
  · simpa only [coordCLM_apply] using
      (contDiff_const.mul (coordCLM 0).contDiff).add (contDiff_const.mul (coordCLM 1).contDiff)
  · rcases mem_box01_iff.mp hw with ⟨⟨hw0, hw01⟩, ⟨hw1, hw11⟩⟩
    exact ⟨by positivity, by nlinarith⟩
  · have hdiff : (a * (x - h • α) 0 + b * (x - h • α) 1) - (a * x 0 + b * x 1) =
        -(h * (a * α 0 + b * α 1)) := by
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hdiff, abs_neg, abs_mul, abs_of_nonneg hh]
    have h0 : |α 0| ≤ R_A := (abs_apply_le_norm_fin2 α 0).trans hR
    have h1 : |α 1| ≤ R_A := (abs_apply_le_norm_fin2 α 1).trans hR
    have hsum : |a * α 0 + b * α 1| ≤ (a + b) * R_A := by
      calc |a * α 0 + b * α 1|
          ≤ |a * α 0| + |b * α 1| := abs_add_le _ _
        _ = a * |α 0| + b * |α 1| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * R_A + b * R_A := add_le_add (mul_le_mul_of_nonneg_left h0 ha)
            (mul_le_mul_of_nonneg_left h1 hb)
        _ = (a + b) * R_A := by ring
    calc h * |a * α 0 + b * α 1|
        ≤ h * ((a + b) * R_A) := mul_le_mul_of_nonneg_left hsum hh
      _ = h * (a + b) * R_A := by ring

private lemma am_gm_barrier_gap (M2 : ℝ) {ε c₀ : ℝ} (hε : 0 < ε)
    {α : EuclideanSpace ℝ (Fin 2)} (hα_nn : α ∈ nonnegQuadrant) (hc₀ : c₀ ≤ ‖α‖) :
    -(M2 ^ 2 / (2 * ε) + ε + 1) * α 0 - ε * α 1 + M2 * Real.sqrt (α 0 * α 1) ≤
      -(ε / 2) * c₀ := by
  rw [mem_nonnegQuadrant_iff] at hα_nn
  have hsum_ge : c₀ ≤ α 0 + α 1 := by
    refine hc₀.trans ?_
    rw [norm_eq_sqrt_fin2]
    exact (Real.sqrt_le_sqrt (show α 0 ^ 2 + α 1 ^ 2 ≤ (α 0 + α 1) ^ 2 by
      nlinarith [hα_nn.1, hα_nn.2])).trans_eq (Real.sqrt_sq (by linarith))
  have hsq : 0 ≤ (M2 * Real.sqrt (α 0) - ε * Real.sqrt (α 1)) ^ 2 := sq_nonneg _
  have hexp : (M2 * Real.sqrt (α 0) - ε * Real.sqrt (α 1)) ^ 2 =
      M2 ^ 2 * α 0 + ε ^ 2 * α 1 - 2 * ε * (M2 * Real.sqrt (α 0 * α 1)) := by
    have hs0 := Real.sq_sqrt hα_nn.1
    have hs1 := Real.sq_sqrt hα_nn.2
    have hp := (Real.sqrt_mul hα_nn.1 (α 1)).symm
    calc (M2 * Real.sqrt (α 0) - ε * Real.sqrt (α 1)) ^ 2
        = M2 ^ 2 * (Real.sqrt (α 0)) ^ 2 + ε ^ 2 * (Real.sqrt (α 1)) ^ 2 -
            2 * ε * M2 * (Real.sqrt (α 0) * Real.sqrt (α 1)) := by ring
      _ = M2 ^ 2 * α 0 + ε ^ 2 * α 1 - 2 * ε * (M2 * Real.sqrt (α 0 * α 1)) := by
          rw [hs0, hs1, hp]; ring
  have hamgm : M2 * Real.sqrt (α 0 * α 1) ≤ M2 ^ 2 / (2 * ε) * α 0 + ε / 2 * α 1 := by
    have hdiv := div_le_div_of_nonneg_right
      (show 2 * ε * (M2 * Real.sqrt (α 0 * α 1)) ≤ M2 ^ 2 * α 0 + ε ^ 2 * α 1 by linarith)
      (by positivity : 0 ≤ 2 * ε)
    have h1 : 2 * ε * (M2 * Real.sqrt (α 0 * α 1)) / (2 * ε) =
        M2 * Real.sqrt (α 0 * α 1) := by field_simp [hε.ne']
    have h2 : (M2 ^ 2 * α 0 + ε ^ 2 * α 1) / (2 * ε) =
        M2 ^ 2 / (2 * ε) * α 0 + ε / 2 * α 1 := by field_simp [hε.ne']
    rwa [h1, h2] at hdiv
  nlinarith [hα_nn.1, hα_nn.2]

private lemma duSq_linear_barrier_bound_step {h fx M_f ε c₀ : ℝ} (hh : 0 < h)
    (hfx_nn : 0 ≤ fx) (hfx_le : fx ≤ M_f) {α : EuclideanSpace ℝ (Fin 2)}
    (hα_nn : α ∈ nonnegQuadrant) {ψx ψs gval ωh : ℝ}
    (hstep_lin : ψs - ψx + h * (2 * M_f) * Real.sqrt (α 0 * α 1) ≤ -h * (ε * c₀ / 2))
    (hg_le : gval ≤ ψs + ωh * h) (hg_nn : 0 ≤ gval) (hωh : ωh < ε * c₀ / 4) :
    h * fx * Real.sqrt (α 0 * α 1) +
      Real.sqrt (h ^ 2 * fx ^ 2 * (α 0 * α 1) + gval ^ 2) ≤ ψx - h * (ε * c₀ / 4) := by
  have h1 : Real.sqrt (h ^ 2 * fx ^ 2 * (α 0 * α 1) + gval ^ 2) ≤
      h * fx * Real.sqrt (α 0 * α 1) + gval := by
    have hnn := mem_nonnegQuadrant_iff.mp hα_nn
    have hsq : h ^ 2 * fx ^ 2 * (α 0 * α 1) + gval ^ 2 ≤
        (h * fx * Real.sqrt (α 0 * α 1) + gval) ^ 2 := by
      rw [add_sq, mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hnn.1 hnn.2)]
      nlinarith [mul_nonneg (mul_nonneg hh.le hfx_nn) (Real.sqrt_nonneg (α 0 * α 1)), hg_nn]
    exact (Real.sqrt_le_sqrt hsq).trans_eq
      (Real.sqrt_sq (add_nonneg (mul_nonneg (mul_nonneg hh.le hfx_nn) (Real.sqrt_nonneg _)) hg_nn))
  have hf2 : h * fx * Real.sqrt (α 0 * α 1) ≤ h * M_f * Real.sqrt (α 0 * α 1) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfx_le hh.le) (Real.sqrt_nonneg _)
  have hω_mul : ωh * h ≤ (ε * c₀ / 4) * h := mul_le_mul_of_nonneg_right hωh.le hh.le
  linarith

private lemma quadInterp_barrier_bound_step {h fx M_f M1 ε c₀ t Lval Gval Δ ωh s : ℝ}
    (hh : 0 < h) (ht_pos : 0 < t) (ht_le : t ≤ M1) (hM_f : 0 ≤ M_f) (hfx_le : fx ≤ M_f)
    (hε : 0 < ε) (hc₀ : 0 < c₀) (hs_nn : 0 ≤ s) (hL_nn : 0 ≤ Lval)
    (hG_up : Gval - t ^ 2 ≤ 2 * (Lval + ε / 4) * Δ + Δ ^ 2 + ωh * h)
    (hΔ_sq : Δ ^ 2 ≤ h * (ε ^ 2 * c₀ / 16))
    (hωh : ωh < ε ^ 2 * c₀ / 8)
    (hΔ_step : Δ + h * ((4 * M1 / ε) * M_f) * s ≤ -h * (ε * c₀ / 2)) :
    (Gval - t ^ 2) / (2 * t * h) + fx * s ≤ -(ε ^ 2 * c₀ / 16) / (2 * t) := by
  have hLpos : 0 ≤ 2 * (Lval + ε / 4) := by linarith
  have h1 : 2 * (Lval + ε / 4) * Δ ≤
      -(2 * (Lval + ε / 4) * (h * (ε * c₀ / 2))) -
        2 * (Lval + ε / 4) * (h * ((4 * M1 / ε) * M_f) * s) := by
    have hst : Δ ≤ -(h * (ε * c₀ / 2)) - h * ((4 * M1 / ε) * M_f) * s := by linarith
    have hm := mul_le_mul_of_nonneg_left hst hLpos
    linarith
  have h2 : -(2 * (Lval + ε / 4) * (h * (ε * c₀ / 2))) ≤ -h * (ε ^ 2 * c₀ / 4) := by
    have hge : ε / 2 ≤ 2 * (Lval + ε / 4) := by linarith
    have hm := mul_le_mul_of_nonneg_right hge (by positivity : 0 ≤ h * (ε * c₀ / 2))
    linarith [show ε / 2 * (h * (ε * c₀ / 2)) = h * (ε ^ 2 * c₀ / 4) by ring]
  have h3 : 2 * t * h * fx * s ≤ 2 * (Lval + ε / 4) * (h * ((4 * M1 / ε) * M_f) * s) := by
    have hM1_nn : 0 ≤ M1 := ht_pos.le.trans ht_le
    have hM2_nn : 0 ≤ (4 * M1 / ε) * M_f := by positivity
    have heq_base : 2 * (ε / 4) * ((4 * M1 / ε) * M_f) = 2 * M1 * M_f := by
      field_simp [hε.ne']
    have hbase_le : 2 * M1 * M_f ≤ 2 * (Lval + ε / 4) * ((4 * M1 / ε) * M_f) := by
      have hm := mul_le_mul_of_nonneg_right (show 2 * (ε / 4) ≤ 2 * (Lval + ε / 4) by linarith)
        hM2_nn
      linarith
    have htfx : 2 * t * fx ≤ 2 * M1 * M_f := by
      have ht1 : 2 * t * fx ≤ 2 * t * M_f :=
        mul_le_mul_of_nonneg_left hfx_le (by linarith)
      have ht2 : 2 * t * M_f ≤ 2 * M1 * M_f :=
        mul_le_mul_of_nonneg_right (by linarith) hM_f
      exact ht1.trans ht2
    have hm := mul_le_mul_of_nonneg_right (htfx.trans hbase_le) (mul_nonneg hh.le hs_nn)
    linarith [show 2 * t * fx * (h * s) = 2 * t * h * fx * s by ring,
      show 2 * (Lval + ε / 4) * ((4 * M1 / ε) * M_f) * (h * s) =
        2 * (Lval + ε / 4) * (h * ((4 * M1 / ε) * M_f) * s) by ring]
  have hω_mul : ωh * h ≤ (ε ^ 2 * c₀ / 8) * h := mul_le_mul_of_nonneg_right hωh.le hh.le
  have hnum : Gval - t ^ 2 + 2 * t * h * fx * s ≤ -h * (ε ^ 2 * c₀ / 16) := by linarith
  have h2th : 0 < 2 * t * h := by positivity
  have hdiv := div_le_div_of_nonneg_right hnum h2th.le
  have hlhs : (Gval - t ^ 2 + 2 * t * h * fx * s) / (2 * t * h) =
      (Gval - t ^ 2) / (2 * t * h) + fx * s := by field_simp [ht_pos.ne', hh.ne']
  have hrhs : (-h * (ε ^ 2 * c₀ / 16)) / (2 * t * h) = -(ε ^ 2 * c₀ / 16) / (2 * t) := by
    field_simp [ht_pos.ne', hh.ne']
  rwa [hlhs, hrhs] at hdiv

/-- Every uniformly bounded non-negative sequence of $D(u^2)$-scheme solutions with valid $g$
attains $\overline{u} = \underline{u} = 0$ on `inflowBoundary`. -/
theorem duSqScheme_inflowBoundary_zero {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : IsCompactDirectionSet A) {g : InterpFamily} (hg : IsValidInterpFamily A g)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {M_f : ℝ} (hM_f : 0 ≤ M_f)
    (hf : ∀ x ∈ box01, 0 ≤ f x ∧ f x ≤ M_f) {uSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ} {M : ℝ}
    (hbd : ∀ᶠ N in atTop, ∀ y ∈ grid01 N, 0 ≤ uSeq N y ∧ uSeq N y ≤ M)
    (hsol : ∀ᶠ N in atTop, IsDuSqSchemeSolution A f g N (uSeq N))
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ inflowBoundary) :
    upperHalfRelaxed uSeq z = 0 ∧ lowerHalfRelaxed uSeq z = 0 := by
  classical
  rcases isCompactDirectionSet_iff.mp hA with ⟨hA_adm, _⟩
  rcases isValidInterpFamily_iff.mp hg with ⟨hg_mono, _, hg_const, hg_sup⟩
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := (isAdmissibleDirectionSet_iff.mp hA_adm).2.2
  have hbd_abs : ∀ᶠ N in atTop, ∀ y ∈ grid01 N, |uSeq N y| ≤ max M 0 :=
    hbd.mono fun N hN y hy ↦ abs_le.mpr
      ⟨by linarith [(hN y hy).1, le_max_right M 0], (hN y hy).2.trans (le_max_left M 0)⟩
  rw [mem_inflowBoundary_iff] at hz
  have hlo_ge : 0 ≤ lowerHalfRelaxed uSeq z := by
    rw [lowerHalfRelaxed_apply, Left.nonneg_neg_iff]
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hbd
    have hbd_neg : ∀ᶠ N in atTop, ∀ y ∈ grid01 N, |-uSeq N y| ≤ max M 0 :=
      hbd_abs.mono fun N hN y hy ↦ by simpa [abs_neg] using hN y hy
    exact upperHalfRelaxed_le_of_eventually_le hz.1 hbd_neg
      ⟨1, zero_lt_one, N₀, fun N hN y hy _ ↦ by linarith [(hN₀ N hN y hy).1]⟩
  have hup_le : upperHalfRelaxed uSeq z ≤ 0 := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    let ε := δ / 2; have hε : 0 < ε := half_pos hδ
    let M2 := 2 * M_f
    have hM2 : 0 ≤ M2 := mul_nonneg zero_le_two hM_f
    let K := M2 ^ 2 / (2 * ε) + ε + 1
    have hK : 0 < K := add_pos_of_nonneg_of_pos
      (add_nonneg (div_nonneg (pow_nonneg hM2 2) (mul_nonneg zero_le_two hε.le)) hε.le)
      zero_lt_one
    let L := max M 0 + K + ε + 1
    have hL : 0 < L := by dsimp [L]; positivity
    have hbar1 := affine_fin2_props (a := K) (b := ε) hK.le hε.le
    have hbar2 := affine_fin2_props (a := ε) (b := K) hε.le hK.le
    have hlin1_eq : duLinearBarrier M2 ε = fun w ↦ K * w 0 + ε * w 1 :=
      funext (duLinearBarrier_def M2 ε)
    have hlin2_eq : duLinearBarrierSwap M2 ε = fun w ↦ ε * w 0 + K * w 1 :=
      funext (duLinearBarrierSwap_def M2 ε)
    obtain ⟨ω₁, hω₁_m, hω₁⟩ := isSuperlinearInterp_iff.mp hg_sup (duLinearBarrier M2 ε)
      ((hlin1_eq ▸ hbar1.1).of_le le_top) L hL
    obtain ⟨ω₂, hω₂_m, hω₂⟩ := isSuperlinearInterp_iff.mp hg_sup (duLinearBarrierSwap M2 ε)
      ((hlin2_eq ▸ hbar2.1).of_le le_top) L hL
    have htend (ω : ℝ → ℝ) (hm : IsModulusOfContinuity ω) :
        Tendsto (fun N ↦ ω (gridStep N)) atTop (𝓝 0) :=
      (isModulusOfContinuity_iff.mp hm).2.2.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          tendsto_gridStep_atTop ((eventually_ge_atTop 1).mono fun N hN ↦ gridStep_pos hN))
    have hgap_pos : 0 < ε * c₀ / 4 := by positivity
    have hev_bar : ∀ᶠ N in atTop, ∀ y ∈ grid01 N,
        uSeq N y ≤ duLinearBarrier M2 ε y ∧ uSeq N y ≤ duLinearBarrierSwap M2 ε y := by
      filter_upwards [eventually_ge_atTop 1, hbd, hsol,
        (htend ω₁ hω₁_m).eventually (Iio_mem_nhds hgap_pos),
        (htend ω₂ hω₂_m).eventually (Iio_mem_nhds hgap_pos)] with N hN hbdN hsolN h1N h2N
      rw [isDuSqSchemeSolution_iff] at hsolN
      have hh := gridStep_pos hN
      have hprove (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (ω : ℝ → ℝ)
          (hωN : ω (gridStep N) < ε * c₀ / 4) (hψ_nn : ∀ w ∈ grid01 N, 0 ≤ ψ w)
          (hψ_step : ∀ x ∈ gridInterior N, ∀ α ∈ A,
            ψ (x - gridStep N • α) - ψ x + gridStep N * M2 * Real.sqrt (α 0 * α 1) ≤
              -gridStep N * (ε * c₀ / 2))
          (hω_sup : ∀ x ∈ gridInterior N, ∀ α ∈ A, ∀ ξ : ℝ, |ξ| ≤ L →
            |(g N x α (fun w ↦ ψ w + ξ) - ψ (x - gridStep N • α) - ξ) / gridStep N| ≤
              ω (gridStep N)) :
          ∀ y ∈ grid01 N, uSeq N y ≤ ψ y := by
        by_contra! hbad
        obtain ⟨y₀, hy₀, hy₀_gt⟩ := hbad
        have hfin := finite_grid01 N
        obtain ⟨ystar, hystar_f, hmax⟩ := hfin.toFinset.exists_max_image (fun w ↦ uSeq N w - ψ w)
          (hfin.toFinset_nonempty.mpr ⟨y₀, hy₀⟩)
        have hystar := hfin.mem_toFinset.mp hystar_f
        let ξ := uSeq N ystar - ψ ystar
        have hξ_pos : 0 < ξ :=
          lt_of_lt_of_le (sub_pos.mpr hy₀_gt) (hmax y₀ (hfin.mem_toFinset.mpr hy₀))
        have hystar_int : ystar ∈ gridInterior N := by
          have hu : ystar ∈ gridBoundary N ∪ gridInterior N := by rwa [← grid01_eq_union N]
          rcases hu with hb | hi
          · exfalso
            dsimp only [ξ] at hξ_pos
            rw [hsolN.1 ystar hb] at hξ_pos
            linarith [hψ_nn ystar hystar]
          · exact hi
        have hξ_L : |ξ| ≤ L := by
          rw [abs_of_pos hξ_pos]
          dsimp only [ξ, L]
          linarith [(hbdN ystar hystar).2, le_max_left M 0, hψ_nn ystar hystar]
        have hfx := hf ystar (grid01_subset_box01 N hystar)
        have hlt_rhs : duSqSchemeRhs A f g N ystar (uSeq N) < ψ ystar + ξ := by
          rw [duSqSchemeRhs_def]
          refine (csSup_le (hA.nonempty.image _) ?_).trans_lt
            (show ψ ystar + ξ - gridStep N * (ε * c₀ / 4) < ψ ystar + ξ by
              linarith [mul_pos hh hgap_pos])
          rintro _ ⟨α, hα, rfl⟩
          dsimp only
          have hg_nn : 0 ≤ g N ystar α (uSeq N) :=
            (interp_bdd_of_grid01_bdd hg_mono hg_const hN hystar_int hα hbdN).1
          have hg_m : g N ystar α (uSeq N) ≤ g N ystar α (fun w ↦ ψ w + ξ) :=
            isMonotoneInterp_iff.mp hg_mono N hN ystar hystar_int α hα _ _ fun w hw ↦ by
              have := hmax w (hfin.mem_toFinset.mpr hw); dsimp only [ξ] at this ⊢; linarith
          have hsup := hω_sup ystar hystar_int α hα ξ hξ_L
          rw [abs_div, abs_of_pos hh, div_le_iff₀ hh] at hsup
          have hup_g : g N ystar α (uSeq N) ≤
              (ψ (ystar - gridStep N • α) + ξ) + ω (gridStep N) * gridStep N := by
            linarith [(abs_le.mp hsup).2]
          have hst : (ψ (ystar - gridStep N • α) + ξ) - (ψ ystar + ξ) +
              gridStep N * (2 * M_f) * Real.sqrt (α 0 * α 1) ≤
              -gridStep N * (ε * c₀ / 2) := by
            have := hψ_step ystar hystar_int α hα; dsimp only [M2] at this; linarith
          exact duSq_linear_barrier_bound_step hh hfx.1 hfx.2
            ((isAdmissibleDirectionSet_iff.mp hA_adm).1 hα) hst hup_g hg_nn hωN
        have heq_sol := hsolN.2 ystar hystar_int
        dsimp only [ξ] at hlt_rhs
        linarith
      intro y hy
      refine ⟨hprove (duLinearBarrier M2 ε) ω₁ h1N
        (fun w hw ↦ hlin1_eq ▸ (hbar1.2.1 w (grid01_subset_box01 N hw)).1)
        (fun x _ α hα ↦ by
          have hlin : duLinearBarrier M2 ε (x - gridStep N • α) - duLinearBarrier M2 ε x =
              gridStep N * (-(M2 ^ 2 / (2 * ε) + ε + 1) * α 0 - ε * α 1) := by
            simp only [duLinearBarrier_def, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
          have hg1 := am_gm_barrier_gap M2 hε ((isAdmissibleDirectionSet_iff.mp hA_adm).1 hα)
            (hc₀ α hα)
          have hm := mul_le_mul_of_nonneg_left hg1 hh.le
          rw [hlin]
          linarith [show gridStep N * (-(M2 ^ 2 / (2 * ε) + ε + 1) * α 0 - ε * α 1 +
              M2 * Real.sqrt (α 0 * α 1)) =
            gridStep N * (-(M2 ^ 2 / (2 * ε) + ε + 1) * α 0 - ε * α 1) +
              gridStep N * M2 * Real.sqrt (α 0 * α 1) by ring,
            show gridStep N * (-(ε / 2) * c₀) = -gridStep N * (ε * c₀ / 2) by ring])
        (hω₁ N hN) y hy,
        hprove (duLinearBarrierSwap M2 ε) ω₂ h2N
        (fun w hw ↦ hlin2_eq ▸ (hbar2.2.1 w (grid01_subset_box01 N hw)).1)
        (fun x _ α hα ↦ by
          let α' := vec2 (α 1) (α 0)
          have hnn := mem_nonnegQuadrant_iff.mp ((isAdmissibleDirectionSet_iff.mp hA_adm).1 hα)
          have hα'_nn : α' ∈ nonnegQuadrant :=
            mem_nonnegQuadrant_iff.mpr (by simpa [α'] using ⟨hnn.2, hnn.1⟩)
          have hα'_c : c₀ ≤ ‖α'‖ := (hc₀ α hα).trans_eq (by
            rw [norm_eq_sqrt_fin2, norm_eq_sqrt_fin2]
            simp only [α', vec2_zero_apply, vec2_one_apply, add_comm])
          have hg2 := am_gm_barrier_gap M2 hε hα'_nn hα'_c
          simp only [α', vec2_zero_apply, vec2_one_apply, mul_comm (α 1) (α 0)] at hg2
          have hlin : duLinearBarrierSwap M2 ε (x - gridStep N • α) - duLinearBarrierSwap M2 ε x =
              gridStep N * (-ε * α 0 - (M2 ^ 2 / (2 * ε) + ε + 1) * α 1) := by
            simp only [duLinearBarrierSwap_def, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
          have hm := mul_le_mul_of_nonneg_left hg2 hh.le
          rw [hlin]
          linarith [show gridStep N * (-(M2 ^ 2 / (2 * ε) + ε + 1) * α 1 - ε * α 0 +
              M2 * Real.sqrt (α 0 * α 1)) =
            gridStep N * (-ε * α 0 - (M2 ^ 2 / (2 * ε) + ε + 1) * α 1) +
              gridStep N * M2 * Real.sqrt (α 0 * α 1) by ring,
            show gridStep N * (-(ε / 2) * c₀) = -gridStep N * (ε * c₀ / 2) by ring])
        (hω₂ N hN) y hy⟩
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev_bar
    refine upperHalfRelaxed_le_of_eventually_le hz.1 hbd_abs ⟨ε / K, div_pos hε hK, N₀,
      fun N hN y hy hdy ↦ ?_⟩
    have hy_box := mem_box01_iff.mp (grid01_subset_box01 N hy)
    rcases hz.2 with hz0 | hz1
    · have hy0 : y 0 < ε / K := by
        have := (abs_apply_le_norm_fin2 (y - z) 0).trans_lt (by simpa [dist_eq_norm] using hdy)
        rw [PiLp.sub_apply, hz0, sub_zero, abs_of_nonneg hy_box.1.1] at this; exact this
      have hb : uSeq N y ≤ K * y 0 + ε * y 1 := by
        simpa only [hlin1_eq] using (hN₀ N hN y hy).1
      have hmul : K * y 0 ≤ ε :=
        (mul_le_mul_of_nonneg_left hy0.le hK.le).trans_eq (mul_div_cancel₀ ε hK.ne')
      have hy1_le : ε * y 1 ≤ ε := by linarith [mul_le_of_le_one_right hε.le hy_box.2.2]
      have h2ε : 2 * ε = δ := by dsimp only [ε]; ring
      linarith
    · have hy1 : y 1 < ε / K := by
        have := (abs_apply_le_norm_fin2 (y - z) 1).trans_lt (by simpa [dist_eq_norm] using hdy)
        rw [PiLp.sub_apply, hz1, sub_zero, abs_of_nonneg hy_box.2.1] at this; exact this
      have hb : uSeq N y ≤ ε * y 0 + K * y 1 := by
        simpa only [hlin2_eq] using (hN₀ N hN y hy).2
      have hmul : K * y 1 ≤ ε :=
        (mul_le_mul_of_nonneg_left hy1.le hK.le).trans_eq (mul_div_cancel₀ ε hK.ne')
      have hy0_le : ε * y 0 ≤ ε := by linarith [mul_le_of_le_one_right hε.le hy_box.1.2]
      have h2ε : 2 * ε = δ := by dsimp only [ε]; ring
      linarith
  have hord := lowerHalfRelaxed_le_upperHalfRelaxed hz.1 hbd_abs
  exact ⟨by linarith, by linarith⟩

/-- Inflow boundary attainment for $v = u^2$-interpolated $D(u^2)$-schemes (`quadSqrtInterp G`). -/
theorem duSqScheme_quadInterp_inflowBoundary_zero {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : IsCompactDirectionSet A) {G : InterpFamily} (hG : IsValidInterpFamily A G)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {M_f : ℝ} (hM_f : 0 ≤ M_f)
    (hf : ∀ x ∈ box01, 0 ≤ f x ∧ f x ≤ M_f) {uSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ} {M : ℝ}
    (hbd : ∀ᶠ N in atTop, ∀ y ∈ grid01 N, 0 ≤ uSeq N y ∧ uSeq N y ≤ M)
    (hsol : ∀ᶠ N in atTop, IsDuSqSchemeSolution A f (quadSqrtInterp G) N (uSeq N))
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ inflowBoundary) :
    upperHalfRelaxed uSeq z = 0 ∧ lowerHalfRelaxed uSeq z = 0 := by
  classical
  rcases isCompactDirectionSet_iff.mp hA with ⟨hA_adm, _⟩
  rcases isValidInterpFamily_iff.mp hG with ⟨hG_mono, _, hG_const, hG_sup⟩
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := (isAdmissibleDirectionSet_iff.mp hA_adm).2.2
  have hbd_abs : ∀ᶠ N in atTop, ∀ y ∈ grid01 N, |uSeq N y| ≤ max M 0 :=
    hbd.mono fun N hN y hy ↦ abs_le.mpr
      ⟨by linarith [(hN y hy).1, le_max_right M 0], (hN y hy).2.trans (le_max_left M 0)⟩
  rw [mem_inflowBoundary_iff] at hz
  have hlo_ge : 0 ≤ lowerHalfRelaxed uSeq z := by
    rw [lowerHalfRelaxed_apply, Left.nonneg_neg_iff]
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hbd
    have hbd_neg : ∀ᶠ N in atTop, ∀ y ∈ grid01 N, |-uSeq N y| ≤ max M 0 :=
      hbd_abs.mono fun N hN y hy ↦ by simpa [abs_neg] using hN y hy
    exact upperHalfRelaxed_le_of_eventually_le hz.1 hbd_neg
      ⟨1, zero_lt_one, N₀, fun N hN y hy _ ↦ by linarith [(hN₀ N hN y hy).1]⟩
  have hup_le : upperHalfRelaxed uSeq z ≤ 0 := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    let ε := δ / 3; have hε : 0 < ε := by dsimp [ε]; positivity
    let M1 := max M 1
    have hM1_pos : 0 < M1 := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    let M2 := (4 * M1 / ε) * M_f
    let K := M2 ^ 2 / (2 * ε) + ε + 1
    have hK : 0 < K := by dsimp [K]; positivity
    let B_sq := M1 ^ 2 + (K + ε + 1) ^ 2 + 1
    have hB_sq : 0 < B_sq := by dsimp [B_sq]; positivity
    have hbar1 := affine_fin2_props (a := K) (b := ε) hK.le hε.le
    have hbar2 := affine_fin2_props (a := ε) (b := K) hε.le hK.le
    have hlin1_eq : duLinearBarrier M2 ε = fun w ↦ K * w 0 + ε * w 1 :=
      funext (duLinearBarrier_def M2 ε)
    have hlin2_eq : duLinearBarrierSwap M2 ε = fun w ↦ ε * w 0 + K * w 1 :=
      funext (duLinearBarrierSwap_def M2 ε)
    let ψ₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ (duLinearBarrier M2 ε w + ε / 4) ^ 2
    let ψ₂ : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ (duLinearBarrierSwap M2 ε w + ε / 4) ^ 2
    have hψ₁_cd : ContDiff ℝ ⊤ ψ₁ := ((hlin1_eq ▸ hbar1.1).add contDiff_const).pow 2
    have hψ₂_cd : ContDiff ℝ ⊤ ψ₂ := ((hlin2_eq ▸ hbar2.1).add contDiff_const).pow 2
    obtain ⟨ω₁, hω₁_m, hω₁⟩ :=
      isSuperlinearInterp_iff.mp hG_sup ψ₁ (hψ₁_cd.of_le le_top) B_sq hB_sq
    obtain ⟨ω₂, hω₂_m, hω₂⟩ :=
      isSuperlinearInterp_iff.mp hG_sup ψ₂ (hψ₂_cd.of_le le_top) B_sq hB_sq
    have htend (ω : ℝ → ℝ) (hm : IsModulusOfContinuity ω) :
        Tendsto (fun N ↦ ω (gridStep N)) atTop (𝓝 0) :=
      (isModulusOfContinuity_iff.mp hm).2.2.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          tendsto_gridStep_atTop ((eventually_ge_atTop 1).mono fun N hN ↦ gridStep_pos hN))
    have hgap_pos : 0 < ε ^ 2 * c₀ / 8 := by positivity
    obtain ⟨R_A, hR_A_pos, hR_A⟩ := hA.exists_norm_le
    have hKE_pos : 0 < (K + ε) ^ 2 * R_A ^ 2 + 1 := by positivity
    have hh_thresh : 0 < (ε ^ 2 * c₀ / 16) / ((K + ε) ^ 2 * R_A ^ 2 + 1) := by positivity
    have hev_bar : ∀ᶠ N in atTop, ∀ y ∈ grid01 N,
        (uSeq N y) ^ 2 ≤ ψ₁ y ∧ (uSeq N y) ^ 2 ≤ ψ₂ y := by
      filter_upwards [eventually_ge_atTop 1, hbd, hsol,
        (htend ω₁ hω₁_m).eventually (Iio_mem_nhds hgap_pos),
        (htend ω₂ hω₂_m).eventually (Iio_mem_nhds hgap_pos),
        tendsto_gridStep_atTop.eventually (Iio_mem_nhds hh_thresh)]
        with N hN hbdN hsolN h1N h2N hh_small
      rw [isDuSqSchemeSolution_iff] at hsolN
      have hh := gridStep_pos hN
      have hprove (Lfn : EuclideanSpace ℝ (Fin 2) → ℝ) (ω : ℝ → ℝ)
          (hωN : ω (gridStep N) < ε ^ 2 * c₀ / 8)
          (hL_nn : ∀ w ∈ grid01 N, 0 ≤ Lfn w)
          (hL_lip : ∀ x α, α ∈ A → |Lfn (x - gridStep N • α) - Lfn x| ≤
            gridStep N * (K + ε) * R_A)
          (hL_step : ∀ x ∈ gridInterior N, ∀ α ∈ A,
            Lfn (x - gridStep N • α) - Lfn x + gridStep N * M2 * Real.sqrt (α 0 * α 1) ≤
              -gridStep N * (ε * c₀ / 2))
          (hω_sup : ∀ x ∈ gridInterior N, ∀ α ∈ A, ∀ ξ : ℝ, |ξ| ≤ B_sq →
            |(G N x α (fun w ↦ (Lfn w + ε / 4) ^ 2 + ξ) -
              (Lfn (x - gridStep N • α) + ε / 4) ^ 2 - ξ) / gridStep N| ≤ ω (gridStep N)) :
          ∀ y ∈ grid01 N, (uSeq N y) ^ 2 ≤ (Lfn y + ε / 4) ^ 2 := by
        by_contra! hbad
        obtain ⟨y₀, hy₀, hy₀_gt⟩ := hbad
        have hfin := finite_grid01 N
        obtain ⟨ystar, hystar_f, hmax⟩ := hfin.toFinset.exists_max_image
          (fun w ↦ (uSeq N w) ^ 2 - (Lfn w + ε / 4) ^ 2)
          (hfin.toFinset_nonempty.mpr ⟨y₀, hy₀⟩)
        have hystar := hfin.mem_toFinset.mp hystar_f
        let ξ := (uSeq N ystar) ^ 2 - (Lfn ystar + ε / 4) ^ 2
        have hξ_pos : 0 < ξ :=
          lt_of_lt_of_le (sub_pos.mpr hy₀_gt) (hmax y₀ (hfin.mem_toFinset.mpr hy₀))
        have hystar_int : ystar ∈ gridInterior N := by
          have hu : ystar ∈ gridBoundary N ∪ gridInterior N := by rwa [← grid01_eq_union N]
          rcases hu with hb | hi
          · exfalso
            dsimp only [ξ] at hξ_pos
            rw [hsolN.1 ystar hb] at hξ_pos
            nlinarith [sq_nonneg (Lfn ystar + ε / 4)]
          · exact hi
        have hξ_B : |ξ| ≤ B_sq := by
          rw [abs_of_pos hξ_pos]
          have hu_le : uSeq N ystar ≤ M1 := (hbdN ystar hystar).2.trans (le_max_left M 1)
          have hu_sq : (uSeq N ystar) ^ 2 ≤ M1 ^ 2 := by
            nlinarith [(hbdN ystar hystar).1, hu_le]
          dsimp only [ξ, B_sq]
          linarith [sq_nonneg (Lfn ystar + ε / 4), sq_nonneg (K + ε + 1)]
        have hfx := hf ystar (grid01_subset_box01 N hystar)
        let t := uSeq N ystar
        have ht_le : t ≤ M1 := (hbdN ystar hystar).2.trans (le_max_left M 1)
        have ht_pos : 0 < t := by
          have h1 : (Lfn ystar + ε / 4) ^ 2 < t ^ 2 := by dsimp only [t, ξ] at *; linarith
          have h2 : 0 < Lfn ystar + ε / 4 := by linarith [hL_nn ystar hystar]
          nlinarith [(hbdN ystar hystar).1]
        have hlt_op : duSqSchemeOp A f (quadSqrtInterp G) N ystar t (uSeq N) < 0 := by
          rw [duSqSchemeOp_def]
          refine (csSup_le (hA.nonempty.image _) ?_).trans_lt
            (show -(ε ^ 2 * c₀ / 16) / (2 * t) < 0 from
              div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by positivity))
          rintro _ ⟨α, hα, rfl⟩
          dsimp only
          rw [quadSqrtInterp_sq_of_nonneg hG_mono hG_const hN hystar_int hα (uSeq N)]
          have hG_m : G N ystar α (fun w ↦ (uSeq N w) ^ 2) ≤
              G N ystar α (fun w ↦ (Lfn w + ε / 4) ^ 2 + ξ) :=
            isMonotoneInterp_iff.mp hG_mono N hN ystar hystar_int α hα _ _ fun w hw ↦ by
              have := hmax w (hfin.mem_toFinset.mpr hw); dsimp only [ξ] at this ⊢; linarith
          have hsup := hω_sup ystar hystar_int α hα ξ hξ_B
          rw [abs_div, abs_of_pos hh, div_le_iff₀ hh] at hsup
          let Δ := Lfn (ystar - gridStep N • α) - Lfn ystar
          have hG_up : G N ystar α (fun w ↦ (uSeq N w) ^ 2) - t ^ 2 ≤
              2 * (Lfn ystar + ε / 4) * Δ + Δ ^ 2 + ω (gridStep N) * gridStep N := by
            have ht2 : t ^ 2 = (Lfn ystar + ε / 4) ^ 2 + ξ := by dsimp only [t, ξ]; ring
            have hdiff_sq : (Lfn (ystar - gridStep N • α) + ε / 4) ^ 2 -
                (Lfn ystar + ε / 4) ^ 2 = 2 * (Lfn ystar + ε / 4) * Δ + Δ ^ 2 := by
              dsimp only [Δ]; ring
            linarith [(abs_le.mp hsup).2]
          have hΔ_sq : Δ ^ 2 ≤ gridStep N * (ε ^ 2 * c₀ / 16) := by
            have hlip : |Δ| ≤ gridStep N * (K + ε) * R_A := hL_lip ystar α hα
            have hnn_rhs : 0 ≤ gridStep N * (K + ε) * R_A :=
              (abs_nonneg Δ).trans hlip
            have hsq1 : Δ ^ 2 ≤ (gridStep N) ^ 2 * ((K + ε) ^ 2 * R_A ^ 2) := by
              calc Δ ^ 2 = |Δ| ^ 2 := (sq_abs Δ).symm
                _ ≤ (gridStep N * (K + ε) * R_A) ^ 2 :=
                    pow_le_pow_left₀ (abs_nonneg Δ) hlip 2
                _ = (gridStep N) ^ 2 * ((K + ε) ^ 2 * R_A ^ 2) := by ring
            have hsmall_mul : gridStep N * ((K + ε) ^ 2 * R_A ^ 2 + 1) < ε ^ 2 * c₀ / 16 :=
              (lt_div_iff₀ hKE_pos).mp hh_small
            have hsq2 : gridStep N * ((K + ε) ^ 2 * R_A ^ 2) ≤ ε ^ 2 * c₀ / 16 := by
              linarith [hh]
            calc Δ ^ 2 ≤ gridStep N * (gridStep N * ((K + ε) ^ 2 * R_A ^ 2)) := by
                  linarith [show (gridStep N) ^ 2 * ((K + ε) ^ 2 * R_A ^ 2) =
                    gridStep N * (gridStep N * ((K + ε) ^ 2 * R_A ^ 2)) by ring]
              _ ≤ gridStep N * (ε ^ 2 * c₀ / 16) := mul_le_mul_of_nonneg_left hsq2 hh.le
          exact quadInterp_barrier_bound_step hh ht_pos ht_le hM_f hfx.2 hε hc₀_pos
            (Real.sqrt_nonneg _) (hL_nn ystar hystar) hG_up hΔ_sq hωN
            (hL_step ystar hystar_int α hα)
        have hM_G : ∀ α ∈ A, |quadSqrtInterp G N ystar α (uSeq N)| ≤ M1 := fun α hα ↦ by
          have hsq_bd : ∀ w ∈ grid01 N, 0 ≤ (uSeq N w) ^ 2 ∧ (uSeq N w) ^ 2 ≤ M1 ^ 2 :=
            fun w hw ↦ ⟨sq_nonneg _,
              pow_le_pow_left₀ (hbdN w hw).1 ((hbdN w hw).2.trans (le_max_left M 1)) 2⟩
          have hGb := interp_bdd_of_grid01_bdd hG_mono hG_const hN hystar_int hα hsq_bd
          rw [quadSqrtInterp_def, max_eq_left hGb.1, abs_of_nonneg (Real.sqrt_nonneg _)]
          exact (Real.sqrt_le_sqrt hGb.2).trans_eq (Real.sqrt_sq hM1_pos.le)
        have h0 := (duSqSchemeOp_eq_zero_iff hA f hN ht_pos hfx.1 (uSeq N)
          hM1_pos.le hM_G).mpr (hsolN.2 ystar hystar_int)
        linarith
      intro y hy
      refine ⟨hprove (duLinearBarrier M2 ε) ω₁ h1N
        (fun w hw ↦ hlin1_eq ▸ (hbar1.2.1 w (grid01_subset_box01 N hw)).1)
        (fun x α hα ↦ by
          simpa only [hlin1_eq] using hbar1.2.2 x α hh.le (hR_A α hα))
        (fun x _ α hα ↦ by
          have hlin : duLinearBarrier M2 ε (x - gridStep N • α) - duLinearBarrier M2 ε x =
              gridStep N * (-(M2 ^ 2 / (2 * ε) + ε + 1) * α 0 - ε * α 1) := by
            simp only [duLinearBarrier_def, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
          have hg1 := am_gm_barrier_gap M2 hε ((isAdmissibleDirectionSet_iff.mp hA_adm).1 hα)
            (hc₀ α hα)
          have hm := mul_le_mul_of_nonneg_left hg1 hh.le
          rw [hlin]
          linarith [show gridStep N * (-(M2 ^ 2 / (2 * ε) + ε + 1) * α 0 - ε * α 1 +
              M2 * Real.sqrt (α 0 * α 1)) =
            gridStep N * (-(M2 ^ 2 / (2 * ε) + ε + 1) * α 0 - ε * α 1) +
              gridStep N * M2 * Real.sqrt (α 0 * α 1) by ring,
            show gridStep N * (-(ε / 2) * c₀) = -gridStep N * (ε * c₀ / 2) by ring])
        (hω₁ N hN) y hy,
        hprove (duLinearBarrierSwap M2 ε) ω₂ h2N
        (fun w hw ↦ hlin2_eq ▸ (hbar2.2.1 w (grid01_subset_box01 N hw)).1)
        (fun x α hα ↦ by
          simpa only [hlin2_eq, add_comm ε K] using hbar2.2.2 x α hh.le (hR_A α hα))
        (fun x _ α hα ↦ by
          let α' := vec2 (α 1) (α 0)
          have hnn := mem_nonnegQuadrant_iff.mp ((isAdmissibleDirectionSet_iff.mp hA_adm).1 hα)
          have hα'_nn : α' ∈ nonnegQuadrant :=
            mem_nonnegQuadrant_iff.mpr (by simpa [α'] using ⟨hnn.2, hnn.1⟩)
          have hα'_c : c₀ ≤ ‖α'‖ := (hc₀ α hα).trans_eq (by
            rw [norm_eq_sqrt_fin2, norm_eq_sqrt_fin2]
            simp only [α', vec2_zero_apply, vec2_one_apply, add_comm])
          have hg2 := am_gm_barrier_gap M2 hε hα'_nn hα'_c
          simp only [α', vec2_zero_apply, vec2_one_apply, mul_comm (α 1) (α 0)] at hg2
          have hlin : duLinearBarrierSwap M2 ε (x - gridStep N • α) - duLinearBarrierSwap M2 ε x =
              gridStep N * (-ε * α 0 - (M2 ^ 2 / (2 * ε) + ε + 1) * α 1) := by
            simp only [duLinearBarrierSwap_def, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
          have hm := mul_le_mul_of_nonneg_left hg2 hh.le
          rw [hlin]
          linarith [show gridStep N * (-(M2 ^ 2 / (2 * ε) + ε + 1) * α 1 - ε * α 0 +
              M2 * Real.sqrt (α 0 * α 1)) =
            gridStep N * (-ε * α 0 - (M2 ^ 2 / (2 * ε) + ε + 1) * α 1) +
              gridStep N * M2 * Real.sqrt (α 0 * α 1) by ring,
            show gridStep N * (-(ε / 2) * c₀) = -gridStep N * (ε * c₀ / 2) by ring])
        (hω₂ N hN) y hy⟩
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hev_bar.and hbd)
    refine upperHalfRelaxed_le_of_eventually_le hz.1 hbd_abs ⟨ε / K, div_pos hε hK, N₀,
      fun N hN y hy hdy ↦ ?_⟩
    have hy_box := mem_box01_iff.mp (grid01_subset_box01 N hy)
    have hu_nn : 0 ≤ uSeq N y := ((hN₀ N hN).2 y hy).1
    rcases hz.2 with hz0 | hz1
    · have hy0 : y 0 < ε / K := by
        have := (abs_apply_le_norm_fin2 (y - z) 0).trans_lt (by simpa [dist_eq_norm] using hdy)
        rw [PiLp.sub_apply, hz0, sub_zero, abs_of_nonneg hy_box.1.1] at this; exact this
      have hb_sq := ((hN₀ N hN).1 y hy).1
      have hbar_nn : 0 ≤ duLinearBarrier M2 ε y + ε / 4 := by
        have := (hbar1.2.1 y (grid01_subset_box01 N hy)).1
        rw [← funext_iff.mp hlin1_eq y] at this
        linarith
      have hb_u : uSeq N y ≤ K * y 0 + ε * y 1 + ε / 4 := by
        have := (Real.sqrt_sq hu_nn).symm.trans_le
          ((Real.sqrt_le_sqrt hb_sq).trans_eq (Real.sqrt_sq hbar_nn))
        simpa only [hlin1_eq] using this
      have hmul : K * y 0 ≤ ε :=
        (mul_le_mul_of_nonneg_left hy0.le hK.le).trans_eq (mul_div_cancel₀ ε hK.ne')
      have hy1_le : ε * y 1 ≤ ε := by linarith [mul_le_of_le_one_right hε.le hy_box.2.2]
      have h3ε : 3 * ε = δ := by dsimp only [ε]; ring
      linarith
    · have hy1 : y 1 < ε / K := by
        have := (abs_apply_le_norm_fin2 (y - z) 1).trans_lt (by simpa [dist_eq_norm] using hdy)
        rw [PiLp.sub_apply, hz1, sub_zero, abs_of_nonneg hy_box.2.1] at this; exact this
      have hb_sq := ((hN₀ N hN).1 y hy).2
      have hbar_nn : 0 ≤ duLinearBarrierSwap M2 ε y + ε / 4 := by
        have := (hbar2.2.1 y (grid01_subset_box01 N hy)).1
        rw [← funext_iff.mp hlin2_eq y] at this
        linarith
      have hb_u : uSeq N y ≤ ε * y 0 + K * y 1 + ε / 4 := by
        have := (Real.sqrt_sq hu_nn).symm.trans_le
          ((Real.sqrt_le_sqrt hb_sq).trans_eq (Real.sqrt_sq hbar_nn))
        simpa only [hlin2_eq] using this
      have hmul : K * y 1 ≤ ε :=
        (mul_le_mul_of_nonneg_left hy1.le hK.le).trans_eq (mul_div_cancel₀ ε hK.ne')
      have hy0_le : ε * y 0 ≤ ε := by linarith [mul_le_of_le_one_right hε.le hy_box.1.2]
      have h3ε : 3 * ε = δ := by dsimp only [ε]; ring
      linarith
  have hord := lowerHalfRelaxed_le_upperHalfRelaxed hz.1 hbd_abs
  exact ⟨by linarith, by linarith⟩

end Papers.arxiv_2103_16537
