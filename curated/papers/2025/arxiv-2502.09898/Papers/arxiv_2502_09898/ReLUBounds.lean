module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Freeman, Daniel Haider, "Optimal
   lower Lipschitz bounds for ReLU layers, saturation, and phase retrieval", arXiv:2502.09898
   (v1), https://arxiv.org/abs/2502.09898. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_09898.PhaseSpace

/-!
# Optimal Lower Lipschitz Bounds for ReLU Layers

Formalizes Section 3.1 of `arXiv:2502.09898v1` ("Optimal lower Lipschitz bounds for ReLU layers,
saturation, and phase retrieval" by Daniel Freeman and Daniel Haider): the input-dependent and
minimal active lower frame bounds $A_\alpha(x)$ and $A_\alpha$, the midpoint active-set inclusion
and coordinate comparison lemmas, the pairwise lower Lipschitz estimate for ReLU layers
(Theorem 3.1), the global two-sided bound $\frac{1}{2}\sqrt{A_\alpha} \le \kappa_L \le
\sqrt{A_\alpha}$ (Corollary 3.2), and the doubled-frame construction $(\phi_i)_{i \in I} \cup
(-\phi_i)_{i \in I}$ achieving $\kappa_L = \frac{1}{\sqrt{2}}\sqrt{A_\alpha}$ (Proposition 3.3).

## Main declarations

* Optimal ReLU lower frame bounds: `reluOptLowerBoundAt`, `reluOptLowerBoundAt_def`,
  `reluOptLowerBound`, `reluOptLowerBound_def`, `exists_minimizer_reluOptLowerBound`,
  `reluOptLowerBound_le`, `reluOptLowerBound_nonneg`, `pos_reluOptLowerBound_of_forall_isFrame`.
* Midpoint coordinate-set and coordinate-bound lemmas: `reluActive_inter_subset_midpoint`,
  `reluActive_midpoint_subset_union`, `relu_midpoint_coord_bound`.
* Main ReLU stability bounds: `reluLayer_pair_lower_bound` (Theorem 3.1),
  `optLowerLip_reluLayer_le_sqrt`, `optLowerLip_reluLayer_bounds` (Corollary 3.2).
* Doubled-frame sharpness example: `doubledFrame`, `doubledFrame_def`, `doubledFrame_inl`,
  `doubledFrame_inr`, `doubledFrame_reluLayer_injective` (Proposition 3.3 (i)),
  `doubledFrame_reluOptLowerBound_eq` (Proposition 3.3 (ii)),
  `doubledFrame_optLowerLip_eq` (Proposition 3.3 (iii)).

## Source correspondence

From `main.tex` (`arXiv:2502.09898v1`, Section 3.1):
* Equation `(11)` (lines 368–371): `reluOptLowerBoundAt`, `reluOptLowerBound`,
  `exists_minimizer_reluOptLowerBound`, `reluOptLowerBound_le`, `reluOptLowerBound_nonneg`,
  `pos_reluOptLowerBound_of_forall_isFrame`.
* Prose lines 372–374: `optLowerLip_reluLayer_le_sqrt`.
* `\label{thm:relu}` (Theorem 3.1, lines 381–436): `reluLayer_pair_lower_bound`.
* `\label{eq:relu1}` (line 399): `reluActive_inter_subset_midpoint`.
* `\label{eq:relu2}` (line 406): `reluActive_midpoint_subset_union`.
* `\label{E:half}` (line 418): `relu_midpoint_coord_bound`.
* `\label{cor:lip}` (Corollary 3.2, lines 445–454): `optLowerLip_reluLayer_bounds`.
* `\label{prop:ex}` (Proposition 3.3, lines 459–503): `doubledFrame`,
  `doubledFrame_reluLayer_injective`, `doubledFrame_reluOptLowerBound_eq`,
  `doubledFrame_optLowerLip_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Papers.arxiv_2502_09898

/-! ### Optimal ReLU Lower Frame Bounds -/

section ReLUFrameBounds

variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype I]

/-- Optimal lower frame bound `A_α(x)` of the active ReLU subfamily `(Φ i)_{i ∈ I_α(x)}`. -/
noncomputable def reluOptLowerBoundAt (Φ : I → E) (α : I → ℝ) (x : E) : ℝ :=
  subfamilyOptLowerFrameBound Φ (reluActive Φ α x)

/-- Definitional equation for `reluOptLowerBoundAt`. -/
theorem reluOptLowerBoundAt_def (Φ : I → E) (α : I → ℝ) (x : E) :
    reluOptLowerBoundAt Φ α x = subfamilyOptLowerFrameBound Φ (reluActive Φ α x) := rfl

/-- Minimal active lower frame bound `A_α = inf_{x : E} A_α(x)` over all active coordinate
sets. -/
noncomputable def reluOptLowerBound (Φ : I → E) (α : I → ℝ) : ℝ :=
  sInf (Set.range (reluOptLowerBoundAt Φ α))

/-- Definitional equation for `reluOptLowerBound`. -/
theorem reluOptLowerBound_def (Φ : I → E) (α : I → ℝ) :
    reluOptLowerBound Φ α = sInf (Set.range (reluOptLowerBoundAt Φ α)) := rfl

/-- Since there are only finitely many active subsets `I_α(x) ⊆ I`, the infimum `A_α` is attained
at some `xStar : E`. -/
theorem exists_minimizer_reluOptLowerBound (Φ : I → E) (α : I → ℝ) :
    ∃ xStar : E, reluOptLowerBoundAt Φ α xStar = reluOptLowerBound Φ α := by
  classical
  let S : Finset ℝ :=
    (Finset.univ.image (subfamilyOptLowerFrameBound Φ)).filter
      (· ∈ Set.range (reluOptLowerBoundAt Φ α))
  have hSne : S.Nonempty := by
    refine ⟨reluOptLowerBoundAt Φ α 0, Finset.mem_filter.mpr ⟨?_, ⟨0, rfl⟩⟩⟩
    exact Finset.mem_image.mpr ⟨reluActive Φ α 0, Finset.mem_univ _, rfl⟩
  have hmin_mem : S.min' hSne ∈ S := Finset.min'_mem S hSne
  obtain ⟨xStar, hxStar⟩ : S.min' hSne ∈ Set.range (reluOptLowerBoundAt Φ α) :=
    (Finset.mem_filter.mp hmin_mem).2
  refine ⟨xStar, hxStar.trans (le_antisymm ?_ ?_)⟩
  · refine le_csInf ⟨_, ⟨0, rfl⟩⟩ ?_
    rintro _ ⟨y, rfl⟩
    refine Finset.min'_le S _ (Finset.mem_filter.mpr ⟨?_, ⟨y, rfl⟩⟩)
    exact Finset.mem_image.mpr ⟨reluActive Φ α y, Finset.mem_univ _, rfl⟩
  · refine csInf_le ⟨0, ?_⟩ ⟨xStar, hxStar⟩
    rintro _ ⟨y, rfl⟩
    exact subfamilyOptLowerFrameBound_nonneg Φ (reluActive Φ α y)

/-- `reluOptLowerBound Φ α` is at most `reluOptLowerBoundAt Φ α x` for every `x : E`. -/
theorem reluOptLowerBound_le (Φ : I → E) (α : I → ℝ) (x : E) :
    reluOptLowerBound Φ α ≤ reluOptLowerBoundAt Φ α x := by
  refine csInf_le ⟨0, ?_⟩ ⟨x, rfl⟩
  rintro _ ⟨y, rfl⟩
  exact subfamilyOptLowerFrameBound_nonneg Φ (reluActive Φ α y)

/-- Nonnegativity of `reluOptLowerBound`. -/
theorem reluOptLowerBound_nonneg (Φ : I → E) (α : I → ℝ) :
    0 ≤ reluOptLowerBound Φ α := by
  refine Real.sInf_nonneg ?_
  rintro _ ⟨x, rfl⟩
  exact subfamilyOptLowerFrameBound_nonneg Φ (reluActive Φ α x)

/-- If every active subfamily `(Φ i)_{i ∈ I_α(x)}` is a frame, then `0 < reluOptLowerBound Φ α`. -/
theorem pos_reluOptLowerBound_of_forall_isFrame [Nontrivial E] {Φ : I → E} {α : I → ℝ}
    (hframe : ∀ x : E, FiniteFrame.IsFrame ℝ (subfamily Φ (reluActive Φ α x))) :
    0 < reluOptLowerBound Φ α := by
  obtain ⟨xStar, hxStar⟩ := exists_minimizer_reluOptLowerBound Φ α
  rw [← hxStar]
  exact pos_subfamilyOptLowerFrameBound_iff_isFrame.mpr (hframe xStar)

end ReLUFrameBounds

/-! ### Midpoint Coordinate-Set and Coordinate-Bound Lemmas -/

section MidpointLemmas

variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype I] [DecidableEq I]

/-- Any coordinate active at both `x` and `y` is also active at the midpoint `(x + y) / 2`. -/
theorem reluActive_inter_subset_midpoint (Φ : I → E) (α : I → ℝ) (x y : E) :
    reluActive Φ α x ∩ reluActive Φ α y ⊆ reluActive Φ α ((1 / 2 : ℝ) • (x + y)) := by
  intro i hi
  rw [Finset.mem_inter, mem_reluActive_iff, mem_reluActive_iff] at hi
  rw [mem_reluActive_iff, inner_smul_left, inner_add_left]
  simp only [RCLike.conj_to_real]
  linarith

/-- Any coordinate active at the midpoint `(x + y) / 2` is active at `x` or at `y`. -/
theorem reluActive_midpoint_subset_union (Φ : I → E) (α : I → ℝ) (x y : E) :
    reluActive Φ α ((1 / 2 : ℝ) • (x + y)) ⊆ reluActive Φ α x ∪ reluActive Φ α y := by
  intro i hi
  rw [mem_reluActive_iff, inner_smul_left, inner_add_left] at hi
  simp only [RCLike.conj_to_real] at hi
  rw [Finset.mem_union, mem_reluActive_iff, mem_reluActive_iff]
  by_cases hx : α i ≤ ⟪x, Φ i⟫_ℝ
  · exact Or.inl hx
  · exact Or.inr (by linarith)

/-- On `(I_α(x) \ I_α(y)) ∩ I_α((x + y) / 2)`, `|⟪x - y, Φ i⟫_ℝ| ≤ 2 * |⟪x, Φ i⟫_ℝ - α i|`. -/
theorem relu_midpoint_coord_bound {Φ : I → E} {α : I → ℝ} {x y : E} {i : I}
    (hi : i ∈ (reluActive Φ α x \ reluActive Φ α y) ∩
      reluActive Φ α ((1 / 2 : ℝ) • (x + y))) :
    |⟪x - y, Φ i⟫_ℝ| ≤ 2 * |⟪x, Φ i⟫_ℝ - α i| := by
  rw [Finset.mem_inter, Finset.mem_sdiff, mem_reluActive_iff, mem_reluActive_iff,
    mem_reluActive_iff, inner_smul_left, inner_add_left] at hi
  simp only [RCLike.conj_to_real] at hi
  obtain ⟨⟨hx, hy⟩, hm⟩ := hi
  push Not at hy
  have hdiff_nonneg : 0 ≤ ⟪x - y, Φ i⟫_ℝ := by
    rw [inner_sub_left]
    linarith
  have hx_nonneg : 0 ≤ ⟪x, Φ i⟫_ℝ - α i := sub_nonneg.mpr hx
  rw [abs_of_nonneg hdiff_nonneg, abs_of_nonneg hx_nonneg, inner_sub_left]
  linarith

end MidpointLemmas

/-! ### Theorem 3.1 and Corollary 3.2: Lower Lipschitz Bounds for ReLU Layers -/

section ReLULowerLipschitz

variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype I]

private lemma relu_diff_sq_mem_sdiff_left [DecidableEq I] {Φ : I → E} {α : I → ℝ} {x y : E}
    {i : I} (hi : i ∈ reluActive Φ α x \ reluActive Φ α y) :
    (relu (⟪x, Φ i⟫_ℝ - α i) - relu (⟪y, Φ i⟫_ℝ - α i)) ^ 2 = (⟪x, Φ i⟫_ℝ - α i) ^ 2 := by
  rw [Finset.mem_sdiff, mem_reluActive_iff, mem_reluActive_iff] at hi
  push Not at hi
  rw [relu_of_nonneg (sub_nonneg.mpr hi.1), relu_of_nonpos (sub_nonpos.mpr hi.2.le), sub_zero]

private lemma relu_diff_sq_mem_inter [DecidableEq I] {Φ : I → E} {α : I → ℝ} {x y : E}
    {i : I} (hi : i ∈ reluActive Φ α x ∩ reluActive Φ α y) :
    (relu (⟪x, Φ i⟫_ℝ - α i) - relu (⟪y, Φ i⟫_ℝ - α i)) ^ 2 = ⟪x - y, Φ i⟫_ℝ ^ 2 := by
  rw [Finset.mem_inter, mem_reluActive_iff, mem_reluActive_iff] at hi
  rw [relu_of_nonneg (sub_nonneg.mpr hi.1), relu_of_nonneg (sub_nonneg.mpr hi.2), inner_sub_left]
  ring

private lemma relu_diff_sq_mem_compl_union [DecidableEq I] {Φ : I → E} {α : I → ℝ} {x y : E}
    {i : I} (hi : i ∈ (reluActive Φ α x ∪ reluActive Φ α y)ᶜ) :
    (relu (⟪x, Φ i⟫_ℝ - α i) - relu (⟪y, Φ i⟫_ℝ - α i)) ^ 2 = 0 := by
  rw [Finset.mem_compl, Finset.mem_union, not_or, mem_reluActive_iff, mem_reluActive_iff] at hi
  push Not at hi
  rw [relu_of_nonpos (sub_nonpos.mpr hi.1.le), relu_of_nonpos (sub_nonpos.mpr hi.2.le)]
  ring

/-- **Theorem 3.1**: Pairwise lower Lipschitz bound for `reluLayer Φ α`
governed by the optimal lower frame bound at the midpoint `(x + y) / 2`. -/
theorem reluLayer_pair_lower_bound (Φ : I → E) (α : I → ℝ) (x y : E) :
    (1 / 4 : ℝ) * reluOptLowerBoundAt Φ α ((1 / 2 : ℝ) • (x + y)) * ‖x - y‖ ^ 2 ≤
      ‖reluLayer Φ α x - reluLayer Φ α y‖ ^ 2 := by
  classical
  let Ix := reluActive Φ α x
  let Iy := reluActive Φ α y
  let m : E := (1 / 2 : ℝ) • (x + y)
  let Im := reluActive Φ α m
  let f : I → ℝ := fun i ↦ (relu (⟪x, Φ i⟫_ℝ - α i) - relu (⟪y, Φ i⟫_ℝ - α i)) ^ 2
  have hnorm_sq : ‖reluLayer Φ α x - reluLayer Φ α y‖ ^ 2 = ∑ i : I, f i := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [f, Real.norm_eq_abs, sq_abs]
  have hunion_eq : (Ix \ Iy) ∪ (Iy \ Ix) ∪ (Ix ∩ Iy) = Ix ∪ Iy := by
    ext i
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hdisj1 : Disjoint (Ix \ Iy) (Iy \ Ix) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_sdiff] at hi1 hi2
    exact hi2.2 hi1.1
  have hdisj2 : Disjoint ((Ix \ Iy) ∪ (Iy \ Ix)) (Ix ∩ Iy) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter] at hi1 hi2
    rcases hi1 with ⟨_, hny⟩ | ⟨_, hnx⟩
    · exact hny hi2.2
    · exact hnx hi2.1
  have hpart : ∑ i : I, f i =
      (∑ i ∈ Ix \ Iy, f i) + (∑ i ∈ Iy \ Ix, f i) +
        (∑ i ∈ Ix ∩ Iy, f i) + (∑ i ∈ (Ix ∪ Iy)ᶜ, f i) := by
    calc ∑ i : I, f i
        = ∑ i ∈ (Ix ∪ Iy) ∪ (Ix ∪ Iy)ᶜ, f i := by rw [Finset.union_compl]
      _ = (∑ i ∈ Ix ∪ Iy, f i) + (∑ i ∈ (Ix ∪ Iy)ᶜ, f i) :=
          Finset.sum_union disjoint_compl_right
      _ = (∑ i ∈ (Ix \ Iy) ∪ (Iy \ Ix) ∪ (Ix ∩ Iy), f i) + (∑ i ∈ (Ix ∪ Iy)ᶜ, f i) := by
          rw [hunion_eq]
      _ = (∑ i ∈ Ix \ Iy, f i) + (∑ i ∈ Iy \ Ix, f i) +
            (∑ i ∈ Ix ∩ Iy, f i) + (∑ i ∈ (Ix ∪ Iy)ᶜ, f i) := by
          rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1]
  have hsum1 : ∑ i ∈ (Ix \ Iy) ∩ Im, (1 / 4 : ℝ) * ⟪x - y, Φ i⟫_ℝ ^ 2 ≤
      ∑ i ∈ Ix \ Iy, f i := by
    calc ∑ i ∈ (Ix \ Iy) ∩ Im, (1 / 4 : ℝ) * ⟪x - y, Φ i⟫_ℝ ^ 2
        ≤ ∑ i ∈ (Ix \ Iy) ∩ Im, f i := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hmem : i ∈ Ix \ Iy := (Finset.mem_inter.mp hi).1
          have hb := relu_midpoint_coord_bound hi
          have hsq : ⟪x - y, Φ i⟫_ℝ ^ 2 ≤ (2 * |⟪x, Φ i⟫_ℝ - α i|) ^ 2 := by
            simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hb 2
          dsimp only [f]
          rw [relu_diff_sq_mem_sdiff_left hmem]
          linarith [sq_abs (⟪x, Φ i⟫_ℝ - α i)]
      _ ≤ ∑ i ∈ Ix \ Iy, f i :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left fun _ _ _ ↦ sq_nonneg _
  have hsum2 : ∑ i ∈ (Iy \ Ix) ∩ Im, (1 / 4 : ℝ) * ⟪x - y, Φ i⟫_ℝ ^ 2 ≤
      ∑ i ∈ Iy \ Ix, f i := by
    calc ∑ i ∈ (Iy \ Ix) ∩ Im, (1 / 4 : ℝ) * ⟪x - y, Φ i⟫_ℝ ^ 2
        ≤ ∑ i ∈ (Iy \ Ix) ∩ Im, f i := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hmem : i ∈ Iy \ Ix := (Finset.mem_inter.mp hi).1
          have hi' : i ∈ (reluActive Φ α y \ reluActive Φ α x) ∩
              reluActive Φ α ((1 / 2 : ℝ) • (y + x)) := by
            simpa only [m, Im, add_comm y x] using hi
          have hb := relu_midpoint_coord_bound hi'
          have hsymm : |⟪y - x, Φ i⟫_ℝ| = |⟪x - y, Φ i⟫_ℝ| := by
            rw [inner_sub_left, inner_sub_left, abs_sub_comm]
          rw [hsymm] at hb
          have hsq : ⟪x - y, Φ i⟫_ℝ ^ 2 ≤ (2 * |⟪y, Φ i⟫_ℝ - α i|) ^ 2 := by
            simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hb 2
          have hf_symm : f i = (relu (⟪y, Φ i⟫_ℝ - α i) - relu (⟪x, Φ i⟫_ℝ - α i)) ^ 2 := by
            dsimp only [f]
            ring
          rw [hf_symm, relu_diff_sq_mem_sdiff_left hmem]
          linarith [sq_abs (⟪y, Φ i⟫_ℝ - α i)]
      _ ≤ ∑ i ∈ Iy \ Ix, f i :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left fun _ _ _ ↦ sq_nonneg _
  have hsum3 : ∑ i ∈ (Ix ∩ Iy) ∩ Im, (1 / 4 : ℝ) * ⟪x - y, Φ i⟫_ℝ ^ 2 ≤
      ∑ i ∈ Ix ∩ Iy, f i := by
    have hinter_eq : (Ix ∩ Iy) ∩ Im = Ix ∩ Iy :=
      Finset.inter_eq_left.mpr (reluActive_inter_subset_midpoint Φ α x y)
    rw [hinter_eq]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    dsimp only [f]
    rw [relu_diff_sq_mem_inter hi]
    linarith [sq_nonneg ⟪x - y, Φ i⟫_ℝ]
  have hsum4 : ∑ i ∈ (Ix ∪ Iy)ᶜ, f i = 0 :=
    Finset.sum_eq_zero fun _ hi ↦ relu_diff_sq_mem_compl_union hi
  have hmid_union :
      ((Ix \ Iy) ∩ Im) ∪ ((Iy \ Ix) ∩ Im) ∪ ((Ix ∩ Iy) ∩ Im) = Im := by
    rw [← Finset.union_inter_distrib_right, ← Finset.union_inter_distrib_right, hunion_eq]
    exact Finset.inter_eq_right.mpr (reluActive_midpoint_subset_union Φ α x y)
  have hdisj1' : Disjoint ((Ix \ Iy) ∩ Im) ((Iy \ Ix) ∩ Im) :=
    hdisj1.mono Finset.inter_subset_left Finset.inter_subset_left
  have hdisj2' : Disjoint (((Ix \ Iy) ∩ Im) ∪ ((Iy \ Ix) ∩ Im)) ((Ix ∩ Iy) ∩ Im) := by
    rw [← Finset.union_inter_distrib_right]
    exact hdisj2.mono Finset.inter_subset_left Finset.inter_subset_left
  have hmid_sum : ∑ i ∈ Im, (1 / 4 : ℝ) * ⟪x - y, Φ i⟫_ℝ ^ 2 ≤
      ‖reluLayer Φ α x - reluLayer Φ α y‖ ^ 2 := by
    rw [hnorm_sq, hpart, hsum4, add_zero, ← hmid_union,
      Finset.sum_union hdisj2', Finset.sum_union hdisj1']
    linarith
  have hframe := subfamilyOptLowerFrameBound_spec Φ Im (x - y)
  have hcomm : ∑ i ∈ Im, ⟪Φ i, x - y⟫_ℝ ^ 2 = ∑ i ∈ Im, ⟪x - y, Φ i⟫_ℝ ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm]
  rw [hcomm] at hframe
  calc (1 / 4 : ℝ) * reluOptLowerBoundAt Φ α ((1 / 2 : ℝ) • (x + y)) * ‖x - y‖ ^ 2
      = (1 / 4 : ℝ) * (reluOptLowerBoundAt Φ α m * ‖x - y‖ ^ 2) := by ring
    _ ≤ (1 / 4 : ℝ) * ∑ i ∈ Im, ⟪x - y, Φ i⟫_ℝ ^ 2 :=
        mul_le_mul_of_nonneg_left hframe (by norm_num)
    _ = ∑ i ∈ Im, (1 / 4 : ℝ) * ⟪x - y, Φ i⟫_ℝ ^ 2 := Finset.mul_sum _ _ _
    _ ≤ ‖reluLayer Φ α x - reluLayer Φ α y‖ ^ 2 := hmid_sum

private lemma exists_ball_inactive_of_reluActive (Φ : I → E) (α : I → ℝ) (xStar : E) :
    ∃ r : ℝ, 0 < r ∧ ∀ z ∈ Metric.ball xStar r, ∀ i ∉ reluActive Φ α xStar, ⟪z, Φ i⟫_ℝ < α i := by
  classical
  let Jc : Finset I := (reluActive Φ α xStar)ᶜ
  by_cases hne : Jc.Nonempty
  · let δ : I → ℝ := fun i ↦ (α i - ⟪xStar, Φ i⟫_ℝ) / (‖Φ i‖ + 1)
    have hδ_pos : ∀ i ∈ Jc, 0 < δ i := by
      intro i hi
      simp only [Jc, Finset.mem_compl, mem_reluActive_iff, not_le] at hi
      exact div_pos (sub_pos.mpr hi) (by positivity)
    refine ⟨Jc.inf' hne δ, (Finset.lt_inf'_iff hne).mpr hδ_pos, fun z hz i hi ↦ ?_⟩
    have hiJc : i ∈ Jc := Finset.mem_compl.mpr hi
    have hlt : dist z xStar < δ i := (Metric.mem_ball.mp hz).trans_le (Finset.inf'_le δ hiJc)
    rw [dist_eq_norm] at hlt
    simp only [mem_reluActive_iff, not_le] at hi
    have hgap : 0 < α i - ⟪xStar, Φ i⟫_ℝ := sub_pos.mpr hi
    have h1 : ⟪z, Φ i⟫_ℝ - ⟪xStar, Φ i⟫_ℝ ≤ ‖z - xStar‖ * ‖Φ i‖ := by
      rw [← inner_sub_left]
      exact (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    have h2 : ‖z - xStar‖ * ‖Φ i‖ ≤ δ i * ‖Φ i‖ :=
      mul_le_mul_of_nonneg_right hlt.le (norm_nonneg _)
    have h3 : δ i * ‖Φ i‖ < α i - ⟪xStar, Φ i⟫_ℝ := by
      dsimp only [δ]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  · refine ⟨1, zero_lt_one, fun _ _ i hi ↦ ?_⟩
    exfalso
    exact hne ⟨i, Finset.mem_compl.mpr hi⟩

/-- Upper bound `κ_L ≤ √A_α` on the optimal lower Lipschitz constant of `reluLayer Φ α`
(lines 372–374 of `main.tex`). -/
theorem optLowerLip_reluLayer_le_sqrt [FiniteDimensional ℝ E] [Nontrivial E]
    (Φ : I → E) (α : I → ℝ) :
    optLowerLip (reluLayer Φ α) ≤ Real.sqrt (reluOptLowerBound Φ α) := by
  obtain ⟨xStar, hxStar⟩ := exists_minimizer_reluOptLowerBound Φ α
  let J := reluActive Φ α xStar
  obtain ⟨r, hr_pos, hr_ball⟩ := exists_ball_inactive_of_reluActive Φ α xStar
  obtain ⟨u, hu_norm, hu_eq⟩ := exists_unit_vector_subfamilyOptLowerFrameBound Φ J
  have hu_frame : ∑ i ∈ J, ⟪Φ i, u⟫_ℝ ^ 2 = reluOptLowerBound Φ α := hu_eq.trans hxStar
  let y : E := xStar + (r / 2) • u
  have hxy_ne : xStar ≠ y := by
    intro heq
    have hsmul : (r / 2) • u = 0 := by
      have : y - xStar = 0 := sub_eq_zero.mpr heq.symm
      simpa [y] using this
    have hnorm : ‖(r / 2) • u‖ = r / 2 := by
      rw [norm_smul, hu_norm, mul_one, Real.norm_eq_abs, abs_of_pos (half_pos hr_pos)]
    rw [hsmul, norm_zero] at hnorm
    linarith
  have hy_ball : y ∈ Metric.ball xStar r := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hdiff : y - xStar = (r / 2) • u := add_sub_cancel_left xStar _
    rw [hdiff, norm_smul, hu_norm, mul_one, Real.norm_eq_abs, abs_of_pos (half_pos hr_pos)]
    linarith
  have hdist_xy : dist xStar y = r / 2 := by
    rw [dist_eq_norm]
    have hdiff : xStar - y = (-(r / 2)) • u := by
      dsimp only [y]
      rw [← sub_sub, sub_self, zero_sub, neg_smul]
    rw [hdiff, norm_smul, hu_norm, mul_one, Real.norm_eq_abs, abs_neg,
      abs_of_pos (half_pos hr_pos)]
  have hpair_sq : dist (reluLayer Φ α xStar) (reluLayer Φ α y) ^ 2 ≤
      (Real.sqrt (reluOptLowerBound Φ α) * dist xStar y) ^ 2 := by
    rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, mul_pow,
      Real.sq_sqrt (reluOptLowerBound_nonneg Φ α), hdist_xy]
    have hsum_J : ∑ i : I, ‖(reluLayer Φ α xStar - reluLayer Φ α y) i‖ ^ 2 =
        ∑ i ∈ J, ‖(reluLayer Φ α xStar - reluLayer Φ α y) i‖ ^ 2 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ J) fun i _ hiJ ↦ ?_
      have hx_inact : ⟪xStar, Φ i⟫_ℝ < α i := by
        simpa only [J, mem_reluActive_iff, not_le] using hiJ
      have hy_inact : ⟪y, Φ i⟫_ℝ < α i := hr_ball y hy_ball i hiJ
      simp [relu_of_nonpos (sub_nonpos.mpr hx_inact.le),
        relu_of_nonpos (sub_nonpos.mpr hy_inact.le)]
    rw [hsum_J]
    calc ∑ i ∈ J, ‖(reluLayer Φ α xStar - reluLayer Φ α y) i‖ ^ 2
        ≤ ∑ i ∈ J, ⟪xStar - y, Φ i⟫_ℝ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          simp only [PiLp.sub_apply, reluLayer_apply, Real.norm_eq_abs, sq_abs]
          have hlip := (lipschitzWith_iff_dist_le_mul.mp lipschitzWith_relu)
            (⟪xStar, Φ i⟫_ℝ - α i) (⟪y, Φ i⟫_ℝ - α i)
          simp only [NNReal.coe_one, one_mul, Real.dist_eq, sub_sub_sub_cancel_right,
            ← inner_sub_left] at hlip
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hlip 2
      _ = (r / 2) ^ 2 * ∑ i ∈ J, ⟪Φ i, u⟫_ℝ ^ 2 := by
          have hdiff : xStar - y = (-(r / 2)) • u := by
            dsimp only [y]
            rw [← sub_sub, sub_self, zero_sub, neg_smul]
          simp only [hdiff, inner_smul_left, RCLike.conj_to_real, real_inner_comm u]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = reluOptLowerBound Φ α * (r / 2) ^ 2 := by rw [hu_frame, mul_comm]
  have hpair : dist (reluLayer Φ α xStar) (reluLayer Φ α y) ≤
      Real.sqrt (reluOptLowerBound Φ α) * dist xStar y :=
    (sq_le_sq₀ dist_nonneg (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg)).mp hpair_sq
  have hopt := optLowerLipOn_le_of_pair (f := reluLayer Φ α)
    (Set.mem_univ xStar) (Set.mem_univ y) hxy_ne
  rw [optLowerLip_def]
  exact hopt.trans ((div_le_iff₀ (dist_pos.mpr hxy_ne)).mpr hpair)

private lemma univ_nontrivial (E : Type*) [Nontrivial E] : (Set.univ : Set E).Nontrivial :=
  let ⟨x, y, hxy⟩ := exists_pair_ne E
  ⟨x, Set.mem_univ x, y, Set.mem_univ y, hxy⟩

/-- **Corollary 3.2**: For any frame `(Φ i)_{i ∈ I}` and bias `α : I → ℝ`
such that `reluLayer Φ α` is injective, its optimal lower Lipschitz bound satisfies
`(1 / 2) * √A_α ≤ κ_L ≤ √A_α`. -/
theorem optLowerLip_reluLayer_bounds [FiniteDimensional ℝ E] [Nontrivial E]
    (Φ : I → E) (_hΦ : FiniteFrame.IsFrame ℝ Φ) (α : I → ℝ)
    (_hinj : Function.Injective (reluLayer Φ α)) :
    (1 / 2 : ℝ) * Real.sqrt (reluOptLowerBound Φ α) ≤ optLowerLip (reluLayer Φ α) ∧
      optLowerLip (reluLayer Φ α) ≤ Real.sqrt (reluOptLowerBound Φ α) := by
  refine ⟨?_, optLowerLip_reluLayer_le_sqrt Φ α⟩
  rw [optLowerLip_def]
  refine le_optLowerLipOn (univ_nontrivial E) ⟨by positivity, fun x _ y _ ↦ ?_⟩
  have hsq : ((1 / 2 : ℝ) * Real.sqrt (reluOptLowerBound Φ α) * dist x y) ^ 2 ≤
      dist (reluLayer Φ α x) (reluLayer Φ α y) ^ 2 := by
    rw [dist_eq_norm, dist_eq_norm, mul_pow, mul_pow,
      Real.sq_sqrt (reluOptLowerBound_nonneg Φ α)]
    have hmid := reluOptLowerBound_le Φ α ((1 / 2 : ℝ) • (x + y))
    have hpair := reluLayer_pair_lower_bound Φ α x y
    calc ((1 / 2 : ℝ) ^ 2 * reluOptLowerBound Φ α) * ‖x - y‖ ^ 2
        = (1 / 4 : ℝ) * reluOptLowerBound Φ α * ‖x - y‖ ^ 2 := by ring
      _ ≤ (1 / 4 : ℝ) * reluOptLowerBoundAt Φ α ((1 / 2 : ℝ) • (x + y)) * ‖x - y‖ ^ 2 := by
          have h1 : (1 / 4 : ℝ) * reluOptLowerBound Φ α ≤
              (1 / 4 : ℝ) * reluOptLowerBoundAt Φ α ((1 / 2 : ℝ) • (x + y)) :=
            mul_le_mul_of_nonneg_left hmid (by norm_num)
          exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ ≤ ‖reluLayer Φ α x - reluLayer Φ α y‖ ^ 2 := hpair
  exact (sq_le_sq₀ (by positivity) dist_nonneg).mp hsq

end ReLULowerLipschitz

/-! ### Proposition 3.3: Doubled-Frame Construction Achieving `κ_L = (1 / √2) * √A_α` -/

section DoubledFrame

/-- Symmetric doubled family `(Φ i)_{i ∈ I} ∪ (-Φ i)_{i ∈ I}` indexed by `I ⊕ I`. -/
def doubledFrame {E I : Type*} [Neg E] (Φ : I → E) : I ⊕ I → E :=
  Sum.elim Φ (fun i ↦ -Φ i)

/-- Definitional equation for `doubledFrame`. -/
theorem doubledFrame_def {E I : Type*} [Neg E] (Φ : I → E) :
    doubledFrame Φ = Sum.elim Φ (fun i ↦ -Φ i) := rfl

@[simp]
theorem doubledFrame_inl {E I : Type*} [Neg E] (Φ : I → E) (i : I) :
    doubledFrame Φ (Sum.inl i) = Φ i := rfl

@[simp]
theorem doubledFrame_inr {E I : Type*} [Neg E] (Φ : I → E) (i : I) :
    doubledFrame Φ (Sum.inr i) = -Φ i := rfl

variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma relu_sub_relu_neg (t : ℝ) : relu t - relu (-t) = t := by
  rcases le_total 0 t with ht | ht
  · rw [relu_of_nonneg ht, relu_of_nonpos (neg_nonpos.mpr ht), sub_zero]
  · rw [relu_of_nonpos ht, relu_of_nonneg (neg_nonneg.mpr ht), zero_sub, neg_neg]

private lemma relu_doubled_pair_ge (a b : ℝ) :
    (1 / 2 : ℝ) * (a - b) ^ 2 ≤ (relu a - relu b) ^ 2 + (relu (-a) - relu (-b)) ^ 2 := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [relu_of_nonneg ha, relu_of_nonneg hb,
      relu_of_nonpos (neg_nonpos.mpr ha), relu_of_nonpos (neg_nonpos.mpr hb)]
    nlinarith [sq_nonneg (a - b)]
  · rw [relu_of_nonneg ha, relu_of_nonpos hb,
      relu_of_nonpos (neg_nonpos.mpr ha), relu_of_nonneg (neg_nonneg.mpr hb)]
    nlinarith [sq_nonneg (a + b)]
  · rw [relu_of_nonpos ha, relu_of_nonneg hb,
      relu_of_nonneg (neg_nonneg.mpr ha), relu_of_nonpos (neg_nonpos.mpr hb)]
    nlinarith [sq_nonneg (a + b)]
  · rw [relu_of_nonpos ha, relu_of_nonpos hb,
      relu_of_nonneg (neg_nonneg.mpr ha), relu_of_nonneg (neg_nonneg.mpr hb)]
    nlinarith [sq_nonneg (a - b)]

private lemma relu_doubled_pair_antipodal (a : ℝ) :
    (relu a - relu (-a)) ^ 2 + (relu (-a) - relu (-(-a))) ^ 2 = 2 * a ^ 2 := by
  rw [neg_neg, relu_sub_relu_neg]
  have h2 : relu (-a) - relu a = -a := by linarith [relu_sub_relu_neg a]
  rw [h2]
  ring

private lemma exists_vector_avoiding_nonzero_hyperplanes (Φ : I → E) (s : Finset I) :
    ∃ x : E, ∀ i ∈ s, Φ i ≠ 0 → ⟪x, Φ i⟫_ℝ ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨x, hx⟩ := ih
    by_cases hΦa : Φ a = 0
    · refine ⟨x, fun i hi hΦi ↦ ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact absurd hΦa hΦi
      · exact hx i his hΦi
    · by_cases hxa : ⟪x, Φ a⟫_ℝ = 0
      · let bad : Finset ℝ :=
          insert 0 (s.image fun i ↦ -⟪x, Φ i⟫_ℝ / ⟪Φ a, Φ i⟫_ℝ)
        obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
        have ht0 : t ≠ 0 := fun h ↦ ht (Finset.mem_insert.mpr (Or.inl h))
        refine ⟨x + t • Φ a, fun i hi hΦi ↦ ?_⟩
        rcases Finset.mem_insert.mp hi with rfl | his
        · rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, hxa, zero_add,
            real_inner_self_eq_norm_sq]
          exact mul_ne_zero ht0 (pow_ne_zero 2 (norm_ne_zero_iff.mpr hΦa))
        · intro heq
          rw [inner_add_left, inner_smul_left, RCLike.conj_to_real] at heq
          have hxi : ⟪x, Φ i⟫_ℝ ≠ 0 := hx i his hΦi
          have hai : ⟪Φ a, Φ i⟫_ℝ ≠ 0 := by
            intro h0
            rw [h0, mul_zero, add_zero] at heq
            exact hxi heq
          have ht_eq : t = -⟪x, Φ i⟫_ℝ / ⟪Φ a, Φ i⟫_ℝ := by
            rw [eq_div_iff hai]
            linarith
          exact ht (Finset.mem_insert.mpr
            (Or.inr (Finset.mem_image.mpr ⟨i, his, ht_eq.symm⟩)))
      · refine ⟨x, fun i hi hΦi ↦ ?_⟩
        rcases Finset.mem_insert.mp hi with rfl | his
        · exact hxa
        · exact hx i his hΦi

/-- **Proposition 3.3 (i)**: The zero-bias ReLU layer associated with the
doubled frame `doubledFrame Φ` is injective whenever `Φ` is a frame. -/
theorem doubledFrame_reluLayer_injective [Fintype I] {Φ : I → E}
    (hΦ : FiniteFrame.IsFrame ℝ Φ) :
    Function.Injective (reluLayer (doubledFrame Φ) 0) := by
  obtain ⟨A, B, hAB⟩ := hΦ
  intro x y hxy
  have hinner : ∀ i : I, ⟪x, Φ i⟫_ℝ = ⟪y, Φ i⟫_ℝ := by
    intro i
    have h1 := congr_arg (fun f ↦ f (Sum.inl i)) hxy
    have h2 := congr_arg (fun f ↦ f (Sum.inr i)) hxy
    simp only [reluLayer_apply, Pi.zero_apply, sub_zero, doubledFrame_inl,
      doubledFrame_inr, inner_neg_right] at h1 h2
    calc ⟪x, Φ i⟫_ℝ
        = relu ⟪x, Φ i⟫_ℝ - relu (-⟪x, Φ i⟫_ℝ) := (relu_sub_relu_neg _).symm
      _ = relu ⟪y, Φ i⟫_ℝ - relu (-⟪y, Φ i⟫_ℝ) := by rw [h1, h2]
      _ = ⟪y, Φ i⟫_ℝ := relu_sub_relu_neg _
  have hsum_zero : ∑ i : I, ‖⟪Φ i, x - y⟫_ℝ‖ ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [real_inner_comm, inner_sub_left, hinner i, sub_self, norm_zero, sq, mul_zero]
  have hlow := hAB.lower_bound (x - y)
  rw [hsum_zero] at hlow
  have hnorm_le : ‖x - y‖ ^ 2 ≤ 0 :=
    nonpos_of_mul_nonpos_right hlow hAB.pos_lower
  have hnorm_eq : ‖x - y‖ = 0 :=
    le_antisymm (by nlinarith [norm_nonneg (x - y)]) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm_eq)

/-- **Proposition 3.3 (ii)**: For the zero-bias doubled-frame ReLU layer,
the minimal active lower frame bound equals `optLowerFrameBound Φ`. -/
theorem doubledFrame_reluOptLowerBound_eq [Nontrivial E] [Fintype I] (Φ : I → E) :
    reluOptLowerBound (doubledFrame Φ) 0 = optLowerFrameBound Φ := by
  classical
  have hsum_split : ∀ (x z : E),
      ∑ j ∈ reluActive (doubledFrame Φ) 0 x, ⟪doubledFrame Φ j, z⟫_ℝ ^ 2 =
        ∑ i : I,
          ((if Sum.inl i ∈ reluActive (doubledFrame Φ) 0 x then ⟪Φ i, z⟫_ℝ ^ 2 else 0) +
           (if Sum.inr i ∈ reluActive (doubledFrame Φ) 0 x then ⟪Φ i, z⟫_ℝ ^ 2 else 0)) := by
    intro x z
    have h1 : ∑ j ∈ reluActive (doubledFrame Φ) 0 x, ⟪doubledFrame Φ j, z⟫_ℝ ^ 2 =
        ∑ j : I ⊕ I,
          if j ∈ reluActive (doubledFrame Φ) 0 x then ⟪doubledFrame Φ j, z⟫_ℝ ^ 2 else 0 := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [h1, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [inner_neg_left]
  refine le_antisymm ?_ ?_
  · obtain ⟨x₀, hx₀⟩ := exists_vector_avoiding_nonzero_hyperplanes Φ Finset.univ
    refine (reluOptLowerBound_le (doubledFrame Φ) 0 x₀).trans ?_
    refine optLowerFrameBound_le_of_forall fun z ↦ ?_
    have hspec := subfamilyOptLowerFrameBound_spec (doubledFrame Φ)
      (reluActive (doubledFrame Φ) 0 x₀) z
    rw [hsum_split] at hspec
    have hterm : ∀ i : I,
        (if Sum.inl i ∈ reluActive (doubledFrame Φ) 0 x₀ then ⟪Φ i, z⟫_ℝ ^ 2 else 0) +
        (if Sum.inr i ∈ reluActive (doubledFrame Φ) 0 x₀ then ⟪Φ i, z⟫_ℝ ^ 2 else 0) =
        ⟪Φ i, z⟫_ℝ ^ 2 := by
      intro i
      by_cases hΦi : Φ i = 0
      · simp [hΦi]
      · have hne0 : ⟪x₀, Φ i⟫_ℝ ≠ 0 := hx₀ i (Finset.mem_univ i) hΦi
        simp only [mem_reluActive_iff, Pi.zero_apply, doubledFrame_inl, doubledFrame_inr,
          inner_neg_right]
        rcases lt_trichotomy ⟪x₀, Φ i⟫_ℝ 0 with hneg | heq | hpos
        · rw [ite_eq_right (not_le.mpr hneg), ite_eq_left (neg_nonneg.mpr hneg.le), zero_add]
        · exact absurd heq hne0
        · rw [ite_eq_left hpos.le, ite_eq_right (not_le.mpr (neg_lt_zero.mpr hpos)), add_zero]
    simp only [hterm] at hspec
    exact hspec
  · refine le_csInf ⟨_, ⟨0, rfl⟩⟩ ?_
    rintro _ ⟨x, rfl⟩
    refine optLowerFrameBound_le_of_forall fun z ↦ ?_
    simp only [subfamily_apply]
    rw [Finset.sum_coe_sort _ (fun j ↦ ⟪doubledFrame Φ j, z⟫_ℝ ^ 2), hsum_split]
    refine (optLowerFrameBound_spec Φ z).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    simp only [mem_reluActive_iff, Pi.zero_apply, doubledFrame_inl, doubledFrame_inr,
      inner_neg_right]
    rcases le_total 0 ⟪x, Φ i⟫_ℝ with hpos | hneg
    · rw [ite_eq_left hpos]
      have hnonneg : 0 ≤ if 0 ≤ -⟪x, Φ i⟫_ℝ then ⟪Φ i, z⟫_ℝ ^ 2 else 0 := by
        split_ifs <;> positivity
      linarith
    · rw [ite_eq_left (neg_nonneg.mpr hneg)]
      have hnonneg : 0 ≤ if 0 ≤ ⟪x, Φ i⟫_ℝ then ⟪Φ i, z⟫_ℝ ^ 2 else 0 := by
        split_ifs <;> positivity
      linarith

/-- **Proposition 3.3 (iii)**: The optimal lower Lipschitz bound of the
zero-bias doubled-frame ReLU layer equals `(1 / √2) * √(optLowerFrameBound Φ)`. -/
theorem doubledFrame_optLowerLip_eq [FiniteDimensional ℝ E] [Nontrivial E] [Fintype I]
    (Φ : I → E) :
    optLowerLip (reluLayer (doubledFrame Φ) 0) =
      (1 / Real.sqrt 2) * Real.sqrt (optLowerFrameBound Φ) := by
  have hnorm_expand : ∀ x y : E,
      ‖reluLayer (doubledFrame Φ) 0 x - reluLayer (doubledFrame Φ) 0 y‖ ^ 2 =
        ∑ i : I, ((relu ⟪x, Φ i⟫_ℝ - relu ⟪y, Φ i⟫_ℝ) ^ 2 +
          (relu (-⟪x, Φ i⟫_ℝ) - relu (-⟪y, Φ i⟫_ℝ)) ^ 2) := by
    intro x y
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Real.norm_eq_abs, sq_abs, inner_neg_right]
  refine le_antisymm ?_ ?_
  · obtain ⟨u, hu_norm, hu_eq⟩ := exists_unit_vector_optLowerFrameBound Φ
    have hu_ne : u ≠ -u := by
      intro heq
      have h2u : (2 : ℝ) • u = 0 := by
        rw [two_smul]
        nth_rw 2 [heq]
        exact add_neg_cancel u
      have hnorm : ‖(2 : ℝ) • u‖ = 2 := by
        rw [norm_smul, hu_norm, mul_one, Real.norm_eq_abs, abs_of_pos zero_lt_two]
      rw [h2u, norm_zero] at hnorm
      norm_num at hnorm
    have hdist_u : dist u (-u) = 2 := by
      rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ u, norm_smul, hu_norm, mul_one,
        Real.norm_eq_abs, abs_of_pos zero_lt_two]
    have hpair_sq : dist (reluLayer (doubledFrame Φ) 0 u) (reluLayer (doubledFrame Φ) 0 (-u)) ^ 2 =
        ((1 / Real.sqrt 2) * Real.sqrt (optLowerFrameBound Φ) * dist u (-u)) ^ 2 := by
      rw [dist_eq_norm, hnorm_expand, hdist_u]
      have hterms : ∑ i : I, ((relu ⟪u, Φ i⟫_ℝ - relu ⟪-u, Φ i⟫_ℝ) ^ 2 +
          (relu (-⟪u, Φ i⟫_ℝ) - relu (-⟪-u, Φ i⟫_ℝ)) ^ 2) =
          2 * ∑ i : I, ⟪Φ i, u⟫_ℝ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [inner_neg_left, relu_doubled_pair_antipodal, real_inner_comm u]
      rw [hterms, hu_eq, mul_pow, mul_pow, div_pow, one_pow,
        Real.sq_sqrt zero_le_two, Real.sq_sqrt (optLowerFrameBound_nonneg Φ)]
      ring
    have hpair : dist (reluLayer (doubledFrame Φ) 0 u) (reluLayer (doubledFrame Φ) 0 (-u)) =
        (1 / Real.sqrt 2) * Real.sqrt (optLowerFrameBound Φ) * dist u (-u) :=
      (sq_eq_sq₀ dist_nonneg (by positivity)).mp hpair_sq
    have hopt := optLowerLipOn_le_of_pair (f := reluLayer (doubledFrame Φ) 0)
      (Set.mem_univ u) (Set.mem_univ (-u)) hu_ne
    rw [hpair, mul_div_cancel_right₀ _ (dist_pos.mpr hu_ne).ne'] at hopt
    rw [optLowerLip_def]
    exact hopt
  · rw [optLowerLip_def]
    refine le_optLowerLipOn (univ_nontrivial E) ⟨by positivity, fun x _ y _ ↦ ?_⟩
    have hsq : ((1 / Real.sqrt 2) * Real.sqrt (optLowerFrameBound Φ) * dist x y) ^ 2 ≤
        dist (reluLayer (doubledFrame Φ) 0 x) (reluLayer (doubledFrame Φ) 0 y) ^ 2 := by
      rw [dist_eq_norm, dist_eq_norm, hnorm_expand, mul_pow, mul_pow, div_pow, one_pow,
        Real.sq_sqrt zero_le_two, Real.sq_sqrt (optLowerFrameBound_nonneg Φ)]
      have hsum_le : (1 / 2 : ℝ) * ∑ i : I, ⟪Φ i, x - y⟫_ℝ ^ 2 ≤
          ∑ i : I, ((relu ⟪x, Φ i⟫_ℝ - relu ⟪y, Φ i⟫_ℝ) ^ 2 +
            (relu (-⟪x, Φ i⟫_ℝ) - relu (-⟪y, Φ i⟫_ℝ)) ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [real_inner_comm, inner_sub_left]
        exact relu_doubled_pair_ge ⟪x, Φ i⟫_ℝ ⟪y, Φ i⟫_ℝ
      have hframe := optLowerFrameBound_spec Φ (x - y)
      calc (1 / 2 * optLowerFrameBound Φ) * ‖x - y‖ ^ 2
          = (1 / 2 : ℝ) * (optLowerFrameBound Φ * ‖x - y‖ ^ 2) := by ring
        _ ≤ (1 / 2 : ℝ) * ∑ i : I, ⟪Φ i, x - y⟫_ℝ ^ 2 :=
            mul_le_mul_of_nonneg_left hframe (by norm_num)
        _ ≤ ∑ i : I, ((relu ⟪x, Φ i⟫_ℝ - relu ⟪y, Φ i⟫_ℝ) ^ 2 +
              (relu (-⟪x, Φ i⟫_ℝ) - relu (-⟪y, Φ i⟫_ℝ)) ^ 2) := hsum_le
    exact (sq_le_sq₀ (by positivity) dist_nonneg).mp hsq

end DoubledFrame

end Papers.arxiv_2502_09898
