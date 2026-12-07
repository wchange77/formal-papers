module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marwa El Halabi, Suraj Srinivas, Simon
   Lacoste-Julien, "Data-Efficient Structured Pruning via Submodular Optimization",
   arXiv:2203.04940 (v1), https://arxiv.org/abs/2203.04940. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_04940.LeastSquaresCost

/-!
# Weak DR-Modularity, Total Curvature, and Condition-Number Bounds

Weak DR-submodularity, weak DR-supermodularity, weak DR-modularity, total curvature, and
condition-number pruning guarantees from Appendix D of `arXiv:2203.04940v1` under standard Lean
axioms:

* **Weak DR-modularity (`Def. D.1`, `Prop. 8` of El Halabi et al. 2018)**:
  `IsWeaklyDRSubmodular`, `IsWeaklyDRSupermodular`, `IsWeaklyDRModular`, equivalence at
  `α = β = 1` with classical submodularity / supermodularity / modularity, and the bridge
  `IsWeaklyDRSubmodular.le_submodularityRatio` (`α_{U.card + k - 1} ≤ submodularityRatio F U k`),
  yielding the `(1 - exp(-α_{2 * k - 1}))` greedy guarantee.
* **Total curvature (`Def. D.2`, `Thm. 6` of Sviridenko et al. 2017)**:
  `totalCurvature` defined over `S.card ≤ k ∧ T.card ≤ k ∧ j ∉ S ∪ T ∧ 0 < marginalReturn F j T`
  (with explicit source-erratum counterexample `counterexample_literalPaperTotalCurvature` to the
  unrestricted `j ∉ T` display in Appendix D.1), conversions with `IsWeaklyDRModular`, and the
  `1 - totalCurvature F k` greedy approximation guarantee `greedy_approx_of_totalCurvature`.
* **Asymmetric and symmetric condition-number bounds (`Prop. D.3`, `Prop. D.4`)**:
  weak DR-submodularity, weak DR-supermodularity, total curvature bounds, and strengthened
  `α_k` greedy approximation guarantees for `asymPruningObj` and `pruningObj`.

## Main declarations

* `Papers.arxiv_2203_04940.IsWeaklyDRSubmodular`,
  `Papers.arxiv_2203_04940.IsWeaklyDRSupermodular`,
  `Papers.arxiv_2203_04940.IsWeaklyDRModular`
* `Papers.arxiv_2203_04940.IsWeaklyDRSubmodular.le_submodularityRatio`,
  `Papers.arxiv_2203_04940.greedy_approx_of_isWeaklyDRSubmodular`
* `Papers.arxiv_2203_04940.totalCurvature`,
  `Papers.arxiv_2203_04940.literalPaperTotalCurvature`,
  `Papers.arxiv_2203_04940.counterexample_literalPaperTotalCurvature`,
  `Papers.arxiv_2203_04940.greedy_approx_of_totalCurvature`
* `Papers.arxiv_2203_04940.isWeaklyDRSubmodular_asymPruningObj`,
  `Papers.arxiv_2203_04940.isWeaklyDRSupermodular_asymPruningObj`,
  `Papers.arxiv_2203_04940.totalCurvature_asymPruningObj_le`
* `Papers.arxiv_2203_04940.isWeaklyDRSubmodular_pruningObj`,
  `Papers.arxiv_2203_04940.isWeaklyDRSupermodular_pruningObj`,
  `Papers.arxiv_2203_04940.totalCurvature_pruningObj_le`,
  `Papers.arxiv_2203_04940.greedy_approx_pruningObj_of_totalCurvature`,
  `Papers.arxiv_2203_04940.counterexample_totalCurvature_lt_one_sub_alpha`,
  `Papers.arxiv_2203_04940.counterexample_norm_le_one_zero`

## Source correspondence

* `appendix-proofs.tex` (, , ,
  , , lines 286–410).
* `appendix-subbounds.tex` (, lines 87–88).

## Formalization Notes

* **Total curvature domain (`arXiv:2203.04940v1`, `appendix-proofs.tex` lines 314–316)**:
  Definition D.2 writes `min_{|S| ≤ k, |T| ≤ k, i ∈ V \ T} F(i | S) / F(i | T)` without excluding
  `i ∈ S`. When `i ∈ S`, `F(i | S) = 0` while `F(i | T)` can be positive (even for modular
  functions!), forcing the literal minimum to `0` and `literalPaperTotalCurvature = 1`.
  Formalized in `counterexample_literalPaperTotalCurvature` on `Fin 2`, `A = 1`, `W = 1`, `k = 1`,
  and sharpened via `j ∉ S ∪ T` and `0 < marginalReturn F j T` in `totalCurvature`.
* **Exact curvature equality (`arXiv:2203.04940v1`, `appendix-proofs.tex` lines 329, 359)**:
  Propositions D.3 and D.4 state "has total curvature `1 - α_k`" after proving a lower bound on
  `α_k` (`totalCurvature` is at most `1 - α_k`, not necessarily equal to `1 - α_k`, since the
  condition-number bound need not be tight). Formalized sharply as
  `totalCurvature_asymPruningObj_le` and `totalCurvature_pruningObj_le`, with strict inequality
  witnessed by `counterexample_totalCurvature_lt_one_sub_alpha`.
* **Unit ball vs. unit sphere in sparse minimum (`arXiv:2203.04940v1`, `appendix-proofs.tex`
  lines 345, 358, 396, 398, 409)**: the stated minimum writes `‖z‖₂ ≤ 1` (vanishing at `z = 0`,
  witnessed by `counterexample_norm_le_one_zero`), whereas the proof (`z = v / ‖v‖₂`) and
  `sparseMinEigSq` restrict to the unit sphere `‖z‖₂ = 1` (and prose line 409 writes `k` in place
  of `k + 1` in the `W = I` column-independence remark).
-/

public section

namespace Papers.arxiv_2203_04940

open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### 1. Weak DR-Sub/Super/Modularity (Definition D.1) and Submodularity Ratio Bridge -/

/-- A set function `F : Finset E → ℝ` is `(U, k, α)`-weakly DR-submodular if `0 < α` and
`α * marginalReturn F i T ≤ marginalReturn F i S` for all `S ⊆ T ⊆ U` with `T.card ≤ k` and
`i ∉ T`. -/
def IsWeaklyDRSubmodular {E : Type*} [DecidableEq E] (F : Finset E → ℝ) (U : Finset E)
    (k : ℕ) (α : ℝ) : Prop :=
  0 < α ∧ ∀ ⦃S T : Finset E⦄, S ⊆ T → T ⊆ U → T.card ≤ k → ∀ ⦃i : E⦄, i ∉ T →
    α * marginalReturn F i T ≤ marginalReturn F i S

@[simp]
theorem isWeaklyDRSubmodular_iff {E : Type*} [DecidableEq E] {F : Finset E → ℝ} {U : Finset E}
    {k : ℕ} {α : ℝ} :
    IsWeaklyDRSubmodular F U k α ↔
      0 < α ∧ ∀ ⦃S T : Finset E⦄, S ⊆ T → T ⊆ U → T.card ≤ k → ∀ ⦃i : E⦄, i ∉ T →
        α * marginalReturn F i T ≤ marginalReturn F i S := by rfl

/-- A set function `F : Finset E → ℝ` is `(U, k, β)`-weakly DR-supermodular if `0 < β` and
`β * marginalReturn F i S ≤ marginalReturn F i T` for all `S ⊆ T ⊆ U` with `T.card ≤ k` and
`i ∉ T`. -/
def IsWeaklyDRSupermodular {E : Type*} [DecidableEq E] (F : Finset E → ℝ) (U : Finset E)
    (k : ℕ) (β : ℝ) : Prop :=
  0 < β ∧ ∀ ⦃S T : Finset E⦄, S ⊆ T → T ⊆ U → T.card ≤ k → ∀ ⦃i : E⦄, i ∉ T →
    β * marginalReturn F i S ≤ marginalReturn F i T

@[simp]
theorem isWeaklyDRSupermodular_iff {E : Type*} [DecidableEq E] {F : Finset E → ℝ}
    {U : Finset E} {k : ℕ} {β : ℝ} :
    IsWeaklyDRSupermodular F U k β ↔
      0 < β ∧ ∀ ⦃S T : Finset E⦄, S ⊆ T → T ⊆ U → T.card ≤ k → ∀ ⦃i : E⦄, i ∉ T →
        β * marginalReturn F i S ≤ marginalReturn F i T := by rfl

/-- A set function `F : Finset E → ℝ` is `(U, k, α, β)`-weakly DR-modular if it is both
`α`-weakly DR-submodular and `β`-weakly DR-supermodular. -/
def IsWeaklyDRModular {E : Type*} [DecidableEq E] (F : Finset E → ℝ) (U : Finset E) (k : ℕ)
    (α β : ℝ) : Prop :=
  IsWeaklyDRSubmodular F U k α ∧ IsWeaklyDRSupermodular F U k β

@[simp]
theorem isWeaklyDRModular_iff {E : Type*} [DecidableEq E] {F : Finset E → ℝ} {U : Finset E}
    {k : ℕ} {α β : ℝ} :
    IsWeaklyDRModular F U k α β ↔
      IsWeaklyDRSubmodular F U k α ∧ IsWeaklyDRSupermodular F U k β := by rfl

theorem IsWeaklyDRSubmodular.mono_params {E : Type*} [DecidableEq E] {F : Finset E → ℝ}
    {U₁ U₂ : Finset E} {k₁ k₂ : ℕ} {α₁ α₂ : ℝ} (h : IsWeaklyDRSubmodular F U₂ k₂ α₂)
    (hU : U₁ ⊆ U₂) (hk : k₁ ≤ k₂) (hαpos : 0 < α₁) (hα : α₁ ≤ α₂)
    (hnn : ∀ ⦃T : Finset E⦄, T ⊆ U₁ → T.card ≤ k₁ → ∀ ⦃i : E⦄, i ∉ T →
      0 ≤ marginalReturn F i T) :
    IsWeaklyDRSubmodular F U₁ k₁ α₁ := by
  refine ⟨hαpos, fun S T hST hTU₁ hTk₁ i hiT ↦ ?_⟩
  calc α₁ * marginalReturn F i T
      ≤ α₂ * marginalReturn F i T := mul_le_mul_of_nonneg_right hα (hnn hTU₁ hTk₁ hiT)
    _ ≤ marginalReturn F i S := h.2 hST (hTU₁.trans hU) (hTk₁.trans hk) hiT

theorem IsWeaklyDRSupermodular.mono_params {E : Type*} [DecidableEq E] {F : Finset E → ℝ}
    {U₁ U₂ : Finset E} {k₁ k₂ : ℕ} {β₁ β₂ : ℝ} (h : IsWeaklyDRSupermodular F U₂ k₂ β₂)
    (hU : U₁ ⊆ U₂) (hk : k₁ ≤ k₂) (hβpos : 0 < β₁) (hβ : β₁ ≤ β₂)
    (hnn : ∀ ⦃S : Finset E⦄, S ⊆ U₁ → S.card ≤ k₁ → ∀ ⦃i : E⦄, i ∉ S →
      0 ≤ marginalReturn F i S) :
    IsWeaklyDRSupermodular F U₁ k₁ β₁ := by
  refine ⟨hβpos, fun S T hST hTU₁ hTk₁ i hiT ↦ ?_⟩
  have hSi : i ∉ S := fun hiS ↦ hiT (hST hiS)
  have hSU₁ : S ⊆ U₁ := hST.trans hTU₁
  have hSk₁ : S.card ≤ k₁ := (Finset.card_le_card hST).trans hTk₁
  calc β₁ * marginalReturn F i S
      ≤ β₂ * marginalReturn F i S := mul_le_mul_of_nonneg_right hβ (hnn hSU₁ hSk₁ hSi)
    _ ≤ marginalReturn F i T := h.2 hST (hTU₁.trans hU) (hTk₁.trans hk) hiT

theorem IsWeaklyDRSubmodular.le_one {E : Type*} [DecidableEq E] {F : Finset E → ℝ}
    {U : Finset E} {k : ℕ} {α : ℝ} (h : IsWeaklyDRSubmodular F U k α)
    (hpos : ∃ (T : Finset E) (i : E), T ⊆ U ∧ T.card ≤ k ∧ i ∉ T ∧ 0 < marginalReturn F i T) :
    α ≤ 1 := by
  rcases hpos with ⟨T, i, hTU, hTk, hiT, hi_pos⟩
  have hself := h.2 (Finset.Subset.refl T) hTU hTk hiT
  rw [← mul_one (marginalReturn F i T), mul_comm] at hself
  exact le_of_mul_le_mul_right (by simpa [mul_comm] using hself) hi_pos

theorem IsWeaklyDRSupermodular.le_one {E : Type*} [DecidableEq E] {F : Finset E → ℝ}
    {U : Finset E} {k : ℕ} {β : ℝ} (h : IsWeaklyDRSupermodular F U k β)
    (hpos : ∃ (S : Finset E) (i : E), S ⊆ U ∧ S.card ≤ k ∧ i ∉ S ∧ 0 < marginalReturn F i S) :
    β ≤ 1 := by
  rcases hpos with ⟨S, i, hSU, hSk, hiS, hi_pos⟩
  have hself := h.2 (Finset.Subset.refl S) hSU hSk hiS
  exact le_of_mul_le_mul_right (by simpa [mul_comm] using hself) hi_pos

/-- Classical submodularity holds if and only if `F` is `1`-weakly DR-submodular on
`Finset.univ` for all `k`. -/
theorem isSubmodular_iff_forall_isWeaklyDRSubmodular_one {E : Type*} [Fintype E] [DecidableEq E]
    (F : Finset E → ℝ) :
    TauCeti.IsSubmodular F ↔ ∀ k : ℕ, 1 ≤ k → IsWeaklyDRSubmodular F Finset.univ k 1 := by
  rw [isSubmodular_iff_marginalReturn_antitone]
  constructor
  · intro hsub k _
    exact ⟨zero_lt_one, fun S T hST _ _ i hiT ↦ by simpa using hsub hST hiT⟩
  · intro h S T hST i hiT
    have hk : 1 ≤ max T.card 1 := le_max_right _ _
    have h1 := (h (max T.card 1) hk).2 hST (Finset.subset_univ T) (le_max_left _ _) hiT
    simpa using h1

/-- Classical supermodularity (`TauCeti.IsSubmodular (-F)`) holds if and only if `F` is
`1`-weakly DR-supermodular on `Finset.univ` for all `k`. -/
theorem isSupermodular_iff_forall_isWeaklyDRSupermodular_one {E : Type*} [Fintype E]
    [DecidableEq E] (F : Finset E → ℝ) :
    TauCeti.IsSubmodular (fun S ↦ -F S) ↔
      ∀ k : ℕ, 1 ≤ k → IsWeaklyDRSupermodular F Finset.univ k 1 := by
  rw [isSubmodular_iff_marginalReturn_antitone]
  constructor
  · intro hsup k _
    refine ⟨zero_lt_one, fun S T hST _ _ i hiT ↦ ?_⟩
    have hneg := hsup hST hiT
    simp only [marginalReturn_neg] at hneg
    linarith
  · intro h S T hST i hiT
    have hk : 1 ≤ max T.card 1 := le_max_right _ _
    have h1 := (h (max T.card 1) hk).2 hST (Finset.subset_univ T) (le_max_left _ _) hiT
    simp only [marginalReturn_neg]
    linarith

/-- Classical modularity (`TauCeti.IsSubmodular F ∧ TauCeti.IsSubmodular (-F)`) holds if and only
if `F` is `(1, 1)`-weakly DR-modular on `Finset.univ` for all `k ≥ 1`. -/
theorem isModular_iff_forall_isWeaklyDRModular_one {E : Type*} [Fintype E] [DecidableEq E]
    (F : Finset E → ℝ) :
    (TauCeti.IsSubmodular F ∧ TauCeti.IsSubmodular (fun S ↦ -F S)) ↔
      ∀ k : ℕ, 1 ≤ k → IsWeaklyDRModular F Finset.univ k 1 1 := by
  rw [isSubmodular_iff_forall_isWeaklyDRSubmodular_one,
    isSupermodular_iff_forall_isWeaklyDRSupermodular_one]
  exact ⟨fun h k hk ↦ ⟨h.1 k hk, h.2 k hk⟩, fun h ↦ ⟨fun k hk ↦ (h k hk).1, fun k hk ↦ (h k hk).2⟩⟩

/-- **El Halabi et al. (2018), Proposition 8**: if `F` is monotone and
`α`-weakly DR-submodular on `Finset.univ` at level `U.card + k - 1`, then
`α * (F (S ∪ L) - F L) ≤ ∑ i ∈ S, (F (insert i L) - F L)` for all disjoint `L ⊆ U` and `|S| ≤ k`. -/
theorem IsWeaklyDRSubmodular.mul_contractSetFn_le {E : Type*} [Fintype E] [DecidableEq E]
    {F : Finset E → ℝ} (_hm : Monotone F) {U : Finset E} {k : ℕ} (_hk : 1 ≤ k) {α : ℝ}
    (hα : IsWeaklyDRSubmodular F Finset.univ (U.card + k - 1) α) {L S : Finset E}
    (hLU : L ⊆ U) (hSk : S.card ≤ k) (hLS : Disjoint L S) :
    α * contractSetFn F L S ≤ ∑ i ∈ S, marginalReturn F i L := by
  have haux : ∀ R : Finset E, Disjoint L R → L.card + R.card ≤ U.card + k →
      α * contractSetFn F L R ≤ ∑ i ∈ R, marginalReturn F i L := by
    intro R
    induction R using Finset.induction_on with
    | empty =>
      intro _ _
      simp
    | @insert i R' hiR' ih =>
      intro hdisj hcard
      rw [Finset.disjoint_insert_right] at hdisj
      have hcardR' : L.card + R'.card ≤ U.card + k := by
        rw [Finset.card_insert_of_notMem hiR'] at hcard
        omega
      have ih_bound := ih hdisj.2 hcardR'
      have hiT : i ∉ L ∪ R' := by
        simp [hdisj.1, hiR']
      have hTcard : (L ∪ R').card ≤ U.card + k - 1 := by
        rw [Finset.card_union_of_disjoint hdisj.2]
        rw [Finset.card_insert_of_notMem hiR'] at hcard
        omega
      have hstep : α * marginalReturn F i (L ∪ R') ≤ marginalReturn F i L :=
        hα.2 Finset.subset_union_left (Finset.subset_univ _) hTcard hiT
      have hsum : ∑ x ∈ insert i R', marginalReturn F x L =
          marginalReturn F i L + ∑ x ∈ R', marginalReturn F x L := Finset.sum_insert hiR'
      have hcon : contractSetFn F L (insert i R') =
          marginalReturn F i (L ∪ R') + contractSetFn F L R' := by
        rw [contractSetFn_def, contractSetFn_def, marginalReturn_def, Finset.insert_union,
          Finset.union_comm R' L]
        ring
      rw [hcon, mul_add, hsum]
      exact add_le_add hstep ih_bound
  have hcardLS : L.card + S.card ≤ U.card + k :=
    Nat.add_le_add (Finset.card_le_card hLU) hSk
  exact haux S hLS hcardLS

/-- Weak DR-submodularity implies weak submodularity (`IsWeaklySubmodular`) at level `(U, k)`. -/
theorem IsWeaklyDRSubmodular.isWeaklySubmodular {E : Type*} [Fintype E] [DecidableEq E]
    {F : Finset E → ℝ} (hm : Monotone F) {U : Finset E} {k : ℕ} (hk : 1 ≤ k) {α : ℝ}
    (hα : IsWeaklyDRSubmodular F Finset.univ (U.card + k - 1) α) :
    IsWeaklySubmodular F U k α :=
  isWeaklySubmodular_iff.mpr ⟨hα.1, fun _ _ hLU hSk hLS ↦ hα.mul_contractSetFn_le hm hk hLU hSk hLS⟩

/-- When `F` is monotone and `α`-weakly DR-submodular on `Finset.univ` at level `U.card + k - 1`
with `1 ≤ k`, `α ≤ submodularityRatio F U k`. -/
theorem IsWeaklyDRSubmodular.le_submodularityRatio {E : Type*} [Fintype E] [DecidableEq E]
    {F : Finset E → ℝ} (hm : Monotone F) {U : Finset E} {k : ℕ} (hk : 1 ≤ k) {α : ℝ}
    (hα : IsWeaklyDRSubmodular F Finset.univ (U.card + k - 1) α)
    (hα1 : α ≤ 1) :
    α ≤ submodularityRatio F U k := by
  refine le_submodularityRatio_of_le_one hα1 fun L S hLU hSk hLS hne0 ↦ ?_
  have hpos : 0 < contractSetFn F L S := by
    refine lt_of_le_of_ne ?_ (Ne.symm hne0)
    rw [contractSetFn_def]
    exact sub_nonneg.mpr (hm Finset.subset_union_right)
  exact (le_div_iff₀ hpos).mpr (hα.mul_contractSetFn_le hm hk hLU hSk hLS)

/-- Stronger greedy approximation `(1 - exp (-α)) * F T ≤ F (greedyPrune F k)` from
`α`-weak DR-submodularity at level `2 * k - 1` (`El Halabi et al. 2018`, `Prop. 8`). -/
theorem greedy_approx_of_isWeaklyDRSubmodular {E : Type*} [Fintype E] [DecidableEq E]
    {F : Finset E → ℝ} (h0 : 0 ≤ F ∅) (hm : Monotone F) {k : ℕ} (hk : 1 ≤ k) {α : ℝ}
    (hα : IsWeaklyDRSubmodular F Finset.univ (2 * k - 1) α)
    {T : Finset E} (hTk : T.card ≤ k) :
    (1 - Real.exp (-α)) * F T ≤ F (greedyPrune F k) := by
  let S_hat := greedyPrune F k
  have hS_card : S_hat.card ≤ k := card_greedyPrune_le F k
  by_cases hpos_wit :
      ∃ (T₀ : Finset E) (i : E), T₀ ⊆ Finset.univ ∧ T₀.card ≤ 2 * k - 1 ∧ i ∉ T₀ ∧
        0 < marginalReturn F i T₀
  · have hα1 : α ≤ 1 := hα.le_one hpos_wit
    have hle_level : S_hat.card + k - 1 ≤ 2 * k - 1 := by omega
    have h_nn : ∀ ⦃L : Finset E⦄, L ⊆ Finset.univ → L.card ≤ S_hat.card + k - 1 →
        ∀ ⦃i : E⦄, i ∉ L → 0 ≤ marginalReturn F i L :=
      fun _ _ _ i _ ↦ hm.marginalReturn_nonneg i _
    have hα' : IsWeaklyDRSubmodular F Finset.univ (S_hat.card + k - 1) α :=
      hα.mono_params subset_rfl hle_level hα.1 le_rfl h_nn
    have hratio : α ≤ submodularityRatio F S_hat k :=
      hα'.le_submodularityRatio hm hk hα1
    have hFT : 0 ≤ F T := h0.trans (hm (Finset.empty_subset T))
    have hexp : 1 - Real.exp (-α) ≤ 1 - Real.exp (-submodularityRatio F S_hat k) :=
      sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg hratio)) 1
    exact (mul_le_mul_of_nonneg_right hexp hFT).trans (greedy_weaklySubmodular_approx h0 hm hk hTk)
  · have hconst_sub : ∀ R : Finset E, R.card ≤ k → F R = F ∅ := by
      intro R
      induction R using Finset.induction_on with
      | empty => intro _; rfl
      | @insert x R' hxR' ih =>
        intro hcard
        have hR'card_lt : R'.card < k := by
          rw [Finset.card_insert_of_notMem hxR'] at hcard
          omega
        have hR'card_2k : R'.card ≤ 2 * k - 1 := by omega
        have hmr_eq : marginalReturn F x R' = 0 := by
          apply le_antisymm
          · by_contra hgt
            push Not at hgt
            exact hpos_wit ⟨R', x, Finset.subset_univ _, hR'card_2k, hxR', hgt⟩
          · exact hm.marginalReturn_nonneg x R'
        rw [marginalReturn_def] at hmr_eq
        linarith [ih (Nat.le_of_lt hR'card_lt)]
    rw [hconst_sub T hTk]
    have hF_empty_le : F ∅ ≤ F S_hat := hm (Finset.empty_subset S_hat)
    have hexp_pos : 0 ≤ Real.exp (-α) := (Real.exp_pos (-α)).le
    linarith [mul_nonneg hexp_pos h0]

/-! ### 2. Total Curvature (Definition D.2), Source Discrepancy, and Sviridenko Guarantee -/

/-- Valid index triples `(S, T, j)` for `totalCurvature F k`: `S.card ≤ k`, `T.card ≤ k`,
`j ∉ S ∪ T`, and `0 < marginalReturn F j T`. -/
noncomputable def curvaturePairs {E : Type*} [Fintype E] [DecidableEq E]
    (F : Finset E → ℝ) (k : ℕ) : Finset (Finset E × Finset E × E) :=
  (Finset.univ : Finset (Finset E × Finset E × E)).filter fun p ↦
    p.1.card ≤ k ∧ p.2.1.card ≤ k ∧ p.2.2 ∉ p.1 ∪ p.2.1 ∧ 0 < marginalReturn F p.2.2 p.2.1

@[simp]
theorem mem_curvaturePairs_iff {E : Type*} [Fintype E] [DecidableEq E]
    {F : Finset E → ℝ} {k : ℕ} {p : Finset E × Finset E × E} :
    p ∈ curvaturePairs F k ↔
      p.1.card ≤ k ∧ p.2.1.card ≤ k ∧ p.2.2 ∉ p.1 ∪ p.2.1 ∧ 0 < marginalReturn F p.2.2 p.2.1 := by
  simp [curvaturePairs]

/-- Total curvature `c_k` of a set function `F : Finset E → ℝ` at cardinality bound `k`:
`1 - min { F(j | S) / F(j | T) | |S| ≤ k, |T| ≤ k, j ∉ S ∪ T, 0 < F(j | T) }` (defaulting to `0`
when no positive-denominator triple exists). -/
noncomputable def totalCurvature {E : Type*} [Fintype E] [DecidableEq E] (F : Finset E → ℝ)
    (k : ℕ) : ℝ :=
  1 -
    if h : (curvaturePairs F k).Nonempty then
      (curvaturePairs F k).inf' h fun p ↦
        marginalReturn F p.2.2 p.1 / marginalReturn F p.2.2 p.2.1
    else 1

theorem totalCurvature_def {E : Type*} [Fintype E] [DecidableEq E] (F : Finset E → ℝ) (k : ℕ) :
    totalCurvature F k =
      1 -
        if h : (curvaturePairs F k).Nonempty then
          (curvaturePairs F k).inf' h fun p ↦
            marginalReturn F p.2.2 p.1 / marginalReturn F p.2.2 p.2.1
        else 1 := by rfl

/-- Literal paper formula from `arXiv:2203.04940v1` Definition D.2 using `j ∉ T` instead of
`j ∉ S ∪ T`. -/
noncomputable def literalPaperTotalCurvature {E : Type*} [Fintype E] [DecidableEq E]
    (F : Finset E → ℝ) (k : ℕ) : ℝ :=
  let pairs := (Finset.univ : Finset (Finset E × Finset E × E)).filter fun p ↦
    p.1.card ≤ k ∧ p.2.1.card ≤ k ∧ p.2.2 ∉ p.2.1 ∧ 0 < marginalReturn F p.2.2 p.2.1
  1 - if h : pairs.Nonempty then
      pairs.inf' h fun p ↦ marginalReturn F p.2.2 p.1 / marginalReturn F p.2.2 p.2.1
    else 1

/-- Source erratum counterexample (`arXiv:2203.04940v1`, `appendix-proofs.tex` lines 314–316): on
`Fin 2`, `A = 1`, `W = 1`, and `k = 1`, `pruningObj A W` is modular with `totalCurvature F 1 = 0`,
yet allowing `i ∈ S` in `i ∈ V \ T` forces `literalPaperTotalCurvature F 1 = 1`. -/
theorem counterexample_literalPaperTotalCurvature :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let W : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let F := pruningObj A W
    totalCurvature F 1 = 0 ∧ literalPaperTotalCurvature F 1 = 1 := by
  intro A W F
  have hAW0 : ∀ i : Fin 2, colVec (A * W) 0 i = 1 := fun i ↦ by
    simp [A, W, colVec_apply]
  have hproj : ∀ S : Finset (Fin 2),
      colSpanProj A S (colVec (A * W) 0) =
        WithLp.toLp 2 fun i ↦ if i ∈ S then (1 : ℝ) else 0 := fun S ↦ by
    let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i ↦ if i ∈ S then (1 : ℝ) else 0
    have hmem : u ∈ colSubspace A S := by
      refine mem_colSubspace_iff.mpr ⟨u, fun j hj ↦ by simp [u, hj], ?_⟩
      ext i
      simp only [A, u, matVecLin_apply_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have horth : ∀ w ∈ colSubspace A S, ⟪colVec (A * W) 0 - u, w⟫_ℝ = 0 := by
      intro w hw
      rcases mem_colSubspace_iff.mp hw with ⟨x, hx, rfl⟩
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      have hAx : ∀ i : Fin 2, matVecLin A x i = x i := fun i ↦ by
        simp [A, matVecLin_apply_apply, Matrix.one_apply]
      have h0 : (colVec (A * W) 0 - u) 0 = if (0 : Fin 2) ∈ S then 0 else 1 := by
        simp only [PiLp.sub_apply, hAW0 0, u]; split_ifs <;> norm_num
      have h1 : (colVec (A * W) 0 - u) 1 = if (1 : Fin 2) ∈ S then 0 else 1 := by
        simp only [PiLp.sub_apply, hAW0 1, u]; split_ifs <;> norm_num
      simp only [hAx, RCLike.inner_apply, conj_trivial]
      by_cases hs0 : (0 : Fin 2) ∈ S <;> by_cases hs1 : (1 : Fin 2) ∈ S <;>
        simp [h0, h1, hs0, hs1, hx]
    rw [colSpanProj_def]
    exact Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem horth
  have hF_card : ∀ S : Finset (Fin 2), F S = (S.card : ℝ) := fun S ↦ by
    change pruningObj A W S = (S.card : ℝ)
    rw [pruningObj_eq_sum_proj_sq, Fintype.sum_unique, Fin.default_eq_zero, hproj S,
      EuclideanSpace.real_norm_sq_eq]
    have hsum : ∑ i : Fin 2, (if i ∈ S then (1 : ℝ) else 0) ^ 2 = (S.card : ℝ) := by
      have h1 : ∀ i : Fin 2, (if i ∈ S then (1 : ℝ) else 0) ^ 2 = if i ∈ S then (1 : ℝ) else 0 :=
        fun i ↦ by split_ifs <;> norm_num
      simp only [h1, Finset.sum_boole]
      congr 1
      simp
    have h_eq : ∑ i : Fin 2, (WithLp.toLp 2 fun j ↦ if j ∈ S then (1 : ℝ) else 0) i ^ 2 =
        ∑ i : Fin 2, (if i ∈ S then (1 : ℝ) else 0) ^ 2 := rfl
    exact h_eq.trans hsum
  have hmarg : ∀ (j : Fin 2) (S : Finset (Fin 2)), j ∉ S → marginalReturn F j S = 1 :=
    fun j S hj ↦ by
      rw [marginalReturn_def, hF_card, hF_card, Finset.card_insert_of_notMem hj, Nat.cast_add,
        Nat.cast_one, add_sub_cancel_left]
  refine ⟨?_, ?_⟩
  · rw [totalCurvature_def]
    by_cases hne : (curvaturePairs F 1).Nonempty
    · rw [dite_eq_left_of_eq_true (eq_true hne)]
      have hinf : (curvaturePairs F 1).inf' hne
          (fun p ↦ marginalReturn F p.2.2 p.1 / marginalReturn F p.2.2 p.2.1) = 1 := by
        apply le_antisymm
        · obtain ⟨p, hp⟩ := hne
          rcases mem_curvaturePairs_iff.mp hp with ⟨_, _, hjU, _⟩
          have hjS : p.2.2 ∉ p.1 := fun h ↦ hjU (Finset.mem_union_left _ h)
          have hjT : p.2.2 ∉ p.2.1 := fun h ↦ hjU (Finset.mem_union_right _ h)
          simpa [hmarg p.2.2 p.1 hjS, hmarg p.2.2 p.2.1 hjT] using
            Finset.inf'_le (fun q : Finset (Fin 2) × Finset (Fin 2) × Fin 2 ↦
              marginalReturn F q.2.2 q.1 / marginalReturn F q.2.2 q.2.1) hp
        · rw [Finset.le_inf'_iff]; intro p hp
          rcases mem_curvaturePairs_iff.mp hp with ⟨_, _, hjU, _⟩
          have hjS : p.2.2 ∉ p.1 := fun h ↦ hjU (Finset.mem_union_left _ h)
          have hjT : p.2.2 ∉ p.2.1 := fun h ↦ hjU (Finset.mem_union_right _ h)
          rw [hmarg p.2.2 p.1 hjS, hmarg p.2.2 p.2.1 hjT, div_one]
      rw [hinf, sub_self]
    · rw [dite_eq_right_of_eq_false (eq_false hne), sub_self]
  · rw [literalPaperTotalCurvature]
    set pairs := (Finset.univ : Finset (Finset (Fin 2) × Finset (Fin 2) × Fin 2)).filter
      fun p ↦ p.1.card ≤ 1 ∧ p.2.1.card ≤ 1 ∧ p.2.2 ∉ p.2.1 ∧ 0 < marginalReturn F p.2.2 p.2.1
    have hp0 : (({0}, ∅, (0 : Fin 2)) : Finset (Fin 2) × Finset (Fin 2) × Fin 2) ∈ pairs := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, by decide, by decide, by decide, ?_⟩
      rw [hmarg 0 ∅ (Finset.notMem_empty 0)]; exact zero_lt_one
    have hne : pairs.Nonempty := ⟨_, hp0⟩
    rw [dite_eq_left_of_eq_true (eq_true hne)]
    have hinf : pairs.inf' hne
        (fun p ↦ marginalReturn F p.2.2 p.1 / marginalReturn F p.2.2 p.2.1) = 0 := by
      apply le_antisymm
      · have hle := Finset.inf'_le (fun p : Finset (Fin 2) × Finset (Fin 2) × Fin 2 ↦
          marginalReturn F p.2.2 p.1 / marginalReturn F p.2.2 p.2.1) hp0
        have hnum0 : marginalReturn F (0 : Fin 2) {0} / marginalReturn F (0 : Fin 2) ∅ = 0 := by
          rw [marginalReturn_of_mem F (Finset.mem_singleton_self (0 : Fin 2)), zero_div]
        exact hle.trans_eq hnum0
      · rw [Finset.le_inf'_iff]; intro p hp
        have hmem := (Finset.mem_filter.mp hp).2
        have hm0 : 0 ≤ marginalReturn F p.2.2 p.1 := by
          rw [marginalReturn_def]
          exact sub_nonneg.mpr ((monotone_pruningObj A W) (Finset.subset_insert _ _))
        exact div_nonneg hm0 hmem.2.2.2.le
    rw [hinf, sub_zero]

theorem totalCurvature_nonneg {E : Type*} [Fintype E] [DecidableEq E] {F : Finset E → ℝ}
    (_hm : Monotone F) (k : ℕ) : 0 ≤ totalCurvature F k := by
  rw [totalCurvature_def]
  by_cases hne : (curvaturePairs F k).Nonempty
  · rw [dite_eq_left_of_eq_true (eq_true hne), sub_nonneg]
    obtain ⟨p, hp⟩ := hne
    rcases mem_curvaturePairs_iff.mp hp with ⟨_, hTk, hjU, hj_pos⟩
    have hswap : (p.2.1, p.2.1, p.2.2) ∈ curvaturePairs F k :=
      mem_curvaturePairs_iff.mpr
        ⟨hTk, hTk, fun h ↦ hjU (Finset.mem_union_right _ (Finset.union_self p.2.1 ▸ h)), hj_pos⟩
    have hle := Finset.inf'_le (fun q : Finset E × Finset E × E ↦
      marginalReturn F q.2.2 q.1 / marginalReturn F q.2.2 q.2.1) hswap
    exact hle.trans_eq (div_self hj_pos.ne')
  · rw [dite_eq_right_of_eq_false (eq_false hne), sub_self]

theorem totalCurvature_le_one {E : Type*} [Fintype E] [DecidableEq E] {F : Finset E → ℝ}
    (hm : Monotone F) (k : ℕ) : totalCurvature F k ≤ 1 := by
  rw [totalCurvature_def]
  by_cases hne : (curvaturePairs F k).Nonempty
  · rw [dite_eq_left_of_eq_true (eq_true hne), sub_le_self_iff]
    rw [Finset.le_inf'_iff]
    intro p hp
    have hpos := (mem_curvaturePairs_iff.mp hp).2.2.2
    exact div_nonneg (hm.marginalReturn_nonneg _ _) hpos.le
  · rw [dite_eq_right_of_eq_false (eq_false hne), sub_self]
    exact zero_le_one

theorem one_sub_totalCurvature_mul_le {E : Type*} [Fintype E] [DecidableEq E] {F : Finset E → ℝ}
    (hm : Monotone F) {k : ℕ} {S T : Finset E} (hSk : S.card ≤ k) (hTk : T.card ≤ k)
    {j : E} (hjS : j ∉ S) (hjT : j ∉ T) :
    (1 - totalCurvature F k) * marginalReturn F j T ≤ marginalReturn F j S := by
  by_cases hzero : marginalReturn F j T = 0
  · rw [hzero, mul_zero]
    exact hm.marginalReturn_nonneg j S
  · have hj_pos : 0 < marginalReturn F j T :=
      lt_of_le_of_ne (hm.marginalReturn_nonneg j T) (Ne.symm hzero)
    have hp : (S, T, j) ∈ curvaturePairs F k :=
      mem_curvaturePairs_iff.mpr ⟨hSk, hTk, by simp [hjS, hjT], hj_pos⟩
    have hne : (curvaturePairs F k).Nonempty := ⟨_, hp⟩
    have hle := Finset.inf'_le (fun q : Finset E × Finset E × E ↦
      marginalReturn F q.2.2 q.1 / marginalReturn F q.2.2 q.2.1) hp
    have hcurv : 1 - totalCurvature F k ≤ marginalReturn F j S / marginalReturn F j T := by
      rw [totalCurvature_def, dite_eq_left_of_eq_true (eq_true hne)]
      linarith
    exact (le_div_iff₀ hj_pos).mp hcurv

theorem le_one_sub_totalCurvature {E : Type*} [Fintype E] [DecidableEq E] {F : Finset E → ℝ}
    (k : ℕ) {c : ℝ} (hc : c ≤ 1)
    (h : ∀ ⦃S T : Finset E⦄, S.card ≤ k → T.card ≤ k → ∀ ⦃j : E⦄,
      j ∉ S → j ∉ T → 0 < marginalReturn F j T →
        c * marginalReturn F j T ≤ marginalReturn F j S) :
    c ≤ 1 - totalCurvature F k := by
  rw [totalCurvature_def]
  by_cases hne : (curvaturePairs F k).Nonempty
  · rw [dite_eq_left_of_eq_true (eq_true hne), sub_sub_cancel, Finset.le_inf'_iff]
    intro p hp
    rcases mem_curvaturePairs_iff.mp hp with ⟨hSk, hTk, hjU, hj_pos⟩
    have hjS : p.2.2 ∉ p.1 := fun hm ↦ hjU (Finset.mem_union_left _ hm)
    have hjT : p.2.2 ∉ p.2.1 := fun hm ↦ hjU (Finset.mem_union_right _ hm)
    exact (le_div_iff₀ hj_pos).mpr (h hSk hTk hjS hjT hj_pos)
  · rw [dite_eq_right_of_eq_false (eq_false hne), sub_sub_cancel]
    exact hc

/-- If `F` has `0 ≤ totalCurvature F k < 1` (i.e. `totalCurvature F k < 1`), then `F` is
`(Finset.univ, k, 1 - totalCurvature F k, 1 - totalCurvature F k)`-weakly DR-modular. -/
theorem isWeaklyDRModular_of_totalCurvature {E : Type*} [Fintype E] [DecidableEq E]
    {F : Finset E → ℝ} (hm : Monotone F) {k : ℕ} (hk : totalCurvature F k < 1) :
    IsWeaklyDRModular F Finset.univ k (1 - totalCurvature F k) (1 - totalCurvature F k) := by
  have hpos : 0 < 1 - totalCurvature F k := sub_pos.mpr hk
  refine ⟨⟨hpos, ?_⟩, ⟨hpos, ?_⟩⟩
  · intro S T hST _ hTk i hiT
    have hiS : i ∉ S := fun hiS ↦ hiT (hST hiS)
    have hSk : S.card ≤ k := (Finset.card_le_card hST).trans hTk
    exact one_sub_totalCurvature_mul_le hm hSk hTk hiS hiT
  · intro S T hST _ hTk i hiT
    have hiS : i ∉ S := fun hiS ↦ hiT (hST hiS)
    have hSk : S.card ≤ k := (Finset.card_le_card hST).trans hTk
    exact one_sub_totalCurvature_mul_le hm hTk hSk hiT hiS

/-- If `F` is monotone and `(Finset.univ, 2 * k, α, β)`-weakly DR-modular with `α * β ≤ 1`, then
`totalCurvature F k ≤ 1 - α * β`. -/
theorem totalCurvature_le_of_isWeaklyDRModular {E : Type*} [Fintype E] [DecidableEq E]
    {F : Finset E → ℝ} (_hm : Monotone F) {k : ℕ} {α β : ℝ}
    (hmod : IsWeaklyDRModular F Finset.univ (2 * k) α β) (hprod : α * β ≤ 1) :
    totalCurvature F k ≤ 1 - α * β := by
  have hle : α * β ≤ 1 - totalCurvature F k := by
    refine le_one_sub_totalCurvature k hprod fun S T hSk hTk j hjS hjT _ ↦ ?_
    have hUcard : (S ∪ T).card ≤ 2 * k :=
      (Finset.card_union_le S T).trans (by omega)
    have hjU : j ∉ S ∪ T := by simp [hjS, hjT]
    have h1 : α * marginalReturn F j (S ∪ T) ≤ marginalReturn F j S :=
      hmod.1.2 Finset.subset_union_left (Finset.subset_univ _) hUcard hjU
    have h2 : β * marginalReturn F j T ≤ marginalReturn F j (S ∪ T) :=
      hmod.2.2 Finset.subset_union_right (Finset.subset_univ _) hUcard hjU
    calc α * β * marginalReturn F j T
        = α * (β * marginalReturn F j T) := by ring
      _ ≤ α * marginalReturn F j (S ∪ T) := mul_le_mul_of_nonneg_left h2 hmod.1.1.le
      _ ≤ marginalReturn F j S := h1
  linarith

/-- Total curvature `totalCurvature F k = 0` holds for a monotone function `F` whenever `F` is
modular. -/
theorem totalCurvature_eq_zero_of_isModular {E : Type*} [Fintype E] [DecidableEq E]
    {F : Finset E → ℝ} (hm : Monotone F) (hsub : TauCeti.IsSubmodular F)
    (hsup : TauCeti.IsSubmodular (fun S ↦ -F S)) (k : ℕ) :
    totalCurvature F k = 0 := by
  apply le_antisymm
  · rcases k.eq_zero_or_pos with rfl | hk
    · have hle : totalCurvature F 0 ≤ 1 - 1 * 1 := by
        refine totalCurvature_le_of_isWeaklyDRModular hm ?_ (by norm_num)
        refine ⟨⟨zero_lt_one, fun S T hST _ _ i hiT ↦ ?_⟩,
          ⟨zero_lt_one, fun S T hST _ _ i hiT ↦ ?_⟩⟩
        · simpa using (isSubmodular_iff_marginalReturn_antitone.mp hsub) hST hiT
        · have hneg := (isSubmodular_iff_marginalReturn_antitone.mp hsup) hST hiT
          simp only [marginalReturn_neg] at hneg
          linarith
      linarith
    · have hk2 : 1 ≤ 2 * k := by omega
      have hmod := (isModular_iff_forall_isWeaklyDRModular_one F).mp ⟨hsub, hsup⟩ (2 * k) hk2
      have hle := totalCurvature_le_of_isWeaklyDRModular hm hmod (by norm_num)
      linarith
  · exact totalCurvature_nonneg hm k

/-- **Sviridenko et al. (2017), Theorem 6**: for any non-negative (`0 ≤ F ∅`) monotone set function
`F`, budget `1 ≤ k`, and subset `T` with `T.card ≤ k`, the greedy output satisfies
`(1 - totalCurvature F k) * F T ≤ F (greedyPrune F k)`. -/
theorem greedy_approx_of_totalCurvature {E : Type*} [Fintype E] [DecidableEq E]
    {F : Finset E → ℝ} (h0 : 0 ≤ F ∅) (hm : Monotone F) {k : ℕ} (_hk : 1 ≤ k)
    {T : Finset E} (hTk : T.card ≤ k) :
    (1 - totalCurvature F k) * F T ≤ F (greedyPrune F k) := by
  let score : E → Finset E → ℝ := fun x S ↦ F (insert x S)
  let seq := greedyPoolSeq score Finset.univ
  let S_hat := greedyPrune F k
  have hS_hat_eq : S_hat = seq k := by
    rw [show S_hat = greedyPrune F k from rfl, greedyPrune_def, greedyPoolSet_def]
  by_cases hU_empty : (Finset.univ : Finset E) = ∅
  · have hT0 : T = ∅ := Finset.eq_empty_of_forall_notMem fun x _ ↦
      by simpa [hU_empty] using Finset.mem_univ x
    rw [hT0]
    have hcurv_nonneg : 0 ≤ totalCurvature F k := totalCurvature_nonneg hm k
    have hF_le : F ∅ ≤ F S_hat := hm (Finset.empty_subset S_hat)
    linarith [mul_nonneg hcurv_nonneg h0]
  · have hU_ne : (Finset.univ : Finset E).Nonempty := Finset.nonempty_iff_ne_empty.mpr hU_empty
    have hstep_seq : ∀ t : ℕ, ∃ m : E, seq (t + 1) = insert m (seq t) ∧
        ∀ y : E, marginalReturn F y (seq t) ≤ marginalReturn F m (seq t) := by
      intro t
      obtain ⟨m, _, hm_eq, hm_max⟩ := exists_mem_greedyPoolStep (score := score) (S := seq t) hU_ne
      refine ⟨m, ?_, fun y ↦ ?_⟩
      · simpa [seq, greedyPoolSeq_succ] using hm_eq
      · rw [marginalReturn_def, marginalReturn_def]
        exact sub_le_sub_right (hm_max y (Finset.mem_univ y)) (F (seq t))
    let m : ℕ → E := fun t ↦ Classical.choose (hstep_seq t)
    have hm_spec : ∀ t : ℕ, seq (t + 1) = insert (m t) (seq t) ∧
        ∀ y : E, marginalReturn F y (seq t) ≤ marginalReturn F (m t) (seq t) :=
      fun t ↦ Classical.choose_spec (hstep_seq t)
    have hseq_sub : ∀ t ≤ k, seq t ⊆ S_hat := fun t ht ↦ by
      rw [hS_hat_eq]
      exact greedyPoolSeq_mono score Finset.univ ht
    have hseq_card : ∀ t ≤ k, (seq t).card ≤ k := fun t ht ↦
      (card_greedyPoolSeq_le score Finset.univ t).trans ht
    have hfirst_step : ∀ j ∈ S_hat, ∃ t < k, j = m t ∧ j ∉ seq t := by
      intro j hj
      have hex : ∃ t ≤ k, j ∈ seq t := ⟨k, le_rfl, by rwa [← hS_hat_eq]⟩
      let t₀ := Nat.find hex
      have ht₀_spec : t₀ ≤ k ∧ j ∈ seq t₀ := Nat.find_spec hex
      have ht₀_pos : 0 < t₀ := by
        by_contra h0t
        have h0_eq : t₀ = 0 := Nat.eq_zero_of_not_pos h0t
        have hj0 : j ∈ seq 0 := h0_eq ▸ ht₀_spec.2
        change j ∈ greedyPoolSeq score Finset.univ 0 at hj0
        rw [greedyPoolSeq_zero] at hj0
        exact Finset.notMem_empty j hj0
      obtain ⟨t, ht_eq⟩ := Nat.exists_eq_add_one.mpr ht₀_pos
      have ht_lt : t < k := by omega
      have hj_not : j ∉ seq t := by
        intro hj_in
        exact Nat.find_min hex (by omega) ⟨ht_lt.le, hj_in⟩
      have hj_ins : j ∈ insert (m t) (seq t) := by
        rw [← (hm_spec t).1, ← ht_eq]
        exact ht₀_spec.2
      rcases Finset.mem_insert.mp hj_ins with hjm | hj_in
      · exact ⟨t, ht_lt, hjm, hj_not⟩
      · exact False.elim (hj_not hj_in)
    have hstepIdx : ∀ j ∈ S_hat, ∃ t < k, m t = j ∧ j ∉ seq t := by
      intro j hj
      obtain ⟨t, ht, hjm, hjnot⟩ := hfirst_step j hj
      exact ⟨t, ht, hjm.symm, hjnot⟩
    let stepIdx : E → ℕ := fun j ↦
      if hj : j ∈ S_hat then Classical.choose (hstepIdx j hj) else 0
    have hstepIdx_spec : ∀ j (hj : j ∈ S_hat),
        stepIdx j < k ∧ m (stepIdx j) = j ∧ j ∉ seq (stepIdx j) := by
      intro j hj
      simpa [stepIdx, hj] using Classical.choose_spec (hstepIdx j hj)
    have hstepIdx_inj : ∀ j₁ ∈ T ∩ S_hat, ∀ j₂ ∈ T ∩ S_hat,
        stepIdx j₁ = stepIdx j₂ → j₁ = j₂ := by
      intro j₁ hj₁ j₂ hj₂ heq
      have h1 := (hstepIdx_spec j₁ (Finset.mem_inter.mp hj₁).2).2.1
      have h2 := (hstepIdx_spec j₂ (Finset.mem_inter.mp hj₂).2).2.1
      rw [← h1, ← h2, heq]
    let usedSteps : Finset ℕ := (T ∩ S_hat).image stepIdx
    let remSteps : Finset ℕ := (Finset.range k) \ usedSteps
    have hused_sub : usedSteps ⊆ Finset.range k := by
      intro t ht
      rcases Finset.mem_image.mp ht with ⟨j, hj, rfl⟩
      exact Finset.mem_range.mpr (hstepIdx_spec j (Finset.mem_inter.mp hj).2).1
    have hused_card : usedSteps.card = (T ∩ S_hat).card :=
      Finset.card_image_of_injOn fun j₁ hj₁ j₂ hj₂ h ↦ hstepIdx_inj j₁ hj₁ j₂ hj₂ h
    have hrem_card : (T \ S_hat).card ≤ remSteps.card := by
      rw [Finset.card_sdiff_of_subset hused_sub, Finset.card_range, hused_card]
      have hdisj : Disjoint (T ∩ S_hat) (T \ S_hat) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
      have hsum : (T ∩ S_hat).card + (T \ S_hat).card = T.card := by
        rw [← Finset.card_union_of_disjoint hdisj]
        congr 1
        ext x; by_cases hx : x ∈ S_hat <;> simp
      omega
    obtain ⟨sub, hsub_rem, hsub_card⟩ := Finset.exists_subset_card_eq hrem_card
    let e_match : ↥(T \ S_hat) ≃ ↥sub := Finset.equivOfCardEq hsub_card.symm
    let stepAll : E → ℕ := fun j ↦
      if hj_in : j ∈ T ∩ S_hat then stepIdx j
      else if hj_out : j ∈ T \ S_hat then (e_match ⟨j, hj_out⟩).1
      else k
    have hstepAll_mem : ∀ j ∈ T, stepAll j ∈ Finset.range k := fun j hjT ↦ by
      by_cases hj_in : j ∈ S_hat
      · have hj_int : j ∈ T ∩ S_hat := Finset.mem_inter.mpr ⟨hjT, hj_in⟩
        have hstep_eq : stepAll j = stepIdx j := by dsimp only [stepAll]; split_ifs; rfl
        exact hstep_eq ▸ hused_sub (Finset.mem_image_of_mem stepIdx hj_int)
      · have hj_int : j ∉ T ∩ S_hat := fun h ↦ hj_in (Finset.mem_inter.mp h).2
        have hj_out : j ∈ T \ S_hat := Finset.mem_sdiff.mpr ⟨hjT, hj_in⟩
        have hstep_eq : stepAll j = (e_match ⟨j, hj_out⟩).1 := by
          dsimp only [stepAll]; split_ifs; rfl
        exact hstep_eq ▸ (Finset.mem_sdiff.mp (hsub_rem (e_match ⟨j, hj_out⟩).2)).1
    have hstepAll_inj : ∀ j₁ ∈ T, ∀ j₂ ∈ T, stepAll j₁ = stepAll j₂ → j₁ = j₂ := by
      intro j₁ hj₁ j₂ hj₂ heq
      by_cases h1 : j₁ ∈ S_hat <;> by_cases h2 : j₂ ∈ S_hat
      · have h1i := Finset.mem_inter.mpr ⟨hj₁, h1⟩
        have h2i := Finset.mem_inter.mpr ⟨hj₂, h2⟩
        simp only [stepAll, h1i, h2i] at heq
        exact hstepIdx_inj j₁ h1i j₂ h2i heq
      · have h1i := Finset.mem_inter.mpr ⟨hj₁, h1⟩
        have h2i : j₂ ∉ T ∩ S_hat := fun h ↦ h2 (Finset.mem_inter.mp h).2
        have h2o := Finset.mem_sdiff.mpr ⟨hj₂, h2⟩
        simp only [stepAll, h1i, h2i, h2o, ↓reduceDIte] at heq
        exact False.elim ((Finset.mem_sdiff.mp (hsub_rem (e_match ⟨j₂, h2o⟩).2)).2
          (heq ▸ Finset.mem_image_of_mem stepIdx h1i))
      · have h1i : j₁ ∉ T ∩ S_hat := fun h ↦ h1 (Finset.mem_inter.mp h).2
        have h1o := Finset.mem_sdiff.mpr ⟨hj₁, h1⟩
        have h2i := Finset.mem_inter.mpr ⟨hj₂, h2⟩
        simp only [stepAll, h1i, h1o, h2i, ↓reduceDIte] at heq
        exact False.elim ((Finset.mem_sdiff.mp (hsub_rem (e_match ⟨j₁, h1o⟩).2)).2
          (heq.symm ▸ Finset.mem_image_of_mem stepIdx h2i))
      · have h1i : j₁ ∉ T ∩ S_hat := fun h ↦ h1 (Finset.mem_inter.mp h).2
        have h2i : j₂ ∉ T ∩ S_hat := fun h ↦ h2 (Finset.mem_inter.mp h).2
        have h1o := Finset.mem_sdiff.mpr ⟨hj₁, h1⟩
        have h2o := Finset.mem_sdiff.mpr ⟨hj₂, h2⟩
        simp only [stepAll, h1i, h2i, h1o, h2o, ↓reduceDIte] at heq
        exact congrArg Subtype.val (e_match.injective (Subtype.ext heq))
    have hT_curv : ∀ R : Finset E, R ⊆ T →
        (1 - totalCurvature F k) * (F R - F ∅) ≤
          ∑ j ∈ R, marginalReturn F (m (stepAll j)) (seq (stepAll j)) := by
      intro R
      induction R using Finset.induction_on with
      | empty =>
        intro _
        simp
      | @insert j R' hjR' ih =>
        intro hRsub
        have hR'sub : R' ⊆ T := Finset.Subset.trans (Finset.subset_insert j R') hRsub
        have ihb := ih hR'sub
        have hjT : j ∈ T := hRsub (Finset.mem_insert_self j R')
        have ht_lt : stepAll j < k := Finset.mem_range.mp (hstepAll_mem j hjT)
        have hR'card : R'.card ≤ k := (Finset.card_le_card hR'sub).trans hTk
        have hseq_t_card : (seq (stepAll j)).card ≤ k := hseq_card (stepAll j) ht_lt.le
        have hj_not_seq : j ∉ seq (stepAll j) := by
          by_cases hjS : j ∈ S_hat
          · have hj_int : j ∈ T ∩ S_hat := Finset.mem_inter.mpr ⟨hjT, hjS⟩
            have hstep_eq : stepAll j = stepIdx j := by
              dsimp only [stepAll]
              split_ifs
              rfl
            rw [hstep_eq]
            exact (hstepIdx_spec j hjS).2.2
          · have hj_mem_seq : seq (stepAll j) ⊆ S_hat := hseq_sub (stepAll j) ht_lt.le
            exact fun h ↦ hjS (hj_mem_seq h)
        have hcurv_step : (1 - totalCurvature F k) * marginalReturn F j R' ≤
            marginalReturn F j (seq (stepAll j)) :=
          one_sub_totalCurvature_mul_le hm hseq_t_card hR'card hj_not_seq hjR'
        have hgreedy_step : marginalReturn F j (seq (stepAll j)) ≤
            marginalReturn F (m (stepAll j)) (seq (stepAll j)) :=
          (hm_spec (stepAll j)).2 j
        have hFR : F (insert j R') - F ∅ = marginalReturn F j R' + (F R' - F ∅) := by
          rw [marginalReturn_def]; ring
        rw [hFR, mul_add, Finset.sum_insert hjR']
        exact add_le_add (hcurv_step.trans hgreedy_step) ihb
    have htot_gain : ∑ j ∈ T, marginalReturn F (m (stepAll j)) (seq (stepAll j)) ≤
        ∑ t ∈ Finset.range k, marginalReturn F (m t) (seq t) := by
      have h_inj_img :
          ∑ j ∈ T, marginalReturn F (m (stepAll j)) (seq (stepAll j)) =
            ∑ t ∈ T.image stepAll, marginalReturn F (m t) (seq t) := by
        symm
        exact Finset.sum_image fun j₁ hj₁ j₂ hj₂ heq ↦ hstepAll_inj j₁ hj₁ j₂ hj₂ heq
      rw [h_inj_img]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun t ht ↦ ?_) (fun t _ _ ↦ ?_)
      · rcases Finset.mem_image.mp ht with ⟨j, hjT, rfl⟩
        exact hstepAll_mem j hjT
      · exact hm.marginalReturn_nonneg (m t) (seq t)
    have htel : ∑ t ∈ Finset.range k, marginalReturn F (m t) (seq t) = F S_hat - F ∅ := by
      have hsub_tel : ∀ n : ℕ,
          ∑ t ∈ Finset.range n, marginalReturn F (m t) (seq t) = F (seq n) - F ∅ := by
        intro n
        induction n with
        | zero => simp [seq]
        | succ n ihn =>
          rw [Finset.sum_range_succ, ihn, (hm_spec n).1, marginalReturn_def]
          ring
      rw [hS_hat_eq, hsub_tel k]
    have hbound : (1 - totalCurvature F k) * (F T - F ∅) ≤ F S_hat - F ∅ :=
      ((hT_curv T subset_rfl).trans htot_gain).trans_eq htel
    have hcurv_nonneg : 0 ≤ totalCurvature F k := totalCurvature_nonneg hm k
    linarith [mul_nonneg hcurv_nonneg h0]

/-- Greedy `(1 - totalCurvature F k) * F T ≤ F (greedyPrune F k)` guarantee from
`(Finset.univ, 2 * k, α, β)`-weak DR-modularity: combines `totalCurvature_le_of_isWeaklyDRModular`
with `greedy_approx_of_totalCurvature` (`Sviridenko et al. 2017`, `Thm. 6`). -/
theorem greedy_approx_of_isWeaklyDRModular_curv {E : Type*} [Fintype E] [DecidableEq E]
    {F : Finset E → ℝ} (h0 : 0 ≤ F ∅) (hm : Monotone F) {k : ℕ} (hk : 1 ≤ k) {α β : ℝ}
    (hmod : IsWeaklyDRModular F Finset.univ (2 * k) α β) (hprod : α * β ≤ 1)
    {T : Finset E} (hTk : T.card ≤ k) :
    (α * β) * F T ≤ F (greedyPrune F k) := by
  have hcurv : totalCurvature F k ≤ 1 - α * β :=
    totalCurvature_le_of_isWeaklyDRModular hm hmod hprod
  have hFT : 0 ≤ F T := h0.trans (hm (Finset.empty_subset T))
  have hmul : (α * β) * F T ≤ (1 - totalCurvature F k) * F T :=
    mul_le_mul_of_nonneg_right (by linarith) hFT
  exact hmul.trans (greedy_approx_of_totalCurvature h0 hm hk hTk)

/-! ### 3. Weak DR-Modularity and Total Curvature of `asymPruningObj` and `pruningObj` -/

private theorem asymPruningObj_marginalReturn_bounds {N V M : Type*} [Fintype N] [Fintype V]
    [DecidableEq V] [Fintype M] [Nonempty N] (A B : Matrix N V ℝ) (W : Matrix V M ℝ)
    {i : V} {S : Finset V} (hr : colSpanRes B S (colVec B i) ≠ 0) :
    sparseMinEigSq (A * W)ᵀ (Fintype.card N) ≤ marginalReturn (asymPruningObj A B W) i S ∧
      marginalReturn (asymPruningObj A B W) i S ≤ sparseMaxEigSq (A * W)ᵀ (Fintype.card N) := by
  let r := colSpanRes B S (colVec B i)
  let u : EuclideanSpace ℝ N := ‖r‖⁻¹ • r
  have hnorm_r : ‖r‖ ≠ 0 := norm_ne_zero_iff.mpr hr
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg r)), inv_mul_cancel₀ hnorm_r]
  have hu_l0 : u.l0Norm ≤ Fintype.card N := by
    rw [← card_vecSupp_eq_l0Norm]
    exact Finset.card_le_univ _
  have hm_eq : marginalReturn (asymPruningObj A B W) i S = ‖matVecLin (A * W)ᵀ u‖ ^ 2 :=
    marginalReturn_asymPruningObj_eq_norm_sq_unit A B W hr
  rw [hm_eq]
  have hmin := sparseMinEigSq_mul_norm_sq_le (A * W)ᵀ hu_l0
  have hmax := norm_sq_le_sparseMaxEigSq_mul_norm_sq (A * W)ᵀ (Fintype.card_pos (α := N)) hu_l0
  rw [hu_norm, one_pow, mul_one] at hmin hmax
  exact ⟨hmin, hmax⟩

private theorem norm_colSpanRes_antitone_subset {N V : Type*} [Fintype N] [Fintype V]
    (D : Matrix N V ℝ) {S T : Finset V} (hST : S ⊆ T) (i : V) :
    colSpanRes D S (colVec D i) = 0 → colSpanRes D T (colVec D i) = 0 := by
  intro hrS
  have hle : ‖colSpanRes D T (colVec D i)‖ ≤ ‖colSpanRes D S (colVec D i)‖ :=
    norm_colSpanRes_anti D hST (colVec D i)
  rw [hrS, norm_zero] at hle
  exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))

/-- **Proposition D.3 (Weak DR-submodularity of `asymPruningObj`)**: for any `k`, whenever
`0 < sparseMinEigSq (A * W)ᵀ (Fintype.card N)` and `0 < sparseMaxEigSq (A * W)ᵀ (Fintype.card N)`
(in fact `sparseMinEigSq > 0` already implies `sparseMaxEigSq > 0`), `asymPruningObj A B W` is
`α`-weakly DR-submodular on `Finset.univ` for
`α = sparseMinEigSq (A * W)ᵀ (Fintype.card N) / sparseMaxEigSq (A * W)ᵀ (Fintype.card N)`. -/
theorem isWeaklyDRSubmodular_asymPruningObj {N V M : Type*} [Fintype N] [Fintype V]
    [DecidableEq V] [Fintype M] [Nonempty N] (A B : Matrix N V ℝ) (W : Matrix V M ℝ)
    (k : ℕ) (hmin_pos : 0 < sparseMinEigSq (A * W)ᵀ (Fintype.card N)) :
    IsWeaklyDRSubmodular (asymPruningObj A B W) Finset.univ k
      (sparseMinEigSq (A * W)ᵀ (Fintype.card N) / sparseMaxEigSq (A * W)ᵀ (Fintype.card N)) := by
  have hmax_pos : 0 < sparseMaxEigSq (A * W)ᵀ (Fintype.card N) :=
    lt_of_lt_of_le hmin_pos
      (sparseMinEigSq_le_sparseMaxEigSq (A * W)ᵀ (Fintype.card_pos (α := N)))
  let α : ℝ := sparseMinEigSq (A * W)ᵀ (Fintype.card N) / sparseMaxEigSq (A * W)ᵀ (Fintype.card N)
  refine ⟨div_pos hmin_pos hmax_pos, fun S T hST _ _ i _ ↦ ?_⟩
  by_cases hrS : colSpanRes B S (colVec B i) = 0
  · have hrT : colSpanRes B T (colVec B i) = 0 := norm_colSpanRes_antitone_subset B hST i hrS
    rw [marginalReturn_asymPruningObj_of_colSpanRes_eq_zero A B W hrS,
      marginalReturn_asymPruningObj_of_colSpanRes_eq_zero A B W hrT, mul_zero]
  · have hS := (asymPruningObj_marginalReturn_bounds A B W hrS).1
    by_cases hrT : colSpanRes B T (colVec B i) = 0
    · rw [marginalReturn_asymPruningObj_of_colSpanRes_eq_zero A B W hrT, mul_zero]
      exact (sparseMinEigSq_nonneg _ _).trans hS
    · have hT := (asymPruningObj_marginalReturn_bounds A B W hrT).2
      have hdiv : α * marginalReturn (asymPruningObj A B W) i T ≤
          sparseMinEigSq (A * W)ᵀ (Fintype.card N) := by
        calc α * marginalReturn (asymPruningObj A B W) i T
            ≤ α * sparseMaxEigSq (A * W)ᵀ (Fintype.card N) :=
              mul_le_mul_of_nonneg_left hT (div_pos hmin_pos hmax_pos).le
          _ = sparseMinEigSq (A * W)ᵀ (Fintype.card N) := by
              dsimp [α]; field_simp [hmax_pos.ne']
      exact hdiv.trans hS

/-- **Proposition D.3 (Weak DR-supermodularity of `asymPruningObj`)**: if any `k + 1` columns of
`B` are linearly independent (i.e. `0 < sparseMinEigSq B (k + 1)`) and
`0 < sparseMinEigSq (A * W)ᵀ (Fintype.card N)`, then `asymPruningObj A B W` is also
`α`-weakly DR-supermodular on `(Finset.univ, k)`. -/
theorem isWeaklyDRSupermodular_asymPruningObj {N V M : Type*} [Fintype N] [Fintype V]
    [DecidableEq V] [Fintype M] [Nonempty N] (A B : Matrix N V ℝ) (W : Matrix V M ℝ)
    (k : ℕ) (hmin_pos : 0 < sparseMinEigSq (A * W)ᵀ (Fintype.card N))
    (hB_pos : 0 < sparseMinEigSq B (k + 1)) :
    IsWeaklyDRSupermodular (asymPruningObj A B W) Finset.univ k
      (sparseMinEigSq (A * W)ᵀ (Fintype.card N) / sparseMaxEigSq (A * W)ᵀ (Fintype.card N)) := by
  have hmax_pos : 0 < sparseMaxEigSq (A * W)ᵀ (Fintype.card N) :=
    lt_of_lt_of_le hmin_pos
      (sparseMinEigSq_le_sparseMaxEigSq (A * W)ᵀ (Fintype.card_pos (α := N)))
  let α : ℝ := sparseMinEigSq (A * W)ᵀ (Fintype.card N) / sparseMaxEigSq (A * W)ᵀ (Fintype.card N)
  refine ⟨div_pos hmin_pos hmax_pos, fun S T hST _ hTk i hiT ↦ ?_⟩
  have hT_nonempty : 0 < ‖colSpanRes B T (colVec B i)‖ ^ 2 := by
    by_cases hV_empty : IsEmpty V
    · exact False.elim (hV_empty.false i)
    · have _ : Nonempty V := not_isEmpty_iff.mp hV_empty
      have hres := sparseMinEigSq_le_norm_sq_colSpanRes_colVec B hiT
      have hanti : sparseMinEigSq B (k + 1) ≤ sparseMinEigSq B (T.card + 1) :=
        sparseMinEigSq_anti B (Nat.succ_le_succ (Nat.zero_le T.card)) (Nat.succ_le_succ hTk)
      exact hB_pos.trans_le (hanti.trans hres)
  have hrT : colSpanRes B T (colVec B i) ≠ 0 := by
    intro hr0
    rw [hr0, norm_zero, zero_pow two_ne_zero] at hT_nonempty
    exact lt_irrefl _ hT_nonempty
  have hT_lb := (asymPruningObj_marginalReturn_bounds A B W hrT).1
  by_cases hrS : colSpanRes B S (colVec B i) = 0
  · rw [marginalReturn_asymPruningObj_of_colSpanRes_eq_zero A B W hrS, mul_zero]
    exact (sparseMinEigSq_nonneg _ _).trans hT_lb
  · have hS_ub := (asymPruningObj_marginalReturn_bounds A B W hrS).2
    calc α * marginalReturn (asymPruningObj A B W) i S
        ≤ α * sparseMaxEigSq (A * W)ᵀ (Fintype.card N) :=
          mul_le_mul_of_nonneg_left hS_ub (div_pos hmin_pos hmax_pos).le
      _ = sparseMinEigSq (A * W)ᵀ (Fintype.card N) := by
          dsimp [α]; field_simp [hmax_pos.ne']
      _ ≤ marginalReturn (asymPruningObj A B W) i T := hT_lb

/-- **Proposition D.3 (Total curvature bound for `asymPruningObj`)**: whenever any `k + 1` columns
of `B` are linearly independent, the total curvature satisfies
`totalCurvature (asymPruningObj A B W) k ≤ 1 - α`, where
`α = sparseMinEigSq (A * W)ᵀ (Fintype.card N) / sparseMaxEigSq (A * W)ᵀ (Fintype.card N)`. -/
theorem totalCurvature_asymPruningObj_le {N V M : Type*} [Fintype N] [Fintype V]
    [DecidableEq V] [Fintype M] [Nonempty N] (A B : Matrix N V ℝ) (W : Matrix V M ℝ)
    (k : ℕ) (hB_pos : 0 < sparseMinEigSq B (k + 1)) :
    totalCurvature (asymPruningObj A B W) k ≤
      1 - sparseMinEigSq (A * W)ᵀ (Fintype.card N) /
        sparseMaxEigSq (A * W)ᵀ (Fintype.card N) := by
  by_cases hmin_pos : 0 < sparseMinEigSq (A * W)ᵀ (Fintype.card N)
  · have hmax_pos : 0 < sparseMaxEigSq (A * W)ᵀ (Fintype.card N) :=
      lt_of_lt_of_le hmin_pos
        (sparseMinEigSq_le_sparseMaxEigSq (A * W)ᵀ (Fintype.card_pos (α := N)))
    let α : ℝ :=
      sparseMinEigSq (A * W)ᵀ (Fintype.card N) / sparseMaxEigSq (A * W)ᵀ (Fintype.card N)
    have hα_le1 : α ≤ 1 := by
      rw [div_le_one hmax_pos]
      exact sparseMinEigSq_le_sparseMaxEigSq (A * W)ᵀ (Fintype.card_pos (α := N))
    have hle : α ≤ 1 - totalCurvature (asymPruningObj A B W) k := by
      refine le_one_sub_totalCurvature k hα_le1 fun S T hSk hTk j hjS hjT _ ↦ ?_
      have hS_pos : 0 < ‖colSpanRes B S (colVec B j)‖ ^ 2 := by
        by_cases hV_empty : IsEmpty V
        · exact False.elim (hV_empty.false j)
        · have _ : Nonempty V := not_isEmpty_iff.mp hV_empty
          have hres := sparseMinEigSq_le_norm_sq_colSpanRes_colVec B hjS
          have hanti : sparseMinEigSq B (k + 1) ≤ sparseMinEigSq B (S.card + 1) :=
            sparseMinEigSq_anti B (Nat.succ_le_succ (Nat.zero_le S.card)) (Nat.succ_le_succ hSk)
          exact hB_pos.trans_le (hanti.trans hres)
      have hrS : colSpanRes B S (colVec B j) ≠ 0 := by
        intro hr0
        rw [hr0, norm_zero, zero_pow two_ne_zero] at hS_pos
        exact lt_irrefl _ hS_pos
      have hS_lb := (asymPruningObj_marginalReturn_bounds A B W hrS).1
      by_cases hrT : colSpanRes B T (colVec B j) = 0
      · rw [marginalReturn_asymPruningObj_of_colSpanRes_eq_zero A B W hrT, mul_zero]
        exact (sparseMinEigSq_nonneg _ _).trans hS_lb
      · have hT_ub := (asymPruningObj_marginalReturn_bounds A B W hrT).2
        calc α * marginalReturn (asymPruningObj A B W) j T
            ≤ α * sparseMaxEigSq (A * W)ᵀ (Fintype.card N) :=
              mul_le_mul_of_nonneg_left hT_ub (div_pos hmin_pos hmax_pos).le
          _ = sparseMinEigSq (A * W)ᵀ (Fintype.card N) := by
              dsimp [α]; field_simp [hmax_pos.ne']
          _ ≤ marginalReturn (asymPruningObj A B W) j S := hS_lb
    linarith
  · have hmin0 : sparseMinEigSq (A * W)ᵀ (Fintype.card N) = 0 :=
      le_antisymm (not_lt.mp hmin_pos) (sparseMinEigSq_nonneg (A * W)ᵀ (Fintype.card N))
    rw [hmin0, zero_div, sub_zero]
    exact totalCurvature_le_one (monotone_asymPruningObj A B W) k

/-- Greedy `(1 - exp (-α))` guarantee for `asymPruningObj` from Proposition D.3 and
El Halabi et al. (2018) Proposition 8. -/
theorem greedy_approx_asymPruningObj_of_isWeaklyDRSubmodular {N V M : Type*} [Fintype N] [Fintype V]
    [DecidableEq V] [Fintype M] [Nonempty N] (A B : Matrix N V ℝ) (W : Matrix V M ℝ)
    {k : ℕ} (hk : 1 ≤ k) (hmin_pos : 0 < sparseMinEigSq (A * W)ᵀ (Fintype.card N))
    {T : Finset V} (hTk : T.card ≤ k) :
    let α := sparseMinEigSq (A * W)ᵀ (Fintype.card N) / sparseMaxEigSq (A * W)ᵀ (Fintype.card N)
    (1 - Real.exp (-α)) * asymPruningObj A B W T ≤
      asymPruningObj A B W (greedyPrune (asymPruningObj A B W) k) := by
  exact greedy_approx_of_isWeaklyDRSubmodular (asymPruningObj_empty A B W).ge
    (monotone_asymPruningObj A B W) hk
    (isWeaklyDRSubmodular_asymPruningObj A B W (2 * k - 1) hmin_pos) hTk

/-- Greedy `α` guarantee for `asymPruningObj` from Proposition D.3 and Sviridenko et al. (2017)
Theorem 6 when any `k + 1` columns of `B` are linearly independent. -/
theorem greedy_approx_asymPruningObj_of_totalCurvature {N V M : Type*} [Fintype N] [Fintype V]
    [DecidableEq V] [Fintype M] [Nonempty N] (A B : Matrix N V ℝ) (W : Matrix V M ℝ)
    {k : ℕ} (hk : 1 ≤ k) (hB_pos : 0 < sparseMinEigSq B (k + 1))
    {T : Finset V} (hTk : T.card ≤ k) :
    let α := sparseMinEigSq (A * W)ᵀ (Fintype.card N) / sparseMaxEigSq (A * W)ᵀ (Fintype.card N)
    α * asymPruningObj A B W T ≤ asymPruningObj A B W (greedyPrune (asymPruningObj A B W) k) := by
  intro α
  have hcurv : totalCurvature (asymPruningObj A B W) k ≤ 1 - α :=
    totalCurvature_asymPruningObj_le A B W k hB_pos
  have hFT : 0 ≤ asymPruningObj A B W T := asymPruningObj_nonneg A B W T
  have hmul : α * asymPruningObj A B W T ≤
      (1 - totalCurvature (asymPruningObj A B W) k) * asymPruningObj A B W T :=
    mul_le_mul_of_nonneg_right (by linarith) hFT
  exact hmul.trans (greedy_approx_of_totalCurvature (asymPruningObj_empty A B W).ge
    (monotone_asymPruningObj A B W) hk hTk)

private theorem pruningObj_marginalReturn_lower_second {N V M : Type*} [Fintype N] [Fintype V]
    [DecidableEq V] [Fintype M] (A : Matrix N V ℝ) (W : Matrix V M ℝ)
    {i : V} {S : Finset V} (hi : i ∉ S) (hr : colSpanRes A S (colVec A i) ≠ 0) :
    sparseMinEigSq Wᵀ (Fintype.card V) * sparseMinEigSq A (S.card + 1) ≤
      marginalReturn (pruningObj A W) i S := by
  let r := colSpanRes A S (colVec A i)
  let p : EuclideanSpace ℝ V :=
    WithLp.toLp 2 fun j ↦ if j ∈ S then 0 else scalarLS r (colVec A j)
  have hp_i : p i = 1 := by
    simp only [p, hi, ↓reduceIte]
    exact scalarLS_colSpanRes_self A S hr
  have hp_norm_sq : 1 ≤ ‖p‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    have hle := Finset.single_le_sum (f := fun j : V ↦ ‖p j‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    simpa [Real.norm_eq_abs, sq_abs, hp_i] using hle
  have hp_l0 : p.l0Norm ≤ Fintype.card V := by
    rw [← card_vecSupp_eq_l0Norm]
    exact Finset.card_le_univ _
  have hWp_eq : ‖matVecLin Wᵀ p‖ ^ 2 =
      ∑ m : M, (∑ j ∈ Finset.univ \ S, scalarLS r (colVec A j) * W j m) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, matVecLin_apply_apply]
    have hsum : ∑ j : V, Wᵀ m j * p j =
        ∑ j ∈ Finset.univ \ S, scalarLS r (colVec A j) * W j m := by
      rw [← Finset.sum_sdiff (Finset.subset_univ S)]
      have hS0 : ∑ j ∈ S, Wᵀ m j * p j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by simp [p, hj]
      rw [hS0, add_zero]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjS : j ∉ S := (Finset.mem_sdiff.mp hj).2
      simp [p, hjS, mul_comm]
    rw [hsum]
  have hm_fact : marginalReturn (pruningObj A W) i S = ‖matVecLin Wᵀ p‖ ^ 2 * ‖r‖ ^ 2 := by
    rw [marginalReturn_pruningObj_eq_factored, hWp_eq, Finset.sum_mul]
  have hW_lb : sparseMinEigSq Wᵀ (Fintype.card V) ≤ ‖matVecLin Wᵀ p‖ ^ 2 := by
    calc sparseMinEigSq Wᵀ (Fintype.card V)
        = sparseMinEigSq Wᵀ (Fintype.card V) * 1 := (mul_one _).symm
      _ ≤ sparseMinEigSq Wᵀ (Fintype.card V) * ‖p‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hp_norm_sq (sparseMinEigSq_nonneg Wᵀ (Fintype.card V))
      _ ≤ ‖matVecLin Wᵀ p‖ ^ 2 := sparseMinEigSq_mul_norm_sq_le Wᵀ hp_l0
  have hr_lb : sparseMinEigSq A (S.card + 1) ≤ ‖r‖ ^ 2 :=
    sparseMinEigSq_le_norm_sq_colSpanRes_colVec A hi
  rw [hm_fact]
  exact mul_le_mul hW_lb hr_lb (sparseMinEigSq_nonneg A (S.card + 1)) (sq_nonneg _)

private theorem pruningObj_marginalReturn_bounds {N V M : Type*} [Fintype N] [Fintype V]
    [DecidableEq V] [Fintype M] [Nonempty N] [Nonempty V] (A : Matrix N V ℝ) (W : Matrix V M ℝ)
    (k : ℕ) {S : Finset V} (hSk : S.card ≤ k) {i : V} (hi : i ∉ S)
    (hr : colSpanRes A S (colVec A i) ≠ 0) :
    max (sparseMinEigSq (A * W)ᵀ (Fintype.card N))
        (sparseMinEigSq Wᵀ (Fintype.card V) * sparseMinEigSq A (k + 1)) ≤
      marginalReturn (pruningObj A W) i S ∧
        marginalReturn (pruningObj A W) i S ≤ sparseMaxEigSq (A * W)ᵀ (Fintype.card N) := by
  have heq : pruningObj A W = asymPruningObj A A W := funext (pruningObj_def A W)
  have h1 := asymPruningObj_marginalReturn_bounds A A W hr
  rw [← heq] at h1
  have h2 := pruningObj_marginalReturn_lower_second A W hi hr
  have hanti : sparseMinEigSq A (k + 1) ≤ sparseMinEigSq A (S.card + 1) :=
    sparseMinEigSq_anti A (Nat.succ_le_succ (Nat.zero_le S.card)) (Nat.succ_le_succ hSk)
  have h2' : sparseMinEigSq Wᵀ (Fintype.card V) * sparseMinEigSq A (k + 1) ≤
      marginalReturn (pruningObj A W) i S :=
    (mul_le_mul_of_nonneg_left hanti (sparseMinEigSq_nonneg Wᵀ (Fintype.card V))).trans h2
  exact ⟨max_le h1.1 h2', h1.2⟩

private theorem pruningObj_max_eig_le_sparseMaxEigSq {N V M : Type*} [Fintype N] [Fintype V]
    [Fintype M] [Nonempty N] [Nonempty V] (A : Matrix N V ℝ) (W : Matrix V M ℝ)
    (k : ℕ) :
    max (sparseMinEigSq (A * W)ᵀ (Fintype.card N))
        (sparseMinEigSq Wᵀ (Fintype.card V) * sparseMinEigSq A (k + 1)) ≤
      sparseMaxEigSq (A * W)ᵀ (Fintype.card N) := by
  classical
  have h1 : sparseMinEigSq (A * W)ᵀ (Fintype.card N) ≤
      sparseMaxEigSq (A * W)ᵀ (Fintype.card N) :=
    sparseMinEigSq_le_sparseMaxEigSq (A * W)ᵀ (Fintype.card_pos (α := N))
  refine max_le h1 ?_
  by_cases hA_pos : 0 < sparseMinEigSq A (k + 1)
  · obtain ⟨i⟩ := ‹Nonempty V›
    have hr_pos : 0 < ‖colSpanRes A ∅ (colVec A i)‖ ^ 2 := by
      have hres := sparseMinEigSq_le_norm_sq_colSpanRes_colVec A (Finset.notMem_empty i)
      have hanti : sparseMinEigSq A (k + 1) ≤ sparseMinEigSq A ((∅ : Finset V).card + 1) :=
        sparseMinEigSq_anti A le_rfl (by simp)
      exact hA_pos.trans_le (hanti.trans hres)
    have hr0 : colSpanRes A ∅ (colVec A i) ≠ 0 := by
      intro hz
      rw [hz, norm_zero, zero_pow two_ne_zero] at hr_pos
      exact lt_irrefl _ hr_pos
    have hb := pruningObj_marginalReturn_bounds A W k (S := (∅ : Finset V))
      (by simp) (Finset.notMem_empty i) hr0
    exact (le_max_right _ _).trans (hb.1.trans hb.2)
  · have hA0 : sparseMinEigSq A (k + 1) = 0 :=
      le_antisymm (not_lt.mp hA_pos) (sparseMinEigSq_nonneg A (k + 1))
    rw [hA0, mul_zero]
    exact sparseMaxEigSq_nonneg (A * W)ᵀ (Fintype.card_pos (α := N))

/-- **Proposition D.4 (Weak DR-submodularity of `pruningObj`)**: for any `k`, whenever
`α = max (sparseMinEigSq (A * W)ᵀ (Fintype.card N))
(sparseMinEigSq Wᵀ (Fintype.card V) * sparseMinEigSq A (k + 1)) /
sparseMaxEigSq (A * W)ᵀ (Fintype.card N) > 0` (i.e. the numerator is positive),
`pruningObj A W` is `α`-weakly DR-submodular on `(Finset.univ, k)`. -/
theorem isWeaklyDRSubmodular_pruningObj {N V M : Type*} [Fintype N] [Fintype V]
    [DecidableEq V] [Fintype M] [Nonempty N] [Nonempty V] (A : Matrix N V ℝ) (W : Matrix V M ℝ)
    (k : ℕ)
    (hnum_pos : 0 < max (sparseMinEigSq (A * W)ᵀ (Fintype.card N))
      (sparseMinEigSq Wᵀ (Fintype.card V) * sparseMinEigSq A (k + 1))) :
    IsWeaklyDRSubmodular (pruningObj A W) Finset.univ k
      (max (sparseMinEigSq (A * W)ᵀ (Fintype.card N))
        (sparseMinEigSq Wᵀ (Fintype.card V) * sparseMinEigSq A (k + 1)) /
          sparseMaxEigSq (A * W)ᵀ (Fintype.card N)) := by
  let num := max (sparseMinEigSq (A * W)ᵀ (Fintype.card N))
    (sparseMinEigSq Wᵀ (Fintype.card V) * sparseMinEigSq A (k + 1))
  let α := num / sparseMaxEigSq (A * W)ᵀ (Fintype.card N)
  have hmax_pos : 0 < sparseMaxEigSq (A * W)ᵀ (Fintype.card N) :=
    hnum_pos.trans_le (pruningObj_max_eig_le_sparseMaxEigSq A W k)
  refine ⟨div_pos hnum_pos hmax_pos, fun S T hST _ hTk i hiT ↦ ?_⟩
  have hiS : i ∉ S := fun h ↦ hiT (hST h)
  have hSk : S.card ≤ k := (Finset.card_le_card hST).trans hTk
  by_cases hrS : colSpanRes A S (colVec A i) = 0
  · have hrT : colSpanRes A T (colVec A i) = 0 := norm_colSpanRes_antitone_subset A hST i hrS
    have heq : pruningObj A W = asymPruningObj A A W := funext (pruningObj_def A W)
    rw [heq, marginalReturn_asymPruningObj_of_colSpanRes_eq_zero A A W hrS,
      marginalReturn_asymPruningObj_of_colSpanRes_eq_zero A A W hrT, mul_zero]
  · have hS := (pruningObj_marginalReturn_bounds A W k hSk hiS hrS).1
    by_cases hrT : colSpanRes A T (colVec A i) = 0
    · have hm_pos : 0 ≤ marginalReturn (pruningObj A W) i S :=
        (le_max_of_le_left (sparseMinEigSq_nonneg (A * W)ᵀ (Fintype.card N))).trans hS
      have hmT0 : marginalReturn (pruningObj A W) i T = 0 := by
        rw [show pruningObj A W = asymPruningObj A A W from funext (pruningObj_def A W)]
        exact marginalReturn_asymPruningObj_of_colSpanRes_eq_zero A A W hrT
      rw [hmT0, mul_zero]
      exact hm_pos
    · have hT := (pruningObj_marginalReturn_bounds A W k hTk hiT hrT).2
      have hdiv : α * marginalReturn (pruningObj A W) i T ≤ num := by
        calc α * marginalReturn (pruningObj A W) i T
            ≤ α * sparseMaxEigSq (A * W)ᵀ (Fintype.card N) :=
              mul_le_mul_of_nonneg_left hT (div_pos hnum_pos hmax_pos).le
          _ = num := by dsimp [α]; field_simp [hmax_pos.ne']
      exact hdiv.trans hS

/-- **Proposition D.4 (Weak DR-supermodularity of `pruningObj`)**: if any `k + 1` columns of `A`
are linearly independent and the numerator of `α_k` is positive, then `pruningObj A W` is also
`α_k`-weakly DR-supermodular on `(Finset.univ, k)`. -/
theorem isWeaklyDRSupermodular_pruningObj {N V M : Type*} [Fintype N] [Fintype V]
    [DecidableEq V] [Fintype M] [Nonempty N] [Nonempty V] (A : Matrix N V ℝ) (W : Matrix V M ℝ)
    (k : ℕ)
    (hnum_pos : 0 < max (sparseMinEigSq (A * W)ᵀ (Fintype.card N))
      (sparseMinEigSq Wᵀ (Fintype.card V) * sparseMinEigSq A (k + 1)))
    (hA_pos : 0 < sparseMinEigSq A (k + 1)) :
    IsWeaklyDRSupermodular (pruningObj A W) Finset.univ k
      (max (sparseMinEigSq (A * W)ᵀ (Fintype.card N))
        (sparseMinEigSq Wᵀ (Fintype.card V) * sparseMinEigSq A (k + 1)) /
          sparseMaxEigSq (A * W)ᵀ (Fintype.card N)) := by
  let num := max (sparseMinEigSq (A * W)ᵀ (Fintype.card N))
    (sparseMinEigSq Wᵀ (Fintype.card V) * sparseMinEigSq A (k + 1))
  let α := num / sparseMaxEigSq (A * W)ᵀ (Fintype.card N)
  have hmax_pos : 0 < sparseMaxEigSq (A * W)ᵀ (Fintype.card N) :=
    hnum_pos.trans_le (pruningObj_max_eig_le_sparseMaxEigSq A W k)
  refine ⟨div_pos hnum_pos hmax_pos, fun S T hST _ hTk i hiT ↦ ?_⟩
  have hiS : i ∉ S := fun h ↦ hiT (hST h)
  have hT_pos : 0 < ‖colSpanRes A T (colVec A i)‖ ^ 2 := by
    have hres := sparseMinEigSq_le_norm_sq_colSpanRes_colVec A hiT
    have hanti : sparseMinEigSq A (k + 1) ≤ sparseMinEigSq A (T.card + 1) :=
      sparseMinEigSq_anti A (Nat.succ_le_succ (Nat.zero_le T.card)) (Nat.succ_le_succ hTk)
    exact hA_pos.trans_le (hanti.trans hres)
  have hrT : colSpanRes A T (colVec A i) ≠ 0 := by
    intro hz
    rw [hz, norm_zero, zero_pow two_ne_zero] at hT_pos
    exact lt_irrefl _ hT_pos
  have hT_lb := (pruningObj_marginalReturn_bounds A W k hTk hiT hrT).1
  by_cases hrS : colSpanRes A S (colVec A i) = 0
  · have hm_pos : 0 ≤ marginalReturn (pruningObj A W) i T :=
      (le_max_of_le_left (sparseMinEigSq_nonneg (A * W)ᵀ (Fintype.card N))).trans hT_lb
    have hmS0 : marginalReturn (pruningObj A W) i S = 0 := by
      rw [show pruningObj A W = asymPruningObj A A W from funext (pruningObj_def A W)]
      exact marginalReturn_asymPruningObj_of_colSpanRes_eq_zero A A W hrS
    rw [hmS0, mul_zero]
    exact hm_pos
  · have hSk : S.card ≤ k := (Finset.card_le_card hST).trans hTk
    have hS_ub := (pruningObj_marginalReturn_bounds A W k hSk hiS hrS).2
    calc α * marginalReturn (pruningObj A W) i S
        ≤ α * sparseMaxEigSq (A * W)ᵀ (Fintype.card N) :=
          mul_le_mul_of_nonneg_left hS_ub (div_pos hnum_pos hmax_pos).le
      _ = num := by dsimp [α]; field_simp [hmax_pos.ne']
      _ ≤ marginalReturn (pruningObj A W) i T := hT_lb

/-- **Proposition D.4 (Total curvature bound for `pruningObj`)**: whenever any `k + 1` columns of
`A` are linearly independent, the total curvature satisfies
`totalCurvature (pruningObj A W) k ≤ 1 - α`. -/
theorem totalCurvature_pruningObj_le {N V M : Type*} [Fintype N] [Fintype V]
    [DecidableEq V] [Fintype M] [Nonempty N] [Nonempty V] (A : Matrix N V ℝ) (W : Matrix V M ℝ)
    (k : ℕ) (hA_pos : 0 < sparseMinEigSq A (k + 1)) :
    totalCurvature (pruningObj A W) k ≤
      1 - max (sparseMinEigSq (A * W)ᵀ (Fintype.card N))
        (sparseMinEigSq Wᵀ (Fintype.card V) * sparseMinEigSq A (k + 1)) /
          sparseMaxEigSq (A * W)ᵀ (Fintype.card N) := by
  let num := max (sparseMinEigSq (A * W)ᵀ (Fintype.card N))
    (sparseMinEigSq Wᵀ (Fintype.card V) * sparseMinEigSq A (k + 1))
  let α := num / sparseMaxEigSq (A * W)ᵀ (Fintype.card N)
  by_cases hnum_pos : 0 < num
  · have hmax_pos : 0 < sparseMaxEigSq (A * W)ᵀ (Fintype.card N) :=
      hnum_pos.trans_le (pruningObj_max_eig_le_sparseMaxEigSq A W k)
    have hα_le1 : α ≤ 1 := by
      rw [div_le_one hmax_pos]
      exact pruningObj_max_eig_le_sparseMaxEigSq A W k
    have hle : α ≤ 1 - totalCurvature (pruningObj A W) k := by
      refine le_one_sub_totalCurvature k hα_le1 fun S T hSk hTk j hjS hjT _ ↦ ?_
      have hS_pos : 0 < ‖colSpanRes A S (colVec A j)‖ ^ 2 := by
        have hres := sparseMinEigSq_le_norm_sq_colSpanRes_colVec A hjS
        have hanti : sparseMinEigSq A (k + 1) ≤ sparseMinEigSq A (S.card + 1) :=
          sparseMinEigSq_anti A (Nat.succ_le_succ (Nat.zero_le S.card)) (Nat.succ_le_succ hSk)
        exact hA_pos.trans_le (hanti.trans hres)
      have hrS : colSpanRes A S (colVec A j) ≠ 0 := by
        intro hz
        rw [hz, norm_zero, zero_pow two_ne_zero] at hS_pos
        exact lt_irrefl _ hS_pos
      have hS_lb := (pruningObj_marginalReturn_bounds A W k hSk hjS hrS).1
      by_cases hrT : colSpanRes A T (colVec A j) = 0
      · have hm_pos : 0 ≤ marginalReturn (pruningObj A W) j S :=
          (le_max_of_le_left (sparseMinEigSq_nonneg (A * W)ᵀ (Fintype.card N))).trans hS_lb
        have hmT0 : marginalReturn (pruningObj A W) j T = 0 := by
          rw [show pruningObj A W = asymPruningObj A A W from funext (pruningObj_def A W)]
          exact marginalReturn_asymPruningObj_of_colSpanRes_eq_zero A A W hrT
        rw [hmT0, mul_zero]
        exact hm_pos
      · have hT_ub := (pruningObj_marginalReturn_bounds A W k hTk hjT hrT).2
        calc α * marginalReturn (pruningObj A W) j T
            ≤ α * sparseMaxEigSq (A * W)ᵀ (Fintype.card N) :=
              mul_le_mul_of_nonneg_left hT_ub (div_pos hnum_pos hmax_pos).le
          _ = num := by dsimp [α]; field_simp [hmax_pos.ne']
          _ ≤ marginalReturn (pruningObj A W) j S := hS_lb
    linarith
  · have hnum_nonneg : 0 ≤ num :=
      le_max_of_le_left (sparseMinEigSq_nonneg (A * W)ᵀ (Fintype.card N))
    have hnum0 : num = 0 := le_antisymm (not_lt.mp hnum_pos) hnum_nonneg
    change totalCurvature (pruningObj A W) k ≤ 1 - α
    rw [show α = num / sparseMaxEigSq (A * W)ᵀ (Fintype.card N) from rfl, hnum0, zero_div,
      sub_zero]
    exact totalCurvature_le_one (monotone_pruningObj A W) k

/-- Greedy `(1 - exp (-α))` guarantee for `pruningObj` from Proposition D.4 and
El Halabi et al. (2018) Proposition 8. -/
theorem greedy_approx_pruningObj_of_isWeaklyDRSubmodular {N V M : Type*} [Fintype N] [Fintype V]
    [DecidableEq V] [Fintype M] [Nonempty N] [Nonempty V] (A : Matrix N V ℝ) (W : Matrix V M ℝ)
    {k : ℕ} (hk : 1 ≤ k)
    (hnum_pos : 0 < max (sparseMinEigSq (A * W)ᵀ (Fintype.card N))
      (sparseMinEigSq Wᵀ (Fintype.card V) * sparseMinEigSq A (2 * k)))
    {T : Finset V} (hTk : T.card ≤ k) :
    let α := max (sparseMinEigSq (A * W)ᵀ (Fintype.card N))
      (sparseMinEigSq Wᵀ (Fintype.card V) * sparseMinEigSq A (2 * k)) /
        sparseMaxEigSq (A * W)ᵀ (Fintype.card N)
    (1 - Real.exp (-α)) * pruningObj A W T ≤
      pruningObj A W (greedyPrune (pruningObj A W) k) := by
  intro α
  have hk2 : 2 * k - 1 + 1 = 2 * k := by omega
  have hnum_pos' : 0 < max (sparseMinEigSq (A * W)ᵀ (Fintype.card N))
      (sparseMinEigSq Wᵀ (Fintype.card V) * sparseMinEigSq A (2 * k - 1 + 1)) := by
    rwa [hk2]
  have hwdr := isWeaklyDRSubmodular_pruningObj A W (2 * k - 1) hnum_pos'
  rw [hk2] at hwdr
  exact greedy_approx_of_isWeaklyDRSubmodular (pruningObj_empty A W).ge (monotone_pruningObj A W)
    hk hwdr hTk

/-- Greedy `α` guarantee for `pruningObj` from Proposition D.4 and Sviridenko et al. (2017)
Theorem 6 when any `k + 1` columns of `A` are linearly independent. -/
theorem greedy_approx_pruningObj_of_totalCurvature {N V M : Type*} [Fintype N] [Fintype V]
    [DecidableEq V] [Fintype M] [Nonempty N] [Nonempty V] (A : Matrix N V ℝ) (W : Matrix V M ℝ)
    {k : ℕ} (hk : 1 ≤ k) (hA_pos : 0 < sparseMinEigSq A (k + 1))
    {T : Finset V} (hTk : T.card ≤ k) :
    let α := max (sparseMinEigSq (A * W)ᵀ (Fintype.card N))
      (sparseMinEigSq Wᵀ (Fintype.card V) * sparseMinEigSq A (k + 1)) /
        sparseMaxEigSq (A * W)ᵀ (Fintype.card N)
    α * pruningObj A W T ≤ pruningObj A W (greedyPrune (pruningObj A W) k) := by
  intro α
  have hcurv := totalCurvature_pruningObj_le A W k hA_pos
  have hFT : 0 ≤ pruningObj A W T := pruningObj_nonneg A W T
  have hmul : α * pruningObj A W T ≤ (1 - totalCurvature (pruningObj A W) k) * pruningObj A W T :=
    mul_le_mul_of_nonneg_right (by linarith) hFT
  exact hmul.trans (greedy_approx_of_totalCurvature (pruningObj_empty A W).ge
    (monotone_pruningObj A W) hk hTk)

/-- Column subset selection special case (`W = 1`, `appendix-proofs.tex` line 409): when
`W = 1 : Matrix V V ℝ`, `pruningObj A 1` is `α`-weakly DR-submodular with
`α = max (sparseMinEigSq Aᵀ (Fintype.card N)) (sparseMinEigSq A (k + 1)) /
sparseMaxEigSq Aᵀ (Fintype.card N)`. -/
theorem isWeaklyDRSubmodular_pruningObj_one {N V : Type*} [Fintype N] [Fintype V]
    [DecidableEq V] [Nonempty N] [Nonempty V] (A : Matrix N V ℝ) (k : ℕ)
    (hnum_pos : 0 < max (sparseMinEigSq Aᵀ (Fintype.card N)) (sparseMinEigSq A (k + 1))) :
    IsWeaklyDRSubmodular (pruningObj A (1 : Matrix V V ℝ)) Finset.univ k
      (max (sparseMinEigSq Aᵀ (Fintype.card N)) (sparseMinEigSq A (k + 1)) /
        sparseMaxEigSq Aᵀ (Fintype.card N)) := by
  have hone : sparseMinEigSq (1 : Matrix V V ℝ)ᵀ (Fintype.card V) = 1 := by
    obtain ⟨z, hz, hz_eq⟩ :=
      exists_mem_sparseUnitSphere_eq_sparseMinEigSq (1 : Matrix V V ℝ)ᵀ (Fintype.card_pos (α := V))
    rw [mem_sparseUnitSphere_iff] at hz
    have h1z : matVecLin (1 : Matrix V V ℝ)ᵀ z = z := by
      ext i
      simp [matVecLin_apply_apply, Matrix.one_apply]
    rw [← hz_eq, h1z, hz.1, one_pow]
  have h1 := isWeaklyDRSubmodular_pruningObj A (1 : Matrix V V ℝ) k
    (by
      rw [Matrix.mul_one, Matrix.transpose_one]
      rw [Matrix.transpose_one] at hone
      simpa [hone] using hnum_pos)
  rw [Matrix.mul_one, Matrix.transpose_one] at h1
  rw [Matrix.transpose_one] at hone
  simpa [hone] using h1

/-- Non-tightness witness linking Appendix D and Appendix F (`appendix-subbounds.tex` lines
87–88): for `A = ![1, 1] : Matrix (Fin 1) (Fin 2) ℝ` and `W = Matrix.of (fun _ _ ↦ 1) : Matrix
(Fin 2) (Fin 1) ℝ`, `2`-column linear dependence forces `sparseMinEigSq A 2 / sparseMaxEigSq A 2
= 0` in Proposition 3.1, whereas `(A * W)ᵀ = Matrix.of (fun _ _ ↦ 2)` has linearly independent
columns so Proposition D.4's lower bound is strictly positive. -/
theorem exists_rankDeficient_pos_weaklyDRSubmodular :
    let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
    let W : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    sparseMinEigSq A 2 / sparseMaxEigSq A 2 = 0 ∧
      0 < sparseMinEigSq (A * W)ᵀ (Fintype.card (Fin 1)) /
        sparseMaxEigSq (A * W)ᵀ (Fintype.card (Fin 1)) := by
  intro A W
  have hminA : sparseMinEigSq A 2 = 0 := by
    refine le_antisymm ?_ (sparseMinEigSq_nonneg A 2)
    let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / Real.sqrt 2, -(1 / Real.sqrt 2)]
    have hz_norm : ‖z‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      have hs : ∑ j : Fin 2, ‖z j‖ ^ 2 = 1 := by
        simp [z, Fin.sum_univ_two, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
      rw [hs, Real.sqrt_one]
    have hz_l0 : z.l0Norm ≤ 2 := by
      rw [← card_vecSupp_eq_l0Norm]; exact (Finset.card_le_univ _).trans_eq (by simp)
    have hAz : matVecLin A z = 0 := by
      ext i; fin_cases i; simp [matVecLin_apply_apply, Fin.sum_univ_two, A, z]
    simpa [hz_norm, hAz] using sparseMinEigSq_mul_norm_sq_le A hz_l0
  have hAW : (A * W)ᵀ = Matrix.of fun _ _ ↦ (2 : ℝ) := by
    ext i j; fin_cases i; fin_cases j
    simp only [A, W, Matrix.transpose_apply, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two]
    norm_num
  have hminAW : 0 < sparseMinEigSq (A * W)ᵀ (Fintype.card (Fin 1)) := by
    rw [sparseMinEigSq_pos_iff_linearIndependent (A * W)ᵀ (Fintype.card_pos (α := Fin 1))]
    intro S _; rw [Fintype.linearIndependent_iff]; intro g hg v
    have hv0 : v.1 = 0 := Fin.eq_zero v.1
    have hv_eq : v = ⟨0, hv0 ▸ v.2⟩ := Subtype.ext hv0
    have hS_eq : S = {0} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨hv0 ▸ v.2, fun x _ ↦ Fin.eq_zero x⟩
    subst hS_eq
    have hlen : (∑ j : ({0} : Finset (Fin 1)), g j • colVec (A * W)ᵀ j.1) 0 = 0 := by rw [hg]; rfl
    simp only [Finset.univ_unique, Finset.sum_singleton, PiLp.smul_apply, colVec_apply,
      smul_eq_mul, hAW, Matrix.of_apply] at hlen
    have hdef : (default : ↥({0} : Finset (Fin 1))) = ⟨0, Finset.mem_singleton_self 0⟩ :=
      Subtype.ext (Fin.eq_zero _)
    rw [hdef] at hlen
    have hg0 : g ⟨0, Finset.mem_singleton_self 0⟩ = 0 := by linarith
    simpa [hv_eq] using hg0
  have hmaxAW : 0 < sparseMaxEigSq (A * W)ᵀ (Fintype.card (Fin 1)) :=
    lt_of_lt_of_le hminAW
      (sparseMinEigSq_le_sparseMaxEigSq (A * W)ᵀ (Fintype.card_pos (α := Fin 1)))
  exact ⟨by rw [hminA, zero_div], div_pos hminAW hmaxAW⟩

/-- Strict-inequality counterexample to the exact curvature equality claim in Propositions D.3–D.4
(`arXiv:2203.04940v1`, `appendix-proofs.tex` lines 329, 359): on `A = 1 : Matrix (Fin 2) (Fin 2) ℝ`,
`W = Matrix.diagonal ![1, 2]`, and `k = 1`, all `k + 1 = 2` columns of `A` are linearly independent
(`0 < sparseMinEigSq A 2`), `0 < α_1 = 1 / 4`, and yet `pruningObj A W` is modular so
`totalCurvature (pruningObj A W) 1 = 0 < 1 - 1 / 4`. -/
theorem counterexample_totalCurvature_lt_one_sub_alpha :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let F := pruningObj A W
    let num := max (sparseMinEigSq (A * W)ᵀ (Fintype.card (Fin 2)))
      (sparseMinEigSq Wᵀ (Fintype.card (Fin 2)) * sparseMinEigSq A (1 + 1))
    let α := num / sparseMaxEigSq (A * W)ᵀ (Fintype.card (Fin 2))
    0 < sparseMinEigSq A (1 + 1) ∧ α = 1 / 4 ∧
      0 < sparseMinEigSq (A * W)ᵀ (Fintype.card (Fin 2)) /
        sparseMaxEigSq (A * W)ᵀ (Fintype.card (Fin 2)) ∧
      totalCurvature F 1 = 0 ∧ totalCurvature F 1 < 1 - α := by
  intro A W F num α
  have hminA2 : sparseMinEigSq A (1 + 1) = 1 := by
    apply le_antisymm
    · let e0 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
      have he0_l0 : e0.l0Norm ≤ 1 + 1 := by
        rw [EuclideanSpace.l0Norm_single_of_ne_zero 0 one_ne_zero]; norm_num
      have hAe0 : matVecLin A e0 = e0 := by ext i; fin_cases i <;> simp [A, e0]
      simpa [show ‖e0‖ = 1 by simp [e0], hAe0] using sparseMinEigSq_mul_norm_sq_le A he0_l0
    · obtain ⟨z, hz, hz_eq⟩ :=
        exists_mem_sparseUnitSphere_eq_sparseMinEigSq A (m := 1 + 1) (by norm_num)
      rw [mem_sparseUnitSphere_iff] at hz
      have hAz : matVecLin A z = z := by ext i; fin_cases i <;> simp [A]
      rw [← hz_eq, hAz, hz.1, one_pow]
  have hAW : (A * W)ᵀ = Matrix.diagonal ![1, 2] := by
    rw [Matrix.one_mul]; ext i j; fin_cases i <;> fin_cases j <;> simp [W]
  have hW : Wᵀ = Matrix.diagonal ![1, 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [W]
  have hdiag_norm_sq : ∀ z : EuclideanSpace ℝ (Fin 2), ‖z‖ = 1 → (z 0) ^ 2 + (z 1) ^ 2 = 1 :=
    fun z hz ↦ by
      have hsq := congrArg (· ^ 2) hz
      simpa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] using hsq
  have hdiag_quad : ∀ z : EuclideanSpace ℝ (Fin 2),
      ‖matVecLin (Matrix.diagonal ![1, 2]) z‖ ^ 2 = (z 0) ^ 2 + 4 * (z 1) ^ 2 := fun z ↦ by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [matVecLin_apply_apply]; ring
  have hdiag_min : ∀ D : Matrix (Fin 2) (Fin 2) ℝ, D = Matrix.diagonal ![1, 2] →
      sparseMinEigSq D (Fintype.card (Fin 2)) = 1 := fun D hD ↦ by
    subst hD; rw [Fintype.card_fin]; apply le_antisymm
    · let e0 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
      have he0_l0 : e0.l0Norm ≤ 2 := by
        rw [EuclideanSpace.l0Norm_single_of_ne_zero 0 one_ne_zero]; norm_num
      have hDe0 : ‖matVecLin (Matrix.diagonal ![1, 2]) e0‖ ^ 2 = 1 := by
        rw [hdiag_quad]; simp [e0]
      simpa [show ‖e0‖ = 1 by simp [e0], hDe0] using
        sparseMinEigSq_mul_norm_sq_le (Matrix.diagonal ![1, 2]) he0_l0
    · obtain ⟨z, hz, hz_eq⟩ := exists_mem_sparseUnitSphere_eq_sparseMinEigSq
        (Matrix.diagonal ![1, 2]) (m := 2) (by norm_num)
      rw [mem_sparseUnitSphere_iff] at hz
      have hnorm := hdiag_norm_sq z hz.1
      rw [← hz_eq, hdiag_quad]; nlinarith [sq_nonneg (z 1)]
  have hdiag_max : sparseMaxEigSq (A * W)ᵀ (Fintype.card (Fin 2)) = 4 := by
    rw [hAW, Fintype.card_fin]; apply le_antisymm
    · obtain ⟨z, hz, hz_eq⟩ := exists_mem_sparseUnitSphere_eq_sparseMaxEigSq
        (Matrix.diagonal ![1, 2]) (m := 2) (by norm_num)
      rw [mem_sparseUnitSphere_iff] at hz
      have hnorm := hdiag_norm_sq z hz.1
      rw [← hz_eq, hdiag_quad]; nlinarith [sq_nonneg (z 0)]
    · let e1 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
      have he1_l0 : e1.l0Norm ≤ 2 := by
        rw [EuclideanSpace.l0Norm_single_of_ne_zero 1 one_ne_zero]; norm_num
      have hDe1 : ‖matVecLin (Matrix.diagonal ![1, 2]) e1‖ ^ 2 = 4 := by
        rw [hdiag_quad]; simp [e1]
      simpa [show ‖e1‖ = 1 by simp [e1], hDe1] using
        norm_sq_le_sparseMaxEigSq_mul_norm_sq (Matrix.diagonal ![1, 2]) (by norm_num) he1_l0
  have hmin_AW : sparseMinEigSq (A * W)ᵀ (Fintype.card (Fin 2)) = 1 := hdiag_min _ hAW
  have hmin_W : sparseMinEigSq Wᵀ (Fintype.card (Fin 2)) = 1 := hdiag_min _ hW
  have hα_eq : α = 1 / 4 := by
    dsimp [α, num]; rw [hmin_AW, hmin_W, hminA2, hdiag_max]; norm_num
  have hAW_ratio :
      0 < sparseMinEigSq (A * W)ᵀ (Fintype.card (Fin 2)) /
        sparseMaxEigSq (A * W)ᵀ (Fintype.card (Fin 2)) := by
    rw [hmin_AW, hdiag_max]; norm_num
  have hproj : ∀ S : Finset (Fin 2), ∀ m : Fin 2,
      colSpanProj A S (colVec (A * W) m) = if m ∈ S then colVec W m else 0 := fun S m ↦ by
    rw [Matrix.one_mul]
    by_cases hm : m ∈ S
    · simp only [hm, ↓reduceIte]
      refine colSpanProj_eq_self_of_mem (mem_colSubspace_iff.mpr
        ⟨(W m m) • EuclideanSpace.single m 1, fun j hj ↦ by
          simp [show j ≠ m from fun h ↦ hj (h ▸ hm)],
          by ext i; fin_cases i <;> fin_cases m <;> simp [A, W]⟩)
    · simp only [hm, ↓reduceIte]
      have hmin0 : IsSparseLSMinimizer A S (colVec W m) 0 := by
        rw [isSparseLSMinimizer_iff_normal_eq]
        refine ⟨fun _ _ ↦ rfl, fun i hi ↦ ?_⟩
        rw [map_zero, zero_sub, inner_neg_right, PiLp.inner_apply, Fin.sum_univ_two]
        fin_cases i <;> fin_cases m <;> simp_all [A, W]
      simpa only [map_zero] using ((isSparseLSMinimizer_iff_proj.mp hmin0).2).symm
  have hF_eval : ∀ S : Finset (Fin 2),
      F S = ∑ i ∈ S, (if i = (0 : Fin 2) then (1 : ℝ) else 4) := fun S ↦ by
    change pruningObj A W S = _
    rw [pruningObj_eq_sum_proj_sq, Fin.sum_univ_two, hproj S 0, hproj S 1]
    by_cases hs0 : (0 : Fin 2) ∈ S <;> by_cases hs1 : (1 : Fin 2) ∈ S
    · have hS : S = {0, 1} := by ext i; fin_cases i <;> simp [hs0, hs1]
      rw [hS]; simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, W]; norm_num
    · have hS : S = {0} := by ext i; fin_cases i <;> simp [hs0, hs1]
      rw [hS]; simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, W]
    · have hS : S = {1} := by ext i; fin_cases i <;> simp [hs0, hs1]
      rw [hS]; simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, W]; norm_num
    · have hS : S = ∅ := by ext i; fin_cases i <;> simp [hs0, hs1]
      rw [hS, Finset.sum_empty]; simp
  have hsub : TauCeti.IsSubmodular F := by
    rw [funext hF_eval]
    exact (isPolymatroidFn_finsetSum (fun i : Fin 2 ↦ by fin_cases i <;> norm_num)).2.2
  have hsup : TauCeti.IsSubmodular (fun S ↦ -F S) := by
    rw [isSubmodular_iff_marginalReturn_antitone]
    intro S T hST j hjT
    have hjS : j ∉ S := fun h ↦ hjT (hST h)
    rw [marginalReturn_neg, marginalReturn_neg, marginalReturn_def, marginalReturn_def,
      hF_eval (insert j S), hF_eval S, hF_eval (insert j T), hF_eval T,
      Finset.sum_insert hjS, Finset.sum_insert hjT]
    ring_nf; exact le_rfl
  have hcurv0 : totalCurvature F 1 = 0 :=
    totalCurvature_eq_zero_of_isModular (monotone_pruningObj A W) hsub hsup 1
  refine ⟨by rw [hminA2]; norm_num, hα_eq, hAW_ratio, hcurv0, ?_⟩
  rw [hcurv0, hα_eq]; norm_num

/-- Witness documenting the `‖z‖₂ ≤ 1` vs `‖z‖₂ = 1` domain typo in `arXiv:2203.04940v1`
(`appendix-proofs.tex` lines 345, 358, 396, 398, 409): minimizing `‖matVecLin A z‖ ^ 2` over the
unit ball `{z | ‖z‖ ≤ 1 ∧ z.l0Norm ≤ k + 1}` always gives `0` (attained at `z = 0`), whereas
`sparseMinEigSq A (k + 1)` restricts to the unit sphere `‖z‖ = 1` and is strictly positive when
every `k + 1` columns of `A` are linearly independent. -/
theorem counterexample_norm_le_one_zero {N V : Type*} [Fintype N] [Fintype V]
    (A : Matrix N V ℝ) (k : ℕ) :
    sInf ((fun z : EuclideanSpace ℝ V ↦ ‖matVecLin A z‖ ^ 2) ''
      {z : EuclideanSpace ℝ V | ‖z‖ ≤ 1 ∧ z.l0Norm ≤ k + 1}) = 0 := by
  refine le_antisymm ?_ (Real.sInf_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ sq_nonneg _)
  refine csInf_le ⟨0, fun _ ⟨_, _, hy⟩ ↦ hy ▸ sq_nonneg _⟩ ?_
  refine ⟨0, ⟨by simp, by simp [EuclideanSpace.l0Norm_zero]⟩, by simp⟩

end Papers.arxiv_2203_04940
