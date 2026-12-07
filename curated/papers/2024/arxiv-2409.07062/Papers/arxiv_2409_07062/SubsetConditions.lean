module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janet D. Godolphin, James D. E. Grant,
   "Identifiability of Polynomial Models from First Principles and via a Gr\"obner Basis
   Approach", arXiv:2409.07062, https://arxiv.org/abs/2409.07062. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_07062.HierarchicalExistence

/-!
# Necessary and Sufficient Conditions on Monomials in `HI` and `HIS` Models

Formalization of Section 4 of Godolphin and Grant (`arXiv:2409.07062`):
- Reduced sub-design `𝒟_U` on a subset `U` of indeterminates and sharp bound `n_U` on the size of
  `HI` models supported on `U`.
- Single-indeterminate `HI` models `{1, x_j, ..., x_j^{n_j - 1}}` and
  sufficiency of `n_U = n` for a proper subset `U`.
- Subset product necessary condition `∏_{i ∈ U} (α_i + 1) ≤ n_U` and marginal
  degree bound `α_j ≤ n_j - 1`.
- Sufficient inclusion threshold `G(α) = ∏ n_i - ∏ (n_i - α_i) + 1 ≤ n` guaranteeing that `α`
  belongs to every leaf of the statistical fan, and the equal-level
  main-effect bound `m^{r-1} + 1`.

## Main declarations

- `Design.subDesignCount`, `Design.restrict`: the distinct-row count `n_U` and reduced design `𝒟_U`.
- `Design.exists_isHI_subDesign`, `Design.card_le_subDesignCount_of_isIdentifiable`: Lemma 4.1.
- `Design.isHI_singleIndeterminate`: Corollary 4.2.
- `Design.exists_isHIS_of_subDesignCount_eq`: Corollary 4.3.
- `Design.prod_succ_le_subDesignCount_of_mem_isHI`: Theorem 4.4.
- `Design.coord_le_levelCount_sub_one_of_mem_isHI`: Corollary 4.5.
- `Design.inclusionThreshold`, `Design.mem_of_inclusionThreshold_le_of_isHIS`: Theorem 4.6.
- `Design.inclusionThreshold_single_eq`, `Design.single_mem_of_pow_sub_one_add_one_le_of_isHIS`:
  Corollary 4.7.

## Source correspondence

Corresponds to `main.tex`, Section 4:
- Lemma 4.1 (`\label{th:idsub}`, lines 395–399) → `Design.exists_isHI_subDesign`,
  `Design.card_le_subDesignCount_of_isIdentifiable`.
- Corollary 4.2 (`\label{idonecor}`, lines 421–423) → `Design.isHI_singleIndeterminate`.
- Corollary 4.3 (`\label{newc}`, lines 427–429) → `Design.exists_isHIS_of_subDesignCount_eq`.
- Theorem 4.4 (`\label{subset}`, lines 471–483) →
  `Design.prod_succ_le_subDesignCount_of_mem_isHI`.
- Corollary 4.5 (`\label{xyz}`, lines 488–491) → `Design.coord_le_levelCount_sub_one_of_mem_isHI`.
- Theorem 4.6 (`\label{inc}`, lines 573–587) → `Design.inclusionThreshold`,
  `Design.mem_of_inclusionThreshold_le_of_isHIS`.
- Corollary 4.7 (`\label{cormain}`, lines 624–626) → `Design.inclusionThreshold_single_eq`,
  `Design.single_mem_of_pow_sub_one_add_one_le_of_isHIS`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_07062

namespace Design

variable {n r : ℕ} (D : Design n r)

/-! ### 1. Restricted design `𝒟_U` and Lemma 4.1 -/

/-- The set of distinct rows obtained by restricting `X_𝒟` to the columns in `U`. -/
noncomputable def subDesignRowSet (U : Finset (Fin r)) : Finset (U → ℝ) :=
  Finset.univ.image (fun i : Fin n ↦ fun j : U ↦ D.matrix i j.1)

theorem subDesignRowSet_def (U : Finset (Fin r)) :
    D.subDesignRowSet U = Finset.univ.image (fun i : Fin n ↦ fun j : U ↦ D.matrix i j.1) := rfl

/-- The number `n_U` of distinct points in `𝒟_U` (distinct rows of `X_{𝒟U}`). -/
noncomputable def subDesignCount (U : Finset (Fin r)) : ℕ :=
  (D.subDesignRowSet U).card

theorem subDesignCount_def (U : Finset (Fin r)) :
    D.subDesignCount U = (D.subDesignRowSet U).card := rfl

theorem subDesignCount_le (U : Finset (Fin r)) : D.subDesignCount U ≤ n := by
  rw [subDesignCount_def, subDesignRowSet]
  exact Finset.card_image_le.trans (by simp)

@[simp]
theorem subDesignCount_empty : D.subDesignCount ∅ = 1 := by
  have hn0 : 0 < n := Nat.zero_lt_of_lt D.one_lt_points
  rw [subDesignCount_def, subDesignRowSet]
  have heq : (Finset.univ.image (fun i : Fin n ↦ fun j : (∅ : Finset (Fin r)) ↦ D.matrix i j.1)) =
      {fun j : (∅ : Finset (Fin r)) ↦ False.elim (Finset.notMem_empty j.1 j.2)} := by
    ext f
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      ext j
      exact False.elim (Finset.notMem_empty j.1 j.2)
    · rintro rfl
      refine ⟨⟨0, hn0⟩, ?_⟩
      ext j
      exact False.elim (Finset.notMem_empty j.1 j.2)
  rw [heq, Finset.card_singleton]

@[simp]
theorem subDesignCount_singleton (j : Fin r) : D.subDesignCount {j} = D.levelCount j := by
  rw [subDesignCount_def, subDesignRowSet, levelCount_def, levelSet_def]
  refine Finset.card_bij (fun f _ ↦ f ⟨j, Finset.mem_singleton_self j⟩) ?_ ?_ ?_
  · intro f hf
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hf
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  · intro f₁ _ f₂ _ heq
    ext ⟨k, hk⟩
    rw [Finset.mem_singleton] at hk
    subst hk
    exact heq
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨fun k : ({j} : Finset (Fin r)) ↦ D.matrix i k.1,
      Finset.mem_image_of_mem _ (Finset.mem_univ i), rfl⟩

/-- The reduced `n_U × |U|` design `𝒟_U` obtained by projecting `𝒟` onto a nonempty subset `U` of
indeterminates and deduplicating rows. -/
noncomputable def restrict (U : Finset (Fin r)) (hU : U.Nonempty) :
    Design (D.subDesignCount U) U.card where
  matrix rowIdx colIdx :=
    ((D.subDesignRowSet U).equivFin.symm rowIdx).1 (U.equivFin.symm colIdx)
  distinct_points r₁ r₂ h := by
    apply (D.subDesignRowSet U).equivFin.symm.injective
    apply Subtype.ext
    ext j
    have h' := congrFun h (U.equivFin j)
    simpa using h'
  one_lt_points := by
    obtain ⟨j₀, hj₀⟩ := hU
    have h1 : 1 < (D.levelSet j₀).card := D.one_lt_levels j₀
    rw [Finset.one_lt_card] at h1
    obtain ⟨v₁, hv₁, v₂, hv₂, hvne⟩ := h1
    obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hv₁
    obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp hv₂
    rw [subDesignCount_def, Finset.one_lt_card]
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ i₁),
      _, Finset.mem_image_of_mem _ (Finset.mem_univ i₂), ?_⟩
    intro heq
    exact hvne (congrFun heq ⟨j₀, hj₀⟩)
  one_lt_levels colIdx := by
    let j : U := U.equivFin.symm colIdx
    have himg : (Finset.univ.image fun rowIdx : Fin (D.subDesignCount U) ↦
        ((D.subDesignRowSet U).equivFin.symm rowIdx).1 j) = D.levelSet j.1 := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, levelSet_def]
      constructor
      · rintro ⟨rowIdx, rfl⟩
        have hmem := ((D.subDesignRowSet U).equivFin.symm rowIdx).2
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
        exact ⟨i, congrFun hi j⟩
      · rintro ⟨i, rfl⟩
        let f : D.subDesignRowSet U :=
          ⟨fun k : U ↦ D.matrix i k.1, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
        refine ⟨(D.subDesignRowSet U).equivFin f, ?_⟩
        simp [f]
    rw [himg]
    exact D.one_lt_levels j.1

/-- Zero-extension of a monomial in `Fin U.card →₀ ℕ` to `Fin r →₀ ℕ` supported on `U`. -/
private noncomputable def liftMonomial (U : Finset (Fin r)) (β : Fin U.card →₀ ℕ) :
    Fin r →₀ ℕ :=
  β.mapDomain (fun k : Fin U.card ↦ (U.equivFin.symm k).1)

private lemma liftMonomial_apply_symm (U : Finset (Fin r)) (β : Fin U.card →₀ ℕ)
    (k : Fin U.card) :
    liftMonomial U β (U.equivFin.symm k).1 = β k := by
  have hinj : Function.Injective (fun a : Fin U.card ↦ (U.equivFin.symm a).1) :=
    fun _ _ h ↦ U.equivFin.symm.injective (Subtype.ext h)
  rw [liftMonomial, Finsupp.mapDomain_apply _ β ((U.equivFin.symm k).1)]
  rw [Finsupp.sum_eq_single k]
  · simp
  · intro a _ hak
    exact Finsupp.single_eq_of_ne (hinj.ne hak.symm)
  · intro _
    simp

private lemma liftMonomial_apply_of_notMem {U : Finset (Fin r)} (β : Fin U.card →₀ ℕ)
    {j : Fin r} (hj : j ∉ U) :
    liftMonomial U β j = 0 := by
  rw [liftMonomial, Finsupp.mapDomain_apply _ β j]
  exact Finset.sum_eq_zero fun a _ ↦
    Finsupp.single_eq_of_ne fun h ↦ hj (h ▸ (U.equivFin.symm a).2)

private lemma liftMonomial_injective (U : Finset (Fin r)) :
    Function.Injective (liftMonomial U) :=
  Finsupp.mapDomain_injective (fun _ _ h ↦ U.equivFin.symm.injective (Subtype.ext h))

private lemma liftMonomial_support_subset (U : Finset (Fin r)) (β : Fin U.card →₀ ℕ) :
    ((liftMonomial U β).support : Set (Fin r)) ⊆ U := by
  intro j hj
  rw [Finset.mem_coe, Finsupp.mem_support_iff] at hj
  by_contra hjU
  exact hj (liftMonomial_apply_of_notMem β hjU)

private lemma liftMonomial_le_iff (U : Finset (Fin r)) (β₁ β₂ : Fin U.card →₀ ℕ) :
    liftMonomial U β₁ ≤ liftMonomial U β₂ ↔ β₁ ≤ β₂ := by
  constructor
  · intro h k
    have hk := h (U.equivFin.symm k).1
    rwa [liftMonomial_apply_symm, liftMonomial_apply_symm] at hk
  · intro h j
    by_cases hj : j ∈ U
    · have hj_eq : j = (U.equivFin.symm (U.equivFin ⟨j, hj⟩)).1 := by simp
      rw [hj_eq, liftMonomial_apply_symm, liftMonomial_apply_symm]
      exact h (U.equivFin ⟨j, hj⟩)
    · rw [liftMonomial_apply_of_notMem β₁ hj, liftMonomial_apply_of_notMem β₂ hj]

private lemma liftMonomial_isHierarchical {U : Finset (Fin r)} {M_U : Finset (Fin U.card →₀ ℕ)}
    (hH : IsHierarchical M_U) : IsHierarchical (M_U.image (liftMonomial U)) := by
  intro α γ hα hγα
  obtain ⟨β, hβM, rfl⟩ := Finset.mem_image.mp hα
  have hγsupp : (γ.support : Set (Fin r)) ⊆ U := by
    intro j hj
    rw [Finset.mem_coe, Finsupp.mem_support_iff] at hj
    have hle := hγα j
    have hpos : 0 < liftMonomial U β j := Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero hj) hle
    exact liftMonomial_support_subset U β
      (Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr hpos.ne'))
  let δ : Fin U.card →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm fun k : Fin U.card ↦ γ (U.equivFin.symm k).1
  have hδ_eq : liftMonomial U δ = γ := by
    ext j
    by_cases hj : j ∈ U
    · have hj_eq : j = (U.equivFin.symm (U.equivFin ⟨j, hj⟩)).1 := by simp
      conv_lhs => rw [hj_eq, liftMonomial_apply_symm]
      simp [δ]
    · rw [liftMonomial_apply_of_notMem δ hj]
      symm
      by_contra hne
      exact hj (hγsupp (Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr hne)))
  rw [← hδ_eq] at hγα ⊢
  rw [liftMonomial_le_iff] at hγα
  exact Finset.mem_image_of_mem _ (hH hβM hγα)

private lemma prod_eq_prod_subtype {U : Finset (Fin r)} {α : Fin r →₀ ℕ}
    (hsupp : (α.support : Set (Fin r)) ⊆ U) (x : Fin r → ℝ) :
    ∏ j : Fin r, x j ^ α j = ∏ j : U, x j.1 ^ α j.1 := by
  have h1 : ∏ j ∈ U, x j ^ α j = ∏ j : Fin r, x j ^ α j := by
    refine Finset.prod_subset (Finset.subset_univ U) fun j _ hjU ↦ ?_
    have hj0 : α j = 0 := Finsupp.notMem_support_iff.mp fun hjs ↦ hjU (hsupp hjs)
    rw [hj0, pow_zero]
  rw [← h1]
  exact (Finset.prod_coe_sort U (fun j ↦ x j ^ α j)).symm

private lemma prod_eq_prod_finCard {U : Finset (Fin r)} {α : Fin r →₀ ℕ}
    (hsupp : (α.support : Set (Fin r)) ⊆ U) (x : Fin r → ℝ) :
    ∏ j : Fin r, x j ^ α j =
      ∏ k : Fin U.card, x (U.equivFin.symm k).1 ^ α (U.equivFin.symm k).1 := by
  rw [prod_eq_prod_subtype hsupp]
  exact (Equiv.prod_comp U.equivFin.symm (fun j : U ↦ x j.1 ^ α j.1)).symm

/-- **Lemma 4.1 (`\label{th:idsub}`, Part 1 — Existence)**: For any design `𝒟` and any subset
`U` of indeterminates, `𝒟` supports at least one `HI` model involving `n_U` monomials in
indeterminates in `U` only. -/
theorem exists_isHI_subDesign (U : Finset (Fin r)) :
    ∃ M : Finset (Fin r →₀ ℕ),
      D.IsHI M ∧ M.card = D.subDesignCount U ∧ ∀ α ∈ M, (α.support : Set (Fin r)) ⊆ U := by
  classical
  rcases U.eq_empty_or_nonempty with rfl | hU
  · refine ⟨{0}, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro α β hα hβα
      simp only [Finset.mem_singleton] at hα ⊢
      subst hα
      exact le_bot_iff.mp hβα
    · rw [isIdentifiable_iff_linearIndependent]
      have hn0 : 0 < n := Nat.zero_lt_of_lt D.one_lt_points
      rw [Fintype.linearIndependent_iff]
      intro g hg ⟨α, hα⟩
      simp only [Finset.mem_singleton] at hα
      subst hα
      have h0 := congrFun hg ⟨0, hn0⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Finset.univ_unique, Finset.sum_singleton] at h0
      have hdef : (default : ({0} : Finset (Fin r →₀ ℕ))) = ⟨0, hα⟩ := Subtype.ext rfl
      rw [hdef, monomialVec_zero, Pi.one_apply, mul_one] at h0
      exact h0
    · simp
    · intro α hα
      simp only [Finset.mem_singleton] at hα
      subst hα
      simp
  · let DU := D.restrict U hU
    obtain ⟨MU, hMU_hier, hMU_id, hMU_card⟩ := DU.exists_isHIS
    let M : Finset (Fin r →₀ ℕ) := MU.image (liftMonomial U)
    refine ⟨M, ⟨liftMonomial_isHierarchical hMU_hier, ?_⟩, ?_, ?_⟩
    · rw [isIdentifiable_iff_linearIndependent] at hMU_id ⊢
      rw [Fintype.linearIndependent_iff] at hMU_id ⊢
      intro g hg ⟨α, hαM⟩
      obtain ⟨β, hβMU, rfl⟩ := Finset.mem_image.mp hαM
      let gU : MU → ℝ := fun b ↦ g ⟨liftMonomial U b.1, Finset.mem_image_of_mem _ b.2⟩
      have hgU : ∑ b : MU, gU b • DU.monomialVec b.1 = 0 := by
        ext rowIdx
        let rowElem := (D.subDesignRowSet U).equivFin.symm rowIdx
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp rowElem.2
        have hrow := congrFun hg i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hrow ⊢
        have hsum_eq : ∑ b : MU, gU b * DU.monomialVec b.1 rowIdx =
            ∑ a : M, g a * D.monomialVec a.1 i := by
          refine Finset.sum_bij (fun (b : MU) _ ↦
            (⟨liftMonomial U b.1, Finset.mem_image_of_mem _ b.2⟩ : M)) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro b₁ _ b₂ _ h
            exact Subtype.ext (liftMonomial_injective U (Subtype.mk.inj h))
          · intro ⟨a, ha⟩ _
            obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
            exact ⟨⟨b, hb⟩, Finset.mem_univ _, rfl⟩
          · intro b _
            congr 1
            rw [monomialVec_apply, monomialVec_apply,
              prod_eq_prod_finCard (liftMonomial_support_subset U b.1)]
            refine Finset.prod_congr rfl fun k _ ↦ ?_
            have hmat : DU.matrix rowIdx k = D.matrix i (U.equivFin.symm k).1 :=
              (congrFun hi (U.equivFin.symm k)).symm
            rw [hmat, liftMonomial_apply_symm]
        rw [hsum_eq]
        exact hrow
      exact hMU_id gU hgU ⟨β, hβMU⟩
    · rw [Finset.card_image_of_injective _ (liftMonomial_injective U), hMU_card]
    · intro α hα
      obtain ⟨β, _, rfl⟩ := Finset.mem_image.mp hα
      exact liftMonomial_support_subset U β

/-- **Lemma 4.1 (`\label{th:idsub}`, Part 2 — Upper bound)**: `𝒟` supports no identifiable
(and hence no `HI`) model involving more than `n_U` monomials in indeterminates in `U` only. -/
theorem card_le_subDesignCount_of_isIdentifiable {U : Finset (Fin r)}
    {M : Finset (Fin r →₀ ℕ)} (hM : D.IsIdentifiable M)
    (hsupp : ∀ α ∈ M, (α.support : Set (Fin r)) ⊆ U) :
    M.card ≤ D.subDesignCount U := by
  rw [isIdentifiable_iff_linearIndependent] at hM
  let liftVec : (D.subDesignRowSet U → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun f i ↦
        f ⟨fun j : U ↦ D.matrix i j.1, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let vU : M → (D.subDesignRowSet U → ℝ) :=
    fun α p ↦ ∏ j : U, p.1 j ^ α.1 j.1
  have hcomp : (fun α : M ↦ D.monomialVec α.1) = liftVec ∘ vU := by
    ext α i
    simp only [Function.comp_apply, liftVec, LinearMap.coe_mk, AddHom.coe_mk, vU, monomialVec_apply]
    exact prod_eq_prod_subtype (hsupp α.1 α.2) (D.matrix i)
  have hvU_li : LinearIndependent ℝ vU :=
    LinearIndependent.of_comp liftVec (hcomp ▸ hM)
  have hcard := hvU_li.fintype_card_le_finrank
  simpa [subDesignCount_def] using hcard

/-! ### 2. Single-indeterminate models and full-rank subsets (Corollaries 4.2 and 4.3) -/

/-- The single-indeterminate monomial set `{1, x_j, ..., x_j^{n_j - 1}}`. -/
noncomputable def singleIndeterminateModel (j : Fin r) : Finset (Fin r →₀ ℕ) :=
  (Finset.range (D.levelCount j)).image (fun k ↦ Finsupp.single j k)

@[simp]
theorem card_singleIndeterminateModel (j : Fin r) :
    (D.singleIndeterminateModel j).card = D.levelCount j := by
  rw [singleIndeterminateModel, Finset.card_image_of_injective _ (Finsupp.single_injective j),
    Finset.card_range]

/-- Any `HI` model of size `n_j` supported on `{j}` equals `{1, x_j, ..., x_j^{n_j - 1}}`. -/
theorem eq_singleIndeterminateModel_of_isHI {j : Fin r} {M : Finset (Fin r →₀ ℕ)}
    (hM : D.IsHI M) (hcard : M.card = D.levelCount j)
    (hsupp : ∀ α ∈ M, (α.support : Set (Fin r)) ⊆ ({j} : Finset (Fin r))) :
    M = D.singleIndeterminateModel j := by
  suffices hsub : M ⊆ D.singleIndeterminateModel j from
    Finset.eq_of_subset_of_card_le hsub (by simp [hcard])
  intro α hα
  have hα_eq : α = Finsupp.single j (α j) := by
    ext i
    rw [Finsupp.single_apply]
    split_ifs with hji
    · subst hji; rfl
    · by_contra hne
      have hi : i ∈ (α.support : Set (Fin r)) := Finsupp.mem_support_iff.mpr hne
      have hij : i ∈ ({j} : Finset (Fin r)) := hsupp α hα hi
      exact hji (Finset.mem_singleton.mp hij).symm
  have hlt : α j < D.levelCount j := by
    by_contra hge
    push Not at hge
    have hconst : constituents α ⊆ M := constituents_subset_of_isHierarchical hM.1 hα
    have hle := Finset.card_le_card hconst
    rw [card_constituents, hcard] at hle
    have hprod_ge : α j + 1 ≤ ∏ i : Fin r, (α i + 1) := by
      calc
        α j + 1 = ∏ i ∈ ({j} : Finset (Fin r)), (α i + 1) := by simp
        _ ≤ ∏ i : Fin r, (α i + 1) :=
          Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ _) fun _ _ _ ↦ by omega
    omega
  rw [hα_eq, singleIndeterminateModel]
  exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hlt)

/-- **Corollary 4.2**: For any indeterminate `x_j`, design `𝒟` supports the
`HI` model with monomial set `{1, x_j, ..., x_j^{n_j - 1}}`. -/
theorem isHI_singleIndeterminate (j : Fin r) :
    D.IsHI (D.singleIndeterminateModel j) := by
  obtain ⟨M, hM, hcard, hsupp⟩ := D.exists_isHI_subDesign {j}
  rw [subDesignCount_singleton] at hcard
  rwa [← D.eq_singleIndeterminateModel_of_isHI hM hcard hsupp]

/-- **Corollary 4.3**: If there exists a proper subset of indeterminates `U`
with `n_U = n`, then `𝒟` supports a `HIS` model involving monomials with indeterminates only from
`U`. -/
theorem exists_isHIS_of_subDesignCount_eq {U : Finset (Fin r)} (_hU : U ⊂ Finset.univ)
    (hcard : D.subDesignCount U = n) :
    ∃ M : Finset (Fin r →₀ ℕ), D.IsHIS M ∧ ∀ α ∈ M, (α.support : Set (Fin r)) ⊆ U := by
  obtain ⟨M, hHI, hMcard, hsupp⟩ := D.exists_isHI_subDesign U
  exact ⟨M, ⟨hHI.1, hHI.2, hMcard.trans hcard⟩, hsupp⟩

/-! ### 3. Subset product and degree necessary conditions (Theorem 4.4 and Corollary 4.5) -/

/-- **Theorem 4.4**: A necessary condition for the monomial
`α = (α_1, ..., α_r)` to be included in a `HI` model is `∏_{i ∈ U} (α_i + 1) ≤ n_U` for every
subset of indeterminates `U`. -/
theorem prod_succ_le_subDesignCount_of_mem_isHI {M : Finset (Fin r →₀ ℕ)} (hM : D.IsHI M)
    {α : Fin r →₀ ℕ} (hα : α ∈ M) (U : Finset (Fin r)) :
    ∏ i ∈ U, (α i + 1) ≤ D.subDesignCount U := by
  let β : Fin r →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i : Fin r ↦ if i ∈ U then α i else 0
  have hβα : β ≤ α := by
    intro i
    simp only [β, Finsupp.equivFunOnFinite_symm_apply_apply]
    split_ifs <;> omega
  have hβM : β ∈ M := hM.1 hα hβα
  have hsub : constituents β ⊆ M := constituents_subset_of_isHierarchical hM.1 hβM
  have hid : D.IsIdentifiable (constituents β) := D.isIdentifiable_subset hsub hM.2
  have hsupp : ∀ γ ∈ constituents β, (γ.support : Set (Fin r)) ⊆ U := by
    intro γ hγ i hi
    rw [Finset.mem_coe, Finsupp.mem_support_iff] at hi
    rw [mem_constituents_iff] at hγ
    have hle := hγ i
    by_contra hiU
    rw [Finset.mem_coe] at hiU
    simp only [β, Finsupp.equivFunOnFinite_symm_apply_apply, hiU, ↓reduceIte] at hle
    omega
  have hle := D.card_le_subDesignCount_of_isIdentifiable hid hsupp
  have hcard : (constituents β).card = ∏ i ∈ U, (α i + 1) := by
    rw [card_constituents]
    have hprod := Finset.prod_subset (Finset.subset_univ U)
      (f := fun i : Fin r ↦ β i + 1) fun i _ hiU ↦ by
        simp [β, hiU]
    rw [← hprod]
    refine Finset.prod_congr rfl fun i hiU ↦ ?_
    simp [β, hiU]
  rwa [hcard] at hle

/-- **Corollary 4.5**: A necessary condition for the monomial
`α = (α_1, ..., α_r)` to be included in a `HI` model is `α_j ≤ n_j - 1` for `j = 1, ..., r`. -/
theorem coord_le_levelCount_sub_one_of_mem_isHI {M : Finset (Fin r →₀ ℕ)} (hM : D.IsHI M)
    {α : Fin r →₀ ℕ} (hα : α ∈ M) (j : Fin r) :
    α j ≤ D.levelCount j - 1 := by
  have h := D.prod_succ_le_subDesignCount_of_mem_isHI hM hα {j}
  simp only [Finset.prod_singleton, subDesignCount_singleton] at h
  omega

theorem coord_lt_levelCount_of_mem_isHI {M : Finset (Fin r →₀ ℕ)} (hM : D.IsHI M)
    {α : Fin r →₀ ℕ} (hα : α ∈ M) (j : Fin r) :
    α j < D.levelCount j := by
  have h1 := D.one_lt_levelCount j
  have h2 := D.coord_le_levelCount_sub_one_of_mem_isHI hM hα j
  omega

/-! ### 4. Sufficient inclusion threshold `G(α)` (Theorem 4.6 and Corollary 4.7) -/

/-- The inclusion threshold `G(α) = ∏_{i=1}^r n_i - ∏_{i=1}^r (n_i - α_i) + 1` from
equation `\eqref{Geq}`. -/
noncomputable def inclusionThreshold (α : Fin r →₀ ℕ) : ℕ :=
  (∏ j : Fin r, D.levelCount j) - (∏ j : Fin r, (D.levelCount j - α j)) + 1

theorem inclusionThreshold_def (α : Fin r →₀ ℕ) :
    D.inclusionThreshold α =
      (∏ j : Fin r, D.levelCount j) - (∏ j : Fin r, (D.levelCount j - α j)) + 1 := rfl

/-- **Theorem 4.6**: A sufficient condition for the monomial
`α = (α_1, ..., α_r)` with `α_i < n_i` for `i = 1, ..., r` to be included in every leaf of the
statistical fan of `𝒟` is `n ≥ G(α)`. -/
theorem mem_of_inclusionThreshold_le_of_isHIS {α : Fin r →₀ ℕ}
    (hα : ∀ j : Fin r, α j < D.levelCount j) (hG : D.inclusionThreshold α ≤ n)
    {M : Finset (Fin r →₀ ℕ)} (hM : D.IsHIS M) :
    α ∈ M := by
  let maxMon : Fin r →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j : Fin r ↦ D.levelCount j - 1
  let B : Finset (Fin r →₀ ℕ) := constituents maxMon
  let V : Finset (Fin r →₀ ℕ) := B.filter (fun β ↦ α ≤ β)
  have hM_sub : M ⊆ B := by
    intro β hβ
    rw [mem_constituents_iff]
    intro j
    have hlt := D.coord_lt_levelCount_of_mem_isHI hM.isHI hβ j
    simp only [maxMon, Finsupp.equivFunOnFinite_symm_apply_apply]
    omega
  have hB_card : B.card = ∏ j : Fin r, D.levelCount j := by
    rw [card_constituents]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have h1 := D.one_lt_levelCount j
    simp only [maxMon, Finsupp.equivFunOnFinite_symm_apply_apply]
    omega
  have hV_eq : V = (constituents (maxMon - α)).image (fun δ ↦ α + δ) := by
    ext β
    simp only [V, B, Finset.mem_filter, mem_constituents_iff, Finset.mem_image]
    constructor
    · rintro ⟨hβB, hαβ⟩
      refine ⟨β - α, ?_, add_tsub_cancel_of_le hαβ⟩
      intro j
      have h1 := hβB j
      simp only [Finsupp.coe_tsub, Pi.sub_apply]
      omega
    · rintro ⟨δ, hδ, rfl⟩
      refine ⟨?_, le_self_add⟩
      intro j
      have h1 := hδ j
      have hαj : α j < D.levelCount j := hα j
      have hmax : maxMon j = D.levelCount j - 1 :=
        Finsupp.equivFunOnFinite_symm_apply_apply _ j
      rw [Finsupp.tsub_apply, hmax] at h1
      rw [Finsupp.add_apply, hmax]
      omega
  have hV_card : V.card = ∏ j : Fin r, (D.levelCount j - α j) := by
    rw [hV_eq, Finset.card_image_of_injective _ (add_right_injective α), card_constituents]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hαj : α j < D.levelCount j := hα j
    have h1 : 1 < D.levelCount j := D.one_lt_levelCount j
    have hmax : maxMon j = D.levelCount j - 1 :=
      Finsupp.equivFunOnFinite_symm_apply_apply _ j
    rw [Finsupp.tsub_apply, hmax]
    omega
  have hunion : M ∪ V ⊆ B := Finset.union_subset hM_sub (Finset.filter_subset _ _)
  have hcard_union := Finset.card_le_card hunion
  have hpie := Finset.card_union_add_card_inter M V
  rw [hM.2.2, hV_card] at hpie
  rw [hB_card] at hcard_union
  rw [inclusionThreshold_def] at hG
  have hinter_pos : 0 < (M ∩ V).card := by omega
  obtain ⟨β, hβ⟩ := Finset.card_pos.mp hinter_pos
  rw [Finset.mem_inter] at hβ
  have hαβ : α ≤ β := (Finset.mem_filter.mp hβ.2).2
  exact hM.1 hβ.1 hαβ

/-- **Corollary 4.7 (`\label{cormain}`, formula)**: For a design with `r` indeterminates each
having `n_j = m`, for any monomial `x_i` of total degree one, `G(x_i) = m^{r-1} + 1`. -/
theorem inclusionThreshold_single_eq {m : ℕ} (hm : ∀ j : Fin r, D.levelCount j = m)
    (i : Fin r) :
    D.inclusionThreshold (Finsupp.single i 1) = m ^ (r - 1) + 1 := by
  have hr : 0 < r := D.pos_vars
  have hm_gt1 : 1 < m := hm i ▸ D.one_lt_levelCount i
  rw [inclusionThreshold_def]
  have hprod1 : (∏ j : Fin r, D.levelCount j) = m ^ r := by
    simp [hm]
  have hprod2 : (∏ j : Fin r, (D.levelCount j - Finsupp.single i 1 j)) = (m - 1) * m ^ (r - 1) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hi : D.levelCount i - Finsupp.single i 1 i = m - 1 := by simp [hm i]
    have herase : (∏ j ∈ Finset.univ.erase i, (D.levelCount j - Finsupp.single i 1 j)) =
        m ^ (r - 1) := by
      have heq : ∀ j ∈ Finset.univ.erase i, D.levelCount j - Finsupp.single i 1 j = m := by
        intro j hj
        have hji : j ≠ i := Finset.ne_of_mem_erase hj
        simp [hm j, hji]
      rw [Finset.prod_congr rfl heq, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    rw [hi, herase]
  rw [hprod1, hprod2]
  have hpow : m ^ r = m * m ^ (r - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hr, pow_succ']
  have hmul : m * m ^ (r - 1) = (m - 1) * m ^ (r - 1) + m ^ (r - 1) := by
    calc
      m * m ^ (r - 1) = (m - 1 + 1) * m ^ (r - 1) := by rw [Nat.sub_add_cancel (by omega)]
      _ = (m - 1) * m ^ (r - 1) + m ^ (r - 1) := by ring
  omega

/-- **Corollary 4.7 (`\label{cormain}`, inclusion)**: If all `r` indeterminates have `m` levels
and `n ≥ m^{r-1} + 1`, then every degree-one monomial `x_i` belongs to every `HIS` model. -/
theorem single_mem_of_pow_sub_one_add_one_le_of_isHIS {m : ℕ}
    (hm : ∀ j : Fin r, D.levelCount j = m) (hn : m ^ (r - 1) + 1 ≤ n)
    (i : Fin r) {M : Finset (Fin r →₀ ℕ)} (hM : D.IsHIS M) :
    Finsupp.single i 1 ∈ M := by
  have hm_gt1 : 1 < m := hm i ▸ D.one_lt_levelCount i
  refine D.mem_of_inclusionThreshold_le_of_isHIS ?_ ?_ hM
  · intro j
    by_cases hji : j = i
    · subst hji; simp [hm j]; omega
    · simp [hm j, hji]; omega
  · rwa [D.inclusionThreshold_single_eq hm i]

end Design

end Papers.arxiv_2409_07062
