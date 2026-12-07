module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kaan Buyukkalayci, Kyle Pak, Merve Karakas, Xinlin Li, and Christina Fragouli,
"Top-P Sensor Selection for Target Localization", arXiv:2604.07020 (v2),
https://arxiv.org/abs/2604.07020. Original paper copyright (c) 2026 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Top-K / Bottom-K Sensor Selection and Distinct-Distance Grid (`arXiv:2604.07020`, Section II)

Formalizes the finite-set selection operators (`\mathrm{BottomM}`, `\mathrm{TopK}`),
the true `p`-closest sensor set `K(h)`, the top-`p` normalized measurement decision rule
`\widehat{K}`, and the no-tie distance assumption from Section II (`\section{Setup and Notation}`)
of Kaan Buyukkalayci, Kyle Pak, Merve Karakas, Xinlin Li, and Christina Fragouli,
*Top-P Sensor Selection for Target Localization* (`arXiv:2604.07020v2`).

## Main declarations

* `Papers.«arxiv-2604.07020».bottomKBy`, `Papers.«arxiv-2604.07020».topKBy`: deterministic
  `k`-selection operators on arbitrary `Finset`s via `Finset.equivFin` and `Tuple.sort`, with
  optimality, subset-monotonicity in `k`, characterization, and monotone-transformation invariance.
* `Papers.«arxiv-2604.07020».closestSensors`, `Papers.«arxiv-2604.07020».topMeasuredSensors`:
  the `p` closest sensor nodes to a spatial location `h` and the `p` sensors with largest normalized
  measurements `z`.
* `Papers.«arxiv-2604.07020».DistinctSensorDistances`: standing assumption that no two sensors
  share the same Euclidean distance to any grid hypothesis `h ∈ H`, together with a concrete
  non-degenerate witness `Papers.«arxiv-2604.07020».exists_distinctSensorDistances`.

## Source correspondence

* Section II (`\section{Setup and Notation}`): `closestSensors`, `DistinctSensorDistances`.
* Section III.B (`\label{thm:top-p-error}`): `topMeasuredSensors`,
  `topMeasuredSensors_eq_iff_of_injective`, `topMeasuredSensors_eq_iff_sup'_lt_inf'`.
* Section IV.A (`\label{subsec:km-alg}`): `bottomKBy`, `topKBy`.

-/

public section

namespace Papers.arxiv_2604_07020

/-! ### Top-k and Bottom-k Selection on Finsets -/

section TopBottomK

/-- Selects `min k S.card` elements of `S` minimizing `cost`, breaking ties via `S.equivFin` and
`Tuple.sort`. -/
noncomputable def bottomKBy {α : Type*} (S : Finset α) (cost : α → ℝ) (k : ℕ) : Finset α :=
  let e := S.equivFin
  let σ := Tuple.sort (fun i : Fin S.card => cost (e.symm i).1)
  Finset.univ.map
    ⟨fun j : Fin (min k S.card) => (e.symm (σ (Fin.castLE (Nat.min_le_right k S.card) j))).1,
      Subtype.coe_injective.comp
        (e.symm.injective.comp (σ.injective.comp (Fin.castLE_injective _)))⟩

/-- Definitional equation for `bottomKBy`. -/
theorem bottomKBy_def {α : Type*} (S : Finset α) (cost : α → ℝ) (k : ℕ) :
    bottomKBy S cost k =
      let e := S.equivFin
      let σ := Tuple.sort (fun i : Fin S.card => cost (e.symm i).1)
      Finset.univ.map
        ⟨fun j : Fin (min k S.card) =>
          (e.symm (σ (Fin.castLE (Nat.min_le_right k S.card) j))).1,
          Subtype.coe_injective.comp
            (e.symm.injective.comp (σ.injective.comp (Fin.castLE_injective _)))⟩ := by
  rfl

@[simp]
theorem bottomKBy_subset {α : Type*} (S : Finset α) (cost : α → ℝ) (k : ℕ) :
    bottomKBy S cost k ⊆ S := by
  intro x hx
  rw [bottomKBy_def] at hx
  rcases Finset.mem_map.mp hx with ⟨j, _, rfl⟩
  exact (S.equivFin.symm _).2

@[simp]
theorem card_bottomKBy {α : Type*} (S : Finset α) (cost : α → ℝ) (k : ℕ) :
    (bottomKBy S cost k).card = min k S.card := by
  rw [bottomKBy_def, Finset.card_map, Finset.card_fin]

@[simp]
theorem bottomKBy_zero {α : Type*} (S : Finset α) (cost : α → ℝ) :
    bottomKBy S cost 0 = ∅ := by
  rw [← Finset.card_eq_zero, card_bottomKBy, Nat.zero_min]

/-- Increasing `k` yields a monotone family of selected subsets `bottomKBy S cost k`. -/
theorem bottomKBy_subset_of_le {α : Type*} (S : Finset α) (cost : α → ℝ) {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) : bottomKBy S cost k₁ ⊆ bottomKBy S cost k₂ := by
  intro x hx
  rw [bottomKBy_def] at hx ⊢
  rcases Finset.mem_map.mp hx with ⟨j, _, rfl⟩
  have hj : (j : ℕ) < min k₂ S.card := by
    have hlt := j.isLt
    omega
  refine Finset.mem_map.mpr ⟨⟨j.1, hj⟩, Finset.mem_univ _, ?_⟩
  rfl

/-- When `S.card ≤ k`, `bottomKBy S cost k` returns all of `S`. -/
theorem bottomKBy_eq_self_of_le {α : Type*} (S : Finset α) (cost : α → ℝ) {k : ℕ}
    (hk : S.card ≤ k) : bottomKBy S cost k = S :=
  Finset.eq_of_subset_of_card_le (bottomKBy_subset S cost k)
    (by rw [card_bottomKBy, min_eq_right hk])

/-- Every element selected by `bottomKBy S cost k` has `cost` at most that of any unselected
element of `S`. -/
theorem bottomKBy_le {α : Type*} {S : Finset α} {cost : α → ℝ} {k : ℕ}
    {x y : α} (hx : x ∈ bottomKBy S cost k) (hy : y ∈ S) (hyK : y ∉ bottomKBy S cost k) :
    cost x ≤ cost y := by
  rw [bottomKBy_def] at hx hyK
  rcases Finset.mem_map.mp hx with ⟨jx, _, rfl⟩
  set e := S.equivFin
  set f : Fin S.card → ℝ := fun i => cost (e.symm i).1
  set σ := Tuple.sort f
  let iy : Fin S.card := σ.symm (e ⟨y, hy⟩)
  have hiy_val : (e.symm (σ iy)).1 = y := by simp [iy]
  have hle : (jx : ℕ) ≤ (iy : ℕ) := by
    by_contra! hlt
    have hiy_lt : (iy : ℕ) < min k S.card := lt_trans hlt jx.isLt
    let jy : Fin (min k S.card) := ⟨iy, hiy_lt⟩
    have hjy_eq : Fin.castLE (Nat.min_le_right k S.card) jy = iy := rfl
    apply hyK
    refine Finset.mem_map.mpr ⟨jy, Finset.mem_univ jy, ?_⟩
    simpa [hjy_eq] using hiy_val
  have hmono := Tuple.monotone_sort f (show Fin.castLE (Nat.min_le_right k S.card) jx ≤ iy from hle)
  simpa [f, σ, hiy_val] using hmono

/-- When `cost` is injective on `S`, every element selected by `bottomKBy S cost k` has strictly
smaller `cost` than any unselected element of `S`. -/
theorem bottomKBy_lt_of_injOn {α : Type*} {S : Finset α} {cost : α → ℝ} {k : ℕ}
    (h_inj : Set.InjOn cost S) {x y : α} (hx : x ∈ bottomKBy S cost k)
    (hy : y ∈ S) (hyK : y ∉ bottomKBy S cost k) :
    cost x < cost y := by
  refine lt_of_le_of_ne (bottomKBy_le hx hy hyK) ?_
  intro heq
  exact hyK (h_inj (bottomKBy_subset S cost k hx) hy heq ▸ hx)

/-- Characterization of `bottomKBy S cost k` when `cost` is injective on `S`. -/
theorem eq_bottomKBy_iff {α : Type*} (S : Finset α) (cost : α → ℝ) (k : ℕ)
    (h_inj : Set.InjOn cost S) (K : Finset α) :
    K = bottomKBy S cost k ↔
      K ⊆ S ∧ K.card = min k S.card ∧ ∀ x ∈ K, ∀ y ∈ S, y ∉ K → cost x < cost y := by
  constructor
  · rintro rfl
    exact ⟨bottomKBy_subset S cost k, card_bottomKBy S cost k,
      fun x hx y hy hyK => bottomKBy_lt_of_injOn h_inj hx hy hyK⟩
  · rintro ⟨hKS, hcard, hlt⟩
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_)
      (by rw [card_bottomKBy, hcard])
    by_contra hxB
    have hnot : ¬ (bottomKBy S cost k ⊆ K) := fun hsub =>
      hxB (Finset.eq_of_subset_of_card_le hsub (by rw [card_bottomKBy, hcard]) ▸ hx)
    rcases Finset.not_subset.mp hnot with ⟨y, hyB, hyK⟩
    exact absurd (hlt x hx y (bottomKBy_subset S cost k hyB) hyK)
      (not_lt_of_ge (bottomKBy_le hyB (hKS hx) hxB))

private lemma sum_inter_add_sum_sdiff_eq {α : Type*} [DecidableEq α]
    (B K : Finset α) (cost : α → ℝ) :
    (∑ x ∈ B ∩ K, cost x) + ∑ x ∈ B \ K, cost x = ∑ x ∈ B, cost x :=
  Finset.sum_inter_add_sum_sdiff B K cost

private lemma card_sdiff_eq_of_card_eq {α : Type*} [DecidableEq α]
    {B K : Finset α} (hcard : B.card = K.card) :
    (B \ K).card = (K \ B).card := by
  have h1 := Finset.card_sdiff_add_card_inter B K
  have h2 := Finset.card_sdiff_add_card_inter K B
  rw [Finset.inter_comm K B] at h2
  omega

/-- `bottomKBy S cost k` achieves the minimum sum of `cost` among all subsets of `S` of
cardinality `min k S.card`. -/
theorem sum_bottomKBy_le {α : Type*} {S K : Finset α} (cost : α → ℝ) {k : ℕ}
    (hKS : K ⊆ S) (hcard : K.card = min k S.card) :
    ∑ x ∈ bottomKBy S cost k, cost x ≤ ∑ x ∈ K, cost x := by
  classical
  set B := bottomKBy S cost k
  have hcard_eq : B.card = K.card := (card_bottomKBy S cost k).trans hcard.symm
  have hsdiff_card : (B \ K).card = (K \ B).card := card_sdiff_eq_of_card_eq hcard_eq
  rw [← sum_inter_add_sum_sdiff_eq B K cost, ← sum_inter_add_sum_sdiff_eq K B cost,
    Finset.inter_comm K B]
  refine add_le_add_right ?_ _
  by_cases hne : (B \ K).Nonempty
  · have hne' : (K \ B).Nonempty :=
      Finset.card_pos.mp (hsdiff_card ▸ Finset.card_pos.mpr hne)
    obtain ⟨x₀, hx₀, hx₀max⟩ := (B \ K).exists_max_image cost hne
    obtain ⟨y₀, hy₀, hy₀min⟩ := (K \ B).exists_min_image cost hne'
    have hxy : cost x₀ ≤ cost y₀ :=
      bottomKBy_le (Finset.mem_sdiff.mp hx₀).1 (hKS (Finset.mem_sdiff.mp hy₀).1)
        (Finset.mem_sdiff.mp hy₀).2
    calc
      ∑ x ∈ B \ K, cost x ≤ (B \ K).card • cost x₀ := Finset.sum_le_card_nsmul _ _ _ hx₀max
      _ = (K \ B).card • cost x₀ := by rw [hsdiff_card]
      _ ≤ (K \ B).card • cost y₀ := nsmul_le_nsmul_right hxy _
      _ ≤ ∑ y ∈ K \ B, cost y := Finset.card_nsmul_le_sum _ _ _ hy₀min
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hne' : K \ B = ∅ := Finset.card_eq_zero.mp (hsdiff_card ▸ hne ▸ rfl)
    simp [hne, hne']

/-- When `cost` is injective on `S`, `bottomKBy S cost k` is the unique minimizer of
`∑ x ∈ K, cost x` among subsets `K ⊆ S` of cardinality `min k S.card`. -/
theorem sum_lt_of_ne_bottomKBy {α : Type*} {S K : Finset α} (cost : α → ℝ) {k : ℕ}
    (h_inj : Set.InjOn cost S) (hKS : K ⊆ S) (hcard : K.card = min k S.card)
    (hne : K ≠ bottomKBy S cost k) :
    ∑ x ∈ bottomKBy S cost k, cost x < ∑ x ∈ K, cost x := by
  classical
  set B := bottomKBy S cost k
  have hcard_eq : B.card = K.card := (card_bottomKBy S cost k).trans hcard.symm
  have hsdiff_card : (B \ K).card = (K \ B).card := card_sdiff_eq_of_card_eq hcard_eq
  have hne_sdiff : (B \ K).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
    exact hne (Finset.eq_of_subset_of_card_le hempty hcard_eq.symm.le).symm
  have hne_sdiff' : (K \ B).Nonempty :=
    Finset.card_pos.mp (hsdiff_card ▸ Finset.card_pos.mpr hne_sdiff)
  obtain ⟨x₀, hx₀, hx₀max⟩ := (B \ K).exists_max_image cost hne_sdiff
  obtain ⟨y₀, hy₀, hy₀min⟩ := (K \ B).exists_min_image cost hne_sdiff'
  have hxy : cost x₀ < cost y₀ :=
    bottomKBy_lt_of_injOn h_inj (Finset.mem_sdiff.mp hx₀).1
      (hKS (Finset.mem_sdiff.mp hy₀).1) (Finset.mem_sdiff.mp hy₀).2
  rw [← sum_inter_add_sum_sdiff_eq B K cost, ← sum_inter_add_sum_sdiff_eq K B cost,
    Finset.inter_comm K B]
  refine add_lt_add_right ?_ _
  calc
    ∑ x ∈ B \ K, cost x ≤ (B \ K).card • cost x₀ := Finset.sum_le_card_nsmul _ _ _ hx₀max
    _ = (K \ B).card • cost x₀ := by rw [hsdiff_card]
    _ < (K \ B).card • cost y₀ :=
      nsmul_lt_nsmul_right (Finset.card_pos.mpr hne_sdiff').ne' hxy
    _ ≤ ∑ y ∈ K \ B, cost y := Finset.card_nsmul_le_sum _ _ _ hy₀min

/-- Selects `min k S.card` elements of `S` maximizing `score`, breaking ties via `S.equivFin` and
`Tuple.sort`. -/
noncomputable def topKBy {α : Type*} (S : Finset α) (score : α → ℝ) (k : ℕ) : Finset α :=
  bottomKBy S (fun x => -score x) k

/-- Definitional equation for `topKBy`. -/
theorem topKBy_def {α : Type*} (S : Finset α) (score : α → ℝ) (k : ℕ) :
    topKBy S score k = bottomKBy S (fun x => -score x) k := by
  rfl

@[simp]
theorem topKBy_subset {α : Type*} (S : Finset α) (score : α → ℝ) (k : ℕ) :
    topKBy S score k ⊆ S := by
  rw [topKBy_def]
  exact bottomKBy_subset S _ k

@[simp]
theorem card_topKBy {α : Type*} (S : Finset α) (score : α → ℝ) (k : ℕ) :
    (topKBy S score k).card = min k S.card := by
  rw [topKBy_def, card_bottomKBy]

@[simp]
theorem topKBy_zero {α : Type*} (S : Finset α) (score : α → ℝ) :
    topKBy S score 0 = ∅ := by
  rw [topKBy_def, bottomKBy_zero]

/-- Increasing `k` yields a monotone family of selected subsets `topKBy S score k`. -/
theorem topKBy_subset_of_le {α : Type*} (S : Finset α) (score : α → ℝ) {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) : topKBy S score k₁ ⊆ topKBy S score k₂ := by
  rw [topKBy_def, topKBy_def]
  exact bottomKBy_subset_of_le S _ hk

/-- When `S.card ≤ k`, `topKBy S score k` returns all of `S`. -/
theorem topKBy_eq_self_of_le {α : Type*} (S : Finset α) (score : α → ℝ) {k : ℕ}
    (hk : S.card ≤ k) : topKBy S score k = S := by
  rw [topKBy_def]
  exact bottomKBy_eq_self_of_le S _ hk

/-- Every unselected element of `S` has `score` at most that of any element in
`topKBy S score k`. -/
theorem le_topKBy {α : Type*} {S : Finset α} {score : α → ℝ} {k : ℕ}
    {x y : α} (hx : x ∈ topKBy S score k) (hy : y ∈ S) (hyK : y ∉ topKBy S score k) :
    score y ≤ score x := by
  rw [topKBy_def] at hx hyK
  exact neg_le_neg_iff.mp (bottomKBy_le (S := S) (cost := fun z => -score z) hx hy hyK)

/-- When `score` is injective on `S`, every unselected element of `S` has strictly smaller `score`
than any element in `topKBy S score k`. -/
theorem lt_topKBy_of_injOn {α : Type*} {S : Finset α} {score : α → ℝ} {k : ℕ}
    (h_inj : Set.InjOn score S) {x y : α} (hx : x ∈ topKBy S score k)
    (hy : y ∈ S) (hyK : y ∉ topKBy S score k) :
    score y < score x := by
  rw [topKBy_def] at hx hyK
  have h_inj' : Set.InjOn (fun z => -score z) S := fun a ha b hb hab =>
    h_inj ha hb (neg_inj.mp hab)
  exact neg_lt_neg_iff.mp (bottomKBy_lt_of_injOn h_inj' hx hy hyK)

/-- Characterization of `topKBy S score k` when `score` is injective on `S`. -/
theorem eq_topKBy_iff {α : Type*} (S : Finset α) (score : α → ℝ) (k : ℕ)
    (h_inj : Set.InjOn score S) (K : Finset α) :
    K = topKBy S score k ↔
      K ⊆ S ∧ K.card = min k S.card ∧ ∀ x ∈ K, ∀ y ∈ S, y ∉ K → score y < score x := by
  have h_inj' : Set.InjOn (fun z => -score z) S := fun a ha b hb hab =>
    h_inj ha hb (neg_inj.mp hab)
  rw [topKBy_def, eq_bottomKBy_iff S (fun x => -score x) k h_inj' K]
  simp only [neg_lt_neg_iff]

/-- If `K ⊆ S` has size `min k S.card` and every element of `K` has strictly larger `score` than
every element of `S \ K`, then `topKBy S score k = K` (even when ties occur inside `K` or
`S \ K`). -/
theorem topKBy_eq_of_forall_lt {α : Type*} {S K : Finset α} {score : α → ℝ} {k : ℕ}
    (hKS : K ⊆ S) (hcard : K.card = min k S.card)
    (hlt : ∀ x ∈ K, ∀ y ∈ S, y ∉ K → score y < score x) :
    topKBy S score k = K := by
  classical
  refine Finset.eq_of_subset_of_card_le (fun z hz => ?_)
    (by rw [card_topKBy, hcard])
  by_contra hzK
  have hnot : ¬ (K ⊆ topKBy S score k) := fun hsub =>
    hzK (Finset.eq_of_subset_of_card_le hsub (by rw [card_topKBy, hcard]) ▸ hz)
  rcases Finset.not_subset.mp hnot with ⟨x, hxK, hxTop⟩
  have hle : score x ≤ score z := le_topKBy hz (hKS hxK) hxTop
  have hlt' : score z < score x := hlt x hxK z (topKBy_subset S score k hz) hzK
  exact absurd hlt' (not_lt_of_ge hle)

/-- `topKBy S score k` achieves the maximum sum of `score` among all subsets of `S` of
cardinality `min k S.card`. -/
theorem le_sum_topKBy {α : Type*} {S K : Finset α} (score : α → ℝ) {k : ℕ}
    (hKS : K ⊆ S) (hcard : K.card = min k S.card) :
    ∑ x ∈ K, score x ≤ ∑ x ∈ topKBy S score k, score x := by
  rw [topKBy_def]
  have h := sum_bottomKBy_le (fun x => -score x) hKS hcard
  simp only [Finset.sum_neg_distrib, neg_le_neg_iff] at h
  exact h

/-- When `score` is injective on `S`, `topKBy S score k` is the unique maximizer of
`∑ x ∈ K, score x` among subsets `K ⊆ S` of cardinality `min k S.card`. -/
theorem sum_lt_sum_topKBy_of_ne {α : Type*} {S K : Finset α} (score : α → ℝ) {k : ℕ}
    (h_inj : Set.InjOn score S) (hKS : K ⊆ S) (hcard : K.card = min k S.card)
    (hne : K ≠ topKBy S score k) :
    ∑ x ∈ K, score x < ∑ x ∈ topKBy S score k, score x := by
  rw [topKBy_def] at hne ⊢
  have h_inj' : Set.InjOn (fun z => -score z) S := fun a ha b hb hab =>
    h_inj ha hb (neg_inj.mp hab)
  have h := sum_lt_of_ne_bottomKBy (fun x => -score x) h_inj' hKS hcard hne
  simp only [Finset.sum_neg_distrib, neg_lt_neg_iff] at h
  exact h

/-- Composing `score` with a function strictly monotone on `score '' S` preserves `topKBy S`. -/
theorem topKBy_congr_strictMono {α : Type*} (S : Finset α) (score : α → ℝ) (f : ℝ → ℝ) (k : ℕ)
    (hf : StrictMonoOn f (score '' S)) :
    topKBy S (fun x => f (score x)) k = topKBy S score k := by
  rw [topKBy_def, topKBy_def, bottomKBy_def, bottomKBy_def]
  set e := S.equivFin
  set g₁ : Fin S.card → ℝ := fun i => -score (e.symm i).1
  set g₂ : Fin S.card → ℝ := fun i => -f (score (e.symm i).1)
  have hsort : Tuple.sort g₁ = Tuple.sort g₂ := by
    rw [Tuple.eq_sort_iff]
    refine ⟨fun i j hij => ?_, fun i j hij heq => ?_⟩
    · have hle : score (e.symm (Tuple.sort g₁ j)).1 ≤ score (e.symm (Tuple.sort g₁ i)).1 :=
        neg_le_neg_iff.mp (Tuple.monotone_sort g₁ hij)
      exact neg_le_neg_iff.mpr (hf.monotoneOn
        ⟨_, Finset.mem_coe.mpr (e.symm _).2, rfl⟩
        ⟨_, Finset.mem_coe.mpr (e.symm _).2, rfl⟩ hle)
    · have heq' : f (score (e.symm (Tuple.sort g₁ i)).1) =
          f (score (e.symm (Tuple.sort g₁ j)).1) := neg_inj.mp heq
      have hsc : score (e.symm (Tuple.sort g₁ i)).1 = score (e.symm (Tuple.sort g₁ j)).1 :=
        hf.injOn ⟨_, Finset.mem_coe.mpr (e.symm _).2, rfl⟩
          ⟨_, Finset.mem_coe.mpr (e.symm _).2, rfl⟩ heq'
      exact (Tuple.eq_sort_iff.mp rfl).2 hij (congrArg Neg.neg hsc)
  ext j
  simp [g₁, g₂, hsort]

end TopBottomK

/-! ### Closest Sensors, Top Measured Sensors, and No-Tie Hypothesis Grid -/

section SensorSelection

/-- The index set of the `p` closest sensors to location `h` in Euclidean distance. -/
noncomputable def closestSensors {d s : ℕ}
    (sensorPos : Fin s → EuclideanSpace ℝ (Fin d))
    (h : EuclideanSpace ℝ (Fin d)) (p : ℕ) : Finset (Fin s) :=
  bottomKBy Finset.univ (fun i => ‖h - sensorPos i‖) p

/-- Definitional equation for `closestSensors`. -/
theorem closestSensors_def {d s : ℕ}
    (sensorPos : Fin s → EuclideanSpace ℝ (Fin d))
    (h : EuclideanSpace ℝ (Fin d)) (p : ℕ) :
    closestSensors sensorPos h p = bottomKBy Finset.univ (fun i => ‖h - sensorPos i‖) p := by
  rfl

@[simp]
theorem card_closestSensors {d s : ℕ}
    (sensorPos : Fin s → EuclideanSpace ℝ (Fin d))
    (h : EuclideanSpace ℝ (Fin d)) (p : ℕ) :
    (closestSensors sensorPos h p).card = min p s := by
  rw [closestSensors_def, card_bottomKBy, Finset.card_fin]

/-- Increasing `p` increases `closestSensors sensorPos h p` by set inclusion. -/
theorem closestSensors_subset_of_le {d s : ℕ}
    (sensorPos : Fin s → EuclideanSpace ℝ (Fin d))
    (h : EuclideanSpace ℝ (Fin d)) {p₁ p₂ : ℕ} (hp : p₁ ≤ p₂) :
    closestSensors sensorPos h p₁ ⊆ closestSensors sensorPos h p₂ := by
  rw [closestSensors_def, closestSensors_def]
  exact bottomKBy_subset_of_le Finset.univ _ hp

/-- Every sensor in `closestSensors sensorPos h p` is at least as close to `h` as any sensor not
in `closestSensors sensorPos h p`. -/
theorem closestSensors_dist_le {d s : ℕ}
    (sensorPos : Fin s → EuclideanSpace ℝ (Fin d))
    (h : EuclideanSpace ℝ (Fin d)) (p : ℕ) {i j : Fin s}
    (hi : i ∈ closestSensors sensorPos h p) (hj : j ∉ closestSensors sensorPos h p) :
    ‖h - sensorPos i‖ ≤ ‖h - sensorPos j‖ := by
  rw [closestSensors_def] at hi hj
  exact bottomKBy_le (S := Finset.univ) (cost := fun k => ‖h - sensorPos k‖)
    hi (Finset.mem_univ j) hj

/-- When distances from `h` to sensors are pairwise distinct, every sensor in
`closestSensors sensorPos h p` is strictly closer to `h` than any sensor outside it. -/
theorem closestSensors_dist_lt {d s : ℕ}
    (sensorPos : Fin s → EuclideanSpace ℝ (Fin d))
    (h : EuclideanSpace ℝ (Fin d)) (p : ℕ)
    (h_inj : Function.Injective fun i => ‖h - sensorPos i‖) {i j : Fin s}
    (hi : i ∈ closestSensors sensorPos h p) (hj : j ∉ closestSensors sensorPos h p) :
    ‖h - sensorPos i‖ < ‖h - sensorPos j‖ := by
  rw [closestSensors_def] at hi hj
  exact bottomKBy_lt_of_injOn h_inj.injOn hi (Finset.mem_univ j) hj

/-- Characterization of `closestSensors sensorPos h p` when sensor distances from `h` are
injective. -/
theorem eq_closestSensors_iff {d s : ℕ}
    (sensorPos : Fin s → EuclideanSpace ℝ (Fin d))
    (h : EuclideanSpace ℝ (Fin d)) (p : ℕ)
    (h_inj : Function.Injective fun i => ‖h - sensorPos i‖) (K : Finset (Fin s)) :
    K = closestSensors sensorPos h p ↔
      K.card = min p s ∧ ∀ i ∈ K, ∀ j ∉ K, ‖h - sensorPos i‖ < ‖h - sensorPos j‖ := by
  rw [closestSensors_def, eq_bottomKBy_iff Finset.univ _ p h_inj.injOn K]
  simp

/-- The index set of the `p` sensors with the largest normalized measurements `z`. -/
noncomputable def topMeasuredSensors {s : ℕ} (z : Fin s → ℝ) (p : ℕ) : Finset (Fin s) :=
  topKBy Finset.univ z p

/-- Definitional equation for `topMeasuredSensors`. -/
theorem topMeasuredSensors_def {s : ℕ} (z : Fin s → ℝ) (p : ℕ) :
    topMeasuredSensors z p = topKBy Finset.univ z p := by
  rfl

@[simp]
theorem card_topMeasuredSensors {s : ℕ} (z : Fin s → ℝ) (p : ℕ) :
    (topMeasuredSensors z p).card = min p s := by
  rw [topMeasuredSensors_def, card_topKBy, Finset.card_fin]

/-- Increasing `p` increases `topMeasuredSensors z p` by set inclusion. -/
theorem topMeasuredSensors_subset_of_le {s : ℕ} (z : Fin s → ℝ) {p₁ p₂ : ℕ} (hp : p₁ ≤ p₂) :
    topMeasuredSensors z p₁ ⊆ topMeasuredSensors z p₂ := by
  rw [topMeasuredSensors_def, topMeasuredSensors_def]
  exact topKBy_subset_of_le Finset.univ z hp

/-- Every sensor not in `topMeasuredSensors z p` has measurement at most that of any sensor in
`topMeasuredSensors z p`. -/
theorem topMeasuredSensors_le {s : ℕ} (z : Fin s → ℝ) (p : ℕ) {i j : Fin s}
    (hi : i ∈ topMeasuredSensors z p) (hj : j ∉ topMeasuredSensors z p) :
    z j ≤ z i := by
  rw [topMeasuredSensors_def] at hi hj
  exact le_topKBy hi (Finset.mem_univ j) hj

/-- When `z` is injective, every sensor outside `topMeasuredSensors z p` has strictly smaller
measurement than any sensor in `topMeasuredSensors z p`. -/
theorem topMeasuredSensors_lt_of_injective {s : ℕ} {z : Fin s → ℝ}
    (hz : Function.Injective z) (p : ℕ) {i j : Fin s}
    (hi : i ∈ topMeasuredSensors z p) (hj : j ∉ topMeasuredSensors z p) :
    z j < z i := by
  rw [topMeasuredSensors_def] at hi hj
  exact lt_topKBy_of_injOn hz.injOn hi (Finset.mem_univ j) hj

/-- Characterization of `topMeasuredSensors z p` when `z` is injective. -/
theorem eq_topMeasuredSensors_iff {s : ℕ} {z : Fin s → ℝ}
    (hz : Function.Injective z) (p : ℕ) (K : Finset (Fin s)) :
    K = topMeasuredSensors z p ↔
      K.card = min p s ∧ ∀ i ∈ K, ∀ j ∉ K, z j < z i := by
  rw [topMeasuredSensors_def, eq_topKBy_iff Finset.univ z p hz.injOn K]
  simp

/-- `topMeasuredSensors z p` maximizes `∑ i ∈ K, z i` over all subsets `K` of size `min p s`. -/
theorem le_sum_topMeasuredSensors {s : ℕ} (z : Fin s → ℝ) {p : ℕ} {K : Finset (Fin s)}
    (hcard : K.card = min p s) :
    ∑ i ∈ K, z i ≤ ∑ i ∈ topMeasuredSensors z p, z i := by
  rw [topMeasuredSensors_def]
  exact le_sum_topKBy z (Finset.subset_univ K) (by simpa using hcard)

/-- When `z` is injective, `topMeasuredSensors z p` is the unique maximizer of `∑ i ∈ K, z i` over
subsets `K` of size `min p s`. -/
theorem sum_lt_sum_topMeasuredSensors_of_ne {s : ℕ} {z : Fin s → ℝ}
    (hz : Function.Injective z) {p : ℕ} {K : Finset (Fin s)}
    (hcard : K.card = min p s) (hne : K ≠ topMeasuredSensors z p) :
    ∑ i ∈ K, z i < ∑ i ∈ topMeasuredSensors z p, z i := by
  rw [topMeasuredSensors_def] at hne ⊢
  exact sum_lt_sum_topKBy_of_ne z hz.injOn (Finset.subset_univ K) (by simpa using hcard) hne

/-- For an injective measurement vector `z` and a set `K` of cardinality `min p s`,
`topMeasuredSensors z p = K` if and only if every sensor in `K` dominates every sensor outside
`K`. -/
theorem topMeasuredSensors_eq_iff_of_injective {s : ℕ} {z : Fin s → ℝ}
    (hz : Function.Injective z) {p : ℕ} {K : Finset (Fin s)}
    (hK : K.card = min p s) :
    topMeasuredSensors z p = K ↔ ∀ i ∈ K, ∀ j ∉ K, z j ≤ z i := by
  rw [eq_comm, eq_topMeasuredSensors_iff hz p K, and_iff_right hK]
  refine forall₂_congr fun i hi => forall₂_congr fun j hj => ?_
  have hneq : z j ≠ z i := fun heq => hj (hz heq.symm ▸ hi)
  exact ⟨le_of_lt, fun hle => lt_of_le_of_ne hle hneq⟩

/-- If `K` has cardinality `min p s` and `max_{j ∉ K} z j < min_{i ∈ K} z i`, then
`topMeasuredSensors z p = K`. -/
theorem topMeasuredSensors_eq_of_sup'_lt_inf' {s : ℕ} {z : Fin s → ℝ} {p : ℕ}
    {K : Finset (Fin s)} (hcard : K.card = min p s)
    (hK : K.Nonempty) (hKc : (Finset.univ \ K).Nonempty)
    (hlt : (Finset.univ \ K).sup' hKc z < K.inf' hK z) :
    topMeasuredSensors z p = K := by
  rw [topMeasuredSensors_def]
  refine topKBy_eq_of_forall_lt (Finset.subset_univ K) (by simpa using hcard) ?_
  intro i hi j _ hj
  have hjc : j ∈ Finset.univ \ K := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩
  exact lt_of_le_of_lt (Finset.le_sup' z hjc) (lt_of_lt_of_le hlt (Finset.inf'_le z hi))

/-- When `z` is injective and both `K` and `Kᶜ` are nonempty with `K.card = min p s`,
`topMeasuredSensors z p = K` if and only if `max_{j ∉ K} z j < min_{i ∈ K} z i`. -/
theorem topMeasuredSensors_eq_iff_sup'_lt_inf' {s : ℕ} {z : Fin s → ℝ}
    (hz : Function.Injective z) {p : ℕ} {K : Finset (Fin s)} (hcard : K.card = min p s)
    (hK : K.Nonempty) (hKc : (Finset.univ \ K).Nonempty) :
    topMeasuredSensors z p = K ↔ (Finset.univ \ K).sup' hKc z < K.inf' hK z := by
  refine ⟨fun h => ?_, topMeasuredSensors_eq_of_sup'_lt_inf' hcard hK hKc⟩
  rw [Finset.sup'_lt_iff]
  intro j hj
  rw [Finset.lt_inf'_iff]
  intro i hi
  rw [← h] at hi hj
  exact topMeasuredSensors_lt_of_injective hz p hi (Finset.mem_sdiff.mp hj).2

/-- Standing assumption from Section II that no two sensors are equidistant from any hypothesis
location `h ∈ H`. -/
def DistinctSensorDistances {d s : ℕ} (sensorPos : Fin s → EuclideanSpace ℝ (Fin d))
    (H : Finset (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ h ∈ H, ∀ i j : Fin s, i ≠ j → ‖h - sensorPos i‖ ≠ ‖h - sensorPos j‖

/-- Definitional equation for `DistinctSensorDistances`. -/
theorem distinctSensorDistances_def {d s : ℕ} (sensorPos : Fin s → EuclideanSpace ℝ (Fin d))
    (H : Finset (EuclideanSpace ℝ (Fin d))) :
    DistinctSensorDistances sensorPos H =
      ∀ h ∈ H, ∀ i j : Fin s, i ≠ j → ‖h - sensorPos i‖ ≠ ‖h - sensorPos j‖ := by
  rfl

/-- Under `DistinctSensorDistances sensorPos H`, for every `h ∈ H`, the distance map
`i ↦ ‖h - sensorPos i‖` is injective. -/
theorem DistinctSensorDistances.injective_dist {d s : ℕ}
    {sensorPos : Fin s → EuclideanSpace ℝ (Fin d)} {H : Finset (EuclideanSpace ℝ (Fin d))}
    (hH : DistinctSensorDistances sensorPos H) {h : EuclideanSpace ℝ (Fin d)} (hh : h ∈ H) :
    Function.Injective fun i => ‖h - sensorPos i‖ := by
  intro i j hij
  by_contra hne
  exact hH h hh i j hne hij

/-- Non-degenerate 2D witness for `DistinctSensorDistances` with 3 sensors and a 2-point grid,
where every sensor is at positive distinct distance from every grid point. -/
theorem exists_distinctSensorDistances :
    ∃ (sensorPos : Fin 3 → EuclideanSpace ℝ (Fin 2))
      (H : Finset (EuclideanSpace ℝ (Fin 2))),
      H.Nonempty ∧
      DistinctSensorDistances sensorPos H ∧
      (∀ h ∈ H, ∀ i, 0 < ‖h - sensorPos i‖) := by
  let s0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let s1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
  let s2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4, 0]
  let sensorPos : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![s0, s1, s2]
  let h0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  let h1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 3]
  let H : Finset (EuclideanSpace ℝ (Fin 2)) := {h0, h1}
  have hnorm_sq : ∀ (x y : EuclideanSpace ℝ (Fin 2)),
      ‖x - y‖ ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
    intro x y
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp
  have hpos : ∀ h ∈ H, ∀ i, 0 < ‖h - sensorPos i‖ := by
    intro h hh i
    have hne : h ≠ sensorPos i := by
      rcases Finset.mem_insert.mp hh with rfl | hh1
      · fin_cases i <;> intro heq <;>
          have := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) heq <;>
          norm_num [h0, sensorPos, s0, s1, s2] at this
      · rw [Finset.mem_singleton] at hh1; subst hh1
        fin_cases i <;> intro heq <;>
          have := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) heq <;>
          norm_num [h1, sensorPos, s0, s1, s2] at this
    exact norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hdist : DistinctSensorDistances sensorPos H := by
    intro h hh i j hij heq
    have hsq : ‖h - sensorPos i‖ ^ 2 = ‖h - sensorPos j‖ ^ 2 := by rw [heq]
    rw [hnorm_sq, hnorm_sq] at hsq
    rcases Finset.mem_insert.mp hh with rfl | hh1
    · fin_cases i <;> fin_cases j <;>
        (try exact hij rfl) <;>
        norm_num [h0, sensorPos, s0, s1, s2] at hsq
    · rw [Finset.mem_singleton] at hh1; subst hh1
      fin_cases i <;> fin_cases j <;>
        (try exact hij rfl) <;>
        norm_num [h1, sensorPos, s0, s1, s2] at hsq
  exact ⟨sensorPos, H, ⟨h0, Finset.mem_insert_self _ _⟩, hdist, hpos⟩

end SensorSelection

end Papers.arxiv_2604_07020
