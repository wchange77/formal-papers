module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingyi Zheng, Ying Jin, "Online Selective
   Conformal Prediction with Asymmetric Rules: A Permutation Test Approach", arXiv:2602.10018
   (v1), https://arxiv.org/abs/2602.10018v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.Instances.EReal.Lemmas
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.Distributions.Uniform.Finite
public import TauCeti.Probability.Exchangeability.Basic
public import PaperLib.Data.Fintype.OrderStatistic

/-!
# Shared Permutation Exchangeability, Telescoping Helpers, and Conformal Quantiles

Core shared definitions and finite-sample combinatorial/probabilistic lemmas for the PEMI
framework:

- Subset rank and randomized-tie-breaking telescoping identities (`card_subset_self_rank_le`,
  `sum_subset_uniformMeasure_rand_eq`), discrete uniform product identity (`pi_uniformOn_univ_eq`),
  and filter-cardinality measurability (`measurable_card_filter`).
- Finite-group left-multiplication exchangeability (`uniformGroupDraws`, `leftMulTuple`,
  `map_leftMulTuple_uniformGroupDraws`, `lemma_perm_exchangeable`).
- Finite-sample augmented conformal quantile and exact $p$-value threshold equivalence
  (`conformalQuantile`, `le_conformalQuantile_div_iff`).

## Main declarations

- `Papers.arxiv_2602_10018.uniformGroupDraws`, `Papers.arxiv_2602_10018.leftMulTuple`
- `Papers.arxiv_2602_10018.map_leftMulTuple_uniformGroupDraws`
- `Papers.arxiv_2602_10018.lemma_perm_exchangeable`
- `Papers.arxiv_2602_10018.optPermAct`
- `Papers.arxiv_2602_10018.conformalQuantile`
- `Papers.arxiv_2602_10018.le_conformalQuantile_div_iff`

## Source correspondence

Formalizes the core permutation exchangeability and quantile inversion foundations of
`arXiv:2602.10018v1`:
- Section 3 (`instantiation.tex`): augmented finite-sample quantile inversion.
- Appendix B.1 (`appendix.tex`): Lemma `\label{lemma: perm exchangeability}` and the uniform
  randomization argument supporting Theorem `\label{thm: general scc}`.

## Formalization Notes

None in this module; statement discrepancies in downstream sections are documented in
`README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_10018

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-! ### Finite-subset rank, uniform telescoping, and measurability helpers -/

/-- For any finite subset `s` of `ι` and score `f : ι → ℝ`, the number of `i ∈ s` whose
within-`s` upper-tail count is at most `c ≥ 0` is itself at most `c`. -/
theorem card_subset_self_rank_le {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    {c : ℝ} (hc : 0 ≤ c) :
    ((by classical
      exact (s.filter fun i ↦ ((s.filter fun j ↦ f i ≤ f j).card : ℝ) ≤ c).card : ℕ) : ℝ) ≤
      c := by
  classical
  let A := s.filter fun i ↦ ((s.filter fun j ↦ f i ≤ f j).card : ℝ) ≤ c
  change (A.card : ℝ) ≤ c
  rcases A.eq_empty_or_nonempty with hA | hA
  · simpa [hA] using hc
  · obtain ⟨i₀, hi₀A, hi₀_min⟩ := A.exists_min_image f hA
    have hsub : A ⊆ s.filter fun j ↦ f i₀ ≤ f j := fun j hj ↦
      Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hj).1, hi₀_min j hj⟩
    exact (Nat.cast_le.2 (Finset.card_le_card hsub)).trans (Finset.mem_filter.1 hi₀A).2

private lemma cdf_uniform_zero_one (t : ℝ) :
    (TauCeti.Probability.uniformMeasure 0 1).real {u : ℝ | u ≤ t} = min 1 (max 0 t) := by
  have h := TauCeti.Probability.cdf_uniformMeasure zero_lt_one t
  rw [cdf_eq_real] at h
  change (TauCeti.Probability.uniformMeasure 0 1).real (Set.Iic t) = _
  rw [h]
  split_ifs with h1 h2
  · rw [max_eq_left h1, min_eq_right zero_le_one]
  · rw [max_eq_right (zero_le_one.trans h2), min_eq_left h2]
  · push Not at h1 h2
    rw [max_eq_right h1.le, min_eq_right h2.le]
    ring

private lemma mul_min_max_div_eq' {a b c : ℝ} (hb : 0 < b) :
    b * min 1 (max 0 ((c - a) / b)) = min c (a + b) - min c a := by
  rcases le_or_gt c a with hca | hac
  · rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hca) hb.le),
      min_eq_right zero_le_one, mul_zero,
      min_eq_left (hca.trans (le_add_of_nonneg_right hb.le)), min_eq_left hca, sub_self]
  · rcases le_or_gt (a + b) c with habc | hcab
    · have hdiv : 1 ≤ (c - a) / b := (le_div_iff₀ hb).2 (by linarith)
      rw [max_eq_right (zero_le_one.trans hdiv), min_eq_left hdiv, mul_one,
        min_eq_right habc, min_eq_right hac.le]
      ring
    · rw [max_eq_right (div_nonneg (sub_nonneg.2 hac.le) hb.le),
        min_eq_right ((div_le_iff₀ hb).2 (by linarith)), mul_div_cancel₀ _ hb.ne',
        min_eq_left hcab.le, min_eq_right hac.le]

private lemma sum_level_set_diff_subset {ι : Type*} (f : ι → ℝ) (c : ℝ) :
    ∀ (n : ℕ) (U : Finset ι), U.card = n →
      (by classical
        exact ∑ v ∈ U.image f,
          (min c ((U.filter fun k ↦ v ≤ f k).card : ℝ) -
            min c ((U.filter fun k ↦ v < f k).card : ℝ))) =
        min c (U.card : ℝ) - min c 0 := by
  classical
  intro n
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  intro U hU
  rcases U.eq_empty_or_nonempty with rfl | hne
  · simp
  · let m := (U.image f).min' (hne.image f)
    have hm_mem : m ∈ U.image f := Finset.min'_mem _ (hne.image f)
    have hm_le : ∀ k ∈ U, m ≤ f k := fun k hk ↦
      Finset.min'_le _ (f k) (Finset.mem_image_of_mem f hk)
    let U' := U.filter fun k ↦ m < f k
    have hU'_lt : U'.card < n := by
      rcases Finset.mem_image.1 hm_mem with ⟨k₀, hk₀, hfk₀⟩
      refine hU ▸ Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨U.filter_subset _, ?_⟩)
      exact fun heq ↦ by have hk₀' : k₀ ∈ U' := heq ▸ hk₀; simp [U', hfk₀] at hk₀'
    have himg : U.image f = insert m (U'.image f) := by
      ext v
      simp only [Finset.mem_image, Finset.mem_insert, U', Finset.mem_filter]
      exact ⟨fun ⟨k, hk, hfk⟩ ↦ hfk ▸ (hm_le k hk).eq_or_lt.imp Eq.symm fun h ↦ ⟨k, ⟨hk, h⟩, rfl⟩,
        by rintro (rfl | ⟨k, ⟨hk, _⟩, rfl⟩); exacts [Finset.mem_image.1 hm_mem, ⟨k, hk, rfl⟩]⟩
    have hm_not : m ∉ U'.image f := by
      simp only [Finset.mem_image, U', Finset.mem_filter, not_exists, not_and]
      exact fun _ hk heq ↦ hk.2.ne heq.symm
    rw [himg, Finset.sum_insert hm_not, Finset.filter_true_of_mem hm_le]
    have hcongr : ∀ v ∈ U'.image f,
        min c ((U.filter fun k ↦ v ≤ f k).card : ℝ) -
          min c ((U.filter fun k ↦ v < f k).card : ℝ) =
        min c ((U'.filter fun k ↦ v ≤ f k).card : ℝ) -
          min c ((U'.filter fun k ↦ v < f k).card : ℝ) := by
      intro v hv
      rcases Finset.mem_image.1 hv with ⟨k₁, hk₁, rfl⟩
      have hmv : m < f k₁ := (Finset.mem_filter.1 hk₁).2
      rw [show U.filter (fun k ↦ f k₁ ≤ f k) = U'.filter (fun k ↦ f k₁ ≤ f k) by
            ext k
            simp only [U', Finset.mem_filter]
            exact ⟨fun h ↦ ⟨⟨h.1, hmv.trans_le h.2⟩, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩,
          show U.filter (fun k ↦ f k₁ < f k) = U'.filter (fun k ↦ f k₁ < f k) by
            ext k
            simp only [U', Finset.mem_filter]
            exact ⟨fun h ↦ ⟨⟨h.1, hmv.trans h.2⟩, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩]
    rw [Finset.sum_congr rfl hcongr, ih U'.card hU'_lt U' rfl]
    dsimp only [U']
    ring

/-- Telescoping exact-calibration identity on an arbitrary finite subset `s`: summing the
uniform probability that the randomized rank in `s` is at most `α * s.card` equals
`α * s.card` for `α ∈ [0, 1]`. -/
theorem sum_subset_uniformMeasure_rand_eq {ι : Type*} (s : Finset ι) (f : ι → ℝ) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (by classical
      exact ∑ i ∈ s, (TauCeti.Probability.uniformMeasure 0 1).real
        {u : ℝ | ((s.filter fun j ↦ f i < f j).card : ℝ) +
            u * ((s.filter fun j ↦ f j = f i).card : ℝ) ≤
          α * (s.card : ℝ)}) = α * (s.card : ℝ) := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  set c : ℝ := α * (s.card : ℝ)
  have hc0 : 0 ≤ c := mul_nonneg hα0 (Nat.cast_nonneg _)
  have hc_le : c ≤ (s.card : ℝ) := by
    simpa [c] using mul_le_mul_of_nonneg_right hα1 (Nat.cast_nonneg _)
  have hterm : ∀ i ∈ s,
      (TauCeti.Probability.uniformMeasure 0 1).real
        {u : ℝ | ((s.filter fun j ↦ f i < f j).card : ℝ) +
            u * ((s.filter fun j ↦ f j = f i).card : ℝ) ≤ c} =
      min 1 (max 0 ((c - ((s.filter fun j ↦ f i < f j).card : ℝ)) /
        ((s.filter fun j ↦ f j = f i).card : ℝ))) := fun i hi ↦ by
    have hb : (0 : ℝ) < ((s.filter fun j ↦ f j = f i).card : ℝ) :=
      Nat.cast_pos.2 (Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨hi, rfl⟩⟩)
    have hset : {u : ℝ | ((s.filter fun j ↦ f i < f j).card : ℝ) +
          u * ((s.filter fun j ↦ f j = f i).card : ℝ) ≤ c} =
        {u : ℝ | u ≤ (c - ((s.filter fun j ↦ f i < f j).card : ℝ)) /
          ((s.filter fun j ↦ f j = f i).card : ℝ)} := by
      ext u
      simp only [Set.mem_ofPred_eq]
      rw [le_div_iff₀ hb]
      exact ⟨fun hu ↦ by linarith, fun hu ↦ by linarith⟩
    rw [hset, cdf_uniform_zero_one]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_fiberwise_of_maps_to (g := f) (t := s.image f)
    (fun i hi ↦ Finset.mem_image_of_mem f hi)]
  have hfiber : ∀ v ∈ s.image f,
      ∑ i ∈ s.filter (fun k ↦ f k = v),
        min 1 (max 0 ((c - ((s.filter fun j ↦ f i < f j).card : ℝ)) /
          ((s.filter fun j ↦ f j = f i).card : ℝ))) =
      min c ((s.filter fun j ↦ v ≤ f j).card : ℝ) -
        min c ((s.filter fun j ↦ v < f j).card : ℝ) := by
    intro v hv
    rcases Finset.mem_image.1 hv with ⟨i₀, hi₀, rfl⟩
    have hLpos : (0 : ℝ) < ((s.filter fun j ↦ f j = f i₀).card : ℝ) :=
      Nat.cast_pos.2 (Finset.card_pos.2 ⟨i₀, Finset.mem_filter.2 ⟨hi₀, rfl⟩⟩)
    have hconst : ∑ i ∈ s.filter (fun k ↦ f k = f i₀),
        min 1 (max 0 ((c - ((s.filter fun j ↦ f i < f j).card : ℝ)) /
          ((s.filter fun j ↦ f j = f i).card : ℝ))) =
        ((s.filter fun j ↦ f j = f i₀).card : ℝ) *
          min 1 (max 0 ((c - ((s.filter fun j ↦ f i₀ < f j).card : ℝ)) /
            ((s.filter fun j ↦ f j = f i₀).card : ℝ))) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hfi : f i = f i₀ := (Finset.mem_filter.1 hi).2
      rw [show s.filter (fun j ↦ f i < f j) = s.filter (fun j ↦ f i₀ < f j) by
            ext j; simp [hfi],
          show s.filter (fun j ↦ f j = f i) = s.filter (fun j ↦ f j = f i₀) by
            ext j; simp [hfi]]
    have hcard_eq : (s.filter fun j ↦ f i₀ < f j).card + (s.filter fun j ↦ f j = f i₀).card =
        (s.filter fun j ↦ f i₀ ≤ f j).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext j
        simp only [Finset.mem_union, Finset.mem_filter]
        exact ⟨fun h ↦ h.elim (fun hj ↦ ⟨hj.1, hj.2.le⟩) (fun hj ↦ ⟨hj.1, hj.2.ge⟩),
          fun hj ↦ hj.2.lt_or_eq.imp (fun h ↦ ⟨hj.1, h⟩) (fun h ↦ ⟨hj.1, h.symm⟩)⟩
      · rw [Finset.disjoint_filter]
        exact fun _ _ hlt heq ↦ hlt.ne heq.symm
    rw [hconst, mul_min_max_div_eq' hLpos, ← Nat.cast_add, hcard_eq]
  rw [Finset.sum_congr rfl hfiber, sum_level_set_diff_subset f c s.card s rfl,
    min_eq_left hc_le, min_eq_right hc0, sub_zero]

/-- Product of `K` copies of the uniform measure on `Set.univ : Set G` equals the uniform
measure on `Set.univ : Set (Fin K → G)`. -/
theorem pi_uniformOn_univ_eq {G : Type*} [Finite G] [Nonempty G]
    [MeasurableSpace G] [MeasurableSingletonClass G] (K : ℕ) :
    Measure.pi (fun _ : Fin K ↦ uniformOn (Set.univ : Set G)) =
      uniformOn (Set.univ : Set (Fin K → G)) := by
  have : Fintype G := Fintype.ofFinite G
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set G)) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  refine Measure.ext_of_singleton fun g ↦ ?_
  have hsing : ({g} : Set (Fin K → G)) = Set.univ.pi fun k ↦ {g k} := by
    ext f
    simp [funext_iff]
  rw [hsing, Measure.pi_pi, ← hsing]
  simp only [← Finset.coe_univ, Finset.uniformOn_coe_finset_apply_singleton, Finset.mem_univ,
    ↓reduceIte, Finset.card_univ, Finset.prod_const, Fintype.card_pi, Fintype.card_fin,
    Nat.cast_pow, ENNReal.inv_pow]

/-- Measurability of the cardinality of a finite filter over measurable slice predicates. -/
theorem measurable_card_filter {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    {P : α → ι → Prop} (hP : ∀ i, MeasurableSet {a : α | P a i}) :
    @Measurable α ℕ _ _
      (fun a : α ↦ (by classical exact (Finset.univ.filter fun i : ι ↦ P a i).card)) := by
  classical
  have heq : (fun a : α ↦
      (by classical exact (Finset.univ.filter fun i : ι ↦ P a i).card)) =
      fun a ↦ ∑ i : ι, if P a i then (1 : ℕ) else 0 := by
    ext a
    simp [Finset.sum_boole]
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    Measurable.ite (hP i) measurable_const measurable_const

/-! ### Group-level permutation exchangeability -/

/-- The joint uniform product law of `M + 1` i.i.d. uniform draws on a finite group `G`. -/
def uniformGroupDraws {G : Type*} [MeasurableSpace G] (M : ℕ) :
    Measure (Fin (M + 1) → G) :=
  Measure.pi fun _ : Fin (M + 1) ↦ uniformOn (Set.univ : Set G)

/-- Definitional equation for `uniformGroupDraws`. -/
theorem uniformGroupDraws_def {G : Type*} [MeasurableSpace G] (M : ℕ) :
    uniformGroupDraws (G := G) M =
      Measure.pi fun _ : Fin (M + 1) ↦ uniformOn (Set.univ : Set G) := by
  rfl

/-- `uniformGroupDraws M` is a probability measure whenever `G` is nonempty. -/
instance instIsProbabilityMeasureUniformGroupDraws {G : Type*} [Finite G] [Nonempty G]
    [MeasurableSpace G] [MeasurableSingletonClass G] (M : ℕ) :
    IsProbabilityMeasure (uniformGroupDraws (G := G) M) := by
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set G)) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  rw [uniformGroupDraws_def]
  exact Measure.pi.instIsProbabilityMeasure _

/-- Left-multiplication map sending `(π₀, π₁, ..., π_M)` to `(π₀, π₁ * π₀, ..., π_M * π₀)`. -/
def leftMulTuple {G : Type*} [Mul G] {M : ℕ} (g : Fin (M + 1) → G) : Fin (M + 1) → G :=
  Fin.cons (g 0) fun m : Fin M ↦ g m.succ * g 0

/-- Definitional equation for `leftMulTuple`. -/
theorem leftMulTuple_def {G : Type*} [Mul G] {M : ℕ} (g : Fin (M + 1) → G) :
    leftMulTuple g = Fin.cons (g 0) fun m : Fin M ↦ g m.succ * g 0 := by
  rfl

@[simp]
theorem leftMulTuple_zero {G : Type*} [Mul G] {M : ℕ} (g : Fin (M + 1) → G) :
    leftMulTuple g 0 = g 0 := by
  rfl

@[simp]
theorem leftMulTuple_succ {G : Type*} [Mul G] {M : ℕ} (g : Fin (M + 1) → G) (m : Fin M) :
    leftMulTuple g m.succ = g m.succ * g 0 := by
  rfl

/-- `leftMulTuple` is a bijection on `Fin (M + 1) → G` for any group `G`. -/
def leftMulTupleEquiv {G : Type*} [Group G] (M : ℕ) :
    (Fin (M + 1) → G) ≃ (Fin (M + 1) → G) where
  toFun := leftMulTuple
  invFun h := Fin.cons (h 0) fun m : Fin M ↦ h m.succ * (h 0)⁻¹
  left_inv g := by
    ext i
    refine Fin.cases ?_ (fun m ↦ ?_) i
    · simp
    · simp [mul_assoc]
  right_inv h := by
    ext i
    refine Fin.cases ?_ (fun m ↦ ?_) i
    · simp
    · simp [mul_assoc]

@[simp]
theorem leftMulTupleEquiv_apply {G : Type*} [Group G] (M : ℕ) (g : Fin (M + 1) → G) :
    leftMulTupleEquiv M g = leftMulTuple g := by
  rfl

/-- **Group-level permutation uniformity**: if `π₀, π₁, ..., π_M` are i.i.d. uniform draws from
a finite group `G`, then `(π₀, π₁ * π₀, ..., π_M * π₀)` is uniformly distributed on
`Fin (M + 1) → G`. -/
theorem map_leftMulTuple_uniformGroupDraws {G : Type*} [Group G] [Finite G] [Nonempty G]
    [MeasurableSpace G] [MeasurableSingletonClass G] (M : ℕ) :
    (uniformGroupDraws (G := G) M).map leftMulTuple =
      uniformOn (Set.univ : Set (Fin (M + 1) → G)) := by
  have : Fintype G := Fintype.ofFinite G
  rw [uniformGroupDraws_def, pi_uniformOn_univ_eq (M + 1)]
  exact (leftMulTupleEquiv (G := G) M).map_uniformOn_univ

/-- **Group-level permutation exchangeability**: under `uniformGroupDraws M`, the family
`i ↦ leftMulTuple g i` satisfies `TauCeti.Probability.ExchangeableAt` at length `M + 1`. -/
theorem lemma_perm_exchangeable {G : Type*} [Group G] [Finite G] [Nonempty G]
    [MeasurableSpace G] [MeasurableSingletonClass G] (M : ℕ) :
    TauCeti.Probability.ExchangeableAt (uniformGroupDraws (G := G) M)
      (fun i g ↦ if h : i < M + 1 then leftMulTuple g ⟨i, h⟩ else 1) (M + 1) := by
  intro τ
  have : Fintype G := Fintype.ofFinite G
  let μ := uniformGroupDraws (G := G) M
  have hmap : μ.map leftMulTuple = uniformOn (Set.univ : Set (Fin (M + 1) → G)) :=
    map_leftMulTuple_uniformGroupDraws M
  have heq :
      TauCeti.Probability.blockLaw μ
          (fun i g ↦ if h : i < M + 1 then leftMulTuple g ⟨i, h⟩ else 1)
          (fun i : Fin (M + 1) ↦ (τ i).val) =
        (μ.map leftMulTuple).map (Equiv.piCongrLeft (fun _ : Fin (M + 1) ↦ G) τ.symm) := by
    rw [TauCeti.Probability.blockLaw_def, Measure.map_map (.of_discrete) (.of_discrete)]
    refine congrArg μ.map ?_
    ext g i
    simp [Equiv.piCongrLeft, (τ i).isLt]
  have hpre :
      TauCeti.Probability.prefixLaw μ
          (fun i g ↦ if h : i < M + 1 then leftMulTuple g ⟨i, h⟩ else 1) (M + 1) =
        μ.map leftMulTuple := by
    rw [TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def]
    refine congrArg μ.map ?_
    ext g i
    simp [i.isLt]
  rw [heq, hpre, hmap]
  exact (Equiv.piCongrLeft (fun _ : Fin (M + 1) ↦ G) τ.symm).map_uniformOn_univ

/-- Select either `1` (at `none`) or `gs m` (at `some m`) to form the `(M + 1)`-element reference
multiset combining the identity permutation with `M` random permutations. -/
def optPermAct {G : Type*} {M : ℕ} [One G] (gs : Fin M → G) : Option (Fin M) → G
  | none => 1
  | some m => gs m

@[simp]
theorem optPermAct_none {G : Type*} {M : ℕ} [One G] (gs : Fin M → G) :
    optPermAct gs none = 1 := by
  rfl

@[simp]
theorem optPermAct_some {G : Type*} {M : ℕ} [One G] (gs : Fin M → G) (m : Fin M) :
    optPermAct gs (some m) = gs m := by
  rfl

/-! ### Augmented finite conformal quantile (`Quantile(β; S ∪ {+∞})`) -/

section ConformalQuantile

/-- The conformal quantile $\mathrm{Quantile}(\beta; \{v_i\}_{i \in \iota} \cup \{+\infty\})$ taking
values in `EReal`: `⊥` when `β = 0`, `⊤` (`+∞`) when `ι` is empty or `1 < β`, and the
`(⌈β.toReal * |ι|⌉₊ - 1)`-th order statistic otherwise. Using `β : ℝ≥0∞` prevents division-by-zero
artifacts when the calibration set `ι` is empty. -/
noncomputable def conformalQuantile {ι : Type*} [Fintype ι] (β : ℝ≥0∞) (v : ι → ℝ) : EReal := by
  classical
  exact if h0 : β = 0 then ⊥
  else if htop : IsEmpty ι ∨ 1 < β then ⊤
  else
    let _ : Nonempty ι := not_isEmpty_iff.1 (not_or.1 htop).1
    let hle : β ≤ 1 := not_lt.1 (not_or.1 htop).2
    let hpos : 0 < β.toReal * Fintype.card ι :=
      mul_pos (ENNReal.toReal_pos h0 (ne_top_of_le_ne_top ENNReal.one_ne_top hle))
        (Nat.cast_pos.2 Fintype.card_pos)
    let hceil_le : Nat.ceil (β.toReal * Fintype.card ι) ≤ Fintype.card ι := by
      calc Nat.ceil (β.toReal * Fintype.card ι)
          ≤ Nat.ceil (1 * (Fintype.card ι : ℝ)) :=
            Nat.ceil_mono (mul_le_mul_of_nonneg_right
              (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hle) (Nat.cast_nonneg _))
        _ = Fintype.card ι := by simp
    let k : Fin (Fintype.card ι) :=
      ⟨Nat.ceil (β.toReal * Fintype.card ι) - 1,
        Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.ceil_pos.2 hpos) Nat.one_pos) hceil_le⟩
    ((Fintype.orderStatistic k v : ℝ) : EReal)

@[simp]
theorem conformalQuantile_zero {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    conformalQuantile 0 v = ⊥ := by
  rw [conformalQuantile]
  simp

@[simp]
theorem conformalQuantile_of_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι] {β : ℝ≥0∞}
    (hβ : β ≠ 0) (v : ι → ℝ) : conformalQuantile β v = ⊤ := by
  rw [conformalQuantile]
  simp [hβ, ‹IsEmpty ι›]

theorem conformalQuantile_of_one_lt {ι : Type*} [Fintype ι] {β : ℝ≥0∞} (hβ : 1 < β)
    (v : ι → ℝ) : conformalQuantile β v = ⊤ := by
  rw [conformalQuantile]
  have hβ0 : β ≠ 0 := hβ.bot_lt.ne'
  simp [hβ0, hβ]

/-- Exact finite-sample order-statistic characterization of `conformalQuantile` when `ι` is
nonempty and `0 < β ≤ 1`. -/
theorem conformalQuantile_eq_orderStatistic {ι : Type*} [Fintype ι] [Nonempty ι]
    {β : ℝ≥0∞} (hβ0 : β ≠ 0) (hβ1 : β ≤ 1) (v : ι → ℝ) :
    ∃ hlt : Nat.ceil (β.toReal * Fintype.card ι) - 1 < Fintype.card ι,
      conformalQuantile β v =
        ((Fintype.orderStatistic ⟨Nat.ceil (β.toReal * Fintype.card ι) - 1, hlt⟩ v : ℝ) :
          EReal) := by
  have hpos : 0 < β.toReal * Fintype.card ι :=
    mul_pos (ENNReal.toReal_pos hβ0 (ne_top_of_le_ne_top ENNReal.one_ne_top hβ1))
      (Nat.cast_pos.2 Fintype.card_pos)
  have hceil_le : Nat.ceil (β.toReal * Fintype.card ι) ≤ Fintype.card ι := by
    calc Nat.ceil (β.toReal * Fintype.card ι)
        ≤ Nat.ceil (1 * (Fintype.card ι : ℝ)) :=
          Nat.ceil_mono (mul_le_mul_of_nonneg_right
            (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hβ1) (Nat.cast_nonneg _))
      _ = Fintype.card ι := by simp
  refine ⟨Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.ceil_pos.2 hpos) Nat.one_pos) hceil_le, ?_⟩
  rw [conformalQuantile]
  classical
  have hle1 : ¬ 1 < β := not_lt.2 hβ1
  have hne : ¬ IsEmpty ι := not_isEmpty_of_nonempty ι
  simp only [hβ0, ↓reduceDIte, hne, hle1, or_self]

private lemma int_gt_sub_iff_ge_sub_ceil_add_one (N M : ℕ) {r : ℝ} (hr : 0 < r)
    (hkM : Nat.ceil r ≤ M) :
    (M : ℝ) - r < (N : ℝ) ↔ M - Nat.ceil r + 1 ≤ N := by
  set k := Nat.ceil r
  have hk_pos : 0 < k := Nat.ceil_pos.2 hr
  have hk_lower : (k : ℝ) - 1 < r := by
    have hlt := Nat.lt_ceil.1 (Nat.sub_lt hk_pos Nat.one_pos)
    rwa [Nat.cast_sub hk_pos, Nat.cast_one] at hlt
  have hk_upper : r ≤ (k : ℝ) := Nat.le_ceil r
  constructor
  · intro hlt
    by_contra hnot
    have hN : N ≤ M - k := by omega
    have hN' : (N : ℝ) ≤ (M : ℝ) - (k : ℝ) := by
      have : (N : ℝ) ≤ ((M - k : ℕ) : ℝ) := by exact_mod_cast hN
      rwa [Nat.cast_sub hkM] at this
    linarith
  · intro hle
    have hle' : (M : ℝ) - (k : ℝ) + 1 ≤ (N : ℝ) := by
      have : ((M - k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hle
      rw [Nat.cast_add, Nat.cast_sub hkM, Nat.cast_one] at this
      exact this
    linarith

/-- **Exact quantile inversion lemma**: for `0 ≤ α < 1`, `1 ≤ rCard`, `Fintype.card ι ≤ rCard`,
and `β = (⌈(1 - α) * rCard⌉₊ : ℝ≥0∞) / (Fintype.card ι : ℝ≥0∞)`, an observed score `x : ℝ` is
at most `conformalQuantile β v` if and only if
`((rCard : ℝ) - Fintype.card ι) + #{i : ι | x ≤ v i} > α * rCard`. -/
theorem le_conformalQuantile_div_iff {ι : Type*} [Fintype ι] (v : ι → ℝ) {α : ℝ}
    (_hα0 : 0 ≤ α) (hα1 : α < 1) {rCard : ℕ} (hr : 1 ≤ rCard) (_hBR : Fintype.card ι ≤ rCard)
    (x : ℝ) :
    (x : EReal) ≤
        conformalQuantile
          ((Nat.ceil ((1 - α) * (rCard : ℝ)) : ℝ≥0∞) / (Fintype.card ι : ℝ≥0∞)) v ↔
      α * (rCard : ℝ) <
        ((rCard : ℝ) - (Fintype.card ι : ℝ)) +
          ((by classical exact (Finset.univ.filter fun i : ι ↦ x ≤ v i).card : ℕ) : ℝ) := by
  classical
  let r : ℝ := (1 - α) * (rCard : ℝ)
  have hr_pos : 0 < r := mul_pos (sub_pos.2 hα1) (by exact_mod_cast hr)
  let k : ℕ := Nat.ceil r
  have hk_pos : 1 ≤ k := Nat.ceil_pos.2 hr_pos
  have hk_ne0 : k ≠ 0 := Nat.one_le_iff_ne_zero.1 hk_pos
  let β : ℝ≥0∞ := (k : ℝ≥0∞) / (Fintype.card ι : ℝ≥0∞)
  have hβ_ne0 : β ≠ 0 := by
    dsimp [β]
    rw [div_eq_mul_inv]
    refine mul_ne_zero (Nat.cast_ne_zero.2 hk_ne0) ?_
    exact ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)
  by_cases hB0 : Fintype.card ι = 0
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.1 hB0
    rw [conformalQuantile_of_isEmpty hβ_ne0 v, iff_true_intro le_top, true_iff, hB0, Nat.cast_zero,
      sub_zero, Finset.card_eq_zero.2 (Finset.eq_empty_of_isEmpty _), Nat.cast_zero, add_zero]
    exact mul_lt_of_lt_one_left (by exact_mod_cast hr) hα1
  · have hBpos : 0 < Fintype.card ι := Nat.pos_of_ne_zero hB0
    by_cases hk_gt : Fintype.card ι < k
    · have hβ_gt1 : 1 < β := by
        dsimp [β]
        rw [ENNReal.lt_div_iff_mul_lt (Or.inl (Nat.cast_ne_zero.2 hB0))
          (Or.inl (ENNReal.natCast_ne_top _)), one_mul]
        exact_mod_cast hk_gt
      rw [conformalQuantile_of_one_lt hβ_gt1 v, iff_true_intro le_top, true_iff]
      have hBr : (Fintype.card ι : ℝ) < r := by
        have hk1 : (k : ℝ) - 1 < r := by
          have hlt := Nat.lt_ceil.1 (Nat.sub_lt hk_pos Nat.one_pos)
          rwa [Nat.cast_sub hk_pos, Nat.cast_one] at hlt
        have hBk1 : (Fintype.card ι : ℝ) ≤ (k : ℝ) - 1 := by
          have : (Fintype.card ι : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by
            exact_mod_cast Nat.le_sub_one_of_lt hk_gt
          rwa [Nat.cast_sub hk_pos, Nat.cast_one] at this
        exact lt_of_le_of_lt hBk1 hk1
      have hcard_nn : (0 : ℝ) ≤ ((Finset.univ.filter fun i : ι ↦ x ≤ v i).card : ℝ) :=
        Nat.cast_nonneg _
      dsimp [r] at hBr
      linarith
    · have hk_le : k ≤ Fintype.card ι := le_of_not_gt hk_gt
      have hβ_le1 : β ≤ 1 := by
        dsimp [β]
        rw [ENNReal.div_le_iff_le_mul (Or.inl (Nat.cast_ne_zero.2 hB0))
          (Or.inl (ENNReal.natCast_ne_top _)), one_mul]
        exact_mod_cast hk_le
      have hβ_real : β.toReal * (Fintype.card ι : ℝ) = (k : ℝ) := by
        dsimp [β]
        rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
          div_mul_cancel₀ _ (Nat.cast_ne_zero.2 hB0)]
      have hceil_eq : Nat.ceil (β.toReal * (Fintype.card ι : ℝ)) = k := by
        rw [hβ_real, Nat.ceil_natCast]
      have : Nonempty ι := Fintype.card_pos_iff.1 hBpos
      obtain ⟨hlt, hcon⟩ := conformalQuantile_eq_orderStatistic hβ_ne0 hβ_le1 v
      rw [hcon]
      simp_rw [hceil_eq]
      rw [EReal.coe_le_coe_iff]
      let idx : Fin (Fintype.card ι) :=
        ⟨k - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hk_pos Nat.one_pos) hk_le⟩
      have hord : x ≤ Fintype.orderStatistic idx v ↔
          Fintype.card ι - k + 1 ≤ (Finset.univ.filter fun i : ι ↦ x ≤ v i).card := by
        rw [← not_lt, Fintype.orderStatistic_lt_iff, not_lt]
        have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι))
          (fun i ↦ x ≤ v i)
        simp only [not_le, Finset.card_univ] at hpart
        change (Finset.univ.filter fun i ↦ v i < x).card ≤ k - 1 ↔ _
        omega
      rw [hord, ← int_gt_sub_iff_ge_sub_ceil_add_one _ (Fintype.card ι) hr_pos hk_le]
      change (Fintype.card ι : ℝ) - r < _ ↔ _
      dsimp [r]
      constructor <;> intro h <;> linarith

end ConformalQuantile

end Papers.arxiv_2602_10018
