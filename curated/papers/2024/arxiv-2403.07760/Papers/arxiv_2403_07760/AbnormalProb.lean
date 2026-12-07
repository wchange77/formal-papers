module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Kosolobov, "Simplified Tight Bounds
   for Monotone Minimal Perfect Hashing", arXiv:2403.07760, https://arxiv.org/abs/2403.07760.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_07760.DensePartition

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5.2 (Part 2): Dependent-Product Counting and Abnormal-Block Probability

This module formalizes the abnormal-block probability bound of Section 5.2 (lines 252–271) of
Dmitry Kosolobov's *Simplified Tight Bounds for Monotone Minimal Perfect Hashing*
(`arXiv:2403.07760`), along with the reusable finite dependent-product counting tools used across
Section 5.2:

* `hierProb`: sample-space average of an event on `(k, s)` under the Section 5 hierarchical
  process, with monotonicity (`hierProb_mono`) and union bounds (`hierProb_or_le`,
  `hierProb_exists_le`).
* `card_pi_filter_le_prod`: chain-rule counting inequality on finite dependent products
  `Π i : Fin m, α i`.
* `prob_abnormalFinal_le`: the probability that the final block $B_{n-1}$ is abnormal is at most
  $4(n - 1) n^{-n/4}$ (equation `eq:total-abnorm`, lines 258–271).
-/

public section

namespace Papers.arxiv_2403_07760

/-! ### Sample-Space Probability Averages and Dependent-Product Counting -/

/-- Sample-space average of an event `E` on `(k, s)` under the Section 5 hierarchical process. -/
noncomputable def hierProb {n : ℕ} (E : (k : LevelChoices n) → StepSpace n k → Prop) : ℝ := by
  classical
  exact (∑ k : LevelChoices n,
    ((Finset.univ.filter fun s : StepSpace n k => E k s).card : ℝ) /
      (Fintype.card (StepSpace n k) : ℝ)) /
    (Fintype.card (LevelChoices n) : ℝ)

/-- Semantic evaluation of `hierProb` matching `hierarchicalPMF_toOuterMeasure_toReal`. -/
theorem hierProb_eq {n : ℕ} (E : (k : LevelChoices n) → StepSpace n k → Prop)
    [∀ k, DecidablePred (E k)] :
    hierProb E =
      (∑ k : LevelChoices n,
        ((Finset.univ.filter fun s : StepSpace n k => E k s).card : ℝ) /
          (Fintype.card (StepSpace n k) : ℝ)) /
        (Fintype.card (LevelChoices n) : ℝ) := by
  classical
  unfold hierProb
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  congr 1
  congr 1
  ext s
  simp

/-- Monotonicity of `hierProb`. -/
theorem hierProb_mono {n : ℕ} {E₁ E₂ : (k : LevelChoices n) → StepSpace n k → Prop}
    (h : ∀ k s, E₁ k s → E₂ k s) :
    hierProb E₁ ≤ hierProb E₂ := by
  classical
  rw [hierProb_eq, hierProb_eq]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun k _ => ?_) (by positivity)
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact Nat.cast_le.mpr (Finset.card_le_card fun s hs =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h k s (Finset.mem_filter.mp hs).2⟩)

/-- Binary union bound for `hierProb`. -/
theorem hierProb_or_le {n : ℕ} (E₁ E₂ : (k : LevelChoices n) → StepSpace n k → Prop) :
    hierProb (fun k s => E₁ k s ∨ E₂ k s) ≤ hierProb E₁ + hierProb E₂ := by
  classical
  rw [hierProb_eq, hierProb_eq, hierProb_eq]
  rw [← add_div, ← Finset.sum_add_distrib]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun k _ => ?_) (by positivity)
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hsub :
      Finset.univ.filter (fun s : StepSpace n k => E₁ k s ∨ E₂ k s) ⊆
        Finset.univ.filter (fun s : StepSpace n k => E₁ k s) ∪
          Finset.univ.filter (fun s : StepSpace n k => E₂ k s) := by
    intro s hs
    rcases (Finset.mem_filter.mp hs).2 with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
  exact_mod_cast le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)

/-- Finite union bound for `hierProb`. -/
theorem hierProb_exists_le {n : ℕ} {ι : Type*} (S : Finset ι)
    (E : ι → (k : LevelChoices n) → StepSpace n k → Prop) :
    hierProb (fun k s => ∃ a ∈ S, E a k s) ≤ ∑ a ∈ S, hierProb (E a) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have h0 : hierProb (fun (k : LevelChoices n) (s : StepSpace n k) =>
        ∃ a ∈ (∅ : Finset ι), E a k s) = 0 := by
      rw [hierProb_eq]
      simp
    simpa using le_of_eq h0
  | @insert b S hb ih =>
    rw [Finset.sum_insert hb]
    have hle : hierProb (fun k s => ∃ a ∈ insert b S, E a k s) ≤
        hierProb (fun k s => E b k s ∨ ∃ a ∈ S, E a k s) := by
      refine hierProb_mono fun k s ⟨a, ha, hE⟩ => ?_
      rcases Finset.mem_insert.mp ha with rfl | ha'
      · exact Or.inl hE
      · exact Or.inr ⟨a, ha', hE⟩
    exact le_trans hle (le_trans (hierProb_or_le _ _) (add_le_add le_rfl ih))

/-- Chain-rule counting bound on a finite dependent product `Π i : Fin m, α i`: if each stage
predicate `P i` depends only on coordinates `≤ i` and holds with conditional fraction at most
`c i` given any prefix, then `∀ i, P i x` holds with fraction at most `∏ i, c i`. -/
theorem card_pi_filter_le_prod {m : ℕ} {α : Fin m → Type*}
    [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)]
    (P : (i : Fin m) → ((j : Fin m) → α j) → Prop)
    [∀ i, DecidablePred (P i)]
    (hdep : ∀ i x y, (∀ j : Fin m, j ≤ i → x j = y j) → (P i x ↔ P i y))
    (c : Fin m → ℝ) (hc : ∀ i, 0 ≤ c i)
    (hbound : ∀ i x,
      ((Finset.univ.filter fun v : α i => P i (Function.update x i v)).card : ℝ) ≤
        c i * (Fintype.card (α i) : ℝ)) :
    ((Finset.univ.filter fun x : (i : Fin m) → α i => ∀ i, P i x).card : ℝ) ≤
      (∏ i : Fin m, c i) * (Fintype.card ((i : Fin m) → α i) : ℝ) := by
  classical
  induction m with
  | zero =>
    simp
  | succ m ih =>
    let αInit : Fin m → Type _ := fun i => α i.castSucc
    let v₀ : α (Fin.last m) := Classical.arbitrary (α (Fin.last m))
    let lift : ((j : Fin m) → αInit j) → ((j : Fin (m + 1)) → α j) :=
      fun xInit => Fin.snoc xInit v₀
    let PInit : (i : Fin m) → ((j : Fin m) → αInit j) → Prop :=
      fun i xInit => P i.castSucc (lift xInit)
    have hdepInit : ∀ i x y, (∀ j : Fin m, j ≤ i → x j = y j) → (PInit i x ↔ PInit i y) := by
      intro i x y hxy
      apply hdep i.castSucc (lift x) (lift y)
      intro j hj
      have hlt : j.val < m := lt_of_le_of_lt hj i.isLt
      obtain ⟨j', rfl⟩ : ∃ j' : Fin m, j = j'.castSucc := ⟨⟨j.val, hlt⟩, Fin.ext rfl⟩
      simp only [lift, Fin.snoc_castSucc]
      exact hxy j' hj
    have hboundInit : ∀ i xInit,
        ((Finset.univ.filter fun v : αInit i =>
            PInit i (Function.update xInit i v)).card : ℝ) ≤
          c i.castSucc * (Fintype.card (αInit i) : ℝ) := by
      intro i xInit
      refine le_trans ?_ (hbound i.castSucc (lift xInit))
      refine le_of_eq (congrArg Nat.cast (congrArg Finset.card ?_))
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, PInit]
      apply hdep i.castSucc
      intro j hj
      have hlt : j.val < m := lt_of_le_of_lt hj i.isLt
      obtain ⟨j', rfl⟩ : ∃ j' : Fin m, j = j'.castSucc := ⟨⟨j.val, hlt⟩, Fin.ext rfl⟩
      by_cases hji : j' = i
      · subst hji
        simp [lift]
      · have hne : j'.castSucc ≠ i.castSucc := fun h => hji (Fin.castSucc_injective m h)
        simp [lift, Function.update, hji, hne]
    have hih := ih PInit hdepInit (fun i => c i.castSucc) (fun i => hc i.castSucc) hboundInit
    let goodInit := Finset.univ.filter fun xInit : (j : Fin m) → αInit j => ∀ i, PInit i xInit
    have hcard_split :
        ((Finset.univ.filter fun x : (i : Fin (m + 1)) → α i => ∀ i, P i x).card : ℝ) =
          ∑ xInit ∈ goodInit,
            ((Finset.univ.filter fun v : α (Fin.last m) =>
              P (Fin.last m) (Fin.snoc xInit v)).card : ℝ) := by
      rw [← Nat.cast_sum]
      congr 1
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun x _ => ⟨Fin.init x, x (Fin.last m)⟩) ?_ ?_ ?_
      · intro x hx
        have hxP := (Finset.mem_filter.mp hx).2
        have hsnoc : Fin.snoc (Fin.init x) (x (Fin.last m)) = x := Fin.snoc_init_self x
        refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hsnoc]; exact hxP (Fin.last m)⟩⟩
        have hagree : ∀ j : Fin (m + 1), j ≤ i.castSucc → lift (Fin.init x) j = x j := by
          intro j hj
          have hlt : j.val < m := lt_of_le_of_lt hj i.isLt
          obtain ⟨j', rfl⟩ : ∃ j' : Fin m, j = j'.castSucc := ⟨⟨j.val, hlt⟩, Fin.ext rfl⟩
          simp [lift, Fin.init]
        exact (hdep i.castSucc (lift (Fin.init x)) x hagree).mpr (hxP i.castSucc)
      · intro x₁ _ x₂ _ h
        have h1 : Fin.init x₁ = Fin.init x₂ := congrArg Sigma.fst h
        have h2 : x₁ (Fin.last m) = x₂ (Fin.last m) := by
          have := congrArg Sigma.snd h
          simpa using this
        rw [← Fin.snoc_init_self x₁, ← Fin.snoc_init_self x₂, h1, h2]
      · intro p hp
        obtain ⟨hp1, hp2⟩ := Finset.mem_sigma.mp hp
        have hPinit := (Finset.mem_filter.mp hp1).2
        have hPlast := (Finset.mem_filter.mp hp2).2
        refine ⟨Fin.snoc p.1 p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩, ?_⟩
        · refine Fin.lastCases hPlast (fun j => ?_) i
          have hagree : ∀ k : Fin (m + 1), k ≤ j.castSucc →
              Fin.snoc p.1 p.2 k = lift p.1 k := by
            intro k hk
            have hlt : k.val < m := lt_of_le_of_lt hk j.isLt
            obtain ⟨k', rfl⟩ : ∃ k' : Fin m, k = k'.castSucc := ⟨⟨k.val, hlt⟩, Fin.ext rfl⟩
            simp [lift]
          exact (hdep j.castSucc _ _ hagree).mpr (hPinit j)
        · ext
          · simp
          · simp
    have hstep_le :
        ∑ xInit ∈ goodInit,
            ((Finset.univ.filter fun v : α (Fin.last m) =>
              P (Fin.last m) (Fin.snoc xInit v)).card : ℝ) ≤
          (goodInit.card : ℝ) * (c (Fin.last m) * (Fintype.card (α (Fin.last m)) : ℝ)) := by
      calc
        ∑ xInit ∈ goodInit,
            ((Finset.univ.filter fun v : α (Fin.last m) =>
              P (Fin.last m) (Fin.snoc xInit v)).card : ℝ)
          ≤ ∑ _xInit ∈ goodInit, (c (Fin.last m) * (Fintype.card (α (Fin.last m)) : ℝ)) := by
            refine Finset.sum_le_sum fun xInit _ => ?_
            have heq : ∀ v : α (Fin.last m),
                Fin.snoc xInit v = Function.update (lift xInit) (Fin.last m) v := by
              intro v
              ext j
              refine Fin.lastCases ?_ (fun i => ?_) j
              · simp [Function.update]
              · have hne : i.castSucc ≠ Fin.last m := Fin.castSucc_ne_last i
                simp [lift, Function.update, hne]
            simp_rw [heq]
            exact hbound (Fin.last m) (lift xInit)
        _ = (goodInit.card : ℝ) * (c (Fin.last m) * (Fintype.card (α (Fin.last m)) : ℝ)) := by
            simp
    have hcard_tot :
        Fintype.card ((i : Fin (m + 1)) → α i) =
          Fintype.card ((j : Fin m) → αInit j) * Fintype.card (α (Fin.last m)) := by
      rw [Fintype.card_congr (Fin.snocEquiv α).symm, Fintype.card_prod, mul_comm]
    rw [hcard_split, Fin.prod_univ_castSucc, hcard_tot]
    push_cast
    calc
      ∑ xInit ∈ goodInit,
          ((Finset.univ.filter fun v : α (Fin.last m) =>
            P (Fin.last m) (Fin.snoc xInit v)).card : ℝ)
        ≤ (goodInit.card : ℝ) * (c (Fin.last m) * (Fintype.card (α (Fin.last m)) : ℝ)) := hstep_le
      _ ≤ ((∏ i : Fin m, c i.castSucc) * (Fintype.card ((j : Fin m) → αInit j) : ℝ)) *
            (c (Fin.last m) * (Fintype.card (α (Fin.last m)) : ℝ)) :=
          mul_le_mul_of_nonneg_right hih (mul_nonneg (hc _) (Nat.cast_nonneg _))
      _ = (∏ i : Fin m, c i.castSucc) * c (Fin.last m) *
            ((Fintype.card ((j : Fin m) → αInit j) : ℝ) * (Fintype.card (α (Fin.last m)) : ℝ)) := by
          ring

/-! ### Subblock-Index Factoring and Probability of Ending in an Abnormal Block -/

/-- Type of stage-2 subblock index tuples for fixed `k`. -/
private abbrev SubIdxSpace {n : ℕ} (k : LevelChoices n) : Type :=
  (i : Fin (n - 1)) → Fin (stageSubblocks k i - 1)

/-- Prefix of `SubIdxSpace k` at indices `< i`. -/
private abbrev PreSub {n : ℕ} (k : LevelChoices n) (i : Fin (n - 1)) : Type :=
  (j : {j : Fin (n - 1) // j.val < i.val}) → Fin (stageSubblocks k j.val - 1)

/-- Suffix of `SubIdxSpace k` at indices `≥ i`. -/
private abbrev SufSub {n : ℕ} (k : LevelChoices n) (i : Fin (n - 1)) : Type :=
  (j : {j : Fin (n - 1) // i.val ≤ j.val}) → Fin (stageSubblocks k j.val - 1)

/-- Canonical prefix/suffix split of `SubIdxSpace k` at stage `i`. -/
private def splitSub {n : ℕ} (k : LevelChoices n) (i : Fin (n - 1)) :
    SubIdxSpace k ≃ PreSub k i × SufSub k i where
  toFun r := (fun j => r j.val, fun j => r j.val)
  invFun p j := if h : j.val < i.val then p.1 ⟨j, h⟩ else p.2 ⟨j, Nat.not_lt.mp h⟩
  left_inv r := by
    funext j
    by_cases h : j.val < i.val <;> simp [h]
  right_inv p := by
    ext j
    · simp [j.property]
    · have hnot : ¬ j.val.val < i.val := Nat.not_lt.mpr j.property
      simp [hnot]

/-- Type of stage-2 offset tuples `(offset, lastOffset)` for fixed `k`. -/
private abbrev OffsetSpace {n : ℕ} (k : LevelChoices n) : Type :=
  ((i : Fin (n - 1)) → Fin (blockLen n (levelOf k (i.val + 1)))) ×
    Fin (blockLen n (levelOf k (n - 1)))

/-- When a predicate on `StepSpace n k` depends only on `s.subIdx`, its fraction over
`StepSpace n k` equals its fraction over `SubIdxSpace k`. -/
private lemma stepSpace_subIdx_frac {n : ℕ} (hn : 2 ≤ n) (k : LevelChoices n)
    (Q : SubIdxSpace k → Prop) [DecidablePred Q] :
    ((Finset.univ.filter fun s : StepSpace n k => Q s.subIdx).card : ℝ) /
        (Fintype.card (StepSpace n k) : ℝ) =
      ((Finset.univ.filter Q).card : ℝ) / (Fintype.card (SubIdxSpace k) : ℝ) := by
  let e : StepSpace n k ≃ SubIdxSpace k × OffsetSpace k := stepSpaceEquiv n k
  have hcard_tot : Fintype.card (StepSpace n k) =
      Fintype.card (SubIdxSpace k) * Fintype.card (OffsetSpace k) := by
    rw [Fintype.card_congr e, Fintype.card_prod]
  have hcard_flt : (Finset.univ.filter fun s : StepSpace n k => Q s.subIdx).card =
      (Finset.univ.filter Q).card * Fintype.card (OffsetSpace k) := by
    have hbij : (Finset.univ.filter fun s : StepSpace n k => Q s.subIdx).card =
        ((Finset.univ.filter Q) ×ˢ (Finset.univ : Finset (OffsetSpace k))).card := by
      refine Finset.card_bij (fun s _ => (s.subIdx, (s.offset, s.lastOffset))) ?_ ?_ ?_
      · intro s hs
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hs).2⟩, Finset.mem_univ _⟩
      · intro s₁ _ s₂ _ h
        ext i
        · exact congrArg Fin.val (congrFun (congrArg Prod.fst h) i)
        · exact congrArg Fin.val (congrFun (congrArg (Prod.fst ∘ Prod.snd) h) i)
        · exact congrArg Fin.val (congrArg (Prod.snd ∘ Prod.snd) h)
      · intro p hp
        obtain ⟨hp1, _⟩ := Finset.mem_product.mp hp
        refine ⟨⟨p.1, p.2.1, p.2.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hp1).2⟩, rfl⟩
    rw [hbij, Finset.card_product, Finset.card_univ]
  have hoff_ne : (Fintype.card (OffsetSpace k) : ℝ) ≠ 0 := by
    have : Nonempty (OffsetSpace k) :=
      ⟨(fun _ => ⟨0, blockLen_pos hn _⟩, ⟨0, blockLen_pos hn _⟩)⟩
    exact ne_of_gt (Nat.cast_pos.mpr Fintype.card_pos)
  rw [hcard_tot, hcard_flt]
  push_cast
  exact mul_div_mul_right _ _ hoff_ne

/-- `stageSubblocks k j` depends only on `k j`. -/
private lemma stageSubblocks_eq_of_apply {n : ℕ} {k₁ k₂ : LevelChoices n} {j : Fin (n - 1)}
    (h : k₁ j = k₂ j) :
    stageSubblocks k₁ j = stageSubblocks k₂ j := by
  have hdiff : ∀ k : LevelChoices n,
      levelOf k (j.val + 1) - levelOf k j.val =
        ((k j).val + 1) * levelIntervalLen n (j.val + 1) := by
    intro k
    rw [levelOf_succ k j.isLt, Nat.add_sub_cancel_left]
  rw [stageSubblocks_eq_pow k₁ j, stageSubblocks_eq_pow k₂ j, hdiff k₁, hdiff k₂, h]

/-- Bernoulli lower bound: for `x ≤ 1` and any `m : ℕ`, `1 - m * x ≤ (1 - x) ^ m`. -/
private lemma one_sub_mul_le_pow {x : ℝ} (hx1 : x ≤ 1) (m : ℕ) :
    1 - (m : ℝ) * x ≤ (1 - x) ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have h1x : 0 ≤ 1 - x := by linarith
    have hmul : (1 - (k : ℝ) * x) * (1 - x) ≤ (1 - x) ^ k * (1 - x) :=
      mul_le_mul_of_nonneg_right ih h1x
    have hkx2 : 0 ≤ (k : ℝ) * (x * x) := mul_nonneg (Nat.cast_nonneg k) (mul_self_nonneg x)
    have hexp : 1 - ((k + 1 : ℕ) : ℝ) * x ≤ (1 - (k : ℝ) * x) * (1 - x) := by
      push_cast
      linarith
    exact le_trans hexp hmul

/-- Case (i) of abnormal stage `i` (line 262): the stage-`i` block $B_i$ is not almost sparse and
the level choice `k i` is abnormal. -/
private def AbnCase1 {n : ℕ} (f : Coloring (uSub n) n) (i : Fin (n - 1))
    (k : LevelChoices n) (r : SubIdxSpace k) : Prop :=
  let col : Fin n := ⟨i.val, by omega⟩
  ¬ IsAlmostSparse f col (blockElems n (levelOf k i.val) (blockIdxOf k r i.val)) ∧
    IsAbnormalLevel f col (levelOf k i.val) (blockIdxOf k r i.val)
      (levelIntervalLen n (i.val + 1)) (k i)

/-- Case (ii) of abnormal stage `i` (lines 263–269): $B_i$ is not almost sparse, `k i` is normal,
yet $B_{n-1} \subseteq D_{\ell_{i+1} - 1}$ is sparse for color `i`. -/
private def AbnCase2 {n : ℕ} (f : Coloring (uSub n) n) (i : Fin (n - 1))
    (k : LevelChoices n) (r : SubIdxSpace k) : Prop :=
  let col : Fin n := ⟨i.val, by omega⟩
  let ℓStart := levelOf k i.val
  let aStart := blockIdxOf k r i.val
  let step := levelIntervalLen n (i.val + 1)
  let δ := ((k i).val + 1) * step
  ¬ IsAlmostSparse f col (blockElems n ℓStart aStart) ∧
    ¬ IsAbnormalLevel f col ℓStart aStart step (k i) ∧
    blockElems n (levelOf k (n - 1)) (blockIdxOf k r (n - 1)) ⊆
      denseRem f col ℓStart aStart δ ∧
    ¬ IsDenseBlock f col (levelOf k (n - 1)) (blockIdxOf k r (n - 1))

/-- Case (i) bound (line 262): the probability of picking an abnormal level `k i` at stage `i`
is at most `2 * n ^ (-n / 4)`. -/
private lemma prob_abnCase1_le {n : ℕ} (hn : 2 ≤ n) (f : Coloring (uSub n) n) (i : Fin (n - 1)) :
    hierProb (fun k s => AbnCase1 f i k s.subIdx) ≤ 2 * (n : ℝ) ^ (-(n : ℝ) / 4) := by
  classical
  let col : Fin n := ⟨i.val, by omega⟩
  let step := levelIntervalLen n (i.val + 1)
  let padPre (k : LevelChoices n) (rPre : PreSub k i) : SubIdxSpace k :=
    (splitSub k i).symm (rPre, fun j => ⟨0, by
      have := four_le_hierBranch hn
      have := hierBranch_le_stageSubblocks hn k j.val
      omega⟩)
  -- For any fixed `k`, `AbnCase1 f i k r` depends only on the prefix `rPre`.
  have hinner_pre : ∀ k : LevelChoices n,
      ((Finset.univ.filter fun s : StepSpace n k => AbnCase1 f i k s.subIdx).card : ℝ) /
          (Fintype.card (StepSpace n k) : ℝ) =
        ((Finset.univ.filter fun rPre : PreSub k i =>
            AbnCase1 f i k (padPre k rPre)).card : ℝ) /
          (Fintype.card (PreSub k i) : ℝ) := by
    intro k
    rw [stepSpace_subIdx_frac hn k (fun r => AbnCase1 f i k r)]
    have hcard_tot : Fintype.card (SubIdxSpace k) =
        Fintype.card (PreSub k i) * Fintype.card (SufSub k i) := by
      rw [Fintype.card_congr (splitSub k i), Fintype.card_prod]
    have hdep_r : ∀ r : SubIdxSpace k,
        AbnCase1 f i k r ↔ AbnCase1 f i k (padPre k (splitSub k i r).1) := by
      intro r
      have hidx : blockIdxOf k r i.val = blockIdxOf k (padPre k (splitSub k i r).1) i.val := by
        refine blockIdxOf_congr k fun j hj => ?_
        simp only [padPre, splitSub, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, hj, ↓reduceDIte]
      simp only [AbnCase1, hidx]
    have hcard_flt : (Finset.univ.filter fun r : SubIdxSpace k => AbnCase1 f i k r).card =
        (Finset.univ.filter fun rPre : PreSub k i => AbnCase1 f i k (padPre k rPre)).card *
          Fintype.card (SufSub k i) := by
      have hbij : (Finset.univ.filter fun r : SubIdxSpace k => AbnCase1 f i k r).card =
          ((Finset.univ.filter fun rPre : PreSub k i => AbnCase1 f i k (padPre k rPre)) ×ˢ
            (Finset.univ : Finset (SufSub k i))).card := by
        refine Finset.card_bij (fun r _ => splitSub k i r) ?_ ?_ ?_
        · intro r hr
          exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (hdep_r r).mp (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _⟩
        · intro r₁ _ r₂ _ h
          exact (splitSub k i).injective h
        · intro p hp
          obtain ⟨hp1, _⟩ := Finset.mem_product.mp hp
          refine ⟨(splitSub k i).symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            (splitSub k i).apply_symm_apply p⟩
          rw [hdep_r, (splitSub k i).apply_symm_apply]
          exact (Finset.mem_filter.mp hp1).2
      rw [hbij, Finset.card_product, Finset.card_univ]
    have hsuf_ne : (Fintype.card (SufSub k i) : ℝ) ≠ 0 := by
      have : Nonempty (SufSub k i) := ⟨fun j => ⟨0, by
        have := four_le_hierBranch hn
        have := hierBranch_le_stageSubblocks hn k j.val
        omega⟩⟩
      exact ne_of_gt (Nat.cast_pos.mpr Fintype.card_pos)
    rw [hcard_tot, hcard_flt]
    push_cast
    exact mul_div_mul_right _ _ hsuf_ne
  -- Factor `k : LevelChoices n` into `(kRest : {j // j ≠ i} → _, k_i)`.
  let KRest := {j : Fin (n - 1) // j ≠ i} → Fin (hierBranch n - 1)
  let mkK (kr : KRest) (v : Fin (hierBranch n - 1)) : LevelChoices n := fun j =>
    if hj : j = i then v else kr ⟨j, hj⟩
  let splitK : LevelChoices n ≃ KRest × Fin (hierBranch n - 1) :=
    { toFun := fun k => (fun j => k j.val, k i)
      invFun := fun p => mkK p.1 p.2
      left_inv := fun k => by
        funext j
        by_cases hj : j = i
        · subst hj; simp [mkK]
        · simp [mkK, hj]
      right_inv := fun p => by
        ext j
        · simp [mkK, j.property]
        · simp [mkK] }
  have hfixed_kr : ∀ kr : KRest,
      (∑ v : Fin (hierBranch n - 1),
        ((Finset.univ.filter fun rPre : PreSub (mkK kr v) i =>
            AbnCase1 f i (mkK kr v) (padPre (mkK kr v) rPre)).card : ℝ) /
          (Fintype.card (PreSub (mkK kr v) i) : ℝ)) ≤
      (2 * (n : ℝ) ^ (-(n : ℝ) / 4)) * (Fintype.card (Fin (hierBranch n - 1)) : ℝ) := by
    intro kr
    let v0 : Fin (hierBranch n - 1) := ⟨0, by have := four_le_hierBranch hn; omega⟩
    let k0 := mkK kr v0
    have hstage_eq : ∀ v (j : {j : Fin (n - 1) // j.val < i.val}),
        stageSubblocks (mkK kr v) j.val = stageSubblocks k0 j.val := by
      intro v j
      apply stageSubblocks_eq_of_apply
      have hne : j.val ≠ i := fun h => by
        have hlt := j.property
        rw [h] at hlt
        exact lt_irrefl _ hlt
      simp [mkK, k0, hne]
    let castPre (v : Fin (hierBranch n - 1)) : PreSub k0 i ≃ PreSub (mkK kr v) i :=
      Equiv.piCongrRight fun j => (Fin.castOrderIso (by rw [hstage_eq v j])).toEquiv
    have hpre_card : ∀ v, Fintype.card (PreSub (mkK kr v) i) = Fintype.card (PreSub k0 i) :=
      fun v => Fintype.card_congr (castPre v).symm
    have hlvl_eq : ∀ v, levelOf (mkK kr v) i.val = levelOf k0 i.val := by
      intro v
      refine levelOf_congr fun j hj => ?_
      have hne : j ≠ i := fun h => by subst h; omega
      simp [mkK, k0, hne]
    have hidx_eq : ∀ v (rPre : PreSub k0 i),
        blockIdxOf (mkK kr v) (padPre (mkK kr v) (castPre v rPre)) i.val =
          blockIdxOf k0 (padPre k0 rPre) i.val := by
      intro v rPre
      have hgen : ∀ s ≤ i.val,
          blockIdxOf (mkK kr v) (padPre (mkK kr v) (castPre v rPre)) s =
            blockIdxOf k0 (padPre k0 rPre) s := by
        intro s hs
        induction s with
        | zero => rw [blockIdxOf_zero, blockIdxOf_zero]
        | succ t ih =>
          have ht_lt : t < n - 1 := by omega
          have ht_i : t < i.val := by omega
          rw [blockIdxOf_succ _ _ ht_lt, blockIdxOf_succ _ _ ht_lt, ih (by omega)]
          have hst := hstage_eq v ⟨⟨t, ht_lt⟩, ht_i⟩
          have hr : (padPre (mkK kr v) (castPre v rPre) ⟨t, ht_lt⟩).val =
              (padPre k0 rPre ⟨t, ht_lt⟩).val := by
            simp only [padPre, splitSub, Equiv.coe_fn_symm_mk, ht_i, ↓reduceDIte, castPre,
              Equiv.piCongrRight_apply, RelIso.coe_fn_toEquiv]
            rfl
          rw [hr, hst]
      exact hgen i.val le_rfl
    have hrewrite :
        ∑ v : Fin (hierBranch n - 1),
          ((Finset.univ.filter fun rPre : PreSub (mkK kr v) i =>
              AbnCase1 f i (mkK kr v) (padPre (mkK kr v) rPre)).card : ℝ) /
            (Fintype.card (PreSub (mkK kr v) i) : ℝ) =
        (∑ rPre : PreSub k0 i,
          ((Finset.univ.filter fun v : Fin (hierBranch n - 1) =>
              ¬ IsAlmostSparse f col (blockElems n (levelOf k0 i.val)
                  (blockIdxOf k0 (padPre k0 rPre) i.val)) ∧
                IsAbnormalLevel f col (levelOf k0 i.val)
                  (blockIdxOf k0 (padPre k0 rPre) i.val) step v).card : ℝ)) /
          (Fintype.card (PreSub k0 i) : ℝ) := by
      rw [Finset.sum_div]
      trans (∑ v : Fin (hierBranch n - 1),
        (∑ rPre : PreSub k0 i,
          (if ¬ IsAlmostSparse f col (blockElems n (levelOf k0 i.val)
                (blockIdxOf k0 (padPre k0 rPre) i.val)) ∧
              IsAbnormalLevel f col (levelOf k0 i.val)
                (blockIdxOf k0 (padPre k0 rPre) i.val) step v
            then (1 : ℝ) else 0)) / (Fintype.card (PreSub k0 i) : ℝ))
      · refine Finset.sum_congr rfl fun v _ => ?_
        rw [hpre_card v]
        congr 1
        rw [Finset.sum_boole]
        congr 1
        refine Finset.card_bij (fun rPre _ => (castPre v).symm rPre) ?_ ?_ ?_
        · intro rPre hrPre
          have hAbn := (Finset.mem_filter.mp hrPre).2
          have hback : castPre v ((castPre v).symm rPre) = rPre := (castPre v).apply_symm_apply _
          have hidx := hidx_eq v ((castPre v).symm rPre)
          rw [hback] at hidx
          have hkvi : mkK kr v i = v := by simp [mkK]
          simp only [AbnCase1, hlvl_eq v, hidx, hkvi] at hAbn
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAbn⟩
        · intro r₁ _ r₂ _ h
          exact (castPre v).symm.injective h
        · intro rPre hrPre
          refine ⟨castPre v rPre, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            (castPre v).symm_apply_apply _⟩
          have hkvi : mkK kr v i = v := by simp [mkK]
          simp only [AbnCase1, hlvl_eq v, hidx_eq v rPre, hkvi]
          exact (Finset.mem_filter.mp hrPre).2
      · rw [← Finset.sum_div, Finset.sum_comm, Finset.sum_div]
        refine Finset.sum_congr rfl fun rPre _ => ?_
        rw [Finset.sum_boole]
    rw [hrewrite]
    have hterm : ∀ rPre : PreSub k0 i,
        ((Finset.univ.filter fun v : Fin (hierBranch n - 1) =>
            ¬ IsAlmostSparse f col (blockElems n (levelOf k0 i.val)
                (blockIdxOf k0 (padPre k0 rPre) i.val)) ∧
              IsAbnormalLevel f col (levelOf k0 i.val)
                (blockIdxOf k0 (padPre k0 rPre) i.val) step v).card : ℝ) ≤
          (2 * (n : ℝ) ^ (-(n : ℝ) / 4)) * (Fintype.card (Fin (hierBranch n - 1)) : ℝ) := by
      intro rPre
      let ℓStart := levelOf k0 i.val
      let aStart := blockIdxOf k0 (padPre k0 rPre) i.val
      by_cases hAS : IsAlmostSparse f col (blockElems n ℓStart aStart)
      · have hemp : (Finset.univ.filter fun v : Fin (hierBranch n - 1) =>
            ¬ IsAlmostSparse f col (blockElems n ℓStart aStart) ∧
              IsAbnormalLevel f col ℓStart aStart step v) = ∅ := by
          ext v; simp [hAS]
        rw [hemp]
        simp only [Finset.card_empty, Nat.cast_zero]
        positivity
      · have hfilt_eq : (Finset.univ.filter fun v : Fin (hierBranch n - 1) =>
            ¬ IsAlmostSparse f col (blockElems n ℓStart aStart) ∧
              IsAbnormalLevel f col ℓStart aStart step v) =
          Finset.univ.filter (IsAbnormalLevel f col ℓStart aStart step) := by
          ext v; simp [hAS]
        rw [hfilt_eq]
        have hstep_pos : 0 < step := levelIntervalLen_pos hn (i.val + 1)
        have hℓ_le : ℓStart + hierBranch n * step ≤ hierLevels n := by
          rw [← levelIntervalLen_eq_mul i.isLt]
          exact levelOf_add_len_le hn k0 (by omega)
        have ha_lt : aStart < numBlocks n ℓStart :=
          blockIdxOf_lt hn k0 (padPre k0 rPre) (by omega)
        have hlt := card_abnormalLevels_lt hn f col hstep_pos hℓ_le ha_lt hAS
        have hcard_fin : (Fintype.card (Fin (hierBranch n - 1)) : ℝ) = (hierBranch n : ℝ) - 1 := by
          rw [Fintype.card_fin, Nat.cast_sub (le_trans (by norm_num) (four_le_hierBranch hn))]
          simp
        rw [hcard_fin]
        have hm_half : (hierBranch n : ℝ) / 2 ≤ (hierBranch n : ℝ) - 1 := by
          have h4 : (4 : ℝ) ≤ (hierBranch n : ℝ) := by exact_mod_cast four_le_hierBranch hn
          linarith
        have hpow_eq : (hierBranch n : ℝ) = (n : ℝ) ^ (n : ℝ) := by
          rw [cast_hierBranch, Real.rpow_natCast]
        have hmul_pow : (n : ℝ) ^ (-(n : ℝ) / 4) * (n : ℝ) ^ (n : ℝ) =
            (n : ℝ) ^ (3 * (n : ℝ) / 4) := by
          rw [← Real.rpow_add (by positivity : (0 : ℝ) < n)]
          congr 1; ring
        have hle_exp : (n : ℝ) ^ ((n : ℝ) / 2) ≤ (n : ℝ) ^ (3 * (n : ℝ) / 4) := by
          refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) ?_
          have : (0 : ℝ) ≤ (n : ℝ) := by positivity
          linarith
        calc
          ((Finset.univ.filter (IsAbnormalLevel f col ℓStart aStart step)).card : ℝ)
            ≤ (n : ℝ) ^ ((n : ℝ) / 2) := le_of_lt hlt
          _ ≤ (n : ℝ) ^ (3 * (n : ℝ) / 4) := hle_exp
          _ = (n : ℝ) ^ (-(n : ℝ) / 4) * (hierBranch n : ℝ) := by rw [hpow_eq, hmul_pow]
          _ = (2 * (n : ℝ) ^ (-(n : ℝ) / 4)) * ((hierBranch n : ℝ) / 2) := by ring
          _ ≤ (2 * (n : ℝ) ^ (-(n : ℝ) / 4)) * ((hierBranch n : ℝ) - 1) :=
              mul_le_mul_of_nonneg_left hm_half (by positivity)
    have hpre_pos : (0 : ℝ) < (Fintype.card (PreSub k0 i) : ℝ) := by
      have : Nonempty (PreSub k0 i) := ⟨fun j => ⟨0, by
        have := four_le_hierBranch hn
        have := hierBranch_le_stageSubblocks hn k0 j.val
        omega⟩⟩
      exact Nat.cast_pos.mpr Fintype.card_pos
    rw [div_le_iff₀ hpre_pos]
    calc
      ∑ rPre : PreSub k0 i,
          ((Finset.univ.filter fun v : Fin (hierBranch n - 1) =>
              ¬ IsAlmostSparse f col (blockElems n (levelOf k0 i.val)
                  (blockIdxOf k0 (padPre k0 rPre) i.val)) ∧
                IsAbnormalLevel f col (levelOf k0 i.val)
                  (blockIdxOf k0 (padPre k0 rPre) i.val) step v).card : ℝ)
        ≤ ∑ _rPre : PreSub k0 i,
            ((2 * (n : ℝ) ^ (-(n : ℝ) / 4)) * (Fintype.card (Fin (hierBranch n - 1)) : ℝ)) :=
          Finset.sum_le_sum fun rPre _ => hterm rPre
      _ = (2 * (n : ℝ) ^ (-(n : ℝ) / 4)) * (Fintype.card (Fin (hierBranch n - 1)) : ℝ) *
            (Fintype.card (PreSub k0 i) : ℝ) := by
          simp [mul_comm]
  rw [hierProb_eq]
  have hcard_K : Fintype.card (LevelChoices n) =
      Fintype.card KRest * Fintype.card (Fin (hierBranch n - 1)) := by
    rw [Fintype.card_congr splitK, Fintype.card_prod]
  have hK_pos : (0 : ℝ) < (Fintype.card (LevelChoices n) : ℝ) := by
    have : Nonempty (LevelChoices n) := levelChoices_nonempty hn
    exact Nat.cast_pos.mpr Fintype.card_pos
  rw [div_le_iff₀ hK_pos]
  calc
    ∑ k : LevelChoices n,
        ((Finset.univ.filter fun s : StepSpace n k => AbnCase1 f i k s.subIdx).card : ℝ) /
          (Fintype.card (StepSpace n k) : ℝ)
      = ∑ k : LevelChoices n,
          ((Finset.univ.filter fun rPre : PreSub k i =>
              AbnCase1 f i k (padPre k rPre)).card : ℝ) /
            (Fintype.card (PreSub k i) : ℝ) :=
        Finset.sum_congr rfl fun k _ => hinner_pre k
    _ = ∑ p : KRest × Fin (hierBranch n - 1),
          ((Finset.univ.filter fun rPre : PreSub (mkK p.1 p.2) i =>
              AbnCase1 f i (mkK p.1 p.2) (padPre (mkK p.1 p.2) rPre)).card : ℝ) /
            (Fintype.card (PreSub (mkK p.1 p.2) i) : ℝ) :=
        (Equiv.sum_comp splitK.symm _).symm
    _ = ∑ kr : KRest, ∑ v : Fin (hierBranch n - 1),
          ((Finset.univ.filter fun rPre : PreSub (mkK kr v) i =>
              AbnCase1 f i (mkK kr v) (padPre (mkK kr v) rPre)).card : ℝ) /
            (Fintype.card (PreSub (mkK kr v) i) : ℝ) := Fintype.sum_prod_type _
    _ ≤ ∑ _kr : KRest,
          ((2 * (n : ℝ) ^ (-(n : ℝ) / 4)) * (Fintype.card (Fin (hierBranch n - 1)) : ℝ)) :=
        Finset.sum_le_sum fun kr _ => hfixed_kr kr
    _ = 2 * (n : ℝ) ^ (-(n : ℝ) / 4) * (Fintype.card (LevelChoices n) : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_K]
        push_cast
        ring

/-- Case (ii) bound (lines 263–269): for every fixed `k`, the fraction of `s : StepSpace n k`
falling into `AbnCase2` at stage `i` is at most `2 * n ^ (-n / 4)`. -/
private lemma prob_abnCase2_fixedK_le {n : ℕ} (hn : 2 ≤ n) (f : Coloring (uSub n) n)
    (i : Fin (n - 1)) (k : LevelChoices n) :
    let _ : DecidablePred (fun s : StepSpace n k => AbnCase2 f i k s.subIdx) := Classical.decPred _
    ((Finset.univ.filter fun s : StepSpace n k => AbnCase2 f i k s.subIdx).card : ℝ) /
        (Fintype.card (StepSpace n k) : ℝ) ≤
      2 * (n : ℝ) ^ (-(n : ℝ) / 4) := by
  intro _
  classical
  rw [stepSpace_subIdx_frac hn k (fun r => AbnCase2 f i k r)]
  let col : Fin n := ⟨i.val, by omega⟩
  let ℓStart := levelOf k i.val
  let ℓEnd := levelOf k (n - 1)
  let step := levelIntervalLen n (i.val + 1)
  let δ := ((k i).val + 1) * step
  let total := (hierBranch n) ^ (ℓEnd - ℓStart)
  -- Bound `total ≤ 2 * Fintype.card (SufSub k i)` via Bernoulli's inequality (line 269).
  have htotal_le_two_suf : (total : ℝ) ≤ 2 * (Fintype.card (SufSub k i) : ℝ) := by
    let sufIdx : Finset (Fin (n - 1)) := Finset.univ.filter fun j => i.val ≤ j.val
    have hprod_tot : total = ∏ j ∈ sufIdx, stageSubblocks k j :=
      (prod_stageSubblocks_eq_pow hn k (by omega : i.val ≤ n - 1)).symm
    have hcard_suf : Fintype.card (SufSub k i) = ∏ j ∈ sufIdx, (stageSubblocks k j - 1) := by
      rw [Fintype.card_pi]
      simp only [Fintype.card_fin]
      refine Finset.prod_bij (fun j _ => j.val) ?_ ?_ ?_ ?_
      · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.property⟩
      · intro j₁ _ j₂ _ h; exact Subtype.ext h
      · intro j hj; exact ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩
      · intro _ _; rfl
    have hratio : ((1 : ℝ) - 1 / (hierBranch n : ℝ)) ^ sufIdx.card ≤
        (Fintype.card (SufSub k i) : ℝ) / (total : ℝ) := by
      rw [hcard_suf, hprod_tot]
      push_cast
      rw [← Finset.prod_div_distrib]
      calc
        ((1 : ℝ) - 1 / (hierBranch n : ℝ)) ^ sufIdx.card
          = ∏ _j ∈ sufIdx, ((1 : ℝ) - 1 / (hierBranch n : ℝ)) := by simp
        _ ≤ ∏ j ∈ sufIdx, (((stageSubblocks k j - 1 : ℕ) : ℝ) / (stageSubblocks k j : ℝ)) := by
            gcongr with j _
            · intro _ _
              have h4 : (4 : ℝ) ≤ (hierBranch n : ℝ) := by exact_mod_cast four_le_hierBranch hn
              have hm_pos : (0 : ℝ) < (hierBranch n : ℝ) := by linarith
              rw [sub_nonneg, div_le_one hm_pos]
              linarith
            · have hM_ge := hierBranch_le_stageSubblocks hn k j
              have h4 := four_le_hierBranch hn
              have hM_pos : (0 : ℝ) < (stageSubblocks k j : ℝ) := by
                have : 0 < stageSubblocks k j := by omega
                exact_mod_cast this
              have hm_pos : (0 : ℝ) < (hierBranch n : ℝ) := by
                exact_mod_cast hierBranch_pos hn
              have hsub : ((stageSubblocks k j - 1 : ℕ) : ℝ) = (stageSubblocks k j : ℝ) - 1 := by
                rw [Nat.cast_sub (by omega : 1 ≤ stageSubblocks k j)]; simp
              rw [hsub, sub_div, div_self (ne_of_gt hM_pos)]
              have hle : (1 : ℝ) / (stageSubblocks k j : ℝ) ≤ 1 / (hierBranch n : ℝ) :=
                one_div_le_one_div_of_le hm_pos (by exact_mod_cast hM_ge)
              linarith
    have hbern : (1 / 2 : ℝ) ≤ ((1 : ℝ) - 1 / (hierBranch n : ℝ)) ^ sufIdx.card := by
      have hm_pos : (0 : ℝ) < (hierBranch n : ℝ) := by exact_mod_cast hierBranch_pos hn
      have h4 : (4 : ℝ) ≤ (hierBranch n : ℝ) := by exact_mod_cast four_le_hierBranch hn
      have hx1 : 1 / (hierBranch n : ℝ) ≤ 1 := by rw [div_le_one hm_pos]; linarith
      have h1 := one_sub_mul_le_pow hx1 sufIdx.card
      have hcard_le_n : (sufIdx.card : ℝ) ≤ (n : ℝ) := by
        have hle1 : sufIdx.card ≤ n - 1 := by
          calc
            sufIdx.card ≤ (Finset.univ : Finset (Fin (n - 1))).card := Finset.card_filter_le _ _
            _ = n - 1 := by simp
        exact_mod_cast (show sufIdx.card ≤ n by omega)
      have h2n_le : (2 : ℝ) * (n : ℝ) ≤ (hierBranch n : ℝ) := by
        have hnat : 2 * n ≤ n ^ n := by
          calc
            2 * n ≤ n * n := Nat.mul_le_mul_right n hn
            _ = n ^ 2 := (sq n).symm
            _ ≤ n ^ n := Nat.pow_le_pow_right (by omega) hn
        have hR : ((2 * n : ℕ) : ℝ) ≤ ((n ^ n : ℕ) : ℝ) := Nat.cast_le.mpr hnat
        rw [cast_hierBranch]
        simpa using hR
      have hmul_le : (sufIdx.card : ℝ) * (1 / (hierBranch n : ℝ)) ≤ 1 / 2 := by
        rw [mul_one_div, div_le_iff₀ hm_pos]
        linarith
      linarith
    have htot_pos : (0 : ℝ) < (total : ℝ) := by
      exact_mod_cast Nat.pow_pos (hierBranch_pos hn)
    have hhalf := le_trans hbern hratio
    rw [le_div_iff₀ htot_pos] at hhalf
    linarith
  -- For every fixed prefix `rPre`, `rSuf ↦ blockIdxOf k r (n - 1) % total` is injective.
  have hinj_suf : ∀ rPre : PreSub k i,
      Function.Injective (fun rSuf : SufSub k i =>
        blockIdxOf k ((splitSub k i).symm (rPre, rSuf)) (n - 1) % total) := by
    intro rPre rSuf₁ rSuf₂ hmod
    let r₁ := (splitSub k i).symm (rPre, rSuf₁)
    let r₂ := (splitSub k i).symm (rPre, rSuf₂)
    have hdiv_i : blockIdxOf k r₁ i.val = blockIdxOf k r₂ i.val := by
      refine blockIdxOf_congr k fun j hj => ?_
      simp only [r₁, r₂, splitSub, Equiv.coe_fn_symm_mk, hj, ↓reduceDIte]
    have hdiv_end : blockIdxOf k r₁ (n - 1) / total = blockIdxOf k r₂ (n - 1) / total := by
      rw [blockIdxOf_div_eq hn k r₁ (by omega : i.val ≤ n - 1) le_rfl,
        blockIdxOf_div_eq hn k r₂ (by omega : i.val ≤ n - 1) le_rfl, hdiv_i]
    have hend_eq : blockIdxOf k r₁ (n - 1) = blockIdxOf k r₂ (n - 1) := by
      have h1 := Nat.div_add_mod (blockIdxOf k r₁ (n - 1)) total
      have h2 := Nat.div_add_mod (blockIdxOf k r₂ (n - 1)) total
      change blockIdxOf k r₁ (n - 1) % total = blockIdxOf k r₂ (n - 1) % total at hmod
      rw [← h1, ← h2, hdiv_end, hmod]
    funext j
    have hs_le : j.val.val + 1 ≤ n - 1 := by omega
    have hidx_s : blockIdxOf k r₁ j.val.val = blockIdxOf k r₂ j.val.val := by
      rw [← blockIdxOf_div_eq hn k r₁ (by omega : j.val.val ≤ n - 1) le_rfl,
        ← blockIdxOf_div_eq hn k r₂ (by omega : j.val.val ≤ n - 1) le_rfl, hend_eq]
    have hidx_s1 : blockIdxOf k r₁ (j.val.val + 1) = blockIdxOf k r₂ (j.val.val + 1) := by
      rw [← blockIdxOf_div_eq hn k r₁ hs_le le_rfl,
        ← blockIdxOf_div_eq hn k r₂ hs_le le_rfl, hend_eq]
    rw [blockIdxOf_succ k r₁ j.val.isLt, blockIdxOf_succ k r₂ j.val.isLt, hidx_s] at hidx_s1
    have hnot : ¬ j.val.val < i.val := Nat.not_lt.mpr j.property
    have hr1 : r₁ j.val = rSuf₁ j := by
      simp only [r₁, splitSub, Equiv.coe_fn_symm_mk, hnot, ↓reduceDIte]
    have hr2 : r₂ j.val = rSuf₂ j := by
      simp only [r₂, splitSub, Equiv.coe_fn_symm_mk, hnot, ↓reduceDIte]
    have hval : (rSuf₁ j).val = (rSuf₂ j).val := by
      have hfin : (⟨j.val.val, j.val.isLt⟩ : Fin (n - 1)) = j.val := Fin.eta j.val _
      rw [hfin, hr1, hr2] at hidx_s1
      omega
    exact Fin.ext hval
  have hfixed_pre : ∀ rPre : PreSub k i,
      ((Finset.univ.filter fun rSuf : SufSub k i =>
          AbnCase2 f i k ((splitSub k i).symm (rPre, rSuf))).card : ℝ) ≤
        2 * (n : ℝ) ^ (-(n : ℝ) / 4) * (Fintype.card (SufSub k i) : ℝ) := by
    intro rPre
    let r0Suf : SufSub k i := fun j => ⟨0, by
      have := four_le_hierBranch hn
      have := hierBranch_le_stageSubblocks hn k j.val
      omega⟩
    let aStart := blockIdxOf k ((splitSub k i).symm (rPre, r0Suf)) i.val
    have ha_eq : ∀ rSuf : SufSub k i,
        blockIdxOf k ((splitSub k i).symm (rPre, rSuf)) i.val = aStart := by
      intro rSuf
      refine blockIdxOf_congr k fun j hj => ?_
      simp only [splitSub, Equiv.coe_fn_symm_mk, hj, ↓reduceDIte]
    by_cases hNorm : ¬ IsAbnormalLevel f col ℓStart aStart step (k i)
    · let badSubs := (Finset.range total).filter fun rem =>
        blockElems n ℓEnd (aStart * total + rem) ⊆ denseRem f col ℓStart aStart δ ∧
          ¬ IsDenseBlock f col ℓEnd (aStart * total + rem)
      have hstep_pos : 0 < step := levelIntervalLen_pos hn (i.val + 1)
      have hℓ_bound : ℓStart + hierBranch n * step ≤ hierLevels n := by
        rw [← levelIntervalLen_eq_mul i.isLt]
        exact levelOf_add_len_le hn k (by omega)
      have ha_lt : aStart < numBlocks n ℓStart :=
        blockIdxOf_lt hn k ((splitSub k i).symm (rPre, r0Suf)) (by omega)
      have hℓ_lo : ℓStart + ((k i).val + 1) * step ≤ ℓEnd := by
        have h1 : ℓStart + ((k i).val + 1) * step = levelOf k (i.val + 1) :=
          (levelOf_succ k i.isLt).symm
        rw [h1]
        exact levelOf_mono k (by omega)
      have hℓ_hi : ℓEnd < ℓStart + ((k i).val + 2) * step := by
        have h1 : ℓStart + ((k i).val + 1) * step = levelOf k (i.val + 1) :=
          (levelOf_succ k i.isLt).symm
        have h2 := levelOf_lt_interval_right hn k (by omega : i.val + 1 ≤ n - 1) le_rfl
        have h3 : ℓStart + ((k i).val + 2) * step = levelOf k (i.val + 1) + step := by
          rw [← h1]; ring
        rw [h3]
        exact h2
      have hbad_bound :=
        card_abnormalSubblocks_le hn f col hstep_pos hℓ_bound ha_lt (k i) hNorm hℓ_lo hℓ_hi
      have hcard_le_bad :
          (Finset.univ.filter fun rSuf : SufSub k i =>
              AbnCase2 f i k ((splitSub k i).symm (rPre, rSuf))).card ≤ badSubs.card := by
        refine Finset.card_le_card_of_injOn
          (fun rSuf => blockIdxOf k ((splitSub k i).symm (rPre, rSuf)) (n - 1) % total) ?_ ?_
        · intro rSuf hrSuf
          have hAbn := (Finset.mem_filter.mp (Finset.mem_coe.mp hrSuf)).2
          have hdiv :
              blockIdxOf k ((splitSub k i).symm (rPre, rSuf)) (n - 1) / total = aStart := by
            rw [blockIdxOf_div_eq hn k _ (by omega : i.val ≤ n - 1) le_rfl, ha_eq rSuf]
          have hdecomp : aStart * total +
              blockIdxOf k ((splitSub k i).symm (rPre, rSuf)) (n - 1) % total =
              blockIdxOf k ((splitSub k i).symm (rPre, rSuf)) (n - 1) := by
            have hdm := Nat.div_add_mod
              (blockIdxOf k ((splitSub k i).symm (rPre, rSuf)) (n - 1)) total
            rw [hdiv, mul_comm] at hdm
            exact hdm
          have htot_pos : 0 < total := Nat.pow_pos (hierBranch_pos hn)
          refine Finset.mem_coe.mpr (Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (Nat.mod_lt _ htot_pos), ?_⟩)
          rw [hdecomp]
          simp only [AbnCase2, ha_eq rSuf] at hAbn
          exact ⟨hAbn.2.2.1, hAbn.2.2.2⟩
        · intro r₁ _ r₂ _ h
          exact hinj_suf rPre h
      calc
        ((Finset.univ.filter fun rSuf : SufSub k i =>
            AbnCase2 f i k ((splitSub k i).symm (rPre, rSuf))).card : ℝ)
          ≤ (badSubs.card : ℝ) := Nat.cast_le.mpr hcard_le_bad
        _ ≤ (n : ℝ) ^ (-(n : ℝ) / 4) * (total : ℝ) := hbad_bound
        _ ≤ (n : ℝ) ^ (-(n : ℝ) / 4) * (2 * (Fintype.card (SufSub k i) : ℝ)) :=
            mul_le_mul_of_nonneg_left htotal_le_two_suf (by positivity)
        _ = 2 * (n : ℝ) ^ (-(n : ℝ) / 4) * (Fintype.card (SufSub k i) : ℝ) := by ring
    · have hemp : (Finset.univ.filter fun rSuf : SufSub k i =>
          AbnCase2 f i k ((splitSub k i).symm (rPre, rSuf))) = ∅ := by
        ext rSuf
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hAbn
        simp only [AbnCase2, ha_eq rSuf] at hAbn
        exact hNorm hAbn.2.1
      rw [hemp]
      simp only [Finset.card_empty, Nat.cast_zero]
      positivity
  have hcard_tot : Fintype.card (SubIdxSpace k) =
      Fintype.card (PreSub k i) * Fintype.card (SufSub k i) := by
    rw [Fintype.card_congr (splitSub k i), Fintype.card_prod]
  have htot_pos : (0 : ℝ) < (Fintype.card (SubIdxSpace k) : ℝ) := by
    have : Nonempty (SubIdxSpace k) := ⟨fun j => ⟨0, by
      have := four_le_hierBranch hn
      have := hierBranch_le_stageSubblocks hn k j
      omega⟩⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  rw [div_le_iff₀ htot_pos]
  have hsum_eq :
      ((Finset.univ.filter fun r : SubIdxSpace k => AbnCase2 f i k r).card : ℝ) =
        ∑ rPre : PreSub k i,
          ((Finset.univ.filter fun rSuf : SufSub k i =>
              AbnCase2 f i k ((splitSub k i).symm (rPre, rSuf))).card : ℝ) := by
    rw [← Nat.cast_sum]
    congr 1
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun r _ => ⟨(splitSub k i r).1, (splitSub k i r).2⟩) ?_ ?_ ?_
    · intro r hr
      refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      simpa using (Finset.mem_filter.mp hr).2
    · intro r₁ _ r₂ _ h
      have h1 : (splitSub k i r₁).1 = (splitSub k i r₂).1 := congrArg Sigma.fst h
      have h2 : (splitSub k i r₁).2 = (splitSub k i r₂).2 := by simpa using congrArg Sigma.snd h
      exact (splitSub k i).injective (Prod.ext h1 h2)
    · intro p hp
      have hP := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
      refine ⟨(splitSub k i).symm (p.1, p.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩, ?_⟩
      simp
  rw [hsum_eq]
  calc
    ∑ rPre : PreSub k i,
        ((Finset.univ.filter fun rSuf : SufSub k i =>
            AbnCase2 f i k ((splitSub k i).symm (rPre, rSuf))).card : ℝ)
      ≤ ∑ _rPre : PreSub k i, (2 * (n : ℝ) ^ (-(n : ℝ) / 4) * (Fintype.card (SufSub k i) : ℝ)) :=
        Finset.sum_le_sum fun rPre _ => hfixed_pre rPre
    _ = 2 * (n : ℝ) ^ (-(n : ℝ) / 4) * (Fintype.card (SubIdxSpace k) : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_tot]
        push_cast
        ring

/-- Total probability of ending in an abnormal block (Section 5.2, equation `eq:total-abnorm`,
lines 258–271): at most `4 * (n - 1) * n ^ (-n / 4)`. -/
theorem prob_abnormalFinal_le {n : ℕ} (hn : 2 ≤ n) (f : Coloring (uSub n) n) :
    hierProb (fun k s => IsAbnormalFinal f k s.subIdx) ≤
      4 * ((n - 1 : ℕ) : ℝ) * (n : ℝ) ^ (-(n : ℝ) / 4) := by
  classical
  have hstep : ∀ i : Fin (n - 1),
      hierProb (fun k s => IsAbnormalAtStage f k s.subIdx i) ≤
        4 * (n : ℝ) ^ (-(n : ℝ) / 4) := by
    intro i
    have hsplit : hierProb (fun k s => IsAbnormalAtStage f k s.subIdx i) ≤
        hierProb (fun k s => AbnCase1 f i k s.subIdx ∨ AbnCase2 f i k s.subIdx) := by
      refine hierProb_mono fun k s hAbn => ?_
      rw [isAbnormalAtStage_iff] at hAbn
      rcases hAbn with ⟨hNotAS, h1 | ⟨hsub, hsp⟩⟩
      · exact Or.inl ⟨hNotAS, h1⟩
      · by_cases hL : IsAbnormalLevel f ⟨i.val, by omega⟩ (levelOf k i.val)
            (blockIdxOf k s.subIdx i.val) (levelIntervalLen n (i.val + 1)) (k i)
        · exact Or.inl ⟨hNotAS, hL⟩
        · exact Or.inr ⟨hNotAS, hL, hsub, hsp⟩
    have h2 : hierProb (fun k s => AbnCase2 f i k s.subIdx) ≤ 2 * (n : ℝ) ^ (-(n : ℝ) / 4) := by
      rw [hierProb_eq]
      have hK_pos : (0 : ℝ) < (Fintype.card (LevelChoices n) : ℝ) := by
        have : Nonempty (LevelChoices n) := levelChoices_nonempty hn
        exact Nat.cast_pos.mpr Fintype.card_pos
      rw [div_le_iff₀ hK_pos]
      calc
        ∑ k : LevelChoices n,
            ((Finset.univ.filter fun s : StepSpace n k => AbnCase2 f i k s.subIdx).card : ℝ) /
              (Fintype.card (StepSpace n k) : ℝ)
          ≤ ∑ _k : LevelChoices n, (2 * (n : ℝ) ^ (-(n : ℝ) / 4)) :=
            Finset.sum_le_sum fun k _ => prob_abnCase2_fixedK_le hn f i k
        _ = 2 * (n : ℝ) ^ (-(n : ℝ) / 4) * (Fintype.card (LevelChoices n) : ℝ) := by
            simp [mul_comm]
    calc
      hierProb (fun k s => IsAbnormalAtStage f k s.subIdx i)
        ≤ hierProb (fun k s => AbnCase1 f i k s.subIdx ∨ AbnCase2 f i k s.subIdx) := hsplit
      _ ≤ hierProb (fun k s => AbnCase1 f i k s.subIdx) +
            hierProb (fun k s => AbnCase2 f i k s.subIdx) := hierProb_or_le _ _
      _ ≤ 2 * (n : ℝ) ^ (-(n : ℝ) / 4) + 2 * (n : ℝ) ^ (-(n : ℝ) / 4) :=
          add_le_add (prob_abnCase1_le hn f i) h2
      _ = 4 * (n : ℝ) ^ (-(n : ℝ) / 4) := by ring
  have hunion :
      hierProb (fun k s => IsAbnormalFinal f k s.subIdx) ≤
        hierProb (fun k s => ∃ i ∈ (Finset.univ : Finset (Fin (n - 1))),
          IsAbnormalAtStage f k s.subIdx i) := by
    refine hierProb_mono fun k s hF => ?_
    obtain ⟨i, hi⟩ := isAbnormalFinal_iff.mp hF
    exact ⟨i, Finset.mem_univ _, hi⟩
  calc
    hierProb (fun k s => IsAbnormalFinal f k s.subIdx)
      ≤ ∑ i ∈ (Finset.univ : Finset (Fin (n - 1))),
          hierProb (fun k s => IsAbnormalAtStage f k s.subIdx i) :=
        le_trans hunion (hierProb_exists_le _ _)
    _ ≤ ∑ _i ∈ (Finset.univ : Finset (Fin (n - 1))), (4 * (n : ℝ) ^ (-(n : ℝ) / 4)) :=
        Finset.sum_le_sum fun i _ => hstep i
    _ = 4 * ((n - 1 : ℕ) : ℝ) * (n : ℝ) ^ (-(n : ℝ) / 4) := by
        simp
        ring

end Papers.arxiv_2403_07760
