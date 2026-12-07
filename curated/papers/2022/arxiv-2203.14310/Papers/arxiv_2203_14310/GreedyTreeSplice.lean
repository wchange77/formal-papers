module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Gawrychowski, Karol Pokorski,
   "Sublinear Dynamic Interval Scheduling (on one or multiple machines)", arXiv:2203.14310,
   https://arxiv.org/abs/2203.14310. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_14310.GreedyTreeTour
import Mathlib.Tactic.Linarith

/-!
# Atomic Euler-Tour Splice Theorems for Dynamic Greedy Trees (§2.2 & Remark 9)

This module proves the exact list-splice equations transforming `greedyFullTour A` under atomic
erasure (`greedyFullTour_erase_spec`) and atomic insertion (`greedyFullTour_insert_slot`) of an
active interval on any monotonic active collection `A` (`activeSet A = A`).
-/

public section

namespace Papers.arxiv_2203_14310

section EulerSplice

variable {α : Type} [LinearOrder α]

/-- Insert `ins` immediately after every occurrence of `tok` in `xs`. -/
@[expose] def insertAfterTok (tok : EttToken α) (ins : List (EttToken α))
    (xs : List (EttToken α)) : List (EttToken α) :=
  xs.flatMap (fun t => if t = tok then tok :: ins else [t])

private theorem insertAfterTok_append (tok : EttToken α) (ins xs ys : List (EttToken α)) :
    insertAfterTok tok ins (xs ++ ys) =
      insertAfterTok tok ins xs ++ insertAfterTok tok ins ys :=
  List.flatMap_append ..

private theorem insertAfterTok_flatMap {β : Type} (tok : EttToken α) (ins : List (EttToken α))
    (l : List β) (f : β → List (EttToken α)) :
    insertAfterTok tok ins (l.flatMap f) = l.flatMap (fun x => insertAfterTok tok ins (f x)) := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.flatMap_cons, insertAfterTok_append, ih]

private theorem insertAfterTok_of_notMem {tok : EttToken α} {ins xs : List (EttToken α)}
    (h : tok ∉ xs) : insertAfterTok tok ins xs = xs := by
  induction xs with
  | nil => rfl
  | cons t tl ih =>
    have hne : t ≠ tok := fun heq => h (heq ▸ List.mem_cons_self ..)
    have htl : tok ∉ tl := fun hm => h (List.mem_cons_of_mem _ hm)
    have hstep : insertAfterTok tok ins (t :: tl) = t :: insertAfterTok tok ins tl := by
      simp [insertAfterTok, hne]
    rw [hstep, ih htl]

private theorem insertAfterTok_split {tok : EttToken α} {ins u v : List (EttToken α)}
    (hu : tok ∉ u) (hv : tok ∉ v) :
    insertAfterTok tok ins (u ++ tok :: v) = u ++ tok :: ins ++ v := by
  rw [insertAfterTok_append, insertAfterTok_of_notMem hu]
  have hv' : (v.flatMap (fun t => if t = tok then tok :: ins else [t])) = v :=
    insertAfterTok_of_notMem hv
  simp only [insertAfterTok, List.flatMap_cons, ↓reduceIte, hv', List.cons_append,
    List.append_assoc]

/-- **Atomic active-set erase splice theorem**: Let `A` be a monotonic active set
(`activeSet A = A`) and `I ∈ A`, with `A' = A.erase I`, `succI = activeSucc A I`, and
`C_tour = (greedyChildren A I).flatMap (greedySubtreeTour A)`.
Decomposing `greedyFullTour A = L₁ ++ [.enter I] ++ C_tour ++ [.exit I] ++ L₂`:
* If `succI = none`, then `greedyFullTour A' = C_tour ++ (L₁ ++ L₂)`.
* If `succI = some S`, decomposing `L₁ ++ L₂ = U ++ [.enter S] ++ V`, then
  `greedyFullTour A' = U ++ [.enter S] ++ C_tour ++ V`. -/
theorem greedyFullTour_erase_spec {A : Finset (Interval α)} (hmono : activeSet A = A)
    {I : Interval α} (hIA : I ∈ A) :
    let A' := A.erase I
    let C_tour := (greedyChildren A I).flatMap (greedySubtreeTour A)
    ∃ (L₁ L₂ : List (EttToken α)),
      greedyFullTour A = L₁ ++ [.enter I] ++ C_tour ++ [.exit I] ++ L₂ ∧
      match activeSucc A I with
      | none => greedyFullTour A' = C_tour ++ (L₁ ++ L₂)
      | some S =>
        ∃ U V, L₁ ++ L₂ = U ++ [.enter S] ++ V ∧
          greedyFullTour A' = U ++ [.enter S] ++ C_tour ++ V := by
  intro A' C_tour
  have hIaA : I ∈ activeSet A := hmono.symm ▸ hIA
  obtain ⟨hkeep, hchild_rec, _⟩ := decremental_reconnection_partition hIaA
  have hchild_succ : ∀ c ∈ A, c ≠ I → leftmostCompatible A c = some I →
      leftmostCompatible A' c = activeSucc A I := by
    intro c hcA hcI hlc
    rcases hchild_rec c (hmono.symm ▸ hcA) hcI hlc with h | ⟨K, hKa', hKnot, _⟩
    · exact h
    · exfalso; apply hKnot; rw [hmono]
      exact Finset.mem_of_mem_erase (activeSet_subset _ hKa')
  have hkeep' : ∀ J ∈ A, J ≠ I → leftmostCompatible A J ≠ some I →
      leftmostCompatible A' J = leftmostCompatible A J := fun J hJA hJI hne =>
    hkeep J (hmono.symm ▸ hJA) hJI hne
  have hchild_lt_succChild : ∀ c ∈ greedyChildren A I, ∀ d ∈ A, d ≠ I →
      leftmostCompatible A d = activeSucc A I → c < d := by
    intro c hc d hdA _ hlcd
    obtain ⟨_, hlc_c⟩ := mem_greedyChildren_iff.mp hc
    have hcf_le : c.finish ≤ I.start := leftmostCompatible_start_ge hlc_c
    have hI_lt_df : I.start < d.finish := by
      by_contra hge
      cases hsu : activeSucc A I with
      | none =>
        rw [hsu] at hlcd
        exact not_le_of_gt (leftmostCompatible_eq_none_iff.mp hlcd I hIA) (le_of_not_gt hge)
      | some S =>
        rw [hsu] at hlcd
        have hIS : I < S := (Finset.mem_filter.mp (earliestInterval_mem hsu)).2
        have hS_le_I : S ≤ I := leftmostCompatible_le hlcd hIA (le_of_not_gt hge)
        exact not_lt_of_ge hS_le_I hIS
    exact Interval.lt_of_finish_lt (lt_of_le_of_lt hcf_le hI_lt_df)
  have hlt_unchanged : ∀ X ∈ A', X.finish < I.finish →
      greedySubtreeTour A' X = greedySubtreeTour A X := by
    intro X hXA' hXf
    induction hm : (A.filter (fun K => K.finish < X.finish)).card using Nat.strongRecOn
      generalizing X with
    | ind m ihm =>
      have hch_eq : greedyChildren A' X = greedyChildren A X := by
        apply list_eq_of_pairwise_lt_mem_iff (greedyChildren_pairwise_lt A' X)
          (greedyChildren_pairwise_lt A X)
        intro y
        rw [mem_greedyChildren_iff, mem_greedyChildren_iff]
        constructor
        · rintro ⟨hyA', hlcy'⟩
          have hyA : y ∈ A := Finset.mem_of_mem_erase hyA'
          have hyI : y ≠ I := (Finset.mem_erase.mp hyA').1
          refine ⟨hyA, ?_⟩
          by_cases hlcI : leftmostCompatible A y = some I
          · have hsu := (hchild_succ y hyA hyI hlcI).symm.trans hlcy'
            have hIX : I < X := (Finset.mem_filter.mp (earliestInterval_mem hsu)).2
            exact absurd (Interval.finish_le_of_le (le_of_lt hIX)) (not_le_of_gt hXf)
          · rwa [← hkeep' y hyA hyI hlcI]
        · rintro ⟨hyA, hlcy⟩
          have hyf : y.finish < X.finish := leftmostCompatible_finish_lt hlcy
          have hyI : y ≠ I := fun heq => lt_irrefl _ (lt_trans (heq ▸ hyf) hXf)
          have hneI : leftmostCompatible A y ≠ some I := by
            rw [hlcy]; intro h; cases h; exact lt_irrefl _ hXf
          exact ⟨Finset.mem_erase.mpr ⟨hyI, hyA⟩, (hkeep' y hyA hyI hneI).trans hlcy⟩
      rw [greedySubtreeTour_eq A' X, greedySubtreeTour_eq A X, hch_eq]
      congr 2
      apply List.flatMap_congr
      intro y hy
      have hyA := (mem_greedyChildren_iff.mp hy).1
      have hyf := leftmostCompatible_finish_lt (mem_greedyChildren_iff.mp hy).2
      have hyI : y ≠ I := fun heq => lt_irrefl _ (lt_trans (heq ▸ hyf) hXf)
      exact ihm _ (hm ▸ child_measure_lt hy) y (Finset.mem_erase.mpr ⟨hyI, hyA⟩)
        (lt_trans hyf hXf) rfl
  have hC_unchanged : (greedyChildren A I).flatMap (greedySubtreeTour A') = C_tour := by
    apply List.flatMap_congr
    intro c hc
    have hcA := (mem_greedyChildren_iff.mp hc).1
    have hcf := leftmostCompatible_finish_lt (mem_greedyChildren_iff.mp hc).2
    have hcI : c ≠ I := fun heq => lt_irrefl _ (heq ▸ hcf)
    exact hlt_unchanged c (Finset.mem_erase.mpr ⟨hcI, hcA⟩) hcf
  let P : EttToken α → Bool := fun t => decide (t ∉ greedySubtreeTour A I)
  let T : List (EttToken α) → List (EttToken α) := fun xs =>
    match activeSucc A I with
    | none => xs
    | some S => insertAfterTok (.enter S) C_tour xs
  have hT_app : ∀ xs ys, T (xs ++ ys) = T xs ++ T ys := by
    intro xs ys; dsimp only [T]
    cases activeSucc A I with
    | none => rfl
    | some S => exact insertAfterTok_append (.enter S) C_tour xs ys
  have hT_flat : ∀ {β : Type} (l : List β) (f : β → List (EttToken α)),
      T (l.flatMap f) = l.flatMap (fun x => T (f x)) := by
    intro β l f; dsimp only [T]
    cases activeSucc A I with
    | none => rfl
    | some S => exact insertAfterTok_flatMap (.enter S) C_tour l f
  have hch_not_below : ∀ R ∈ A', I ∉ greedyChain A R →
      (some R ≠ activeSucc A I →
        greedyChildren A' R = (greedyChildren A R).filter (fun c => decide (c ≠ I))) ∧
      (some R = activeSucc A I →
        greedyChildren A' R = greedyChildren A I ++
          (greedyChildren A R).filter (fun c => decide (c ≠ I))) := by
    intro R hRA' _
    have hRI : R ≠ I := (Finset.mem_erase.mp hRA').1
    have hpw_filt : ((greedyChildren A R).filter (fun c => decide (c ≠ I))).Pairwise (· < ·) :=
      (greedyChildren_pairwise_lt A R).filter _
    constructor
    · intro hneS
      apply list_eq_of_pairwise_lt_mem_iff (greedyChildren_pairwise_lt A' R) hpw_filt
      intro c
      rw [mem_greedyChildren_iff, List.mem_filter, mem_greedyChildren_iff, decide_eq_true_eq]
      constructor
      · rintro ⟨hcA', hlcc'⟩
        have hcA := Finset.mem_of_mem_erase hcA'
        have hcI := (Finset.mem_erase.mp hcA').1
        by_cases hlcI : leftmostCompatible A c = some I
        · exact absurd ((hchild_succ c hcA hcI hlcI).symm.trans hlcc').symm hneS
        · exact ⟨⟨hcA, (hkeep' c hcA hcI hlcI).symm.trans hlcc'⟩, hcI⟩
      · rintro ⟨⟨hcA, hlcc⟩, hcI⟩
        have hneI : leftmostCompatible A c ≠ some I := by
          rw [hlcc]; intro h; cases h; exact hRI rfl
        exact ⟨Finset.mem_erase.mpr ⟨hcI, hcA⟩, (hkeep' c hcA hcI hneI).trans hlcc⟩
    · intro heqS
      have hpw_cat : (greedyChildren A I ++
          (greedyChildren A R).filter (fun c => decide (c ≠ I))).Pairwise (· < ·) := by
        rw [List.pairwise_append]
        refine ⟨greedyChildren_pairwise_lt A I, hpw_filt, fun c hc d hd => ?_⟩
        rw [List.mem_filter, mem_greedyChildren_iff, decide_eq_true_eq] at hd
        exact hchild_lt_succChild c hc d hd.1.1 hd.2 (hd.1.2.trans heqS)
      apply list_eq_of_pairwise_lt_mem_iff (greedyChildren_pairwise_lt A' R) hpw_cat
      intro c
      rw [mem_greedyChildren_iff, List.mem_append, mem_greedyChildren_iff, List.mem_filter,
        mem_greedyChildren_iff, decide_eq_true_eq]
      constructor
      · rintro ⟨hcA', hlcc'⟩
        have hcA := Finset.mem_of_mem_erase hcA'
        have hcI := (Finset.mem_erase.mp hcA').1
        by_cases hlcI : leftmostCompatible A c = some I
        · exact Or.inl ⟨hcA, hlcI⟩
        · exact Or.inr ⟨⟨hcA, (hkeep' c hcA hcI hlcI).symm.trans hlcc'⟩, hcI⟩
      · rintro (⟨hcA, hlcI⟩ | ⟨⟨hcA, hlcc⟩, hcI⟩)
        · have hcI : c ≠ I := fun h => lt_irrefl _ (h ▸ leftmostCompatible_finish_lt hlcI)
          exact ⟨Finset.mem_erase.mpr ⟨hcI, hcA⟩, (hchild_succ c hcA hcI hlcI).trans heqS.symm⟩
        · have hneI : leftmostCompatible A c ≠ some I := by
            rw [hlcc]; intro h; cases h; exact hRI rfl
          exact ⟨Finset.mem_erase.mpr ⟨hcI, hcA⟩, (hkeep' c hcA hcI hneI).trans hlcc⟩
  have hflat_filter_aux : ∀ (l : List (Interval α)),
      (∀ c ∈ l, (c = I → T ((greedySubtreeTour A c).filter P) = []) ∧
        (c ≠ I → T ((greedySubtreeTour A c).filter P) = greedySubtreeTour A' c)) →
      l.flatMap (fun c => T ((greedySubtreeTour A c).filter P)) =
        (l.filter (fun c => decide (c ≠ I))).flatMap (greedySubtreeTour A') := by
    intro l hl
    induction l with
    | nil => rfl
    | cons c tl ihc =>
      obtain ⟨hc1, hc2⟩ := hl c (List.mem_cons_self ..)
      have htl := ihc (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      by_cases hcI : c = I
      · have h1 := hc1 hcI
        rw [List.flatMap_cons, List.filter_cons, h1, htl]
        simp [hcI]
      · have h2 := hc2 hcI
        rw [List.flatMap_cons, List.filter_cons, h2, htl]
        simp [hcI]
  have hmain : ∀ R ∈ A', I ∉ greedyChain A R →
      greedySubtreeTour A' R = T ((greedySubtreeTour A R).filter P) := by
    intro R hRA' hnotI
    induction hm : (A.filter (fun K => K.finish < R.finish)).card using Nat.strongRecOn
      generalizing R with
    | ind m ihm =>
      have hRI : R ≠ I := (Finset.mem_erase.mp hRA').1
      have hRA : R ∈ A := Finset.mem_of_mem_erase hRA'
      have hP_enter : P (.enter R) = true := by
        simp only [P, decide_eq_true_eq, mem_greedySubtreeTour_iff hIA]
        rintro ⟨J, _, htok, hI⟩
        rcases htok with h | h <;> cases h
        exact hnotI hI
      have hP_exit : P (.exit R) = true := by
        simp only [P, decide_eq_true_eq, mem_greedySubtreeTour_iff hIA]
        rintro ⟨J, _, htok, hI⟩
        rcases htok with h | h <;> cases h
        exact hnotI hI
      have hflat_step : T (((greedyChildren A R).flatMap (greedySubtreeTour A)).filter P) =
          ((greedyChildren A R).filter (fun c => decide (c ≠ I))).flatMap
            (greedySubtreeTour A') := by
        rw [List.filter_flatMap, hT_flat]
        apply hflat_filter_aux
        intro c hc
        constructor
        · intro hcI
          subst c
          have hnil : (greedySubtreeTour A I).filter P = [] := by
            rw [List.filter_eq_nil_iff]; intro t ht; simp [P, ht]
          rw [hnil]; dsimp only [T]; cases activeSucc A I <;> rfl
        · intro hcI
          have hcA := (mem_greedyChildren_iff.mp hc).1
          have hlc_c := (mem_greedyChildren_iff.mp hc).2
          have hc_notI : I ∉ greedyChain A c := by
            rw [greedyChain_of_some hlc_c, List.mem_cons]
            rintro (rfl | h)
            · exact hcI rfl
            · exact hnotI h
          exact (ihm _ (hm ▸ child_measure_lt hc) c
            (Finset.mem_erase.mpr ⟨hcI, hcA⟩) hc_notI rfl).symm
      have hT_exit : T [.exit R] = [.exit R] := by
        dsimp only [T]; cases activeSucc A I <;> simp [insertAfterTok]
      have hfilt_R : (greedySubtreeTour A R).filter P =
          [.enter R] ++ ((greedyChildren A R).flatMap (greedySubtreeTour A)).filter P ++
          [.exit R] := by
        rw [greedySubtreeTour_eq A R]
        simp only [List.cons_append, List.filter_cons, hP_enter, ↓reduceIte,
          List.filter_append, hP_exit, List.filter_nil, List.nil_append]
      rw [hfilt_R, hT_app, hT_app, hflat_step, hT_exit]
      by_cases hRS : some R = activeSucc A I
      · have hT_enter : T [.enter R] = .enter R :: C_tour := by
          dsimp only [T]; rw [← hRS]; simp [insertAfterTok]
        rw [hT_enter, greedySubtreeTour_eq A' R, (hch_not_below R hRA' hnotI).2 hRS,
          List.flatMap_append, hC_unchanged]
        simp [List.append_assoc]
      · have hT_enter : T [.enter R] = [.enter R] := by
          dsimp only [T]
          cases hsu : activeSucc A I with
          | none => rfl
          | some S =>
            have hne : R ≠ S := fun h => hRS (by rw [h, hsu])
            simp [insertAfterTok, hne]
        rw [hT_enter, greedySubtreeTour_eq A' R, (hch_not_below R hRA' hnotI).1 hRS]
        simp
  have hroots_step : T ((greedyFullTour A).filter P) =
      ((greedyRoots A).filter (fun c => decide (c ≠ I))).flatMap (greedySubtreeTour A') := by
    rw [greedyFullTour_eq_flatMap]
    rw [List.filter_flatMap, hT_flat]
    apply hflat_filter_aux
    intro r hr
    constructor
    · intro hrI
      subst r
      have hnil : (greedySubtreeTour A I).filter P = [] := by
        rw [List.filter_eq_nil_iff]; intro t ht; simp [P, ht]
      rw [hnil]; dsimp only [T]; cases activeSucc A I <;> rfl
    · intro hrI
      obtain ⟨hrA, hlcr⟩ := mem_greedyRoots_iff.mp hr
      have hr_notI : I ∉ greedyChain A r := by
        rw [greedyChain_of_none hlcr, List.mem_singleton]; exact Ne.symm hrI
      exact (hmain r (Finset.mem_erase.mpr ⟨hrI, hrA⟩) hr_notI).symm
  obtain ⟨L₁, L₂, hdecI, _⟩ := greedyFullTour_decompose hIA
  have hdecI' : greedyFullTour A = L₁ ++ [.enter I] ++ C_tour ++ [.exit I] ++ L₂ := by
    rw [hdecI, greedySubtreeTour_eq A I]; simp [C_tour, List.append_assoc]
  have hfilt_full : (greedyFullTour A).filter P = L₁ ++ L₂ := by
    have hnd := greedyFullTour_nodup A
    rw [hdecI] at hnd ⊢
    rw [List.nodup_append] at hnd
    obtain ⟨hnd12, _, hdisj12_3⟩ := hnd
    rw [List.nodup_append] at hnd12
    obtain ⟨_, _, hdisj1_2⟩ := hnd12
    have hL1 : L₁.filter P = L₁ := by
      rw [List.filter_eq_self]
      intro t ht; simp only [P, decide_eq_true_eq]
      exact fun hsub => hdisj1_2 t ht t hsub rfl
    have hSub : (greedySubtreeTour A I).filter P = [] := by
      rw [List.filter_eq_nil_iff]; intro t ht; simp [P, ht]
    have hL2 : L₂.filter P = L₂ := by
      rw [List.filter_eq_self]
      intro t ht; simp only [P, decide_eq_true_eq]
      exact fun hsub => hdisj12_3 t (List.mem_append_right _ hsub) t ht rfl
    rw [List.filter_append, List.filter_append, hL1, hSub, hL2, List.append_nil]
  refine ⟨L₁, L₂, hdecI', ?_⟩
  cases hsu : activeSucc A I with
  | none =>
    have hroots_eq : greedyRoots A' =
        greedyChildren A I ++ (greedyRoots A).filter (fun c => decide (c ≠ I)) := by
      have hpw_filt : ((greedyRoots A).filter (fun c => decide (c ≠ I))).Pairwise (· < ·) :=
        (greedyRoots_pairwise_lt A).filter _
      have hpw_cat : (greedyChildren A I ++
          (greedyRoots A).filter (fun c => decide (c ≠ I))).Pairwise (· < ·) := by
        rw [List.pairwise_append]
        refine ⟨greedyChildren_pairwise_lt A I, hpw_filt, fun c hc d hd => ?_⟩
        rw [List.mem_filter, mem_greedyRoots_iff, decide_eq_true_eq] at hd
        exact hchild_lt_succChild c hc d hd.1.1 hd.2 (hd.1.2.trans hsu.symm)
      apply list_eq_of_pairwise_lt_mem_iff (greedyRoots_pairwise_lt A') hpw_cat
      intro c
      rw [mem_greedyRoots_iff, List.mem_append, mem_greedyChildren_iff, List.mem_filter,
        mem_greedyRoots_iff, decide_eq_true_eq]
      constructor
      · rintro ⟨hcA', hlcc'⟩
        have hcA := Finset.mem_of_mem_erase hcA'
        have hcI := (Finset.mem_erase.mp hcA').1
        by_cases hlcI : leftmostCompatible A c = some I
        · exact Or.inl ⟨hcA, hlcI⟩
        · exact Or.inr ⟨⟨hcA, (hkeep' c hcA hcI hlcI).symm.trans hlcc'⟩, hcI⟩
      · rintro (⟨hcA, hlcI⟩ | ⟨⟨hcA, hlcc⟩, hcI⟩)
        · have hcI : c ≠ I := fun h => lt_irrefl _ (h ▸ leftmostCompatible_finish_lt hlcI)
          exact ⟨Finset.mem_erase.mpr ⟨hcI, hcA⟩, (hchild_succ c hcA hcI hlcI).trans hsu⟩
        · have hneI : leftmostCompatible A c ≠ some I := by rw [hlcc]; simp
          exact ⟨Finset.mem_erase.mpr ⟨hcI, hcA⟩, (hkeep' c hcA hcI hneI).trans hlcc⟩
    rw [greedyFullTour_eq_flatMap]
    rw [hroots_eq, List.flatMap_append, hC_unchanged, ← hroots_step, hfilt_full]
    simp [T, hsu]
  | some S =>
    have hroots_eq : greedyRoots A' = (greedyRoots A).filter (fun c => decide (c ≠ I)) := by
      have hpw_filt : ((greedyRoots A).filter (fun c => decide (c ≠ I))).Pairwise (· < ·) :=
        (greedyRoots_pairwise_lt A).filter _
      apply list_eq_of_pairwise_lt_mem_iff (greedyRoots_pairwise_lt A') hpw_filt
      intro c
      rw [mem_greedyRoots_iff, List.mem_filter, mem_greedyRoots_iff, decide_eq_true_eq]
      constructor
      · rintro ⟨hcA', hlcc'⟩
        have hcA := Finset.mem_of_mem_erase hcA'
        have hcI := (Finset.mem_erase.mp hcA').1
        by_cases hlcI : leftmostCompatible A c = some I
        · have := (hchild_succ c hcA hcI hlcI).symm.trans hlcc'
          rw [hsu] at this; cases this
        · exact ⟨⟨hcA, (hkeep' c hcA hcI hlcI).symm.trans hlcc'⟩, hcI⟩
      · rintro ⟨⟨hcA, hlcc⟩, hcI⟩
        have hneI : leftmostCompatible A c ≠ some I := by rw [hlcc]; simp
        exact ⟨Finset.mem_erase.mpr ⟨hcI, hcA⟩, (hkeep' c hcA hcI hneI).trans hlcc⟩
    have hSm := Finset.mem_filter.mp (earliestInterval_mem hsu)
    have hSA : S ∈ A := hmono ▸ hSm.1
    have hIS : I < S := hSm.2
    have hS_not_sub : EttToken.enter S ∉ greedySubtreeTour A I := by
      rw [mem_greedySubtreeTour_iff hIA]
      rintro ⟨J, _, htok, hIch⟩
      rcases htok with h | h <;> cases h
      have hSI : S ≠ I := ne_of_gt hIS
      have hSf_lt_If : S.finish < I.finish := greedyChain_finish_lt_of_ne hIch (Ne.symm hSI)
      exact not_lt_of_ge (Interval.finish_le_of_le (le_of_lt hIS)) hSf_lt_If
    have hS_in_L12 : EttToken.enter S ∈ L₁ ++ L₂ := by
      rw [← hfilt_full, List.mem_filter]
      exact ⟨(mem_greedyFullTour_iff _).mpr ⟨S, hSA, Or.inl rfl⟩,
        by simp [P, hS_not_sub]⟩
    obtain ⟨U, V, hUV⟩ := List.append_of_mem hS_in_L12
    have hnd12 : (L₁ ++ L₂).Nodup := by
      rw [← hfilt_full]; exact (greedyFullTour_nodup A).filter P
    rw [hUV, List.nodup_append, List.nodup_cons] at hnd12
    have hnotU : EttToken.enter S ∉ U := fun h => hnd12.2.2 _ h _ (List.mem_cons_self ..) rfl
    have hnotV : EttToken.enter S ∉ V := hnd12.2.1.1
    refine ⟨U, V, by simpa [List.singleton_append] using hUV, ?_⟩
    rw [greedyFullTour_eq_flatMap]
    rw [hroots_eq, ← hroots_step, hfilt_full]
    dsimp only [T]
    rw [hsu, hUV]
    dsimp only
    rw [insertAfterTok_split hnotU hnotV]
    simp [List.append_assoc]

/-- **Helper characterizing `greedyChildren (insert I A) I`**: When `A' = insert I A` is monotonic
active (`activeSet A' = A'`) and `I ∉ A`, the children of `I` in `A'` are exactly the elements
`c ∈ A` with `c.finish ≤ I.start` and (if `pred = max {J ∈ A | J < I}`) `pred.start < c.finish`. -/
theorem mem_greedyChildren_insert_iff {A : Finset (Interval α)} {I : Interval α}
    (_hmono' : activeSet (insert I A) = insert I A) (_hInot : I ∉ A) (c : Interval α) :
    c ∈ greedyChildren (insert I A) I ↔
      c ∈ A ∧ c.finish ≤ I.start ∧ ∀ J ∈ A, J < I → J.start < c.finish := by
  rw [mem_greedyChildren_iff, Finset.mem_insert, leftmostCompatible_eq_some_iff]
  constructor
  · rintro ⟨rfl | hcA, _, hcf, hmin⟩
    · exact absurd hcf (not_le_of_gt (Interval.lt c))
    · refine ⟨hcA, hcf, fun J hJA hJI => ?_⟩
      by_contra hge
      have hIle := hmin J (Finset.mem_insert_of_mem hJA) (le_of_not_gt hge)
      exact not_lt_of_ge hIle hJI
  · rintro ⟨hcA, hcf, hpred⟩
    refine ⟨Or.inr hcA, Finset.mem_insert_self I A, hcf, fun J hJA' hst => ?_⟩
    rcases Finset.mem_insert.mp hJA' with rfl | hJA
    · exact le_rfl
    · by_contra hlt
      exact not_le_of_gt (hpred J hJA (lt_of_not_ge hlt)) hst

/-- **Helper characterizing the insertion slot of `[.enter I, .exit I]` in `greedyFullTour A`**:
When `A' = insert I A` is monotonic active (`activeSet A' = A'`) and `I ∉ A`, let
`L₁, L₂` be the decomposition `greedyFullTour A' = L₁ ++ [.enter I] ++ C_tour ++ [.exit I] ++ L₂`
from `greedyFullTour_erase_spec`. Then:
* If `prev = max {J ∈ A | J < I}` exists with `I.start < prev.finish` and
  `LC(A, prev) = LC(A, I)`, then `L₁` ends with `.exit prev`.
* Otherwise, if `LC(A, I) = some P`, `L₁` ends with `.enter P`; if `LC(A, I) = none`, `L₁ = []`. -/
theorem greedyFullTour_insert_slot {A : Finset (Interval α)} {I : Interval α}
    (hmono' : activeSet (insert I A) = insert I A) (hInot : I ∉ A) :
    let A' := insert I A
    let C_tour := (greedyChildren A' I).flatMap (greedySubtreeTour A')
    ∃ (L₁ L₂ : List (EttToken α)),
      greedyFullTour A' = L₁ ++ [.enter I] ++ C_tour ++ [.exit I] ++ L₂ ∧
      (match activeSucc A' I with
       | none => greedyFullTour A = C_tour ++ (L₁ ++ L₂)
       | some S =>
         ∃ U V, L₁ ++ L₂ = U ++ [.enter S] ++ V ∧
           greedyFullTour A = U ++ [.enter S] ++ C_tour ++ V) ∧
      (∀ (prev : Interval α), prev ∈ A → prev < I → (∀ J ∈ A, J < I → J ≤ prev) →
        I.start < prev.finish → leftmostCompatible A prev = leftmostCompatible A I →
        ∃ L₁', L₁ = L₁' ++ [.exit prev]) ∧
      ((∀ prev ∈ A, prev < I → (∀ J ∈ A, J < I → J ≤ prev) →
          ¬ (I.start < prev.finish ∧ leftmostCompatible A prev = leftmostCompatible A I)) →
        match leftmostCompatible A I with
        | none => L₁ = []
        | some P => ∃ L₁', L₁ = L₁' ++ [.enter P]) := by
  intro A' C_tour
  have hIA' : I ∈ A' := Finset.mem_insert_self I A
  have hEr : A'.erase I = A := Finset.erase_insert hInot
  obtain ⟨L₁, L₂, hdec', hA_eq⟩ := greedyFullTour_erase_spec hmono' hIA'
  rw [hEr] at hA_eq
  have hlcI_eq : leftmostCompatible A' I = leftmostCompatible A I := by
    cases h : leftmostCompatible A I with
    | none =>
      rw [leftmostCompatible_eq_none_iff] at h ⊢
      intro K hK
      rcases Finset.mem_insert.mp hK with rfl | hKA
      · exact Interval.lt K
      · exact h K hKA
    | some P =>
      rw [leftmostCompatible_eq_some_iff] at h ⊢
      refine ⟨Finset.mem_insert_of_mem h.1, h.2.1, fun K hK hst => ?_⟩
      rcases Finset.mem_insert.mp hK with rfl | hKA
      · exact absurd hst (not_le_of_gt (Interval.lt K))
      · exact h.2.2 K hKA hst
  have hsame_par_lt : ∀ c ∈ A, c < I →
      (leftmostCompatible A' c = leftmostCompatible A I ↔
        I.start < c.finish ∧ leftmostCompatible A c = leftmostCompatible A I) := by
    intro c hcA hcI
    constructor
    · intro h1
      have hIf_lt : I.start < c.finish := by
        by_contra hle
        have hle' : c.finish ≤ I.start := le_of_not_gt hle
        cases hP : leftmostCompatible A I with
        | none =>
          rw [hP] at h1
          exact not_le_of_gt (leftmostCompatible_eq_none_iff.mp h1 I hIA') hle'
        | some P =>
          rw [hP] at h1
          have hP_le_I : P ≤ I := leftmostCompatible_le h1 hIA' hle'
          have hIf_lt_Pf : I.finish < P.finish := leftmostCompatible_finish_lt hP
          exact not_lt_of_ge (Interval.finish_le_of_le hP_le_I) hIf_lt_Pf
      refine ⟨hIf_lt, ?_⟩
      cases hP : leftmostCompatible A I with
      | none =>
        rw [hP] at h1
        rw [leftmostCompatible_eq_none_iff] at h1 ⊢
        exact fun K hK => h1 K (Finset.mem_insert_of_mem hK)
      | some P =>
        rw [hP] at h1
        have hPA : P ∈ A := leftmostCompatible_mem hP
        rw [leftmostCompatible_eq_some_iff]
        exact ⟨hPA, leftmostCompatible_start_ge h1,
          fun K hK hst => leftmostCompatible_le h1 (Finset.mem_insert_of_mem hK) hst⟩
    · rintro ⟨hIf_lt, h2⟩
      cases hP : leftmostCompatible A I with
      | none =>
        rw [hP] at h2
        rw [leftmostCompatible_eq_none_iff] at h2 ⊢
        intro K hK
        rcases Finset.mem_insert.mp hK with rfl | hKA
        · exact hIf_lt
        · exact h2 K hKA
      | some P =>
        rw [hP] at h2
        rw [leftmostCompatible_eq_some_iff] at h2 ⊢
        refine ⟨Finset.mem_insert_of_mem h2.1, h2.2.1, fun K hK hst => ?_⟩
        rcases Finset.mem_insert.mp hK with rfl | hKA
        · exact absurd hst (not_le_of_gt hIf_lt)
        · exact h2.2.2 K hKA hst
  have hlist_before : ∀ (l : List (Interval α)), l.Pairwise (· < ·) → I ∈ l →
      ∃ l₁ l₂, l = l₁ ++ I :: l₂ ∧ (∀ x ∈ l₁, x < I) ∧ (∀ x ∈ l₂, I < x) := by
    intro l hpw hmem
    obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hmem
    rw [hl, List.pairwise_append, List.pairwise_cons] at hpw
    exact ⟨l₁, l₂, hl, fun x hx => hpw.2.2 x hx I (List.mem_cons_self ..), hpw.2.1.1⟩
  have hdec_unique : ∀ p₁ p₂ : List (EttToken α),
      greedyFullTour A' = p₁ ++ [.enter I] ++ C_tour ++ [.exit I] ++ p₂ → p₁ = L₁ := by
    intro p₁ p₂ h
    have h1 : (greedyFullTour A')[p₁.length]? = some (.enter I) := by
      rw [h, List.append_assoc, List.append_assoc, List.append_assoc,
        List.getElem?_append_right le_rfl]; simp
    have h2 : (greedyFullTour A')[L₁.length]? = some (.enter I) := by
      rw [hdec', List.append_assoc, List.append_assoc, List.append_assoc,
        List.getElem?_append_right le_rfl]; simp
    have hlen : p₁.length = L₁.length := idx_unique_of_nodup (greedyFullTour_nodup A') h1 h2
    have htake : (greedyFullTour A').take p₁.length = p₁ := by
      rw [h, List.append_assoc, List.append_assoc, List.append_assoc, List.take_left]
    have htake2 : (greedyFullTour A').take L₁.length = L₁ := by
      rw [hdec', List.append_assoc, List.append_assoc, List.append_assoc, List.take_left]
    rw [← htake, hlen, htake2]
  refine ⟨L₁, L₂, hdec', hA_eq, ?_, ?_⟩
  · intro prev hprevA hprevI hprevMax hIf_lt hlc_prev
    have hprevA' : prev ∈ A' := Finset.mem_insert_of_mem hprevA
    have hlc_prev' : leftmostCompatible A' prev = leftmostCompatible A I :=
      (hsame_par_lt prev hprevA hprevI).mpr ⟨hIf_lt, hlc_prev⟩
    have hlast_of_sub : ∀ (l₁ : List (Interval α)), l₁.Pairwise (· < ·) →
        (∀ x ∈ l₁, x < I) → prev ∈ l₁ → (∀ x ∈ l₁, x ∈ A) →
        ∃ q, l₁ = q ++ [prev] := by
      intro l₁ hpw hlt hpm hsubA
      obtain ⟨u, v, huv⟩ := List.append_of_mem hpm
      cases v with
      | nil => exact ⟨u, by simpa using huv⟩
      | cons w ws =>
        rw [huv, List.pairwise_append, List.pairwise_cons] at hpw
        have hpw_lt : prev < w := hpw.2.1.1 w (List.mem_cons_self ..)
        have hw_mem : w ∈ l₁ := by rw [huv]; simp
        have hw_le : w ≤ prev := hprevMax w (hsubA w hw_mem) (hlt w hw_mem)
        exact absurd hpw_lt (not_lt_of_ge hw_le)
    cases hP : leftmostCompatible A I with
    | none =>
      have hIroot : I ∈ greedyRoots A' := mem_greedyRoots_iff.mpr ⟨hIA', hlcI_eq.trans hP⟩
      have hproot : prev ∈ greedyRoots A' := mem_greedyRoots_iff.mpr ⟨hprevA', hlc_prev'.trans hP⟩
      obtain ⟨l₁, l₂, hl, hl1_lt, hl2_gt⟩ := hlist_before (greedyRoots A')
        (greedyRoots_pairwise_lt A') hIroot
      have hp_in_l1 : prev ∈ l₁ := by
        rw [hl, List.mem_append, List.mem_cons] at hproot
        rcases hproot with h | rfl | h
        · exact h
        · exact absurd hprevI (lt_irrefl _)
        · exact absurd (lt_trans hprevI (hl2_gt prev h)) (lt_irrefl _)
      have hl1_subA : ∀ x ∈ l₁, x ∈ A := fun x hx =>
        (Finset.mem_insert.mp (mem_greedyRoots_iff.mp (by rw [hl]; simp [hx])).1).resolve_left
          (ne_of_lt (hl1_lt x hx))
      have hpw1 : l₁.Pairwise (· < ·) :=
        (List.pairwise_append.mp (hl ▸ greedyRoots_pairwise_lt A')).1
      obtain ⟨q, hq⟩ := hlast_of_sub l₁ hpw1 hl1_lt hp_in_l1 hl1_subA
      have hfull : greedyFullTour A' =
          (q.flatMap (greedySubtreeTour A') ++ greedySubtreeTour A' prev) ++
          [.enter I] ++ C_tour ++ [.exit I] ++ l₂.flatMap (greedySubtreeTour A') := by
        rw [greedyFullTour_eq_flatMap]
        rw [hl, hq, List.flatMap_append, List.flatMap_cons, List.flatMap_append,
          List.flatMap_singleton, greedySubtreeTour_eq A' I]
        simp [C_tour, List.append_assoc]
      have hL1_eq := hdec_unique _ _ hfull
      rw [← hL1_eq, greedySubtreeTour_eq A' prev]
      exact ⟨q.flatMap (greedySubtreeTour A') ++
        (.enter prev :: (greedyChildren A' prev).flatMap (greedySubtreeTour A')),
        by simp [List.append_assoc]⟩
    | some P =>
      have hPA : P ∈ A := leftmostCompatible_mem hP
      have hPA' : P ∈ A' := Finset.mem_insert_of_mem hPA
      have hIch : I ∈ greedyChildren A' P := mem_greedyChildren_iff.mpr ⟨hIA', hlcI_eq.trans hP⟩
      have hpch : prev ∈ greedyChildren A' P :=
        mem_greedyChildren_iff.mpr ⟨hprevA', hlc_prev'.trans hP⟩
      obtain ⟨l₁, l₂, hl, hl1_lt, hl2_gt⟩ := hlist_before (greedyChildren A' P)
        (greedyChildren_pairwise_lt A' P) hIch
      have hp_in_l1 : prev ∈ l₁ := by
        rw [hl, List.mem_append, List.mem_cons] at hpch
        rcases hpch with h | rfl | h
        · exact h
        · exact absurd hprevI (lt_irrefl _)
        · exact absurd (lt_trans hprevI (hl2_gt prev h)) (lt_irrefl _)
      have hl1_subA : ∀ x ∈ l₁, x ∈ A := fun x hx =>
        (Finset.mem_insert.mp (mem_greedyChildren_iff.mp (by rw [hl]; simp [hx])).1).resolve_left
          (ne_of_lt (hl1_lt x hx))
      have hpw1 : l₁.Pairwise (· < ·) :=
        (List.pairwise_append.mp (hl ▸ greedyChildren_pairwise_lt A' P)).1
      obtain ⟨q, hq⟩ := hlast_of_sub l₁ hpw1 hl1_lt hp_in_l1 hl1_subA
      obtain ⟨prefP, suffP, hdecP, _⟩ := greedyFullTour_decompose hPA'
      have hfull : greedyFullTour A' =
          (prefP ++ [.enter P] ++ q.flatMap (greedySubtreeTour A') ++ greedySubtreeTour A' prev) ++
          [.enter I] ++ C_tour ++ [.exit I] ++
          (l₂.flatMap (greedySubtreeTour A') ++ [.exit P] ++ suffP) := by
        rw [hdecP, greedySubtreeTour_eq A' P, hl, hq, List.flatMap_append, List.flatMap_cons,
          List.flatMap_append, List.flatMap_singleton, greedySubtreeTour_eq A' I]
        simp [C_tour, List.append_assoc]
      have hL1_eq := hdec_unique _ _ hfull
      rw [← hL1_eq, greedySubtreeTour_eq A' prev]
      exact ⟨prefP ++ [.enter P] ++ q.flatMap (greedySubtreeTour A') ++
        (.enter prev :: (greedyChildren A' prev).flatMap (greedySubtreeTour A')),
        by simp [List.append_assoc]⟩
  · intro hno_prev
    have hno_lt_sib : ∀ x ∈ A, x < I → leftmostCompatible A' x ≠ leftmostCompatible A I := by
      intro x hxA hxI hlcx'
      obtain ⟨hIf_lt, hlcx⟩ := (hsame_par_lt x hxA hxI).mp hlcx'
      have hne_lt : (A.filter (fun J => J < I)).Nonempty := ⟨x, Finset.mem_filter.mpr ⟨hxA, hxI⟩⟩
      let prev := (A.filter (fun J => J < I)).max' hne_lt
      have hpm := Finset.mem_filter.mp (Finset.max'_mem _ hne_lt)
      have hx_le_p : x ≤ prev := Finset.le_max' _ x (Finset.mem_filter.mpr ⟨hxA, hxI⟩)
      have hp_max : ∀ J ∈ A, J < I → J ≤ prev := fun J hJA hJI =>
        Finset.le_max' _ J (Finset.mem_filter.mpr ⟨hJA, hJI⟩)
      have hp_fin : I.start < prev.finish :=
        lt_of_lt_of_le hIf_lt (Interval.finish_le_of_le hx_le_p)
      have hlc_p : leftmostCompatible A prev = leftmostCompatible A I := by
        cases hP : leftmostCompatible A I with
        | none =>
          rw [hP] at hlcx
          rw [leftmostCompatible_eq_none_iff] at hlcx ⊢
          exact fun K hK => lt_of_lt_of_le (hlcx K hK) (Interval.finish_le_of_le hx_le_p)
        | some P =>
          rw [hP] at hlcx
          obtain ⟨Jp, hJp, hJp_le⟩ :=
            leftmostCompatible_mono (Interval.finish_le_of_le (le_of_lt hpm.2)) hP
          obtain ⟨Jx, hJx, hJx_le⟩ :=
            leftmostCompatible_mono (Interval.finish_le_of_le hx_le_p) hJp
          rw [hlcx] at hJx; cases hJx
          have hEq : Jp = P := le_antisymm hJp_le hJx_le
          exact hEq ▸ hJp
      exact hno_prev prev hpm.1 hpm.2 hp_max ⟨hp_fin, hlc_p⟩
    cases hP : leftmostCompatible A I with
    | none =>
      have hIroot : I ∈ greedyRoots A' := mem_greedyRoots_iff.mpr ⟨hIA', hlcI_eq.trans hP⟩
      obtain ⟨l₁, l₂, hl, hl1_lt, _⟩ := hlist_before (greedyRoots A')
        (greedyRoots_pairwise_lt A') hIroot
      have hl1_nil : l₁ = [] := by
        cases l₁ with
        | nil => rfl
        | cons x _ =>
          have hx_m : x ∈ greedyRoots A' := by rw [hl]; simp
          have hx_lt : x < I := hl1_lt x (List.mem_cons_self ..)
          have hxA : x ∈ A :=
            (Finset.mem_insert.mp (mem_greedyRoots_iff.mp hx_m).1).resolve_left (ne_of_lt hx_lt)
          exact absurd ((mem_greedyRoots_iff.mp hx_m).2.trans hP.symm) (hno_lt_sib x hxA hx_lt)
      have hfull : greedyFullTour A' =
          [] ++ [.enter I] ++ C_tour ++ [.exit I] ++ l₂.flatMap (greedySubtreeTour A') := by
        rw [greedyFullTour_eq_flatMap]
        rw [hl, hl1_nil, List.nil_append, List.flatMap_cons, greedySubtreeTour_eq A' I]
        simp [C_tour, List.append_assoc]
      exact (hdec_unique _ _ hfull).symm
    | some P =>
      have hPA' : P ∈ A' := Finset.mem_insert_of_mem (leftmostCompatible_mem hP)
      have hIch : I ∈ greedyChildren A' P := mem_greedyChildren_iff.mpr ⟨hIA', hlcI_eq.trans hP⟩
      obtain ⟨l₁, l₂, hl, hl1_lt, _⟩ := hlist_before (greedyChildren A' P)
        (greedyChildren_pairwise_lt A' P) hIch
      have hl1_nil : l₁ = [] := by
        cases l₁ with
        | nil => rfl
        | cons x _ =>
          have hx_m : x ∈ greedyChildren A' P := by rw [hl]; simp
          have hx_lt : x < I := hl1_lt x (List.mem_cons_self ..)
          have hxA : x ∈ A :=
            (Finset.mem_insert.mp (mem_greedyChildren_iff.mp hx_m).1).resolve_left (ne_of_lt hx_lt)
          exact absurd ((mem_greedyChildren_iff.mp hx_m).2.trans hP.symm) (hno_lt_sib x hxA hx_lt)
      obtain ⟨prefP, suffP, hdecP, _⟩ := greedyFullTour_decompose hPA'
      have hfull : greedyFullTour A' =
          (prefP ++ [.enter P]) ++ [.enter I] ++ C_tour ++ [.exit I] ++
          (l₂.flatMap (greedySubtreeTour A') ++ [.exit P] ++ suffP) := by
        rw [hdecP, greedySubtreeTour_eq A' P, hl, hl1_nil, List.nil_append, List.flatMap_cons,
          greedySubtreeTour_eq A' I]
        simp [C_tour, List.append_assoc]
      exact ⟨prefP, (hdec_unique _ _ hfull).symm⟩

end EulerSplice

end Papers.arxiv_2203_14310
