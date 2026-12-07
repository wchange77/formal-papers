module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fedor Ryabinin, Alexey Gotsman, Pierre
   Sutra, "Revisiting Lower Bounds for Two-Step Consensus", arXiv:2505.03627,
   https://arxiv.org/abs/2505.03627. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_03627.TaskExtract

/-!
# Unified Two-Round Splicing Contradiction for Consensus Tasks

Constructs the two-round spliced executions combining a `B`-faulty synchronous run and an
`A`-faulty synchronous run across a 3-way partition `A ⊔ B ⊔ Mset = Π`, proving the unified
splicing contradiction lemma used across Lemma 3 (`prop:zero`) and Theorem 1 (`lower:task`).

## Main results

* `task_splice_contradiction`: unified splicing contradiction lemma for consensus tasks.
-/

public section

namespace Papers.arxiv_2505_03627

/-! ### Spliced Run Construction & Unified Contradiction Lemma -/

private def splicedRec {P V S M : Type*} [Fintype P] [DecidableEq P]
    (π : TaskProtocol P V S M) (Δ : ℕ) (inp : P → V)
    (A B Mset C : Finset P)
    (orderAC orderBC orderC : List P)
    (keys1_r1 keys1_r2 keys2_r1 keys2_r2 : P → List (P × ℕ))
    (p1 p2 : P) (decSide : Bool) : ℕ → TaskState P S M V × List (TaskAction P)
  | 0 =>
    let allOrder := orderAC ++ orderBC ++ orderC
    (π.initState inp, allOrder.map TaskAction.tick)
  | t + 1 =>
    let prev := splicedRec π Δ inp A B Mset C orderAC orderBC orderC
      keys1_r1 keys1_r2 keys2_r1 keys2_r2 p1 p2 decSide t
    let s := π.stepList t prev.1 prev.2
    let Alive := Finset.univ \ C
    let aliveOrder := orderAC ++ orderBC
    let allOrder := orderAC ++ orderBC ++ orderC
    let acts : List (TaskAction P) :=
      if t + 1 < Δ then
        allOrder.map TaskAction.tick
      else if t + 1 = Δ then
        let delivAC := orderAC.flatMap fun q =>
          (resolveKeyIds s.sent (keys1_r1 q)).map TaskAction.deliver
        let delivBC := orderBC.flatMap fun q =>
          (resolveKeyIds s.sent (keys1_r2 q)).map TaskAction.deliver
        let delivC := orderC.flatMap fun q =>
          let ks := if decSide then (if q ∈ B ∪ Mset then keys1_r2 q else [])
                    else (if q ∈ A ∪ Mset then keys1_r1 q else [])
          (resolveKeyIds s.sent ks).map TaskAction.deliver
        delivAC ++ delivBC ++ delivC ++ allOrder.map TaskAction.tick
      else if t + 1 < 2 * Δ then
        allOrder.map TaskAction.tick
      else if t + 1 = 2 * Δ then
        let pStar := if decSide then p2 else p1
        let ks2 := if decSide then keys2_r2 p2 else keys2_r1 p1
        let preDec := (resolveKeyIds s.sent ks2).map TaskAction.deliver ++
          [.tick pStar] ++ crashList orderC
        let sMid := π.stepList (2 * Δ) s preDec
        preDec ++ canonicalSyncEvents Alive aliveOrder sMid
      else
        canonicalSyncEvents Alive aliveOrder s
    (s, acts)

private def splicedRun {P V S M : Type*} [Fintype P] [DecidableEq P]
    (π : TaskProtocol P V S M) (Δ : ℕ) (inp : P → V)
    (A B Mset C : Finset P)
    (orderAC orderBC orderC : List P)
    (keys1_r1 keys1_r2 keys2_r1 keys2_r2 : P → List (P × ℕ))
    (p1 p2 : P) (decSide : Bool) : TaskRun P V where
  inp := inp
  events t := (splicedRec π Δ inp A B Mset C orderAC orderBC orderC
    keys1_r1 keys1_r2 keys2_r1 keys2_r2 p1 p2 decSide t).2

private theorem splicedRun_stateBefore {P V S M : Type*} [Fintype P] [DecidableEq P]
    (π : TaskProtocol P V S M) (Δ : ℕ) (inp : P → V)
    (A B Mset C : Finset P)
    (orderAC orderBC orderC : List P)
    (keys1_r1 keys1_r2 keys2_r1 keys2_r2 : P → List (P × ℕ))
    (p1 p2 : P) (decSide : Bool) (t : ℕ) :
    (splicedRun π Δ inp A B Mset C orderAC orderBC orderC
      keys1_r1 keys1_r2 keys2_r1 keys2_r2 p1 p2 decSide).stateBefore π t =
      (splicedRec π Δ inp A B Mset C orderAC orderBC orderC
        keys1_r1 keys1_r2 keys2_r1 keys2_r2 p1 p2 decSide t).1 := by
  induction t with
  | zero => rfl
  | succ k ih => rw [TaskRun.stateBefore_succ, ih]; rfl

/-- **Unified Splicing Contradiction Lemma**: given a 3-way partition `A ⊔ B ⊔ Mset = Π`, a crash
set `C ⊇ Mset` with `|C| ≤ f` and `Π \ C ≠ ∅`, a `B`-faulty synchronous run `r₁` deciding `v₁` at
`p₁ ∈ C ∩ (A ∪ Mset)`, and an `A`-faulty synchronous run `r₂` deciding `v₂ ≠ v₁` at
`p₂ ∈ C ∩ (B ∪ Mset)` (both starting from the same configuration `I`), `π` cannot be
`f`-resilient. -/
theorem task_splice_contradiction {P V S M : Type*} [Fintype P] [DecidableEq P]
    {π : TaskProtocol P V S M} {Δ f : ℕ} (hΔ : 0 < Δ)
    (hres : π.IsFResilient Δ f)
    {A B Mset C : Finset P}
    (hAB : Disjoint A B) (hAM : Disjoint A Mset) (hBM : Disjoint B Mset)
    (hpart : A ∪ B ∪ Mset = Finset.univ)
    (hMC : Mset ⊆ C) (hCf : C.card ≤ f) (hAlive_ne : (Finset.univ \ C).Nonempty)
    {I : P → V} {r₁ r₂ : TaskRun P V}
    (hr₁_inp : r₁.inp = I) (hr₂_inp : r₂.inp = I)
    (hr₁_sync : r₁.IsEFaultySync π Δ B) (hr₂_sync : r₂.IsEFaultySync π Δ A)
    {p₁ p₂ : P} {v₁ v₂ : V}
    (hp₁_C : p₁ ∈ C) (hp₁_AM : p₁ ∈ A ∪ Mset)
    (hp₂_C : p₂ ∈ C) (hp₂_BM : p₂ ∈ B ∪ Mset)
    (hdec₁ : r₁.IsTwoStepDeciding π Δ p₁ v₁) (hdec₂ : r₂.IsTwoStepDeciding π Δ p₂ v₂)
    (hne : v₁ ≠ v₂) : False := by
  obtain ⟨keys1_r1, keys2_r1, hk1_r1, hr2_r1, hk2_r1⟩ := eFaultySync_twoRound_summary hΔ hr₁_sync
  obtain ⟨keys1_r2, keys2_r2, hk1_r2, hr2_r2, hk2_r2⟩ := eFaultySync_twoRound_summary hΔ hr₂_sync
  let Alive : Finset P := Finset.univ \ C
  let AC : Finset P := A \ C
  let BC : Finset P := B \ C
  let orderAC := AC.toList
  let orderBC := BC.toList
  let orderC := C.toList
  have hndAC : orderAC.Nodup := Finset.nodup_toList AC
  have hndBC : orderBC.Nodup := Finset.nodup_toList BC
  have hndC : orderC.Nodup := Finset.nodup_toList C
  have hmemAC : ∀ p, p ∈ orderAC ↔ p ∈ AC := fun _ => Finset.mem_toList
  have hmemBC : ∀ p, p ∈ orderBC ↔ p ∈ BC := fun _ => Finset.mem_toList
  have hmemC : ∀ p, p ∈ orderC ↔ p ∈ C := fun _ => Finset.mem_toList
  have hAlive_eq : AC ∪ BC = Alive := by
    ext q
    simp only [AC, BC, Alive, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
    · intro hnotC
      have hq : q ∈ A ∪ B ∪ Mset := by rw [hpart]; exact Finset.mem_univ q
      rcases Finset.mem_union.mp hq with hAB' | hM
      · rcases Finset.mem_union.mp hAB' with hA | hB
        · exact Or.inl ⟨hA, hnotC⟩
        · exact Or.inr ⟨hB, hnotC⟩
      · exact False.elim (hnotC (hMC hM))
  have hAC_BC : Disjoint AC BC :=
    Finset.disjoint_of_subset_left Finset.sdiff_subset
      (Finset.disjoint_of_subset_right Finset.sdiff_subset hAB)
  have hndAlive : (orderAC ++ orderBC).Nodup := by
    rw [List.nodup_append]
    exact ⟨hndAC, hndBC, fun x hx1 y hy2 hxy =>
      Finset.disjoint_left.mp hAC_BC ((hmemAC x).mp hx1) (hxy ▸ (hmemBC y).mp hy2)⟩
  have hmemAlive : ∀ p, p ∈ orderAC ++ orderBC ↔ p ∈ Alive := by
    intro p; rw [← hAlive_eq]; simp [hmemAC, hmemBC]
  have hndAll : (orderAC ++ orderBC ++ orderC).Nodup := by
    rw [List.nodup_append]
    refine ⟨hndAlive, hndC, fun x hx1 y hy2 hxy => ?_⟩
    have hxA : x ∈ Alive := (hmemAlive x).mp hx1
    simp [Alive, hxy ▸ (hmemC y).mp hy2] at hxA
  have hmemAll : ∀ p, p ∈ orderAC ++ orderBC ++ orderC := by
    intro p
    by_cases hpC : p ∈ C
    · exact List.mem_append_right _ ((hmemC p).mpr hpC)
    · exact List.mem_append_left _ ((hmemAlive p).mpr (by simp [Alive, hpC]))
  have hnotB_of_AM : ∀ q, q ∈ A ∪ Mset → q ∉ B := by
    intro q hq hB
    rcases Finset.mem_union.mp hq with hA | hM
    · exact Finset.disjoint_left.mp hAB hA hB
    · exact Finset.disjoint_left.mp hBM hB hM
  have hnotA_of_BM : ∀ q, q ∈ B ∪ Mset → q ∉ A := by
    intro q hq hA
    rcases Finset.mem_union.mp hq with hB | hM
    · exact Finset.disjoint_left.mp hAB hA hB
    · exact Finset.disjoint_left.mp hAM hA hM
  have hAM_iff_notB : ∀ q, q ∈ A ∪ Mset ↔ q ∉ B := by
    intro q
    refine ⟨hnotB_of_AM q, fun hnotB => ?_⟩
    have hq : q ∈ A ∪ B ∪ Mset := by rw [hpart]; exact Finset.mem_univ q
    rcases Finset.mem_union.mp hq with hAB' | hM
    · rcases Finset.mem_union.mp hAB' with hA | hB
      · exact Finset.mem_union_left _ hA
      · exact False.elim (hnotB hB)
    · exact Finset.mem_union_right _ hM
  have hBM_iff_notA : ∀ q, q ∈ B ∪ Mset ↔ q ∉ A := by
    intro q
    refine ⟨hnotA_of_BM q, fun hnotA => ?_⟩
    have hq : q ∈ A ∪ B ∪ Mset := by rw [hpart]; exact Finset.mem_univ q
    rcases Finset.mem_union.mp hq with hAB' | hM
    · rcases Finset.mem_union.mp hAB' with hA | hB
      · exact False.elim (hnotA hA)
      · exact Finset.mem_union_left _ hB
    · exact Finset.mem_union_right _ hM
  have hcnt_all : ∀ q,
      ((orderAC ++ orderBC ++ orderC).map TaskAction.tick).count (.tick q) = 1 := by
    intro q
    have hnd_tk : ((orderAC ++ orderBC ++ orderC).map TaskAction.tick).Nodup :=
      hndAll.map fun _ _ h => by injection h
    have hle1 := List.nodup_iff_count_le_one.mp hnd_tk (.tick q)
    have hpos : 0 < ((orderAC ++ orderBC ++ orderC).map TaskAction.tick).count (.tick q) :=
      List.count_pos_iff.mpr (List.mem_map.mpr ⟨q, hmemAll q, rfl⟩)
    omega
  have hnod_all : ∀ id, .deliver id ∉ (orderAC ++ orderBC ++ orderC).map TaskAction.tick := by
    intro id hm; obtain ⟨_, _, h⟩ := List.mem_map.mp hm; cases h
  let σ : Bool → TaskRun P V := fun decSide =>
    splicedRun π Δ I A B Mset C orderAC orderBC orderC
      keys1_r1 keys1_r2 keys2_r1 keys2_r2 p₁ p₂ decSide
  -- Round 1 (`t ≤ Δ`) is identical for both `decSide` values.
  have hR1 : ∀ decSide t, t ≤ Δ →
      (∀ q, ((σ decSide).stateBefore π t).proc q = (round1Local π q (I q) t).1) ∧
      (∀ q, (sentBy ((σ decSide).stateBefore π t).sent q).map Prod.snd =
        (round1Local π q (I q) t).2.1) ∧
      (∀ q, decsBy ((σ decSide).stateBefore π t).decisions q = (round1Local π q (I q) t).2.2) ∧
      ((σ decSide).stateBefore π t).crashed = ∅ ∧
      ((σ decSide).stateBefore π t).delivered = ∅ ∧
      (∀ k, k < t → π.ListEnabled k ((σ decSide).stateBefore π k) ((σ decSide).events k) ∧
        (∀ q, ((σ decSide).events k).count (.tick q) = 1)) ∧
      ((σ decSide).stateBefore π t = (σ false).stateBefore π t) := by
    intro decSide t
    induction t with
    | zero =>
      intro _
      refine ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, rfl, fun _ hk => by omega, rfl⟩
    | succ k ih =>
      intro hkΔ
      obtain ⟨hp, hs, hd, hcr, hdel, hen_prev, hsame⟩ := ih (by omega)
      have hev_of : ∀ b, (σ b).events k = (orderAC ++ orderBC ++ orderC).map TaskAction.tick := by
        intro b
        cases k with
        | zero => rfl
        | succ m =>
          change (splicedRec π Δ I A B Mset C orderAC orderBC orderC
            keys1_r1 keys1_r2 keys2_r1 keys2_r2 p₁ p₂ b (m + 1)).2 = _
          simp [splicedRec, show m + 1 < Δ by omega]
      have hev := hev_of decSide
      have htk := tickList_enabled π k ((σ decSide).stateBefore π k)
        (orderAC ++ orderBC ++ orderC) (fun _ _ => by simp [hcr])
      have hsame_next : (σ decSide).stateBefore π (k + 1) = (σ false).stateBefore π (k + 1) := by
        rw [TaskRun.stateBefore_succ, TaskRun.stateBefore_succ, hev, hev_of false, hsame]
      refine ⟨fun q => ?_, fun q => ?_, fun q => ?_, ?_, ?_, fun j hj => ?_, hsame_next⟩
      · have hst := stepList_tick_only_proc π k q (s := (σ decSide).stateBefore π k)
          (hev ▸ hnod_all) (hev ▸ hcnt_all q)
        rw [TaskRun.stateBefore_succ, hst.1, hp q]; rfl
      · have hst := stepList_tick_only_proc π k q (s := (σ decSide).stateBefore π k)
          (hev ▸ hnod_all) (hev ▸ hcnt_all q)
        rw [TaskRun.stateBefore_succ, hst.2.1, hp q, hs q]; rfl
      · have hst := stepList_tick_only_proc π k q (s := (σ decSide).stateBefore π k)
          (hev ▸ hnod_all) (hev ▸ hcnt_all q)
        rw [TaskRun.stateBefore_succ, hst.2.2, hp q, hd q]; rfl
      · rw [TaskRun.stateBefore_succ, hev, htk.2.1, hcr]
      · rw [TaskRun.stateBefore_succ, hev, htk.2.2, hdel]
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · exact hen_prev j hlt
        · exact ⟨hev ▸ htk.1, hev ▸ hcnt_all⟩
  -- Round 2 (`t = Δ` through `2 * Δ`).
  let keys1Choice : Bool → P → List (P × ℕ) := fun decSide q =>
    if q ∈ AC then keys1_r1 q
    else if q ∈ BC then keys1_r2 q
    else if decSide then (if q ∈ B ∪ Mset then keys1_r2 q else [])
    else (if q ∈ A ∪ Mset then keys1_r1 q else [])
  have hkeys_alive : ∀ q ∈ Alive, keys1Choice true q = keys1Choice false q := by
    intro q hq
    rw [← hAlive_eq, Finset.mem_union] at hq
    rcases hq with h1 | h2
    · simp [keys1Choice, h1]
    · simp [keys1Choice, h2, Finset.disjoint_right.mp hAC_BC h2]
  -- Shared properties of Round 2 per `decSide`, plus `sΔ_mid` for both sides.
  have hR2_core : ∀ decSide,
      let sΔ := (σ decSide).stateBefore π Δ
      let dsΔ := (orderAC ++ orderBC ++ orderC).flatMap fun q =>
        (resolveKeyIds sΔ.sent (keys1Choice decSide q)).map TaskAction.deliver
      let sΔ_mid := π.stepList Δ sΔ dsΔ
      (σ decSide).events Δ = dsΔ ++ (orderAC ++ orderBC ++ orderC).map TaskAction.tick ∧
      π.ListEnabled Δ sΔ dsΔ ∧
      sΔ_mid.crashed = ∅ ∧
      (∀ id ∈ sΔ_mid.delivered, id < sΔ_mid.sent.length) ∧
      (∀ t, t < 2 * Δ →
        π.ListEnabled t ((σ decSide).stateBefore π t) ((σ decSide).events t) ∧
        (∀ q, ((σ decSide).events t).count (.tick q) = 1)) ∧
      ((σ decSide).stateBefore π (2 * Δ)).crashed = ∅ ∧
      (∀ id ∈ ((σ decSide).stateBefore π (2 * Δ)).delivered,
        id < ((σ decSide).stateBefore π (2 * Δ)).sent.length) ∧
      (∀ q, (if decSide then q ∈ B ∪ Mset else q ∈ A ∪ Mset) →
        let rStar := if decSide then r₂ else r₁
        ((σ decSide).stateBefore π (2 * Δ)).proc q = (rStar.stateBefore π (2 * Δ)).proc q ∧
        (sentBy ((σ decSide).stateBefore π (2 * Δ)).sent q).map Prod.snd =
          (sentBy (rStar.stateBefore π (2 * Δ)).sent q).map Prod.snd ∧
        decsBy ((σ decSide).stateBefore π (2 * Δ)).decisions q =
          decsBy (rStar.stateBefore π (2 * Δ)).decisions q) ∧
      (∀ id pkt, ((σ decSide).stateBefore π (2 * Δ)).sent[id]? = some pkt →
        Δ ≤ pkt.sendTime → id ∉ ((σ decSide).stateBefore π (2 * Δ)).delivered) ∧
      (∀ k, k + 1 < Δ →
        (σ decSide).events (Δ + (k + 1)) = (orderAC ++ orderBC ++ orderC).map TaskAction.tick ∧
        ((σ decSide).stateBefore π (Δ + (k + 1))).crashed = ∅) ∧
      (∀ q ∈ orderC, (keys1Choice decSide q).Nodup ∧
        ∀ sj ∈ keys1Choice decSide q, ∃ id pkt,
          (sentBy sΔ.sent sj.1)[sj.2]? = some (id, pkt) ∧ pkt.pkt.dest = q) := by
    intro decSide
    obtain ⟨h1p, h1s, h1d, h1cr, h1del, h1en, _⟩ := hR1 decSide Δ (Nat.le_refl Δ)
    set sΔ := (σ decSide).stateBefore π Δ
    set dsΔ := (orderAC ++ orderBC ++ orderC).flatMap fun q =>
      (resolveKeyIds sΔ.sent (keys1Choice decSide q)).map TaskAction.deliver
    set sΔ_mid := π.stepList Δ sΔ dsΔ
    have hevΔ : (σ decSide).events Δ =
        dsΔ ++ (orderAC ++ orderBC ++ orderC).map TaskAction.tick := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hΔ)
      have heq : (σ decSide).events (m + 1) = (splicedRec π Δ I A B Mset C orderAC orderBC orderC
        keys1_r1 keys1_r2 keys2_r1 keys2_r2 p₁ p₂ decSide (m + 1)).2 := rfl
      dsimp only [splicedRec] at heq
      have hm' : m + 1 = Δ := hm.symm
      simp only [hm', Nat.lt_irrefl, ↓reduceIte] at heq
      have hsΔ_eq : sΔ = π.stepList m
          (splicedRec π Δ I A B Mset C orderAC orderBC orderC
            keys1_r1 keys1_r2 keys2_r1 keys2_r2 p₁ p₂ decSide m).1
          (splicedRec π Δ I A B Mset C orderAC orderBC orderC
            keys1_r1 keys1_r2 keys2_r1 keys2_r2 p₁ p₂ decSide m).2 := by
        dsimp only [sΔ]; conv_lhs => rw [hm]
        rw [TaskRun.stateBefore_succ, splicedRun_stateBefore]; rfl
      rw [← hsΔ_eq] at heq
      rw [heq]
      dsimp only [dsΔ]
      rw [List.flatMap_append, List.flatMap_append]
      apply congrArg (· ++ List.map TaskAction.tick (orderAC ++ orderBC ++ orderC))
      apply congrArg₂ (· ++ ·)
      · apply congrArg₂ (· ++ ·)
        · apply list_flatMap_congr; intro q hq
          simp [keys1Choice, (hmemAC q).mp hq]
        · apply list_flatMap_congr; intro q hq
          have hqBC := (hmemBC q).mp hq
          simp [keys1Choice, hqBC, Finset.disjoint_right.mp hAC_BC hqBC]
      · apply list_flatMap_congr; intro q hq
        have hqC := (hmemC q).mp hq
        simp [keys1Choice, show q ∉ AC by simp [AC, hqC], show q ∉ BC by simp [BC, hqC]]
    have hnd_k : ∀ q ∈ orderAC ++ orderBC ++ orderC, (keys1Choice decSide q).Nodup := by
      intro q _
      dsimp only [keys1Choice]
      by_cases h1 : q ∈ AC
      · simp only [h1, ↓reduceIte]
        exact (hk1_r1 q (hnotB_of_AM q (Finset.mem_union_left _ (Finset.sdiff_subset h1)))).1
      · simp only [h1, ↓reduceIte]
        by_cases h2 : q ∈ BC
        · simp only [h2, ↓reduceIte]
          exact (hk1_r2 q (hnotA_of_BM q (Finset.mem_union_left _ (Finset.sdiff_subset h2)))).1
        · simp only [h2, ↓reduceIte]
          cases decSide <;> simp only [Bool.false_eq_true, ↓reduceIte]
          · split
            · rename_i hAM'; exact (hk1_r1 q (hnotB_of_AM q hAM')).1
            · exact List.nodup_nil
          · split
            · rename_i hBM'; exact (hk1_r2 q (hnotA_of_BM q hBM')).1
            · exact List.nodup_nil
    have hok_k : ∀ q ∈ orderAC ++ orderBC ++ orderC, ∀ sj ∈ keys1Choice decSide q,
        ∃ id pkt, (sentBy sΔ.sent sj.1)[sj.2]? = some (id, pkt) ∧
          pkt.pkt.dest = q ∧ id ∉ sΔ.delivered := by
      intro q _ sj hsj
      have hfrom_r1 : ∀ (hnotB : q ∉ B), sj ∈ keys1_r1 q →
          ∃ id pkt, (sentBy sΔ.sent sj.1)[sj.2]? = some (id, pkt) ∧
            pkt.pkt.dest = q ∧ id ∉ sΔ.delivered := by
        intro hnotB hsj1
        obtain ⟨_, pkt, hpkt, hdest, _⟩ := (hk1_r1 q hnotB).2 sj hsj1
        rw [hr₁_inp, ← h1s sj.1, List.getElem?_map] at hpkt
        cases hby : (sentBy sΔ.sent sj.1)[sj.2]? with
        | none => rw [hby] at hpkt; cases hpkt
        | some ip =>
          rw [hby] at hpkt; injection hpkt with hpkt_eq
          exact ⟨ip.1, pkt, congrArg some (Prod.ext rfl hpkt_eq), hdest, by simp [h1del]⟩
      have hfrom_r2 : ∀ (hnotA : q ∉ A), sj ∈ keys1_r2 q →
          ∃ id pkt, (sentBy sΔ.sent sj.1)[sj.2]? = some (id, pkt) ∧
            pkt.pkt.dest = q ∧ id ∉ sΔ.delivered := by
        intro hnotA hsj2
        obtain ⟨_, pkt, hpkt, hdest, _⟩ := (hk1_r2 q hnotA).2 sj hsj2
        rw [hr₂_inp, ← h1s sj.1, List.getElem?_map] at hpkt
        cases hby : (sentBy sΔ.sent sj.1)[sj.2]? with
        | none => rw [hby] at hpkt; cases hpkt
        | some ip =>
          rw [hby] at hpkt; injection hpkt with hpkt_eq
          exact ⟨ip.1, pkt, congrArg some (Prod.ext rfl hpkt_eq), hdest, by simp [h1del]⟩
      dsimp only [keys1Choice] at hsj
      by_cases h1 : q ∈ AC
      · simp only [h1, ↓reduceIte] at hsj
        exact hfrom_r1 (hnotB_of_AM q (Finset.mem_union_left _ (Finset.sdiff_subset h1))) hsj
      · simp only [h1, ↓reduceIte] at hsj
        by_cases h2 : q ∈ BC
        · simp only [h2, ↓reduceIte] at hsj
          exact hfrom_r2 (hnotA_of_BM q (Finset.mem_union_left _ (Finset.sdiff_subset h2))) hsj
        · simp only [h2, ↓reduceIte] at hsj
          cases decSide <;> simp only [Bool.false_eq_true, ↓reduceIte] at hsj
          · split at hsj
            · rename_i hAM'; exact hfrom_r1 (hnotB_of_AM q hAM') hsj
            · cases hsj
          · split at hsj
            · rename_i hBM'; exact hfrom_r2 (hnotA_of_BM q hBM') hsj
            · cases hsj
    have hrepΔ := replayKeys_over_list π Δ sΔ (orderAC ++ orderBC ++ orderC) (keys1Choice decSide)
      hndAll (fun _ _ => by simp [h1cr]) hnd_k hok_k
    have htkΔ := tickList_enabled π Δ sΔ_mid (orderAC ++ orderBC ++ orderC)
      (fun _ _ => by rw [hrepΔ.2.2.2.1, h1cr]; simp)
    have hres_eq : ∀ q, resolveKeyPkts sΔ.sent (keys1Choice decSide q) =
        (keys1Choice decSide q).filterMap fun sj => (round1Local π sj.1 (I sj.1) Δ).2.1[sj.2]? := by
      intro q; apply list_filterMap_congr; intro sj _
      rw [← h1s sj.1, List.getElem?_map]
    have hsΔ_st : ∀ (id : ℕ) (pkt : TimedPacket P M),
        sΔ.sent[id]? = some pkt → pkt.sendTime < Δ := by
      intro id pkt hget
      obtain ⟨j, hj⟩ := sentBy_find_of_getElem? hget
      have hmem_m : pkt ∈ (sentBy sΔ.sent pkt.pkt.src).map Prod.snd :=
        List.mem_map.mpr ⟨(id, pkt), List.mem_of_getElem? hj, rfl⟩
      rw [h1s pkt.pkt.src] at hmem_m
      have hrl_st : ∀ k (q : P), ∀ p' ∈ (round1Local π q (I q) k).2.1, p'.sendTime < k := by
        intro k q
        induction k with
        | zero => intro _ h; cases h
        | succ n ihn =>
          intro p' hp'
          simp only [round1Local_succ] at hp'
          rcases List.mem_append.mp hp' with h1 | h2
          · exact Nat.lt_succ_of_lt (ihn p' h1)
          · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h2; exact Nat.lt_succ_self n
      exact hrl_st Δ pkt.pkt.src pkt hmem_m
    have hsΔ_mid_del_lt : ∀ id ∈ sΔ_mid.delivered, id < sΔ.sent.length := by
      intro id hid
      rw [hrepΔ.2.2.2.2 id] at hid
      rcases hid with h1 | ⟨q, hq, h2⟩
      · simp [h1del] at h1
      · rw [resolveKeyIds_eq, List.mem_filterMap] at h2
        obtain ⟨sj, hsj, hmap⟩ := h2
        obtain ⟨id', _, hby', _, _⟩ := hok_k q hq sj hsj
        rw [hby'] at hmap; simp only [Option.map_some, Option.some.injEq] at hmap
        subst hmap
        have hget := (sentBy_getElem?_spec hby').1
        by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget; cases hget
    have hR2_go : ∀ m, m + 1 ≤ Δ →
        (∀ t, t < Δ + (m + 1) →
          π.ListEnabled t ((σ decSide).stateBefore π t) ((σ decSide).events t) ∧
          (∀ q, ((σ decSide).events t).count (.tick q) = 1)) ∧
        ((σ decSide).stateBefore π (Δ + (m + 1))).crashed = ∅ ∧
        ((σ decSide).stateBefore π (Δ + (m + 1))).delivered = sΔ_mid.delivered ∧
        (∀ q,
          let loc1 := round1Local π q (I q) Δ
          let locR := recvListLocal π q Δ loc1 ((keys1Choice decSide q).filterMap fun sj =>
            (round1Local π sj.1 (I sj.1) Δ).2.1[sj.2]?)
          let locM := tickRangeLocal π q Δ (m + 1) locR
          ((σ decSide).stateBefore π (Δ + (m + 1))).proc q = locM.1 ∧
          (sentBy ((σ decSide).stateBefore π (Δ + (m + 1))).sent q).map Prod.snd = locM.2.1 ∧
          decsBy ((σ decSide).stateBefore π (Δ + (m + 1))).decisions q = locM.2.2) ∧
        (∀ id ∈ ((σ decSide).stateBefore π (Δ + (m + 1))).delivered, id < sΔ.sent.length) := by
      intro m
      induction m with
      | zero =>
        intro _
        have hcntΔ : ∀ q, ((σ decSide).events Δ).count (.tick q) = 1 := by
          intro q; rw [hevΔ, List.count_append]
          have hd0 : dsΔ.count (.tick q) = 0 := by
            rw [List.count_eq_zero]; intro hm
            rw [List.mem_flatMap] at hm; obtain ⟨_, _, hm'⟩ := hm
            obtain ⟨_, _, h⟩ := List.mem_map.mp hm'; cases h
          rw [hd0, Nat.zero_add]; exact hcnt_all q
        refine ⟨fun t ht => ?_, ?_, ?_, fun q => ?_, ?_⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
          · exact h1en t hlt
          · exact ⟨by rw [hevΔ, TaskProtocol.listEnabled_append]; exact ⟨hrepΔ.1, htkΔ.1⟩, hcntΔ⟩
        · rw [TaskRun.stateBefore_succ, hevΔ, TaskProtocol.stepList_append,
            htkΔ.2.1, hrepΔ.2.2.2.1, h1cr]
        · rw [TaskRun.stateBefore_succ, hevΔ, TaskProtocol.stepList_append, htkΔ.2.2]
        · have hstep := stepList_tick_only_proc π Δ q (s := sΔ_mid) hnod_all (hcnt_all q)
          obtain ⟨hq1, hq2, hq3⟩ := hrepΔ.2.1 q (hmemAll q)
          rw [TaskRun.stateBefore_succ, hevΔ, TaskProtocol.stepList_append]
          refine ⟨?_, ?_, ?_⟩
          · rw [hstep.1, hq1, h1p q, h1s q, h1d q, hres_eq q]; rfl
          · rw [hstep.2.1, hq2, hq1, h1p q, h1s q, h1d q, hres_eq q]; rfl
          · rw [hstep.2.2, hq3, hq1, h1p q, h1s q, h1d q, hres_eq q]; rfl
        · rw [TaskRun.stateBefore_succ, hevΔ, TaskProtocol.stepList_append, htkΔ.2.2]
          exact hsΔ_mid_del_lt
      | succ k ih =>
        intro hkΔ
        obtain ⟨hen_k, hcr_k, hdel_k, hloc_k, _⟩ := ih (by omega)
        have hev_k : (σ decSide).events (Δ + (k + 1)) =
            (orderAC ++ orderBC ++ orderC).map TaskAction.tick := by
          change (splicedRec π Δ I A B Mset C orderAC orderBC orderC
            keys1_r1 keys1_r2 keys2_r1 keys2_r2 p₁ p₂ decSide (Δ + k + 1)).2 = _
          simp [splicedRec, show ¬ (Δ + k + 1 < Δ) by omega,
            show ¬ (Δ + k + 1 = Δ) by omega, show Δ + k + 1 < 2 * Δ by omega]
        have htk_k := tickList_enabled π (Δ + (k + 1)) ((σ decSide).stateBefore π (Δ + (k + 1)))
          (orderAC ++ orderBC ++ orderC) (fun _ _ => by simp [hcr_k])
        rw [show Δ + (k + 1 + 1) = (Δ + (k + 1)) + 1 by omega]
        refine ⟨fun t ht => ?_, ?_, ?_, fun q => ?_, ?_⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
          · exact hen_k t hlt
          · exact ⟨hev_k ▸ htk_k.1, hev_k ▸ hcnt_all⟩
        · rw [TaskRun.stateBefore_succ, hev_k, htk_k.2.1, hcr_k]
        · rw [TaskRun.stateBefore_succ, hev_k, htk_k.2.2, hdel_k]
        · have hstep := stepList_tick_only_proc π (Δ + (k + 1)) q
            (s := (σ decSide).stateBefore π (Δ + (k + 1)))
            (hev_k ▸ hnod_all) (hev_k ▸ hcnt_all q)
          obtain ⟨hq1, hq2, hq3⟩ := hloc_k q
          rw [TaskRun.stateBefore_succ]
          refine ⟨hstep.1.trans (by simp [tickRangeLocal_succ, hq1]),
            hstep.2.1.trans (by simp [tickRangeLocal_succ, hq1, hq2]),
            hstep.2.2.trans (by simp [tickRangeLocal_succ, hq1, hq3])⟩
        · rw [TaskRun.stateBefore_succ, hev_k, htk_k.2.2, hdel_k]
          exact hsΔ_mid_del_lt
    have hR2_end := hR2_go (Δ - 1) (by omega)
    have hΔ1 : Δ - 1 + 1 = Δ := by omega
    rw [hΔ1, show Δ + Δ = 2 * Δ by omega] at hR2_end
    obtain ⟨hen2Δ, hcr2Δ, _, hloc2Δ, hdel_lt_sΔ⟩ := hR2_end
    have hpre_sΔ : sΔ.sent <+: ((σ decSide).stateBefore π (2 * Δ)).sent :=
      TaskRun.stateBefore_sent_prefix_mono π (σ decSide) (by omega)
    refine ⟨hevΔ, hrepΔ.1, hrepΔ.2.2.2.1.trans h1cr,
      stepList_delivered_lt π Δ hrepΔ.1 (by simp [h1del]),
      hen2Δ, hcr2Δ,
      fun id hid => Nat.lt_of_lt_of_le (hdel_lt_sΔ id hid) (List.IsPrefix.length_le hpre_sΔ),
      ?_, ?_, ?_, ?_⟩
    · intro q hq
      cases decSide with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hq ⊢
        have hnotB := hnotB_of_AM q hq
        have hnotBC : q ∉ BC := fun h => hnotB (Finset.sdiff_subset h)
        have h1 := hloc2Δ q
        have h2 := hr2_r1 q hnotB
        rw [hr₁_inp] at h2
        have hkc : keys1Choice false q = keys1_r1 q := by
          dsimp only [keys1Choice]; by_cases hAC' : q ∈ AC <;> simp [hAC', hnotBC, hq]
        rw [hkc] at h1
        exact ⟨h1.1.trans h2.1.symm, h1.2.1.trans h2.2.1.symm, h1.2.2.trans h2.2.2.symm⟩
      | true =>
        simp only [↓reduceIte] at hq ⊢
        have hnotA := hnotA_of_BM q hq
        have hnotAC : q ∉ AC := fun h => hnotA (Finset.sdiff_subset h)
        have h1 := hloc2Δ q
        have h2 := hr2_r2 q hnotA
        rw [hr₂_inp] at h2
        have hkc : keys1Choice true q = keys1_r2 q := by
          dsimp only [keys1Choice]; by_cases hBC' : q ∈ BC <;> simp [hnotAC, hBC', hq]
        rw [hkc] at h1
        exact ⟨h1.1.trans h2.1.symm, h1.2.1.trans h2.2.1.symm, h1.2.2.trans h2.2.2.symm⟩
    · intro id pkt hget hgeΔ hid
      have hlt_sΔ := hdel_lt_sΔ id hid
      have hget_sΔ : sΔ.sent[id]? = some pkt := by
        obtain ⟨t, ht⟩ := hpre_sΔ
        rw [← ht, List.getElem?_append_left hlt_sΔ] at hget
        exact hget
      have hltΔ := hsΔ_st id pkt hget_sΔ
      omega
    · intro k hk
      refine ⟨?_, (hR2_go k (by omega)).2.1⟩
      change (splicedRec π Δ I A B Mset C orderAC orderBC orderC
        keys1_r1 keys1_r2 keys2_r1 keys2_r2 p₁ p₂ decSide (Δ + k + 1)).2 = _
      simp [splicedRec, show ¬ (Δ + k + 1 < Δ) by omega,
        show ¬ (Δ + k + 1 = Δ) by omega, show Δ + k + 1 < 2 * Δ by omega]
    · intro q hq
      exact ⟨hnd_k q (List.mem_append_right _ hq), fun sj hsj => by
        obtain ⟨id, pkt, hby, hdest, _⟩ := hok_k q (List.mem_append_right _ hq) sj hsj
        exact ⟨id, pkt, hby, hdest⟩⟩
  -- Prove `AliveAgree Alive ((σ true).stateBefore π (2 * Δ)) ((σ false).stateBefore π (2 * Δ))`.
  have halive_2Δ : AliveAgree Alive ((σ true).stateBefore π (2 * Δ))
      ((σ false).stateBefore π (2 * Δ)) := by
    have hsame_sΔ : (σ true).stateBefore π Δ = (σ false).stateBefore π Δ :=
      (hR1 true Δ (Nat.le_refl Δ)).2.2.2.2.2.2
    set sΔ := (σ true).stateBefore π Δ
    have h1del : sΔ.delivered = ∅ := (hR1 true Δ (Nat.le_refl Δ)).2.2.2.2.1
    have hR2t := hR2_core true
    have hR2f := hR2_core false
    let dsAlive : List (TaskAction P) := (orderAC ++ orderBC).flatMap fun q =>
      (resolveKeyIds sΔ.sent (keys1Choice false q)).map TaskAction.deliver
    have hdsAlive_eq : ((orderAC ++ orderBC).flatMap fun q =>
        (resolveKeyIds sΔ.sent (keys1Choice true q)).map TaskAction.deliver) = dsAlive :=
      list_flatMap_congr fun q hq => by rw [hkeys_alive q ((hmemAlive q).mp hq)]
    set u0 := π.stepList Δ sΔ dsAlive
    let actsC : Bool → List (TaskAction P) := fun b =>
      orderC.flatMap fun q => (resolveKeyIds sΔ.sent (keys1Choice b q)).map TaskAction.deliver
    have hsplit_t := (TaskProtocol.listEnabled_append (π := π)).mp (by
      have h := hR2t.2.1; rw [List.flatMap_append, hdsAlive_eq] at h; exact h)
    have hsplit_f := (TaskProtocol.listEnabled_append (π := π)).mp (by
      have h := hR2f.2.1
      rw [← hsame_sΔ, List.flatMap_append] at h; exact h)
    have hlu0 : ∀ id ∈ u0.delivered, id < u0.sent.length :=
      stepList_delivered_lt π Δ hsplit_f.1 (by simp [h1del])
    have hkeep_C : ∀ b, π.ListEnabled Δ u0 (actsC b) →
        (∀ q ∈ Alive, (π.stepList Δ u0 (actsC b)).proc q = u0.proc q) ∧
        (∀ q ∈ Alive, decsBy (π.stepList Δ u0 (actsC b)).decisions q = decsBy u0.decisions q) ∧
        pendingAlivePkts (π.stepList Δ u0 (actsC b)) Alive = pendingAlivePkts u0 Alive := by
      intro b henC
      have hC_ok : ∀ q ∈ orderC, ∀ sj ∈ keys1Choice b q,
          ∃ id pkt, (sentBy sΔ.sent sj.1)[sj.2]? = some (id, pkt) ∧ pkt.pkt.dest = q := by
        cases b with
        | true => exact fun q hq => (hR2t.2.2.2.2.2.2.2.2.2.2 q hq).2
        | false =>
          intro q hq sj hsj
          have h := (hR2f.2.2.2.2.2.2.2.2.2.2 q hq).2 sj hsj
          rw [← hsame_sΔ] at h; exact h
      exact stepList_outside_preserves π Alive Δ u0 (actsC b) henC hlu0 (fun a ha => by
        rw [List.mem_flatMap] at ha; obtain ⟨q, hqC, ha'⟩ := ha
        obtain ⟨id, hid, rfl⟩ := List.mem_map.mp ha'
        rw [resolveKeyIds_eq, List.mem_filterMap] at hid
        obtain ⟨sj, hsj, hmap⟩ := hid
        obtain ⟨id', pkt', hby', hdest'⟩ := hC_ok q hqC sj hsj
        rw [hby'] at hmap; simp only [Option.map_some, Option.some.injEq] at hmap
        subst hmap
        exact ⟨pkt', list_prefix_getElem?_eq_some (π.stepList_sent_prefix Δ sΔ dsAlive)
          (sentBy_getElem?_spec hby').1, by simp [Alive, hdest', (hmemC q).mp hqC]⟩)
    have hCt := hkeep_C true hsplit_t.2
    have hCf' := hkeep_C false hsplit_f.2
    set sΔ_mid_t := π.stepList Δ sΔ ((orderAC ++ orderBC ++ orderC).flatMap fun q =>
      (resolveKeyIds sΔ.sent (keys1Choice true q)).map TaskAction.deliver)
    set sΔ_mid_f := π.stepList Δ ((σ false).stateBefore π Δ)
      ((orderAC ++ orderBC ++ orderC).flatMap fun q =>
        (resolveKeyIds ((σ false).stateBefore π Δ).sent (keys1Choice false q)).map
          TaskAction.deliver)
    have hmt_eq : sΔ_mid_t = π.stepList Δ u0 (actsC true) := by
      dsimp only [sΔ_mid_t, u0, actsC]; rw [List.flatMap_append, TaskProtocol.stepList_append,
        hdsAlive_eq]
    have hmf_eq : sΔ_mid_f = π.stepList Δ u0 (actsC false) := by
      dsimp only [sΔ_mid_f, u0, actsC]
      rw [← hsame_sΔ, List.flatMap_append, TaskProtocol.stepList_append]
    have hag_mid : AliveAgree Alive sΔ_mid_t sΔ_mid_f := {
      proc_eq := fun q hq => by rw [hmt_eq, hmf_eq, hCt.1 q hq, hCf'.1 q hq]
      decs_eq := fun q hq => by rw [hmt_eq, hmf_eq, hCt.2.1 q hq, hCf'.2.1 q hq]
      pending_eq := by rw [hmt_eq, hmf_eq, hCt.2.2, hCf'.2.2]
      crashed_disj₁ := fun _ _ => by rw [hR2t.2.2.1]; simp
      crashed_disj₂ := fun _ _ => by rw [hR2f.2.2.1]; simp }
    have htick_all_agree : ∀ (t : ℕ) (w₁ w₂ : TaskState P S M V),
        AliveAgree Alive w₁ w₂ →
        (∀ id ∈ w₁.delivered, id < w₁.sent.length) →
        (∀ id ∈ w₂.delivered, id < w₂.sent.length) →
        w₁.crashed = ∅ → w₂.crashed = ∅ →
        AliveAgree Alive
          (π.stepList t w₁ ((orderAC ++ orderBC ++ orderC).map TaskAction.tick))
          (π.stepList t w₂ ((orderAC ++ orderBC ++ orderC).map TaskAction.tick)) := by
      intro t w₁ w₂ hag hlw₁ hlw₂ hcr₁ hcr₂
      rw [List.map_append, TaskProtocol.stepList_append, TaskProtocol.stepList_append]
      have h1 := tickAlive_agree π Alive t (orderAC ++ orderBC)
        (fun q hq => (hmemAlive q).mp hq) hag hlw₁ hlw₂
      have htk1 := tickList_enabled π t w₁ (orderAC ++ orderBC) (fun _ _ => by simp [hcr₁])
      have htk2 := tickList_enabled π t w₂ (orderAC ++ orderBC) (fun _ _ => by simp [hcr₂])
      have hlw₁' := stepList_delivered_lt π t htk1.1 hlw₁
      have hlw₂' := stepList_delivered_lt π t htk2.1 hlw₂
      have htkC1 := tickList_enabled π t _ orderC (fun _ _ => by rw [htk1.2.1, hcr₁]; simp)
      have htkC2 := tickList_enabled π t _ orderC (fun _ _ => by rw [htk2.2.1, hcr₂]; simp)
      have hC1 := stepList_outside_preserves π Alive t _ (orderC.map TaskAction.tick) htkC1.1 hlw₁'
        (fun a ha => by obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha; simp [Alive, (hmemC q).mp hq])
      have hC2 := stepList_outside_preserves π Alive t _ (orderC.map TaskAction.tick) htkC2.1 hlw₂'
        (fun a ha => by obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha; simp [Alive, (hmemC q).mp hq])
      exact {
        proc_eq := fun q hq => (hC1.1 q hq).trans ((h1.proc_eq q hq).trans (hC2.1 q hq).symm)
        decs_eq := fun q hq => (hC1.2.1 q hq).trans ((h1.decs_eq q hq).trans (hC2.2.1 q hq).symm)
        pending_eq := hC1.2.2.trans (h1.pending_eq.trans hC2.2.2.symm)
        crashed_disj₁ := fun _ _ => by rw [htkC1.2.1, htk1.2.1, hcr₁]; simp
        crashed_disj₂ := fun _ _ => by rw [htkC2.2.1, htk2.2.1, hcr₂]; simp }
    have hag_ind : ∀ m, m + 1 ≤ Δ →
        AliveAgree Alive ((σ true).stateBefore π (Δ + (m + 1)))
          ((σ false).stateBefore π (Δ + (m + 1))) ∧
        (∀ id ∈ ((σ true).stateBefore π (Δ + (m + 1))).delivered,
          id < ((σ true).stateBefore π (Δ + (m + 1))).sent.length) ∧
        (∀ id ∈ ((σ false).stateBefore π (Δ + (m + 1))).delivered,
          id < ((σ false).stateBefore π (Δ + (m + 1))).sent.length) := by
      intro m
      induction m with
      | zero =>
        intro _
        have htk_t := (tickList_enabled π Δ sΔ_mid_t (orderAC ++ orderBC ++ orderC)
          (fun _ _ => by rw [hR2t.2.2.1]; simp)).1
        have htk_f := (tickList_enabled π Δ sΔ_mid_f (orderAC ++ orderBC ++ orderC)
          (fun _ _ => by rw [hR2f.2.2.1]; simp)).1
        rw [TaskRun.stateBefore_succ, TaskRun.stateBefore_succ, hR2t.1, hR2f.1,
          TaskProtocol.stepList_append, TaskProtocol.stepList_append]
        exact ⟨htick_all_agree Δ sΔ_mid_t sΔ_mid_f hag_mid hR2t.2.2.2.1 hR2f.2.2.2.1
            hR2t.2.2.1 hR2f.2.2.1,
          stepList_delivered_lt π Δ htk_t hR2t.2.2.2.1,
          stepList_delivered_lt π Δ htk_f hR2f.2.2.2.1⟩
      | succ k ihk =>
        intro hkΔ
        obtain ⟨hagk, hlt1k, hlt2k⟩ := ihk (by omega)
        obtain ⟨hev_t, hcr_t⟩ := hR2t.2.2.2.2.2.2.2.2.2.1 k (by omega)
        obtain ⟨hev_f, hcr_f⟩ := hR2f.2.2.2.2.2.2.2.2.2.1 k (by omega)
        rw [show Δ + (k + 1 + 1) = (Δ + (k + 1)) + 1 by omega,
          TaskRun.stateBefore_succ, TaskRun.stateBefore_succ, hev_t, hev_f]
        have htk_t := (tickList_enabled π (Δ + (k + 1))
          ((σ true).stateBefore π (Δ + (k + 1))) (orderAC ++ orderBC ++ orderC)
          (fun _ _ => by rw [hcr_t]; simp)).1
        have htk_f := (tickList_enabled π (Δ + (k + 1))
          ((σ false).stateBefore π (Δ + (k + 1))) (orderAC ++ orderBC ++ orderC)
          (fun _ _ => by rw [hcr_f]; simp)).1
        exact ⟨htick_all_agree (Δ + (k + 1)) _ _ hagk hlt1k hlt2k hcr_t hcr_f,
          stepList_delivered_lt π _ htk_t hlt1k,
          stepList_delivered_lt π _ htk_f hlt2k⟩
    have hfin := (hag_ind (Δ - 1) (by omega)).1
    rw [show Δ + (Δ - 1 + 1) = 2 * Δ by omega] at hfin
    exact hfin
  -- Analyze `preDec` and `sMid` at `t = 2 * Δ` uniformly for each `decSide`.
  let preDecOf : Bool → List (TaskAction P) := fun decSide =>
    let s2Δ := (σ decSide).stateBefore π (2 * Δ)
    let pStar := if decSide then p₂ else p₁
    let ks2 := if decSide then keys2_r2 p₂ else keys2_r1 p₁
    (resolveKeyIds s2Δ.sent ks2).map TaskAction.deliver ++ [.tick pStar] ++ crashList orderC
  let sMidOf : Bool → TaskState P S M V := fun decSide =>
    π.stepList (2 * Δ) ((σ decSide).stateBefore π (2 * Δ)) (preDecOf decSide)
  have hMid : ∀ decSide,
      let s2Δ := (σ decSide).stateBefore π (2 * Δ)
      let pStar := if decSide then p₂ else p₁
      let vStar := if decSide then v₂ else v₁
      let sMid := sMidOf decSide
      π.ListEnabled (2 * Δ) s2Δ (preDecOf decSide) ∧
      sMid.crashed = C ∧
      (pStar, vStar) ∈ sMid.decisions ∧
      (∀ q ∈ Alive, sMid.proc q = s2Δ.proc q) ∧
      (∀ q ∈ Alive, decsBy sMid.decisions q = decsBy s2Δ.decisions q) ∧
      pendingAlivePkts sMid Alive = pendingAlivePkts s2Δ Alive ∧
      (∀ id ∈ sMid.delivered, id < sMid.sent.length) ∧
      (σ decSide).events (2 * Δ) =
        preDecOf decSide ++ canonicalSyncEvents Alive (orderAC ++ orderBC) sMid := by
    intro decSide
    have hR2 := hR2_core decSide
    have hcr2Δ := hR2.2.2.2.2.2.1
    have hdel_lt_2Δ := hR2.2.2.2.2.2.2.1
    have hmatch_star := hR2.2.2.2.2.2.2.2.1
    have hround2_notd := hR2.2.2.2.2.2.2.2.2.1
    set s2Δ := (σ decSide).stateBefore π (2 * Δ)
    let pStar := if decSide then p₂ else p₁
    let vStar := if decSide then v₂ else v₁
    let ks2 := if decSide then keys2_r2 p₂ else keys2_r1 p₁
    let rStar := if decSide then r₂ else r₁
    have hpStar_C : pStar ∈ C := by cases decSide <;> assumption
    have hpStar_side : (if decSide then pStar ∈ B ∪ Mset else pStar ∈ A ∪ Mset) := by
      cases decSide <;> assumption
    have hks2_props : ks2.Nodup ∧
        (∀ sj ∈ ks2, ∃ id pkt, (sentBy s2Δ.sent sj.1)[sj.2]? = some (id, pkt) ∧
          pkt.pkt.dest = pStar ∧ id ∉ s2Δ.delivered) ∧
        resolveKeyPkts s2Δ.sent ks2 =
          resolveKeyPkts (rStar.stateBefore π (2 * Δ)).sent ks2 ∧
        (let loc2 := ((rStar.stateBefore π (2 * Δ)).proc pStar,
            (sentBy (rStar.stateBefore π (2 * Δ)).sent pStar).map Prod.snd,
            decsBy (rStar.stateBefore π (2 * Δ)).decisions pStar)
         let loc2R := recvListLocal π pStar (2 * Δ) loc2
            (resolveKeyPkts (rStar.stateBefore π (2 * Δ)).sent ks2)
         let out2 := π.onTick pStar (2 * Δ) loc2R.1
         decsBy (rStar.stateAfter π (2 * Δ)).decisions pStar =
            loc2R.2.2 ++ match out2.decideVal with | none => [] | some w => [w]) := by
      cases decSide with
      | false =>
        obtain ⟨hnd, hok, hdec_eq⟩ := hk2_r1 p₁ (hnotB_of_AM p₁ hp₁_AM)
        refine ⟨hnd, ?_, ?_, hdec_eq⟩
        · intro sj hsj
          obtain ⟨hsrc_notB, _, pkt_r, hby_r, hdest_r, hgeΔ, _⟩ := hok sj hsj
          have hms := (hmatch_star sj.1 ((hAM_iff_notB sj.1).mpr hsrc_notB)).2.1
          simp only [Bool.false_eq_true, ↓reduceIte] at hms
          have hmap : ((sentBy s2Δ.sent sj.1).map Prod.snd)[sj.2]? = some pkt_r := by
            rw [hms, List.getElem?_map, hby_r]; rfl
          rw [List.getElem?_map] at hmap
          cases hby : (sentBy s2Δ.sent sj.1)[sj.2]? with
          | none => rw [hby] at hmap; cases hmap
          | some ip =>
            rw [hby] at hmap; injection hmap with hp_eq
            have hby' : (sentBy s2Δ.sent sj.1)[sj.2]? = some (ip.1, pkt_r) :=
              hby.trans (congrArg some (Prod.ext rfl hp_eq))
            exact ⟨ip.1, pkt_r, congrArg some (Prod.ext rfl hp_eq), hdest_r,
              hround2_notd ip.1 pkt_r (sentBy_getElem?_spec hby').1 hgeΔ⟩
        · apply list_filterMap_congr; intro sj hsj
          obtain ⟨hsrc_notB, _, _, _, _, _, _⟩ := hok sj hsj
          have hms := (hmatch_star sj.1 ((hAM_iff_notB sj.1).mpr hsrc_notB)).2.1
          simp only [rStar, Bool.false_eq_true, ↓reduceIte] at hms ⊢
          rw [← List.getElem?_map, hms, List.getElem?_map]
      | true =>
        obtain ⟨hnd, hok, hdec_eq⟩ := hk2_r2 p₂ (hnotA_of_BM p₂ hp₂_BM)
        refine ⟨hnd, ?_, ?_, hdec_eq⟩
        · intro sj hsj
          obtain ⟨hsrc_notA, _, pkt_r, hby_r, hdest_r, hgeΔ, _⟩ := hok sj hsj
          have hms := (hmatch_star sj.1 ((hBM_iff_notA sj.1).mpr hsrc_notA)).2.1
          simp only [↓reduceIte] at hms
          have hmap : ((sentBy s2Δ.sent sj.1).map Prod.snd)[sj.2]? = some pkt_r := by
            rw [hms, List.getElem?_map, hby_r]; rfl
          rw [List.getElem?_map] at hmap
          cases hby : (sentBy s2Δ.sent sj.1)[sj.2]? with
          | none => rw [hby] at hmap; cases hmap
          | some ip =>
            rw [hby] at hmap; injection hmap with hp_eq
            have hby' : (sentBy s2Δ.sent sj.1)[sj.2]? = some (ip.1, pkt_r) :=
              hby.trans (congrArg some (Prod.ext rfl hp_eq))
            exact ⟨ip.1, pkt_r, congrArg some (Prod.ext rfl hp_eq), hdest_r,
              hround2_notd ip.1 pkt_r (sentBy_getElem?_spec hby').1 hgeΔ⟩
        · apply list_filterMap_congr; intro sj hsj
          obtain ⟨hsrc_notA, _, _, _, _, _, _⟩ := hok sj hsj
          have hms := (hmatch_star sj.1 ((hBM_iff_notA sj.1).mpr hsrc_notA)).2.1
          simp only [rStar, ↓reduceIte] at hms ⊢
          rw [← List.getElem?_map, hms, List.getElem?_map]
    have hrep2 := replayKeys_at_proc π (2 * Δ) pStar s2Δ ks2 hks2_props.1
      (by simp [hcr2Δ]) hks2_props.2.1
    set s2a := π.stepList (2 * Δ) s2Δ ((resolveKeyIds s2Δ.sent ks2).map TaskAction.deliver)
    set s2b := π.stepAction (2 * Δ) s2a (.tick pStar)
    have hsMid_eq : sMidOf decSide = π.stepList (2 * Δ) s2b (crashList orderC) := by
      dsimp only [sMidOf, preDecOf, s2b, s2a]
      rw [TaskProtocol.stepList_append, TaskProtocol.stepList_append, TaskProtocol.stepList_cons,
        TaskProtocol.stepList_nil]
    have hcr_s2b : s2b.crashed = ∅ := by
      dsimp only [s2b]
      rw [TaskProtocol.stepAction_tick, TaskState.applyOut_crashed]
      exact hrep2.2.2.2.2.2.1.trans hcr2Δ
    have hcrashC := crashList_enabled π (2 * Δ) s2b orderC hndC (by simp [hcr_s2b])
    have hpreDec_en : π.ListEnabled (2 * Δ) s2Δ (preDecOf decSide) := by
      dsimp only [preDecOf]
      rw [TaskProtocol.listEnabled_append, TaskProtocol.listEnabled_append]
      refine ⟨⟨hrep2.1, ?_⟩, ?_⟩
      · refine ⟨?_, trivial⟩
        change pStar ∉ s2a.crashed
        rw [hrep2.2.2.2.2.2.1, hcr2Δ]; simp
      · simpa [TaskProtocol.stepList_append, TaskProtocol.stepList_cons, TaskProtocol.stepList_nil,
          s2b, s2a] using hcrashC.1
    have hsMid_cr : (sMidOf decSide).crashed = C := by
      rw [hsMid_eq, hcrashC.2.1, hcr_s2b, Finset.empty_union]; ext q; simp [hmemC]
    have hdec_sMid : (pStar, vStar) ∈ (sMidOf decSide).decisions := by
      rw [← mem_decsBy_iff, hsMid_eq, hcrashC.2.2.2.2.2]
      dsimp only [s2b]
      rw [TaskProtocol.stepAction_tick, decsBy_applyOut_self, hrep2.2.2.2.1, hrep2.2.1]
      obtain ⟨hmp, hms, hmd⟩ := hmatch_star pStar hpStar_side
      have hdec_mem : vStar ∈ decsBy (rStar.stateAfter π (2 * Δ)).decisions pStar := by
        rw [mem_decsBy_iff]; cases decSide
        · exact hdec₁
        · exact hdec₂
      have hdec_eq := hks2_props.2.2.2
      rw [hdec_eq] at hdec_mem
      rw [hmp, hms, hmd, hks2_props.2.2.1]
      dsimp only [rStar] at hdec_mem ⊢
      set dv := (π.onTick pStar (2 * Δ)
        (recvListLocal π pStar (2 * Δ)
          (((if decSide = true then r₂ else r₁).stateBefore π (2 * Δ)).proc pStar,
            (sentBy ((if decSide = true then r₂ else r₁).stateBefore π (2 * Δ)).sent pStar).map
              Prod.snd,
            decsBy ((if decSide = true then r₂ else r₁).stateBefore π (2 * Δ)).decisions pStar)
          (resolveKeyPkts
            ((if decSide = true then r₂ else r₁).stateBefore π (2 * Δ)).sent ks2)).1).decideVal
      cases hdv : dv
      · rw [hdv] at hdec_mem; exact hdec_mem
      · rw [hdv] at hdec_mem; exact hdec_mem
    have hkeep := stepList_outside_preserves π Alive (2 * Δ) s2Δ (preDecOf decSide)
      hpreDec_en hdel_lt_2Δ (fun a ha => by
        dsimp only [preDecOf] at ha
        rcases List.mem_append.mp ha with h12 | h3
        · rcases List.mem_append.mp h12 with h1 | h2
          · obtain ⟨id, hid, rfl⟩ := List.mem_map.mp h1
            rw [resolveKeyIds_eq, List.mem_filterMap] at hid
            obtain ⟨sj, hsj, hmap⟩ := hid
            obtain ⟨id', pkt', hby', hdest', _⟩ := hks2_props.2.1 sj hsj
            rw [hby'] at hmap; simp only [Option.map_some, Option.some.injEq] at hmap
            subst hmap
            exact ⟨pkt', (sentBy_getElem?_spec hby').1, by simp [Alive, hdest', hpStar_C]⟩
          · simp only [List.mem_singleton] at h2; subst h2
            simp only [Alive, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
            exact hpStar_C
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h3; trivial)
    have hev2Δ : (σ decSide).events (2 * Δ) =
        preDecOf decSide ++ canonicalSyncEvents Alive (orderAC ++ orderBC) (sMidOf decSide) := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 2 * Δ ≠ 0)
      have heq : (σ decSide).events (m + 1) = (splicedRec π Δ I A B Mset C orderAC orderBC orderC
        keys1_r1 keys1_r2 keys2_r1 keys2_r2 p₁ p₂ decSide (m + 1)).2 := rfl
      dsimp only [splicedRec] at heq
      have hm' : m + 1 = 2 * Δ := hm.symm
      simp only [hm', show ¬ (2 * Δ < Δ) by omega, show ¬ (2 * Δ = Δ) by omega,
        Nat.lt_irrefl, ↓reduceIte] at heq
      have hs2_eq : s2Δ = π.stepList m
          (splicedRec π Δ I A B Mset C orderAC orderBC orderC
            keys1_r1 keys1_r2 keys2_r1 keys2_r2 p₁ p₂ decSide m).1
          (splicedRec π Δ I A B Mset C orderAC orderBC orderC
            keys1_r1 keys1_r2 keys2_r1 keys2_r2 p₁ p₂ decSide m).2 := by
        dsimp only [s2Δ]; conv_lhs => rw [hm]
        rw [TaskRun.stateBefore_succ, splicedRun_stateBefore]; rfl
      rw [← hs2_eq] at heq
      exact heq
    exact ⟨hpreDec_en, hsMid_cr, hdec_sMid, hkeep.1, hkeep.2.1, hkeep.2.2,
      stepList_delivered_lt π (2 * Δ) hpreDec_en hdel_lt_2Δ, hev2Δ⟩
  -- Validity & post-`2Δ` invariants for both `decSide`.
  have hPost : ∀ decSide,
      (σ decSide).Valid π Δ f ∧
      (∀ q, q ∈ (σ decSide).Correct π ↔ q ∈ Alive) ∧
      ((if decSide then p₂ else p₁, if decSide then v₂ else v₁) ∈
        ((σ decSide).stateAfter π (2 * Δ)).decisions) ∧
      (∀ k, ∀ id ∈ ((σ decSide).stateAfter π (2 * Δ + k)).delivered,
        id < ((σ decSide).stateAfter π (2 * Δ + k)).sent.length) ∧
      (∀ m, (σ decSide).events (2 * Δ + (m + 1)) =
        canonicalSyncEvents Alive (orderAC ++ orderBC)
          ((σ decSide).stateBefore π (2 * Δ + (m + 1)))) := by
    intro decSide
    have hR2 := hR2_core decSide
    have hM := hMid decSide
    have hen2Δ := hR2.2.2.2.2.1
    have hcr2Δ := hR2.2.2.2.2.2.1
    have hdel_lt_2Δ := hR2.2.2.2.2.2.2.1
    let pStar := if decSide then p₂ else p₁
    have hpStar_C : pStar ∈ C := by cases decSide <;> assumption
    have hev_gt : ∀ m, (σ decSide).events (2 * Δ + (m + 1)) =
        canonicalSyncEvents Alive (orderAC ++ orderBC)
          ((σ decSide).stateBefore π (2 * Δ + (m + 1))) := by
      intro m
      rw [show 2 * Δ + (m + 1) = (2 * Δ + m) + 1 by omega]
      change (splicedRec π Δ I A B Mset C orderAC orderBC orderC
        keys1_r1 keys1_r2 keys2_r1 keys2_r2 p₁ p₂ decSide ((2 * Δ + m) + 1)).2 = _
      rw [splicedRun_stateBefore]; dsimp only [splicedRec]
      simp [show ¬ (2 * Δ + m + 1 < Δ) by omega, show ¬ (2 * Δ + m + 1 = Δ) by omega,
        show ¬ (2 * Δ + m + 1 < 2 * Δ) by omega, show ¬ (2 * Δ + m + 1 = 2 * Δ) by omega, Alive]
    have hge2Δ_step : ∀ k,
        π.ListEnabled (2 * Δ + k) ((σ decSide).stateBefore π (2 * Δ + k))
          ((σ decSide).events (2 * Δ + k)) ∧
        ((σ decSide).stateAfter π (2 * Δ + k)).crashed = C ∧
        (∀ q, ((σ decSide).events (2 * Δ + k)).count (.tick q) ≤ 1) ∧
        (∀ q ∈ Alive, .tick q ∈ (σ decSide).events (2 * Δ + k)) ∧
        (∀ id ∈ ((σ decSide).stateAfter π (2 * Δ + k)).delivered,
          id < ((σ decSide).stateAfter π (2 * Δ + k)).sent.length) := by
      intro k
      induction k with
      | zero =>
        simp only [Nat.add_zero]
        have hcan := canonicalSyncEvents_valid π Alive (orderAC ++ orderBC) hndAlive hmemAlive
          (2 * Δ) (sMidOf decSide) (fun q hq => by rw [hM.2.1]; exact (Finset.mem_sdiff.mp hq).2)
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [hM.2.2.2.2.2.2.2, TaskProtocol.listEnabled_append]
          exact ⟨hM.1, hcan.1⟩
        · rw [TaskRun.stateAfter_eq, hM.2.2.2.2.2.2.2, TaskProtocol.stepList_append,
            hcan.2.1, hM.2.1]
        · intro q
          rw [hM.2.2.2.2.2.2.2, List.count_append]
          have hc_pre : (preDecOf decSide).count (.tick q) = if q = pStar then 1 else 0 := by
            dsimp only [preDecOf]
            rw [List.count_append, List.count_append]
            have h1 : ((resolveKeyIds ((σ decSide).stateBefore π (2 * Δ)).sent
                (if decSide then keys2_r2 p₂ else keys2_r1 p₁)).map TaskAction.deliver).count
                (.tick q) = 0 := by
              rw [List.count_eq_zero]; intro hm; obtain ⟨_, _, h⟩ := List.mem_map.mp hm; cases h
            have h3 : (crashList orderC).count (.tick q) = 0 := by
              rw [List.count_eq_zero]; intro hm; obtain ⟨_, _, h⟩ := List.mem_map.mp hm; cases h
            rw [h1, h3, Nat.zero_add, Nat.add_zero]
            by_cases hqp : q = pStar
            · subst hqp; simp [pStar]
            · simp only [hqp, ↓reduceIte, List.count_singleton]
              have hne_tk : (TaskAction.tick (if decSide then p₂ else p₁) == TaskAction.tick q) =
                  false := by
                simp only [beq_eq_false_iff_ne]
                intro h; injection h with heq; exact hqp heq.symm
              simp [hne_tk]
          have hc_can : (canonicalSyncEvents Alive (orderAC ++ orderBC)
              (sMidOf decSide)).count (.tick q) = if q ∈ Alive then 1 else 0 := by
            have hle1 := hcan.2.2.2.1 q
            by_cases hqA : q ∈ Alive
            · have hpos := List.count_pos_iff.mpr (hcan.2.2.2.2 q hqA)
              simp only [hqA, ↓reduceIte]; omega
            · simp only [hqA, ↓reduceIte]
              rw [List.count_eq_zero]; intro hm
              rcases List.mem_append.mp hm with h1 | h2
              · obtain ⟨_, _, h⟩ := List.mem_map.mp h1; cases h
              · obtain ⟨r, hr, h⟩ := List.mem_map.mp h2
                injection h with hrq; subst hrq; exact hqA ((hmemAlive r).mp hr)
          rw [hc_pre, hc_can]
          by_cases hqp : q = pStar
          · subst hqp; simp [show pStar ∉ Alive by simp [Alive, hpStar_C]]
          · by_cases hqA : q ∈ Alive <;> simp [hqp, hqA]
        · intro q hq
          rw [hM.2.2.2.2.2.2.2]; exact List.mem_append_right _ (hcan.2.2.2.2 q hq)
        · rw [TaskRun.stateAfter_eq, hM.2.2.2.2.2.2.2]
          exact stepList_delivered_lt π (2 * Δ)
            ((TaskProtocol.listEnabled_append (π := π)).mpr ⟨hM.1, hcan.1⟩) hdel_lt_2Δ
      | succ m ihm =>
        have hcr_before : ((σ decSide).stateBefore π (2 * Δ + (m + 1))).crashed = C := ihm.2.1
        have hcan := canonicalSyncEvents_valid π Alive (orderAC ++ orderBC) hndAlive hmemAlive
          (2 * Δ + (m + 1)) ((σ decSide).stateBefore π (2 * Δ + (m + 1)))
          (fun q hq => by rw [hcr_before]; exact (Finset.mem_sdiff.mp hq).2)
        refine ⟨hev_gt m ▸ hcan.1, ?_, hev_gt m ▸ hcan.2.2.2.1, hev_gt m ▸ hcan.2.2.2.2, ?_⟩
        · rw [TaskRun.stateAfter_eq, hev_gt m, hcan.2.1, hcr_before]
        · rw [TaskRun.stateAfter_eq]
          exact stepList_delivered_lt π _ (hev_gt m ▸ hcan.1) ihm.2.2.2.2
    have hcorr : ∀ q, q ∈ (σ decSide).Correct π ↔ q ∈ Alive := by
      intro q; rw [TaskRun.mem_correct_iff]
      constructor
      · intro h
        have h0 := h (2 * Δ)
        have hc := (hge2Δ_step 0).2.1; simp only [Nat.add_zero] at hc
        rw [hc] at h0; simp [Alive, h0]
      · intro hq t
        by_cases ht : t < 2 * Δ
        · have hsub := TaskRun.stateBefore_crashed_mono π (σ decSide) (by omega : t + 1 ≤ 2 * Δ)
          intro hm; have hm' := hsub hm; rw [hcr2Δ] at hm'; cases hm'
        · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt ht)
          rw [(hge2Δ_step k).2.1]; exact (Finset.mem_sdiff.mp hq).2
    have hfault : ∀ q, q ∈ (σ decSide).Faulty π ↔ q ∈ C := by
      intro q; rw [← not_iff_not, TaskRun.not_mem_faulty_iff_mem_correct, hcorr q]; simp [Alive]
    have hval : (σ decSide).Valid π Δ f := {
      enabled := fun t => by
        by_cases ht : t < 2 * Δ
        · exact (hen2Δ t ht).1
        · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt ht)
          exact (hge2Δ_step k).1
      tick_nodup := fun t q => by
        by_cases ht : t < 2 * Δ
        · exact le_of_eq ((hen2Δ t ht).2 q)
        · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt ht)
          exact (hge2Δ_step k).2.2.1 q
      tick_live := fun t q hq => by
        by_cases ht : t < 2 * Δ
        · exact List.count_pos_iff.mp (by rw [(hen2Δ t ht).2 q]; exact Nat.zero_lt_one)
        · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt ht)
          exact (hge2Δ_step k).2.2.2.1 q ((hcorr q).mp hq)
      fault_bound := ⟨C, hCf, fun q hq => (hfault q).mp hq⟩
      partial_sync := ⟨2 * Δ, fun t id pkt hget hsrc hdest hle => by
        have hsrcA := (hcorr _).mp hsrc
        have hdestA := (hcorr _).mp hdest
        obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (by omega : 2 * Δ + 1 ≤ t)
        have ht_eq : t = 2 * Δ + (m + 1) := by omega
        subst ht_eq
        have hsent_before : ((σ decSide).stateBefore π (2 * Δ + (m + 1))).sent[id]? = some pkt :=
          sent_before_of_sendTime_lt π (2 * Δ + (m + 1)) _ _ hget (by omega)
        have hcan := canonicalSyncEvents_valid π Alive (orderAC ++ orderBC) hndAlive hmemAlive
          (2 * Δ + (m + 1)) ((σ decSide).stateBefore π (2 * Δ + (m + 1)))
          (fun q hq => by
            rw [show (σ decSide).stateBefore π (2 * Δ + (m + 1)) =
                (σ decSide).stateAfter π (2 * Δ + m) from rfl, (hge2Δ_step m).2.1]
            exact (Finset.mem_sdiff.mp hq).2)
        rw [TaskRun.stateAfter_eq, hev_gt m]
        exact hcan.2.2.1 id pkt hsent_before hsrcA hdestA⟩ }
    have hdec_2Δ : (if decSide then p₂ else p₁, if decSide then v₂ else v₁) ∈
        ((σ decSide).stateAfter π (2 * Δ)).decisions := by
      rw [TaskRun.stateAfter_eq, hM.2.2.2.2.2.2.2, TaskProtocol.stepList_append]
      exact (π.stepList_decisions_prefix (2 * Δ) (sMidOf decSide) _).subset hM.2.2.1
    exact ⟨hval, hcorr, hdec_2Δ, fun k => (hge2Δ_step k).2.2.2.2, hev_gt⟩
  -- `sMidOf true` and `sMidOf false` agree on `Alive`, hence so do all post-`2Δ` states!
  have hMid_agree : AliveAgree Alive (sMidOf true) (sMidOf false) := {
    proc_eq := fun q hq =>
      ((hMid true).2.2.2.1 q hq).trans
        ((halive_2Δ.proc_eq q hq).trans ((hMid false).2.2.2.1 q hq).symm)
    decs_eq := fun q hq =>
      ((hMid true).2.2.2.2.1 q hq).trans
        ((halive_2Δ.decs_eq q hq).trans ((hMid false).2.2.2.2.1 q hq).symm)
    pending_eq :=
      (hMid true).2.2.2.2.2.1.trans
        (halive_2Δ.pending_eq.trans (hMid false).2.2.2.2.2.1.symm)
    crashed_disj₁ := fun q hq => by rw [(hMid true).2.1]; exact (Finset.mem_sdiff.mp hq).2
    crashed_disj₂ := fun q hq => by rw [(hMid false).2.1]; exact (Finset.mem_sdiff.mp hq).2 }
  have hAgree_after : ∀ k,
      AliveAgree Alive ((σ true).stateAfter π (2 * Δ + k))
        ((σ false).stateAfter π (2 * Δ + k)) := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.add_zero]
      rw [TaskRun.stateAfter_eq, TaskRun.stateAfter_eq,
        (hMid true).2.2.2.2.2.2.2, (hMid false).2.2.2.2.2.2.2,
        TaskProtocol.stepList_append (xs := preDecOf true),
        TaskProtocol.stepList_append (xs := preDecOf false)]
      exact canonicalSyncEvents_agree π Alive (orderAC ++ orderBC)
        (fun q hq => (hmemAlive q).mp hq) (2 * Δ) hMid_agree
        (hMid true).2.2.2.2.2.2.1 (hMid false).2.2.2.2.2.2.1
    | succ m ih =>
      rw [TaskRun.stateAfter_eq, TaskRun.stateAfter_eq,
        (hPost true).2.2.2.2 m, (hPost false).2.2.2.2 m]
      exact canonicalSyncEvents_agree π Alive (orderAC ++ orderBC)
        (fun q hq => (hmemAlive q).mp hq) (2 * Δ + (m + 1)) ih
        ((hPost true).2.2.2.1 m) ((hPost false).2.2.2.1 m)
  -- Obtain a surviving process `q ∈ Alive`, force a decision in `σ false`, transfer to `σ true`!
  obtain ⟨q, hqA⟩ := hAlive_ne
  obtain ⟨T, w, hw⟩ := hres.termination (σ false) (hPost false).1 q
    (((hPost false).2.1 q).mpr hqA)
  let T' := max T (2 * Δ)
  have hw_f : (q, w) ∈ ((σ false).stateAfter π T').decisions :=
    (TaskRun.stateBefore_decisions_prefix_mono π (σ false) (by omega : T + 1 ≤ T' + 1)).subset hw
  have hT'_eq : T' = 2 * Δ + (T' - 2 * Δ) := by omega
  have hw_t : (q, w) ∈ ((σ true).stateAfter π T').decisions := by
    rw [← mem_decsBy_iff, hT'_eq, (hAgree_after (T' - 2 * Δ)).decs_eq q hqA,
      ← hT'_eq, mem_decsBy_iff]
    exact hw_f
  have hdec1_T' : (p₁, v₁) ∈ ((σ false).stateAfter π T').decisions :=
    (TaskRun.stateBefore_decisions_prefix_mono π (σ false)
      (by omega : 2 * Δ + 1 ≤ T' + 1)).subset (hPost false).2.2.1
  have hdec2_T' : (p₂, v₂) ∈ ((σ true).stateAfter π T').decisions :=
    (TaskRun.stateBefore_decisions_prefix_mono π (σ true)
      (by omega : 2 * Δ + 1 ≤ T' + 1)).subset (hPost true).2.2.1
  have heq1 : v₁ = w := hres.agreement (σ false) (hPost false).1 T' p₁ q v₁ w hdec1_T' hw_f
  have heq2 : v₂ = w := hres.agreement (σ true) (hPost true).1 T' p₂ q v₂ w hdec2_T' hw_t
  exact hne (heq1.trans heq2.symm)

end Papers.arxiv_2505_03627
