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

public import Papers.arxiv_2505_03627.ObjectSplicingRounds

/-!
# Two-Run Splicing Contradiction for Consensus Object Lower Bounds

Completes Phase 3 (`t ≥ 2 * Δ`) of the two-run consensus object splicing proof in Appendix B.2
(`main.tex:664-720`), deriving a contradiction with `f`-resilience whenever two solo-proposer
two-step runs return distinct values on overlapping quorums.

## Main results

* `object_splice_contradiction`: two solo-proposer two-step runs for distinct values `v₀ ≠ v₁` on
  overlapping `e`-faulty quorums `E₀`, `E₁` with `|F ∪ {p, q}| ≤ f` contradict `f`-resilience.
-/

public section

namespace Papers.arxiv_2505_03627

/-- **Two-Run Object Splicing Contradiction (Appendix B.2, `main.tex:664-720`)**:
Given a partition `Π = F ⊔ E₀* ⊔ E₁* ⊔ {p, q}` with `|F ∪ {p, q}| ≤ f`, `r_surv ∈ E₀*`, and two
solo-proposer `e`-faulty two-step runs `r₀` (`p` returns `v₀`) and `r₁` (`q` returns `v₁`) with
`v₀ ≠ v₁`, no `f`-resilient consensus object protocol can exist. -/
theorem object_splice_contradiction {P V S M : Type*} [Fintype P] [DecidableEq P]
    {π : ObjectProtocol P V S M} {Δ f : ℕ} (hΔ : 0 < Δ)
    (hres : π.IsFResilient Δ f)
    {p q r_surv : P} {v₀ v₁ : V} (hne : v₀ ≠ v₁)
    {F E₀Star E₁Star : Finset P}
    (hpF : p ∉ F) (hpE0 : p ∉ E₀Star) (hpE1 : p ∉ E₁Star)
    (hqF : q ∉ F) (hqE0 : q ∉ E₀Star) (hqE1 : q ∉ E₁Star) (hpq : p ≠ q)
    (hFE0 : Disjoint F E₀Star) (hFE1 : Disjoint F E₁Star) (hE01 : Disjoint E₀Star E₁Star)
    (hpart : F ∪ E₀Star ∪ E₁Star ∪ {p, q} = Finset.univ)
    (hr_surv : r_surv ∈ E₀Star)
    (hCrash_le : (F ∪ {p, q}).card ≤ f)
    {r₀ r₁ : ObjectRun P V}
    (hr0_sync : r₀.IsEFaultySync π Δ (Finset.univ \ (F ∪ E₀Star ∪ {p})))
    (hr0_solo : r₀.OnlyProposes p v₀)
    (hr0_ret : (r₀.stateAfter π (2 * Δ)).returned p = some v₀)
    (hr1_sync : r₁.IsEFaultySync π Δ (Finset.univ \ (F ∪ E₁Star ∪ {q})))
    (hr1_solo : r₁.OnlyProposes q v₁)
    (hr1_ret : (r₁.stateAfter π (2 * Δ)).returned q = some v₁) :
    False := by
  let E₀ : Finset P := F ∪ E₀Star ∪ {p}
  let E₁ : Finset P := F ∪ E₁Star ∪ {q}
  let Alive : Finset P := E₀Star ∪ E₁Star
  let Crash : Finset P := F ∪ {p, q}
  have hp_in_E0 : p ∈ E₀ := by simp [E₀]
  have hq_in_E1 : q ∈ E₁ := by simp [E₁]
  obtain ⟨propFirst₀, keys1_r0, keys2_r0, hk1_r0', hr2_r0, hnd2_r0, hk2_r0, hret2_r0⟩ :=
    obj_eFaultySync_solo_twoRound_summary hΔ (by simp) hr0_sync hr0_solo
  obtain ⟨propFirst₁, keys1_r1, keys2_r1, hk1_r1', hr2_r1, hnd2_r1, hk2_r1, hret2_r1⟩ :=
    obj_eFaultySync_solo_twoRound_summary hΔ (by simp) hr1_sync hr1_solo
  have hnot_compl0 : ∀ x, x ∉ Finset.univ \ E₀ ↔ x ∈ E₀ := by intro x; simp
  have hnot_compl1 : ∀ x, x ∉ Finset.univ \ E₁ ↔ x ∈ E₁ := by intro x; simp
  have hk1_r0 : ∀ x ∈ E₀, (keys1_r0 x).Nodup ∧ ∀ sj ∈ keys1_r0 x, sj.1 ∈ E₀ ∧
      ∃ pkt, (if sj.1 = p then objRound1Solo π p v₀ propFirst₀ Δ
              else objRound1Idle π sj.1 Δ).2.1[sj.2]? = some pkt ∧
        pkt.pkt.dest = x ∧ pkt.sendTime < Δ := fun x hx => by
    obtain ⟨hnd, hok⟩ := hk1_r0' x ((hnot_compl0 x).mpr hx)
    exact ⟨hnd, fun sj hsj => by
      obtain ⟨h1, h2⟩ := hok sj hsj; exact ⟨(hnot_compl0 sj.1).mp h1, h2⟩⟩
  have hk1_r1 : ∀ x ∈ E₁, (keys1_r1 x).Nodup ∧ ∀ sj ∈ keys1_r1 x, sj.1 ∈ E₁ ∧
      ∃ pkt, (if sj.1 = q then objRound1Solo π q v₁ propFirst₁ Δ
              else objRound1Idle π sj.1 Δ).2.1[sj.2]? = some pkt ∧
        pkt.pkt.dest = x ∧ pkt.sendTime < Δ := fun x hx => by
    obtain ⟨hnd, hok⟩ := hk1_r1' x ((hnot_compl1 x).mpr hx)
    exact ⟨hnd, fun sj hsj => by
      obtain ⟨h1, h2⟩ := hok sj hsj; exact ⟨(hnot_compl1 sj.1).mp h1, h2⟩⟩
  let orderE0Star := E₀Star.toList
  let orderE1Star := E₁Star.toList
  let orderF := F.toList
  let orderAlive := orderE0Star ++ orderE1Star
  let orderCrash := orderF ++ [p, q]
  let orderAll := orderAlive ++ orderCrash
  have hndE0S : orderE0Star.Nodup := Finset.nodup_toList E₀Star
  have hndE1S : orderE1Star.Nodup := Finset.nodup_toList E₁Star
  have hndF : orderF.Nodup := Finset.nodup_toList F
  have hmemE0S : ∀ x, x ∈ orderE0Star ↔ x ∈ E₀Star := fun _ => Finset.mem_toList
  have hmemE1S : ∀ x, x ∈ orderE1Star ↔ x ∈ E₁Star := fun _ => Finset.mem_toList
  have hmemF : ∀ x, x ∈ orderF ↔ x ∈ F := fun _ => Finset.mem_toList
  have hndAlive : orderAlive.Nodup := by
    rw [List.nodup_append]
    exact ⟨hndE0S, hndE1S, fun x hx y hy hxy =>
      Finset.disjoint_left.mp hE01 ((hmemE0S x).mp hx) (hxy ▸ (hmemE1S y).mp hy)⟩
  have hmemAlive : ∀ x, x ∈ orderAlive ↔ x ∈ Alive := by
    intro x; simp [orderAlive, Alive, hmemE0S, hmemE1S]
  have hAlive_toFinset : orderAlive.toFinset = Alive := by ext x; simp [hmemAlive]
  have hndCrash : orderCrash.Nodup := by
    rw [List.nodup_append]
    refine ⟨hndF, by simp [hpq], fun x hx y hy hxy => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with hyp | hyq
    · exact hpF ((hxy.trans hyp) ▸ (hmemF x).mp hx)
    · exact hqF ((hxy.trans hyq) ▸ (hmemF x).mp hx)
  have hmemCrash : ∀ x, x ∈ orderCrash ↔ x ∈ Crash := by
    intro x
    simp only [orderCrash, Crash, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      hmemF, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  have hCrash_toFinset : orderCrash.toFinset = Crash := by ext x; simp [hmemCrash]
  have hdisj_AC : Disjoint Alive Crash := by
    rw [Finset.disjoint_left]; intro x hxA hxC
    rcases Finset.mem_union.mp hxC with hxF | hxPQ
    · rcases Finset.mem_union.mp hxA with h0 | h1
      · exact Finset.disjoint_left.mp hFE0 hxF h0
      · exact Finset.disjoint_left.mp hFE1 hxF h1
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hxPQ
      rcases hxPQ with hxp | hxq
      · rw [hxp] at hxA
        rcases Finset.mem_union.mp hxA with h | h
        · exact hpE0 h
        · exact hpE1 h
      · rw [hxq] at hxA
        rcases Finset.mem_union.mp hxA with h | h
        · exact hqE0 h
        · exact hqE1 h
  have hndAll : orderAll.Nodup := by
    rw [List.nodup_append]
    exact ⟨hndAlive, hndCrash, fun x hx y hy hxy =>
      Finset.disjoint_left.mp hdisj_AC ((hmemAlive x).mp hx) (hxy ▸ (hmemCrash y).mp hy)⟩
  have hmemAll : ∀ x, x ∈ orderAll := by
    intro x
    have hx : x ∈ F ∪ E₀Star ∪ E₁Star ∪ {p, q} := by rw [hpart]; exact Finset.mem_univ x
    simp only [orderAll, List.mem_append, hmemAlive, hmemCrash, Alive, Crash,
      Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
  have hAlive_eq_sdiff : Alive = Finset.univ \ Crash := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
    refine ⟨fun hxA hxC => Finset.disjoint_left.mp hdisj_AC hxA hxC, fun hxC => ?_⟩
    rcases List.mem_append.mp (hmemAll x) with hA | hC
    · exact (hmemAlive x).mp hA
    · exact False.elim (hxC ((hmemCrash x).mp hC))
  have hndIdle : (orderE0Star ++ orderE1Star ++ orderF).Nodup := by
    rw [List.nodup_append]
    exact ⟨hndAlive, hndF, fun x hx y hy hxy =>
      Finset.disjoint_left.mp hdisj_AC ((hmemAlive x).mp hx)
        (hxy ▸ Finset.mem_union_left _ ((hmemF y).mp hy))⟩
  have hmemIdle : ∀ x, x ∈ orderE0Star ++ orderE1Star ++ orderF ↔ x ≠ p ∧ x ≠ q := by
    intro x; simp only [List.mem_append, hmemE0S, hmemE1S, hmemF]
    constructor
    · rintro ((h | h) | h)
      · exact ⟨fun he => hpE0 (he ▸ h), fun he => hqE0 (he ▸ h)⟩
      · exact ⟨fun he => hpE1 (he ▸ h), fun he => hqE1 (he ▸ h)⟩
      · exact ⟨fun he => hpF (he ▸ h), fun he => hqF (he ▸ h)⟩
    · rintro ⟨hxp, hxq⟩
      have hx : x ∈ F ∪ E₀Star ∪ E₁Star ∪ {p, q} := by rw [hpart]; exact Finset.mem_univ x
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx; tauto
  let σ : Bool → ObjectRun P V :=
    objSplicedRun π Δ p q r_surv v₀ v₁ propFirst₀ propFirst₁ E₀ E₁
      orderE0Star orderE1Star orderF keys1_r0 keys1_r1 keys2_r0 keys2_r1
  have hR1 := fun side => objSpliced_round1 π p q r_surv hpq v₀ v₁ propFirst₀ propFirst₁ E₀ E₁
    orderE0Star orderE1Star orderF keys1_r0 keys1_r1 keys2_r0 keys2_r1
    hndIdle hmemIdle hndAll hmemAll side Δ hΔ (Nat.le_refl Δ)
  obtain ⟨h2Δ_side, h2Δ_agree⟩ := objSpliced_round2 π hΔ p q r_surv hpq v₀ v₁
    propFirst₀ propFirst₁ F E₀Star E₁Star hpF hpE0 hpE1 hqF hqE0 hqE1 hFE0 hFE1 hE01
    orderE0Star orderE1Star orderF hmemE0S hmemE1S hmemF hndIdle hmemIdle hndAll hmemAll
    keys1_r0 keys1_r1 keys2_r0 keys2_r1 hk1_r0 hk1_r1 (Δ - 1) (by omega)
  have h2Δ_eq : Δ + (Δ - 1) + 1 = 2 * Δ := by omega
  rw [h2Δ_eq] at h2Δ_side h2Δ_agree
  have hloc1_r0 : ∀ x ∈ E₀,
      (if x = p then objRound1Solo π p v₀ propFirst₀ Δ
       else if x = q then objRound1Solo π q v₁ propFirst₁ Δ
       else objRound1Idle π x Δ) =
      (if x = p then objRound1Solo π p v₀ propFirst₀ Δ else objRound1Idle π x Δ) := by
    intro x hx; by_cases hxp : x = p
    · simp [hxp]
    · have hxq : x ≠ q := by
        rintro rfl; simp only [E₀, Finset.mem_union, Finset.mem_singleton] at hx
        rcases hx with (hF | h0) | hqp
        · exact hqF hF
        · exact hqE0 h0
        · exact hpq hqp.symm
      simp [hxp, hxq]
  have hloc1_r1 : ∀ x ∈ E₁,
      (if x = p then objRound1Solo π p v₀ propFirst₀ Δ
       else if x = q then objRound1Solo π q v₁ propFirst₁ Δ
       else objRound1Idle π x Δ) =
      (if x = q then objRound1Solo π q v₁ propFirst₁ Δ else objRound1Idle π x Δ) := by
    intro x hx; by_cases hxq : x = q
    · simp [hxq, hpq.symm]
    · have hxp : x ≠ p := by
        rintro rfl; simp only [E₁, Finset.mem_union, Finset.mem_singleton] at hx
        rcases hx with (hF | h1) | hpq'
        · exact hpF hF
        · exact hpE1 h1
        · exact hpq hpq'
      simp [hxp, hxq]
  have hmatch_r0 : ∀ x ∈ E₀,
      ((σ false).stateBefore π (2 * Δ)).proc x = (r₀.stateBefore π (2 * Δ)).proc x ∧
      (sentBy ((σ false).stateBefore π (2 * Δ)).sent x).map Prod.snd =
        (sentBy (r₀.stateBefore π (2 * Δ)).sent x).map Prod.snd ∧
      ((σ false).stateBefore π (2 * Δ)).proposed x = (r₀.stateBefore π (2 * Δ)).proposed x ∧
      ((σ false).stateBefore π (2 * Δ)).returned x = (r₀.stateBefore π (2 * Δ)).returned x := by
    intro x hx
    have hlo := (h2Δ_side false).2.2.2.2 x
    have hr := hr2_r0 x ((hnot_compl0 x).mpr hx)
    have hΔ1 : Δ - 1 + 1 = Δ := by omega
    rw [hΔ1] at hlo
    have hk1_eq : (if x ∈ E₀Star then keys1_r0 x else if x ∈ E₁Star then keys1_r1 x
        else if false = true then (if x ∈ E₁ then keys1_r1 x else [])
        else (if x ∈ E₀ then keys1_r0 x else [])) = keys1_r0 x := by
      by_cases h0 : x ∈ E₀Star
      · simp [h0]
      · have hn1 : x ∉ E₁Star := by
          intro h1; simp only [E₀, Finset.mem_union, Finset.mem_singleton] at hx
          rcases hx with (hF | h0') | rfl
          · exact Finset.disjoint_left.mp hFE1 hF h1
          · exact h0 h0'
          · exact hpE1 h1
        simp [h0, hn1, hx]
    have hres_eq : resolveKeyPkts ((σ false).stateBefore π Δ).sent (keys1_r0 x) =
        (keys1_r0 x).filterMap fun sj =>
          (if sj.1 = p then objRound1Solo π p v₀ propFirst₀ Δ
           else objRound1Idle π sj.1 Δ).2.1[sj.2]? := by
      rw [resolveKeyPkts_eq]; apply obj_list_filterMap_congr; intro sj hsj
      obtain ⟨hsj_in, _, _, _, _⟩ := (hk1_r0 x hx).2 sj hsj
      have hsent_eq := ((hR1 false).1 sj.1).2.1.trans
        (congrArg (fun l => l.2.1) (hloc1_r0 sj.1 hsj_in))
      rw [← hsent_eq, List.getElem?_map]
    dsimp only [] at hlo hr
    rw [hk1_eq, hres_eq, hloc1_r0 x hx] at hlo
    exact ⟨hlo.1.trans hr.1.symm, hlo.2.1.trans hr.2.1.symm,
      hlo.2.2.1.trans hr.2.2.1.symm, hlo.2.2.2.trans hr.2.2.2.symm⟩
  have hmatch_r1 : ∀ x ∈ E₁,
      ((σ true).stateBefore π (2 * Δ)).proc x = (r₁.stateBefore π (2 * Δ)).proc x ∧
      (sentBy ((σ true).stateBefore π (2 * Δ)).sent x).map Prod.snd =
        (sentBy (r₁.stateBefore π (2 * Δ)).sent x).map Prod.snd ∧
      ((σ true).stateBefore π (2 * Δ)).proposed x = (r₁.stateBefore π (2 * Δ)).proposed x ∧
      ((σ true).stateBefore π (2 * Δ)).returned x = (r₁.stateBefore π (2 * Δ)).returned x := by
    intro x hx
    have hlo := (h2Δ_side true).2.2.2.2 x
    have hr := hr2_r1 x ((hnot_compl1 x).mpr hx)
    have hΔ1 : Δ - 1 + 1 = Δ := by omega
    rw [hΔ1] at hlo
    have hk1_eq : (if x ∈ E₀Star then keys1_r0 x else if x ∈ E₁Star then keys1_r1 x
        else if true = true then (if x ∈ E₁ then keys1_r1 x else [])
        else (if x ∈ E₀ then keys1_r0 x else [])) = keys1_r1 x := by
      have hn0 : x ∉ E₀Star := by
        intro h0; simp only [E₁, Finset.mem_union, Finset.mem_singleton] at hx
        rcases hx with (hF | h1) | rfl
        · exact Finset.disjoint_left.mp hFE0 hF h0
        · exact Finset.disjoint_left.mp hE01 h0 h1
        · exact hqE0 h0
      by_cases h1 : x ∈ E₁Star
      · simp [hn0, h1]
      · simp [hn0, h1, hx]
    have hres_eq : resolveKeyPkts ((σ true).stateBefore π Δ).sent (keys1_r1 x) =
        (keys1_r1 x).filterMap fun sj =>
          (if sj.1 = q then objRound1Solo π q v₁ propFirst₁ Δ
           else objRound1Idle π sj.1 Δ).2.1[sj.2]? := by
      rw [resolveKeyPkts_eq]; apply obj_list_filterMap_congr; intro sj hsj
      obtain ⟨hsj_in, _, _, _, _⟩ := (hk1_r1 x hx).2 sj hsj
      have hsent_eq := ((hR1 true).1 sj.1).2.1.trans
        (congrArg (fun l => l.2.1) (hloc1_r1 sj.1 hsj_in))
      rw [← hsent_eq, List.getElem?_map]
    dsimp only [] at hlo hr
    rw [hk1_eq, hres_eq, hloc1_r1 x hx] at hlo
    exact ⟨hlo.1.trans hr.1.symm, hlo.2.1.trans hr.2.1.symm,
      hlo.2.2.1.trans hr.2.2.1.symm, hlo.2.2.2.trans hr.2.2.2.symm⟩
  let preDecOf : Bool → List (ObjectAction P V) := fun side =>
    (resolveKeyIds ((σ side).stateBefore π (2 * Δ)).sent
      (if side then keys2_r1 q else keys2_r0 p)).map ObjectAction.deliver ++
      [.tick (if side then q else p)] ++ objCrashList orderCrash
  let sMidOf : Bool → ObjectState P S M V := fun side =>
    π.stepList (2 * Δ) ((σ side).stateBefore π (2 * Δ)) (preDecOf side)
  let sPropOf : Bool → ObjectState P S M V := fun side =>
    π.stepAction (2 * Δ) (sMidOf side) (.propose r_surv v₀)
  have hMid : ∀ side : Bool,
      let pSide := if side then q else p
      let vSide := if side then v₁ else v₀
      π.ListEnabled (2 * Δ) ((σ side).stateBefore π (2 * Δ)) (preDecOf side) ∧
      (sMidOf side).crashed = Crash ∧
      (sMidOf side).returned pSide = some vSide ∧
      (sMidOf side).proposed r_surv = none ∧
      (∀ x ∈ Alive, (sMidOf side).proc x = ((σ side).stateBefore π (2 * Δ)).proc x ∧
        (sMidOf side).proposed x = ((σ side).stateBefore π (2 * Δ)).proposed x ∧
        (sMidOf side).returned x = ((σ side).stateBefore π (2 * Δ)).returned x) ∧
      objPendingAlivePkts (sMidOf side) Alive =
        objPendingAlivePkts ((σ side).stateBefore π (2 * Δ)) Alive ∧
      (∀ id ∈ (sMidOf side).delivered, id < (sMidOf side).sent.length) ∧
      (σ side).events (2 * Δ) =
        preDecOf side ++ [.propose r_surv v₀] ++
          canonicalObjSyncEvents Alive orderAlive (sPropOf side) := by
    intro side
    set s2 := (σ side).stateBefore π (2 * Δ)
    let pSide := if side then q else p
    let ks2 := if side then keys2_r1 q else keys2_r0 p
    have hpSide_C : pSide ∈ Crash := by cases side <;> simp [pSide, Crash]
    have hpSide_notA : pSide ∉ Alive := Finset.disjoint_right.mp hdisj_AC hpSide_C
    obtain ⟨hcr2, hlt2, hdel2, _, hloc2⟩ := h2Δ_side side
    have hnd2 : ks2.Nodup := by
      cases side
      · exact hnd2_r0
      · exact hnd2_r1
    have hok2 : ∀ sj ∈ ks2, ∃ id pkt, (sentBy s2.sent sj.1)[sj.2]? = some (id, pkt) ∧
        pkt.pkt.dest = pSide ∧ id ∉ s2.delivered := by
      intro sj hsj
      cases side with
      | false =>
        obtain ⟨hsj_not, _, pkt, hby_r0, hdest, hgeΔ, _⟩ := hk2_r0 sj hsj
        have hsj_E0 : sj.1 ∈ E₀ := (hnot_compl0 sj.1).mp hsj_not
        have hget_map : ((sentBy s2.sent sj.1).map Prod.snd)[sj.2]? = some pkt := by
          rw [(hmatch_r0 sj.1 hsj_E0).2.1, List.getElem?_map, hby_r0]; rfl
        rw [List.getElem?_map] at hget_map
        cases hby : (sentBy s2.sent sj.1)[sj.2]? with
        | none => simp [hby] at hget_map
        | some pr =>
          rcases pr with ⟨id, pkt'⟩
          simp only [hby, Option.map_some, Option.some.injEq] at hget_map
          have hnotd : id ∉ s2.delivered := by
            intro hm
            obtain ⟨pkt0, hg0, hlt0⟩ := hdel2 id hm
            have hg2 := list_prefix_getElem?_eq_some
              (ObjectRun.stateBefore_sent_prefix_mono π (σ false) (by omega : Δ ≤ 2 * Δ)) hg0
            rw [(sentBy_getElem?_spec hby).1] at hg2
            injection hg2 with heq; rw [← heq, hget_map] at hlt0; omega
          exact ⟨id, pkt', rfl, hget_map.symm ▸ hdest, hnotd⟩
      | true =>
        obtain ⟨hsj_not, _, pkt, hby_r1, hdest, hgeΔ, _⟩ := hk2_r1 sj hsj
        have hsj_E1 : sj.1 ∈ E₁ := (hnot_compl1 sj.1).mp hsj_not
        have hget_map : ((sentBy s2.sent sj.1).map Prod.snd)[sj.2]? = some pkt := by
          rw [(hmatch_r1 sj.1 hsj_E1).2.1, List.getElem?_map, hby_r1]; rfl
        rw [List.getElem?_map] at hget_map
        cases hby : (sentBy s2.sent sj.1)[sj.2]? with
        | none => simp [hby] at hget_map
        | some pr =>
          rcases pr with ⟨id, pkt'⟩
          simp only [hby, Option.map_some, Option.some.injEq] at hget_map
          have hnotd : id ∉ s2.delivered := by
            intro hm
            obtain ⟨pkt0, hg0, hlt0⟩ := hdel2 id hm
            have hg2 := list_prefix_getElem?_eq_some
              (ObjectRun.stateBefore_sent_prefix_mono π (σ true) (by omega : Δ ≤ 2 * Δ)) hg0
            rw [(sentBy_getElem?_spec hby).1] at hg2
            injection hg2 with heq; rw [← heq, hget_map] at hlt0; omega
          exact ⟨id, pkt', rfl, hget_map.symm ▸ hdest, hnotd⟩
    have hrep2 := obj_replayKeys_at_proc π (2 * Δ) pSide s2 ks2 hnd2
      (by rw [hcr2]; simp) hok2
    set s2a := π.stepList (2 * Δ) s2 ((resolveKeyIds s2.sent ks2).map ObjectAction.deliver)
    set s2b := π.stepAction (2 * Δ) s2a (.tick pSide)
    have hs2a_cr : s2a.crashed = ∅ := hrep2.2.2.2.2.2.2.1.trans hcr2
    have hcr_en := obj_crashList_enabled π (V := V) (2 * Δ) s2b orderCrash hndCrash
      (by simp [s2b, ObjectProtocol.stepAction_tick, hs2a_cr])
    have hen_pre : π.ListEnabled (2 * Δ) s2 (preDecOf side) := by
      dsimp only [preDecOf]
      rw [ObjectProtocol.listEnabled_append, ObjectProtocol.listEnabled_append]
      refine ⟨⟨hrep2.1, by change pSide ∉ s2a.crashed; rw [hs2a_cr]; simp, trivial⟩, ?_⟩
      simpa [ObjectProtocol.stepList_append, ObjectProtocol.stepList_cons,
        ObjectProtocol.stepList_nil, s2b, s2a] using hcr_en.1
    have hsMid_eq : sMidOf side = π.stepList (2 * Δ) s2b (objCrashList orderCrash) := by
      dsimp only [sMidOf, preDecOf]
      rw [ObjectProtocol.stepList_append, ObjectProtocol.stepList_append,
        ObjectProtocol.stepList_cons, ObjectProtocol.stepList_nil]
    have hMid_cr : (sMidOf side).crashed = Crash := by
      rw [hsMid_eq, hcr_en.2.1, hCrash_toFinset]
      simp [s2b, ObjectProtocol.stepAction_tick, hs2a_cr]
    have hMid_ret : (sMidOf side).returned pSide = some (if side then v₁ else v₀) := by
      rw [hsMid_eq, hcr_en.2.2.2.2.2.2]
      have htk_ret : s2b.returned pSide =
          (objTickLocal π pSide (2 * Δ)
            (s2a.proc pSide, (sentBy s2a.sent pSide).map Prod.snd,
              s2a.proposed pSide, s2a.returned pSide)).2.2.2 := by
        dsimp only [s2b]
        rw [ObjectProtocol.stepAction_tick, ObjectState.applyOut_returned, objTickLocal_eq,
          objApplyOutLocal_eq]
        simp only [ite_true]
        cases s2a.proposed pSide <;> cases s2a.returned pSide <;>
          cases (π.onTick pSide (2 * Δ) (s2a.proc pSide)).decideVal <;> rfl
      rw [htk_ret, hrep2.2.1, hrep2.2.2.1, hrep2.2.2.2.1, hrep2.2.2.2.2.1]
      cases side with
      | false =>
        have hmp := hmatch_r0 p hp_in_E0
        have hres2_eq : resolveKeyPkts s2.sent (keys2_r0 p) =
            resolveKeyPkts (r₀.stateBefore π (2 * Δ)).sent (keys2_r0 p) := by
          rw [resolveKeyPkts_eq, resolveKeyPkts_eq]; apply obj_list_filterMap_congr; intro sj hsj
          obtain ⟨hsj_not, _, _, _, _, _, _⟩ := hk2_r0 sj hsj
          have hsj_E0 : sj.1 ∈ E₀ := (hnot_compl0 sj.1).mp hsj_not
          rw [← List.getElem?_map, (hmatch_r0 sj.1 hsj_E0).2.1, List.getElem?_map]
        simp only [pSide, ks2, Bool.false_eq_true, ↓reduceIte]
        rw [hmp.1, hmp.2.1, hmp.2.2.1, hmp.2.2.2, hres2_eq, ← hret2_r0]; exact hr0_ret
      | true =>
        have hmq := hmatch_r1 q hq_in_E1
        have hres2_eq : resolveKeyPkts s2.sent (keys2_r1 q) =
            resolveKeyPkts (r₁.stateBefore π (2 * Δ)).sent (keys2_r1 q) := by
          rw [resolveKeyPkts_eq, resolveKeyPkts_eq]; apply obj_list_filterMap_congr; intro sj hsj
          obtain ⟨hsj_not, _, _, _, _, _, _⟩ := hk2_r1 sj hsj
          have hsj_E1 : sj.1 ∈ E₁ := (hnot_compl1 sj.1).mp hsj_not
          rw [← List.getElem?_map, (hmatch_r1 sj.1 hsj_E1).2.1, List.getElem?_map]
        simp only [pSide, ks2, ↓reduceIte]
        rw [hmq.1, hmq.2.1, hmq.2.2.1, hmq.2.2.2, hres2_eq, ← hret2_r1]; exact hr1_ret
    have hkeep_pre := obj_stepList_outside_preserves π Alive (2 * Δ) s2 (preDecOf side)
      hen_pre hlt2 (fun a ha => by
        dsimp only [preDecOf] at ha
        rcases List.mem_append.mp ha with h12 | h3
        · rcases List.mem_append.mp h12 with h1 | h2
          · obtain ⟨id, hid, rfl⟩ := List.mem_map.mp h1
            rw [resolveKeyIds_eq, List.mem_filterMap] at hid
            obtain ⟨sj, hsj, hmap⟩ := hid
            obtain ⟨id', pkt, hby, hdest, _⟩ := hok2 sj hsj
            rw [hby] at hmap; simp only [Option.map_some, Option.some.injEq] at hmap; subst hmap
            exact ⟨pkt, (sentBy_getElem?_spec hby).1, hdest.symm ▸ hpSide_notA⟩
          · simp only [List.mem_singleton] at h2; subst h2; exact hpSide_notA
        · obtain ⟨x, _, rfl⟩ := List.mem_map.mp h3; trivial)
    have hMid_rsurv : (sMidOf side).proposed r_surv = none := by
      rw [hkeep_pre.2.1 r_surv (Finset.mem_union_left _ hr_surv)]
      have hlo := (hloc2 r_surv).2.2.1
      have hne_p : r_surv ≠ p := fun h => hpE0 (h ▸ hr_surv)
      have hne_q : r_surv ≠ q := fun h => hqE0 (h ▸ hr_surv)
      have hpr_tk : ∀ n (loc : ObjLocal P S M V),
          (objTickRangeLocal π r_surv Δ n loc).2.2.1 = loc.2.2.1 := by
        intro n; induction n with
        | zero => intro _; rfl
        | succ m ihm => intro loc; exact ihm loc
      have hpr_rcv : ∀ pkts (loc : ObjLocal P S M V),
          (objRecvListLocal π r_surv Δ loc pkts).2.2.1 = loc.2.2.1 := by
        intro pkts; induction pkts with
        | nil => intro _; rfl
        | cons _ rest ihr => intro loc; exact ihr _
      have hpr_idle : ∀ n, (objRound1Idle π r_surv n).2.2.1 = none := by
        intro n; induction n with | zero => rfl | succ m ihm => exact ihm
      dsimp only [] at hlo
      rw [hlo, hpr_tk, hpr_rcv]
      simp only [hne_p, hne_q, ↓reduceIte]
      exact hpr_idle Δ
    have hev2Δ : (σ side).events (2 * Δ) =
        preDecOf side ++ [.propose r_surv v₀] ++
          canonicalObjSyncEvents Alive orderAlive (sPropOf side) := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 2 * Δ ≠ 0)
      have hm' : m + 1 = 2 * Δ := hm.symm
      have heq : (σ side).events (2 * Δ) =
          (objSplicedRec π Δ p q r_surv v₀ v₁ propFirst₀ propFirst₁ E₀ E₁
            orderE0Star orderE1Star orderF keys1_r0 keys1_r1 keys2_r0 keys2_r1 side (m + 1)).2 := by
        rw [hm']; rfl
      have hs2_eq : s2 =
          π.stepList m
            (objSplicedRec π Δ p q r_surv v₀ v₁ propFirst₀ propFirst₁ E₀ E₁
              orderE0Star orderE1Star orderF keys1_r0 keys1_r1 keys2_r0 keys2_r1 side m).1
            (objSplicedRec π Δ p q r_surv v₀ v₁ propFirst₀ propFirst₁ E₀ E₁
              orderE0Star orderE1Star orderF keys1_r0 keys1_r1 keys2_r0 keys2_r1 side m).2 := by
        dsimp only [s2]; conv_lhs => rw [hm]
        rw [ObjectRun.stateBefore_succ, objSplicedRun_stateBefore]; rfl
      rw [heq, objSplicedRec_succ]
      have h1 : ¬ (2 * Δ < Δ) := by omega
      have h2 : ¬ (2 * Δ = Δ) := by omega
      have h3 : ¬ (2 * Δ < 2 * Δ) := by omega
      simp only [hm', h1, h2, h3, ↓reduceIte, ← hs2_eq]
      dsimp only [preDecOf, sPropOf, sMidOf, orderAlive, orderCrash]
      rw [hAlive_toFinset]
    exact ⟨hen_pre, hMid_cr, hMid_ret, hMid_rsurv,
      fun x hx => ⟨hkeep_pre.1 x hx, hkeep_pre.2.1 x hx, hkeep_pre.2.2.1 x hx⟩,
      hkeep_pre.2.2.2, obj_stepList_delivered_lt π (2 * Δ) hen_pre hlt2, hev2Δ⟩
  -- Validity & post-`2 * Δ` canonical synchronous continuation.
  have hPost : ∀ side : Bool,
      let pSide := if side then q else p
      let vSide := if side then v₁ else v₀
      (σ side).Valid π Δ f ∧
      (∀ x, x ∈ (σ side).Correct π ↔ x ∈ Alive) ∧
      ((σ side).stateAfter π (2 * Δ)).returned pSide = some vSide ∧
      ((σ side).stateAfter π (2 * Δ)).proposed r_surv = some v₀ ∧
      (∀ k id, id ∈ ((σ side).stateAfter π (2 * Δ + k)).delivered →
        id < ((σ side).stateAfter π (2 * Δ + k)).sent.length) ∧
      (∀ m, (σ side).events (2 * Δ + (m + 1)) =
        canonicalObjSyncEvents Alive orderAlive ((σ side).stateBefore π (2 * Δ + (m + 1)))) := by
    intro side
    have hM := hMid side
    let pSide := if side then q else p
    have hpSide_C : pSide ∈ Crash := by cases side <;> simp [pSide, Crash]
    have hpSide_notA : pSide ∉ Alive := Finset.disjoint_right.mp hdisj_AC hpSide_C
    have hev_gt : ∀ m, (σ side).events (2 * Δ + (m + 1)) =
        canonicalObjSyncEvents Alive orderAlive ((σ side).stateBefore π (2 * Δ + (m + 1))) := by
      intro m
      have heq : (σ side).events (2 * Δ + (m + 1)) =
          (objSplicedRec π Δ p q r_surv v₀ v₁ propFirst₀ propFirst₁ E₀ E₁
            orderE0Star orderE1Star orderF keys1_r0 keys1_r1 keys2_r0 keys2_r1 side
            ((2 * Δ + m) + 1)).2 := rfl
      have hsb_eq : (σ side).stateBefore π (2 * Δ + (m + 1)) =
          π.stepList (2 * Δ + m)
            (objSplicedRec π Δ p q r_surv v₀ v₁ propFirst₀ propFirst₁ E₀ E₁
              orderE0Star orderE1Star orderF keys1_r0 keys1_r1 keys2_r0 keys2_r1 side
              (2 * Δ + m)).1
            (objSplicedRec π Δ p q r_surv v₀ v₁ propFirst₀ propFirst₁ E₀ E₁
              orderE0Star orderE1Star orderF keys1_r0 keys1_r1 keys2_r0 keys2_r1 side
              (2 * Δ + m)).2 := by
        rw [show 2 * Δ + (m + 1) = (2 * Δ + m) + 1 by omega, ObjectRun.stateBefore_succ,
          objSplicedRun_stateBefore]; rfl
      rw [heq, objSplicedRec_succ]
      have h1 : ¬ (2 * Δ + m + 1 < Δ) := by omega
      have h2 : ¬ (2 * Δ + m + 1 = Δ) := by omega
      have h3 : ¬ (2 * Δ + m + 1 < 2 * Δ) := by omega
      have h4 : ¬ (2 * Δ + m + 1 = 2 * Δ) := by omega
      simp only [h1, h2, h3, h4, ↓reduceIte, ← hsb_eq]
      dsimp only [orderAlive]; rw [hAlive_toFinset]
    have hge2Δ_step : ∀ k,
        π.ListEnabled (2 * Δ + k) ((σ side).stateBefore π (2 * Δ + k))
          ((σ side).events (2 * Δ + k)) ∧
        ((σ side).stateAfter π (2 * Δ + k)).crashed = Crash ∧
        (∀ x, ((σ side).events (2 * Δ + k)).countP (ObjectAction.isTick x) ≤ 1) ∧
        (∀ x ∈ Alive, .tick x ∈ (σ side).events (2 * Δ + k)) ∧
        (∀ id ∈ ((σ side).stateAfter π (2 * Δ + k)).delivered,
          id < ((σ side).stateAfter π (2 * Δ + k)).sent.length) := by
      intro k
      induction k with
      | zero =>
        simp only [Nat.add_zero]
        have hr_en : (sMidOf side).ActionEnabled (.propose r_surv v₀) :=
          ⟨by rw [hM.2.1]; exact Finset.disjoint_left.mp hdisj_AC (Finset.mem_union_left _ hr_surv),
            hM.2.2.2.1⟩
        have hsProp_cr : (sPropOf side).crashed = Crash := hM.2.1
        have hcan := obj_canonicalSyncEvents_valid π Alive orderAlive hndAlive hmemAlive
          (2 * Δ) (sPropOf side) (fun x hx => by
            rw [hsProp_cr]; exact Finset.disjoint_left.mp hdisj_AC hx)
        have hen2Δ : π.ListEnabled (2 * Δ) ((σ side).stateBefore π (2 * Δ))
            ((σ side).events (2 * Δ)) := by
          rw [hM.2.2.2.2.2.2.2, ObjectProtocol.listEnabled_append,
            ObjectProtocol.listEnabled_append]
          refine ⟨⟨hM.1, hr_en, trivial⟩, ?_⟩
          simpa [ObjectProtocol.stepList_append, ObjectProtocol.stepList_cons,
            ObjectProtocol.stepList_nil, sPropOf, sMidOf] using hcan.1
        refine ⟨hen2Δ, ?_, ?_, ?_, ?_⟩
        · rw [ObjectRun.stateAfter_eq, hM.2.2.2.2.2.2.2, ObjectProtocol.stepList_append,
            ObjectProtocol.stepList_append, ObjectProtocol.stepList_cons,
            ObjectProtocol.stepList_nil, hcan.2.1, hsProp_cr]
        · intro x
          rw [hM.2.2.2.2.2.2.2, List.countP_append, List.countP_append]
          have hpre_c : (preDecOf side).countP (ObjectAction.isTick x) =
              if x = pSide then 1 else 0 := by
            dsimp only [preDecOf, pSide]
            rw [List.countP_append, List.countP_append, obj_deliver_list_countP_zero,
              obj_crashList_countP_zero, Nat.zero_add, Nat.add_zero]
            by_cases hxp : x = (if side then q else p) <;>
              simp [ObjectAction.isTick_tick, hxp, Ne.symm]
          have hpr_c : ([ObjectAction.propose r_surv v₀]).countP (ObjectAction.isTick x) = 0 := rfl
          have hcan_c : (canonicalObjSyncEvents Alive orderAlive (sPropOf side)).countP
              (ObjectAction.isTick x) = if x ∈ Alive then 1 else 0 := by
            rw [canonicalObjSyncEvents_eq, List.countP_append, obj_deliver_list_countP_zero,
              Nat.zero_add]
            by_cases hxA : x ∈ Alive
            · have hle := countP_isTick_map_tick_le_one (V := V) hndAlive x
              have hpos : 0 < (orderAlive.map (ObjectAction.tick (V := V))).countP
                  (ObjectAction.isTick x) :=
                List.countP_pos_iff.mpr ⟨.tick x, List.mem_map.mpr ⟨x, (hmemAlive x).mpr hxA, rfl⟩,
                  by simp [ObjectAction.isTick_tick]⟩
              simp only [hxA, ↓reduceIte]; omega
            · simp only [hxA, ↓reduceIte]
              rw [List.countP_eq_zero]; intro a ha
              obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
              simp only [ObjectAction.isTick_tick, decide_eq_true_eq]
              intro hxy; exact hxA (hxy ▸ (hmemAlive y).mp hy)
          rw [hpre_c, hpr_c, hcan_c, Nat.add_zero]
          by_cases hxp : x = pSide
          · rw [hxp]; simp [hpSide_notA]
          · by_cases hxA : x ∈ Alive <;> simp [hxp, hxA]
        · intro x hx
          rw [hM.2.2.2.2.2.2.2]; exact List.mem_append_right _ (hcan.2.2.2.2 x hx)
        · rw [ObjectRun.stateAfter_eq]
          exact obj_stepList_delivered_lt π (2 * Δ) hen2Δ (h2Δ_side side).2.1
      | succ m ihm =>
        generalize hs_eq : (σ side).stateBefore π (2 * Δ + (m + 1)) = sCur
        have hcr_before : sCur.crashed = Crash := by rw [← hs_eq]; exact ihm.2.1
        have hcan := obj_canonicalSyncEvents_valid π Alive orderAlive hndAlive hmemAlive
          (2 * Δ + (m + 1)) sCur (fun x hx => by
            rw [hcr_before]; exact Finset.disjoint_left.mp hdisj_AC hx)
        have hev_m : (σ side).events (2 * Δ + (m + 1)) =
            canonicalObjSyncEvents Alive orderAlive sCur := by rw [← hs_eq]; exact hev_gt m
        have hlt_cur : ∀ id ∈ sCur.delivered, id < sCur.sent.length := by
          rw [← hs_eq]; exact ihm.2.2.2.2
        refine ⟨hev_m ▸ hcan.1, ?_, hev_m ▸ hcan.2.2.2.1, hev_m ▸ hcan.2.2.2.2, ?_⟩
        · rw [ObjectRun.stateAfter_eq, hs_eq, hev_m, hcan.2.1, hcr_before]
        · rw [ObjectRun.stateAfter_eq, hs_eq, hev_m]
          exact obj_stepList_delivered_lt π _ hcan.1 hlt_cur
    have hcorr : ∀ x, x ∈ (σ side).Correct π ↔ x ∈ Alive := by
      intro x; rw [ObjectRun.mem_correct_iff]
      constructor
      · intro h
        have h0 := h (2 * Δ)
        have hc := (hge2Δ_step 0).2.1; simp only [Nat.add_zero] at hc
        rw [hc] at h0; rw [hAlive_eq_sdiff]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h0⟩
      · intro hx t
        by_cases ht : t < 2 * Δ
        · have hsub := ObjectRun.stateBefore_crashed_mono π (σ side) (by omega : t + 1 ≤ 2 * Δ)
          intro hm; have hm' := hsub hm; rw [(h2Δ_side side).1] at hm'; cases hm'
        · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt ht)
          rw [(hge2Δ_step k).2.1]; exact Finset.disjoint_left.mp hdisj_AC hx
    have hfault : ∀ x, x ∈ (σ side).Faulty π ↔ x ∈ Crash := by
      intro x; rw [← not_iff_not, ObjectRun.not_mem_faulty_iff_mem_correct, hcorr x,
        hAlive_eq_sdiff]; simp
    have hval : (σ side).Valid π Δ f := {
      enabled := fun t => by
        by_cases ht : t < 2 * Δ
        · exact ((h2Δ_side side).2.2.2.1 t (by have := hΔ; omega)).1
        · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt ht)
          exact (hge2Δ_step k).1
      tick_nodup := fun t x => by
        by_cases ht : t < 2 * Δ
        · exact le_of_eq (((h2Δ_side side).2.2.2.1 t (by have := hΔ; omega)).2 x)
        · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt ht)
          exact (hge2Δ_step k).2.2.1 x
      tick_live := fun t x hx => by
        by_cases ht : t < 2 * Δ
        · have hc := ((h2Δ_side side).2.2.2.1 t (by have := hΔ; omega)).2 x
          obtain ⟨a, ha, his⟩ := List.countP_pos_iff.mp
            (by rw [hc]; exact Nat.zero_lt_one :
              0 < ((σ side).events t).countP (ObjectAction.isTick x))
          cases a with
          | tick y =>
            simp only [ObjectAction.isTick_tick, decide_eq_true_eq] at his; subst his; exact ha
          | deliver _ | crash _ | propose _ _ =>
            simp [ObjectAction.isTick_deliver, ObjectAction.isTick_crash,
              ObjectAction.isTick_propose] at his
        · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt ht)
          exact (hge2Δ_step k).2.2.2.1 x ((hcorr x).mp hx)
      fault_bound := ⟨Crash, hCrash_le, fun x hx => (hfault x).mp hx⟩
      partial_sync := ⟨2 * Δ, fun t id pkt hget hsrc hdest hle => by
        have hsrcA := (hcorr _).mp hsrc
        have hdestA := (hcorr _).mp hdest
        obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (by omega : 2 * Δ + 1 ≤ t)
        have ht_eq : t = 2 * Δ + (m + 1) := by omega
        subst ht_eq
        have hsent_before : ((σ side).stateBefore π (2 * Δ + (m + 1))).sent[id]? = some pkt :=
          obj_sent_before_of_sendTime_lt π (2 * Δ + (m + 1)) _ _ hget (by omega)
        have hcan := obj_canonicalSyncEvents_valid π Alive orderAlive hndAlive hmemAlive
          (2 * Δ + (m + 1)) ((σ side).stateBefore π (2 * Δ + (m + 1)))
          (fun x hx => by
            rw [show (σ side).stateBefore π (2 * Δ + (m + 1)) =
                (σ side).stateAfter π (2 * Δ + m) from rfl, (hge2Δ_step m).2.1]
            exact Finset.disjoint_left.mp hdisj_AC hx)
        rw [ObjectRun.stateAfter_eq, hev_gt m]
        exact hcan.2.2.1 id pkt hsent_before hsrcA hdestA⟩ }
    have hret_2Δ : ((σ side).stateAfter π (2 * Δ)).returned pSide =
        some (if side then v₁ else v₀) := by
      rw [ObjectRun.stateAfter_eq, hM.2.2.2.2.2.2.2, ObjectProtocol.stepList_append,
        ObjectProtocol.stepList_append, ObjectProtocol.stepList_cons, ObjectProtocol.stepList_nil]
      exact obj_returned_mono_stepList π (2 * Δ) (sPropOf side) _
        (obj_returned_mono_stepAction π (2 * Δ) (sMidOf side) (.propose r_surv v₀) hM.2.2.1)
    have hprop_2Δ : ((σ side).stateAfter π (2 * Δ)).proposed r_surv = some v₀ := by
      rw [ObjectRun.stateAfter_eq, hM.2.2.2.2.2.2.2, ObjectProtocol.stepList_append,
        ObjectProtocol.stepList_append, ObjectProtocol.stepList_cons, ObjectProtocol.stepList_nil]
      rw [obj_no_propose_preserves_proposed π (2 * Δ) _ (sPropOf side) (fun x w hm => by
        rcases List.mem_append.mp hm with h1 | h2
        · obtain ⟨_, _, h⟩ := List.mem_map.mp h1; cases h
        · obtain ⟨_, _, h⟩ := List.mem_map.mp h2; cases h)]
      simp [sPropOf, ObjectProtocol.stepAction_propose]
    exact ⟨hval, hcorr, hret_2Δ, hprop_2Δ, fun k => (hge2Δ_step k).2.2.2.2, hev_gt⟩
  have hMid_agree : ObjAliveAgree Alive (sMidOf true) (sMidOf false) := {
    proc_eq := fun x hx =>
      ((hMid true).2.2.2.2.1 x hx).1.trans
        ((h2Δ_agree.proc_eq x hx).trans ((hMid false).2.2.2.2.1 x hx).1.symm)
    proposed_eq := fun x hx =>
      ((hMid true).2.2.2.2.1 x hx).2.1.trans
        ((h2Δ_agree.proposed_eq x hx).trans ((hMid false).2.2.2.2.1 x hx).2.1.symm)
    returned_eq := fun x hx =>
      ((hMid true).2.2.2.2.1 x hx).2.2.trans
        ((h2Δ_agree.returned_eq x hx).trans ((hMid false).2.2.2.2.1 x hx).2.2.symm)
    pending_eq :=
      (hMid true).2.2.2.2.2.1.trans
        (h2Δ_agree.pending_eq.trans (hMid false).2.2.2.2.2.1.symm)
    crashed_disj₁ := fun x hx => by
      rw [(hMid true).2.1]; exact Finset.disjoint_left.mp hdisj_AC hx
    crashed_disj₂ := fun x hx => by
      rw [(hMid false).2.1]; exact Finset.disjoint_left.mp hdisj_AC hx }
  have hProp_agree : ObjAliveAgree Alive (sPropOf true) (sPropOf false) :=
    obj_propose_agree π Alive (2 * Δ) r_surv v₀ (Finset.mem_union_left _ hr_surv)
      hMid_agree (hMid true).2.2.2.2.2.2.1 (hMid false).2.2.2.2.2.2.1
  have hProp_lt : ∀ side : Bool,
      ∀ id ∈ (sPropOf side).delivered, id < (sPropOf side).sent.length := fun side =>
    obj_stepAction_delivered_lt π (2 * Δ)
      ⟨(by rw [(hMid side).2.1]
           exact Finset.disjoint_left.mp hdisj_AC (Finset.mem_union_left _ hr_surv)),
        (hMid side).2.2.2.1⟩
      (hMid side).2.2.2.2.2.2.1
  have hAgree_after : ∀ k,
      ObjAliveAgree Alive ((σ true).stateAfter π (2 * Δ + k))
        ((σ false).stateAfter π (2 * Δ + k)) := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.add_zero]
      have hs_eq : ∀ side : Bool, (σ side).stateAfter π (2 * Δ) =
          π.stepList (2 * Δ) (sPropOf side)
            (canonicalObjSyncEvents Alive orderAlive (sPropOf side)) := by
        intro side
        rw [ObjectRun.stateAfter_eq, (hMid side).2.2.2.2.2.2.2,
          ObjectProtocol.stepList_append, ObjectProtocol.stepList_append,
          ObjectProtocol.stepList_cons, ObjectProtocol.stepList_nil]
      rw [hs_eq true, hs_eq false]
      exact obj_canonicalSyncEvents_agree π Alive orderAlive
        (fun x hx => (hmemAlive x).mp hx) (2 * Δ) hProp_agree (hProp_lt true) (hProp_lt false)
    | succ m ih =>
      rw [ObjectRun.stateAfter_eq, ObjectRun.stateAfter_eq,
        (hPost true).2.2.2.2.2 m, (hPost false).2.2.2.2.2 m]
      exact obj_canonicalSyncEvents_agree π Alive orderAlive
        (fun x hx => (hmemAlive x).mp hx) (2 * Δ + (m + 1)) ih
        ((hPost true).2.2.2.2.1 m) ((hPost false).2.2.2.2.1 m)
  obtain ⟨T, w, hw⟩ := hres.termination (σ false) (hPost false).1 r_surv (2 * Δ) v₀
    (((hPost false).2.1 r_surv).mpr (Finset.mem_union_left _ hr_surv)) (hPost false).2.2.2.1
  let T' := max T (2 * Δ)
  have hw_f : ((σ false).stateAfter π T').returned r_surv = some w :=
    obj_stateBefore_returned_mono π (σ false) (by omega : T + 1 ≤ T' + 1) hw
  have hT'_eq : T' = 2 * Δ + (T' - 2 * Δ) := by omega
  have hw_t : ((σ true).stateAfter π T').returned r_surv = some w := by
    rw [hT'_eq, (hAgree_after (T' - 2 * Δ)).returned_eq r_surv (Finset.mem_union_left _ hr_surv),
      ← hT'_eq]
    exact hw_f
  have hret_p : ((σ false).stateAfter π T').returned p = some v₀ :=
    obj_stateBefore_returned_mono π (σ false) (by omega : 2 * Δ + 1 ≤ T' + 1) (hPost false).2.2.1
  have hret_q : ((σ true).stateAfter π T').returned q = some v₁ :=
    obj_stateBefore_returned_mono π (σ true) (by omega : 2 * Δ + 1 ≤ T' + 1) (hPost true).2.2.1
  have heq1 : v₀ = w := hres.agreement (hPost false).1 hret_p hw_f
  have heq2 : v₁ = w := hres.agreement (hPost true).1 hret_q hw_t
  exact hne (heq1.trans heq2.symm)

end Papers.arxiv_2505_03627
