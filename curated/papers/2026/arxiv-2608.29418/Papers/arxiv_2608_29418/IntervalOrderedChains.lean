module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanne Albers, G. Wessel van der Heijden,
   "Scheduling to Maximize Weighted Throughput with an Active-Time Budget", arXiv:2608.29418,
   https://arxiv.org/abs/2608.29418. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_29418.IOCForward
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Appendix A: Backward Correctness & Equivalence of the Balanced SAT to IOC Reduction (Lemma 12)

Proves the backward direction (**Lemma 12**, `lem:np_schedule_to_balancedSAT`,
`arXiv:2608.29418`, `main.tex:957–1001`) and combines it with `ioc_balancedSAT_to_schedule`
(**Lemma 11**) to obtain the full reduction equivalence `balancedSATToIOC_mem_iff`.

## Main results

* `ioc_schedule_to_balancedSAT` (**Lemma 12**): a feasible makespan-`τ` IOC schedule induces a
  balanced satisfying truth assignment.
* `balancedSATToIOC_mem_iff`: exact equivalence between `F ∈ BalancedSAT` and
  `balancedSATToIOC F ∈ IOCDecision` for every well-formed `F`.
-/

public section

namespace Papers.arxiv_2608_29418

open Finset Cslib.Logic.PL Cslib.Algorithms.Lean.Scheduling.Precedence

/-! ### Lemma 12: Feasible makespan-`τ` IOC schedule → balanced satisfying assignment -/

/-- **Lemma 12 (`lem:np_schedule_to_balancedSAT`, `main.tex:957–1001`)**: If a well-formed
`BalancedSATInstance` `F` (even `numVars`, variables `< numVars`, clauses of length `≤ numVars`)
satisfies `balancedSATToIOC F ∈ IOCDecision`, then `F ∈ BalancedSAT`. -/
theorem ioc_schedule_to_balancedSAT {F : BalancedSATInstance}
    (heven : Even F.numVars)
    (hvars : ∀ c ∈ F.clauses, ∀ l ∈ c, l.1 < F.numVars)
    (hclLen : ∀ c ∈ F.clauses, c.length ≤ F.numVars)
    (hmem : balancedSATToIOC F ∈ IOCDecision) :
    F ∈ BalancedSAT := by
  classical
  set inst := balancedSATToIOC F
  set n := F.numVars
  set m := iocMachines F
  set τ := iocTau F
  have hinstM : inst.machines = m := by dsimp only [inst, m]; rw [balancedSATToIOC_eq]
  have hinstT : inst.target = τ := by dsimp only [inst, τ]; rw [balancedSATToIOC_eq]
  obtain ⟨_, s, hfeas, hmk⟩ := mem_iocDecision_iff.mp hmem
  have hm_eq : m = 2 * n + 2 := iocMachines_eq F
  have hτ2 : 2 ≤ τ := by dsimp only [τ]; rw [iocTau_eq]; omega
  obtain ⟨nh, hnh⟩ := heven
  have hsLt : ∀ job : IOCJob inst, s job < τ := fun job ↦ by
    have := makespan_le_iff.mp hmk job; rw [hinstT] at this; omega
  have hmem_run : ∀ t (job : IOCJob inst), job ∈ running (fun _ ↦ 1) s t ↔ s job = t := by
    intro t job; rw [mem_running]; omega
  -- Step A: Backbone critical chain forces `s` bounds from interval endpoints.
  have hex_crit : ∀ a < τ, ∃ job : IOCJob inst,
      (inst.chains[job.1]).left = 2 * (a : ℤ) ∧ (inst.chains[job.1]).right ≤ 2 * (a : ℤ) + 1 := by
    intro a ha
    by_cases ha0 : a = 0
    · subst ha0
      obtain ⟨i, hch, _⟩ := exists_chainIdx_of_mem_labeledChains (mem_labeledChains_bL (F := F)
        (i := 0) (by rw [iocMachines_eq]; omega))
      exact ⟨⟨i, ⟨0, by rw [hch]; dsimp only; omega⟩⟩,
        by rw [hch]; norm_num, by rw [hch]; norm_num⟩
    · by_cases haR : a = τ - 1
      · subst haR
        obtain ⟨i, hch, _⟩ := exists_chainIdx_of_mem_labeledChains (mem_labeledChains_bR (F := F)
          (i := 0) (by rw [iocMachines_eq]; omega))
        exact ⟨⟨i, ⟨0, by rw [hch]; dsimp only; omega⟩⟩,
          by rw [hch], by rw [hch]; dsimp only; omega⟩
      · have haLt : a < iocTau F - 1 := by dsimp only [τ] at ha haR; omega
        rcases backbone_partition F (by omega) haLt with ⟨c, hc, rfl⟩ | ⟨occ, hocc, rfl⟩
        · obtain ⟨i, hch, _⟩ := exists_chainIdx_of_mem_labeledChains
            (mem_labeledChains_bC hc (i := 0) (Nat.succ_pos _))
          exact ⟨⟨i, ⟨0, by rw [hch]; dsimp only; omega⟩⟩,
            by rw [hch], by rw [hch]; dsimp only; omega⟩
        · obtain ⟨i, hch, _⟩ := exists_chainIdx_of_mem_labeledChains (mem_labeledChains_varX hocc)
          exact ⟨⟨i, ⟨0, by rw [hch]; dsimp only; omega⟩⟩,
            by rw [hch], by rw [hch]⟩
  choose crit hcritL hcritR using hex_crit
  have hcrit_step : ∀ a (ha : a + 1 < τ), s (crit a (by omega)) + 1 ≤ s (crit (a + 1) ha) := by
    intro a ha; refine hfeas.prec_le _ _ ((iocPrec_iff _ _ _).mpr (Or.inr ?_))
    have h1 := hcritR a (by omega); have h2 := hcritL (a + 1) ha; push_cast at h2; omega
  have hcrit_ge : ∀ a (ha : a < τ), a ≤ s (crit a ha) := by
    intro a; induction a with
    | zero => intro _; exact Nat.zero_le _
    | succ a ih => intro ha; have := ih (by omega); have := hcrit_step a ha; omega
  have hcrit_le : ∀ a (ha : a < τ), s (crit a ha) ≤ a := by
    have hdown : ∀ d (a : ℕ) (ha : a + d < τ),
        s (crit a (by omega)) + d ≤ s (crit (a + d) ha) := by
      intro d; induction d with
      | zero => intro a _; simp
      | succ d ih =>
        intro a ha; have h1 := ih a (by omega); have h2 := hcrit_step (a + d) (by omega)
        have heq : a + (d + 1) = (a + d) + 1 := by omega
        simp only [heq]; omega
    intro a ha
    have h1 := hdown (τ - 1 - a) a (by omega)
    have h2 := hsLt (crit (a + (τ - 1 - a)) (by omega))
    omega
  have hcrit_eq : ∀ a (ha : a < τ), s (crit a ha) = a := fun a ha ↦
    le_antisymm (hcrit_le a ha) (hcrit_ge a ha)
  have hforced_ge : ∀ (job : IOCJob inst) (a : ℕ), a < τ → 2 * (a : ℤ) ≤ (inst.chains[job.1]).left →
      a ≤ s job := by
    intro job a ha hL
    cases a with
    | zero => exact Nat.zero_le _
    | succ a' =>
      have h1 := hfeas.prec_le (crit a' (by omega)) job ((iocPrec_iff _ _ _).mpr (Or.inr (by
        have := hcritR a' (by omega); push_cast at hL; omega)))
      rw [hcrit_eq a' (by omega)] at h1; omega
  have hforced_le : ∀ (job : IOCJob inst) (a : ℕ), a < τ →
      (inst.chains[job.1]).right ≤ 2 * (a : ℤ) + 1 → s job ≤ a := by
    intro job a ha hR
    by_cases hlast : a + 1 = τ
    · have := hsLt job; omega
    · have h1 := hfeas.prec_le job (crit (a + 1) (by omega)) ((iocPrec_iff _ _ _).mpr (Or.inr (by
        have := hcritL (a + 1) (by omega); push_cast at this; omega)))
      rw [hcrit_eq (a + 1) (by omega)] at h1; omega
  -- Step B: Super-chain `zJob r t` (`r < n`, `t < τ - 1`) covering all `τ - 1` copy jobs of `r`.
  have hex_zSeg : ∀ (r : ℕ) (hr : r < n) (t : ℕ) (ht : t < τ - 1),
      ∃ (seg : ℕ) (hseg : seg < (varOccPositions F r).length + 1),
        let p := ((0 :: varOccPositions F r).zip (varOccPositions F r ++ [τ - 1])).zipIdx[seg]'(by
          simp [List.length_zip]; omega)
        p.1.1 ≤ t ∧ t < p.1.2 := by
    intro r _ t ht
    have hsp := zZip_spec hτ2 (varOccPositions_spec F r).1 (varOccPositions_spec F r).2
    set occPos := varOccPositions F r
    have hrec : ∀ (k : ℕ) (hk : k ≤ occPos.length),
        t < (((0 :: occPos).zip (occPos ++ [τ - 1])).zipIdx[k]'(by
          rw [hsp.1]; omega)).1.2 →
        ∃ (seg : ℕ) (hseg : seg ≤ k),
          let p := ((0 :: occPos).zip (occPos ++ [τ - 1])).zipIdx[seg]'(by
            rw [hsp.1]; omega)
          p.1.1 ≤ t ∧ t < p.1.2 := by
      intro k hk
      induction k with
      | zero =>
        intro hlt
        refine ⟨0, le_rfl, ?_, hlt⟩
        have h0 := (hsp.2 0 (Nat.succ_pos _)).2.2.2.1 rfl; omega
      | succ k ih =>
        intro hlt
        have hlink : (((0 :: occPos).zip (occPos ++ [τ - 1])).zipIdx[k]'(by
            rw [hsp.1]; omega)).1.2 =
          (((0 :: occPos).zip (occPos ++ [τ - 1])).zipIdx[k + 1]'(by
            rw [hsp.1]; omega)).1.1 := by
          have h1 := (hsp.2 k (by omega)).2.2.2.2.2.1 (by omega)
          have h2 := (hsp.2 (k + 1) (by omega)).2.2.2.2.1 (Nat.succ_pos k)
          simpa using h1.trans h2.symm
        by_cases hprev : t < (((0 :: occPos).zip (occPos ++ [τ - 1])).zipIdx[k]'(by
            rw [hsp.1]; omega)).1.2
        · obtain ⟨seg, hseg, h1, h2⟩ := ih (by omega) hprev
          exact ⟨seg, by omega, h1, h2⟩
        · exact ⟨k + 1, le_rfl, by omega, hlt⟩
    have hlast : (((0 :: occPos).zip (occPos ++ [τ - 1])).zipIdx[occPos.length]'(by
        dsimp only [occPos]; rw [hsp.1]; exact Nat.lt_succ_self _)).1.2 = τ - 1 :=
      (hsp.2 occPos.length (by omega)).2.2.2.2.2.2 rfl
    obtain ⟨seg, hseg, h1, h2⟩ := hrec occPos.length le_rfl (by rw [hlast]; exact ht)
    exact ⟨seg, Nat.lt_succ_of_le hseg, h1, h2⟩
  have hex_zJob : ∀ (r : ℕ) (hr : r < n) (t : ℕ) (ht : t < τ - 1),
      ∃ (job : IOCJob inst) (lo hi seg : ℕ),
        lo ≤ t ∧ t < hi ∧ seg < (varOccPositions F r).length + 1 ∧
        inst.chains[job.1] = ⟨hi - lo, if seg = 0 then 0 else 2 * (lo : ℤ) + 1, 2 * (hi : ℤ)⟩ ∧
        iocLabelOf F job.1 = IOCLabel.copyZ r lo hi seg ∧
        job.2.val = t - lo := by
    intro r hr t ht
    obtain ⟨seg, hseg, h1, h2⟩ := hex_zSeg r hr t ht
    have hsp := (zZip_spec hτ2 (varOccPositions_spec F r).1 (varOccPositions_spec F r).2).2 seg hseg
    set p := ((0 :: varOccPositions F r).zip (varOccPositions F r ++ [τ - 1])).zipIdx[seg]'(by
      simp [List.length_zip]; omega)
    obtain ⟨i, hch, hget⟩ := exists_chainIdx_of_mem_labeledChains (mem_labeledChains_copyZ hr hseg)
    have hchLen : (inst.chains[i]).length = p.1.2 - p.1.1 := congrArg IOCChain.length hch
    refine ⟨⟨i, ⟨t - p.1.1, by rw [hchLen]; omega⟩⟩, p.1.1, p.1.2, seg, h1, h2, hseg,
      ?_, ?_, rfl⟩
    · rw [hch, hsp.1]
    · rw [hget, hsp.1]
  choose zJob zLo zHi zSeg hzLo hzHi hzSegLT hzCh hzLbl hzU using hex_zJob
  have hz_step : ∀ r (hr : r < n) t (ht : t + 1 < τ - 1),
      s (zJob r hr t (by omega)) + 1 ≤ s (zJob r hr (t + 1) ht) := by
    intro r hr t ht
    refine hfeas.prec_le _ _ ?_
    have hsp := zZip_spec hτ2 (varOccPositions_spec F r).1 (varOccPositions_spec F r).2
    set seg₁ := zSeg r hr t (by omega)
    set seg₂ := zSeg r hr (t + 1) ht
    have hlo₁ := hzLo r hr t (by omega); have hhi₁ := hzHi r hr t (by omega)
    have hlo₂ := hzLo r hr (t + 1) ht; have hhi₂ := hzHi r hr (t + 1) ht
    have hmem₁ := job_mem_labeledChains F (zJob r hr t (by omega)).1
    have hmem₂ := job_mem_labeledChains F (zJob r hr (t + 1) ht).1
    rw [hzLbl r hr t (by omega)] at hmem₁; rw [hzLbl r hr (t + 1) ht] at hmem₂
    obtain ⟨_, hs1, hg1, _⟩ := of_labeledChains_copyZ hmem₁
    obtain ⟨_, hs2, hg2, _⟩ := of_labeledChains_copyZ hmem₂
    have hdisj_seg : ∀ a b (hab : a < b) (hb : b < (varOccPositions F r).length + 1),
        (((0 :: varOccPositions F r).zip (varOccPositions F r ++ [τ - 1])).zipIdx[a]'(by
          rw [hsp.1]; omega)).1.2 ≤
        (((0 :: varOccPositions F r).zip (varOccPositions F r ++ [τ - 1])).zipIdx[b]'(by
          rw [hsp.1]; omega)).1.1 := by
      intro a b hab hb
      have ha := (hsp.2 a (by omega)).2.2.2.2.2.1 (by omega)
      have hb' := (hsp.2 b hb).2.2.2.2.1 (by omega)
      rw [ha, hb']
      by_cases h1 : a = b - 1
      · subst h1; exact le_rfl
      · exact (List.pairwise_iff_getElem.mp (varOccPositions_spec F r).1 a (b - 1)
          (by omega) (by omega) (by omega)).le
    rcases lt_trichotomy seg₁ seg₂ with hlt | heq | hgt
    · rw [iocPrec_iff]; right
      have hle := hdisj_seg seg₁ seg₂ hlt hs2
      rw [hg1, hg2] at hle; dsimp only at hle
      rw [hzCh r hr t (by omega), hzCh r hr (t + 1) ht]
      have hne0 : zSeg r hr (t + 1) ht ≠ 0 := by dsimp only [seg₂] at hlt; omega
      simp only [hne0, ↓reduceIte]; omega
    · rw [iocPrec_iff]; left
      have heq' : zSeg r hr t (by omega) = zSeg r hr (t + 1) ht := heq
      have hpair : ((zLo r hr t (by omega), zHi r hr t (by omega)), zSeg r hr t (by omega)) =
          ((zLo r hr (t + 1) ht, zHi r hr (t + 1) ht), zSeg r hr (t + 1) ht) := by
        rw [← hg1, ← hg2]; congr 1
      have hloEq : zLo r hr t (by omega) = zLo r hr (t + 1) ht :=
        congrArg (fun x ↦ x.1.1) hpair
      have hhiEq : zHi r hr t (by omega) = zHi r hr (t + 1) ht :=
        congrArg (fun x ↦ x.1.2) hpair
      have hchEq : (zJob r hr t (by omega)).1 = (zJob r hr (t + 1) ht).1 :=
        labeledChains_idx_eq_of_snd_eq (by
          rw [hzLbl r hr t (by omega), hzLbl r hr (t + 1) ht, hloEq, hhiEq, heq'])
      refine ⟨hchEq, ?_⟩
      rw [hzU r hr t (by omega), hzU r hr (t + 1) ht]; omega
    · have hle := hdisj_seg seg₂ seg₁ hgt hs1
      rw [hg1, hg2] at hle; dsimp only at hle; omega
  have hz_ge : ∀ r (hr : r < n) t (ht : t < τ - 1),
      s (zJob r hr 0 (by omega)) + t ≤ s (zJob r hr t ht) := by
    intro r hr t; induction t with
    | zero => intro _; simp
    | succ t ih => intro ht; have := ih (by omega); have := hz_step r hr t ht; omega
  have hz_le : ∀ r (hr : r < n) t (ht : t < τ - 1),
      s (zJob r hr t ht) + (τ - 2 - t) ≤ s (zJob r hr (τ - 2) (by omega)) := by
    intro r hr
    have hdown : ∀ d (t : ℕ) (ht : t + d < τ - 1),
        s (zJob r hr t (by omega)) + d ≤ s (zJob r hr (t + d) ht) := by
      intro d; induction d with
      | zero => intro t _; simp
      | succ d ih =>
        intro t ht; have := ih t (by omega); have := hz_step r hr (t + d) (by omega)
        have heq : t + (d + 1) = (t + d) + 1 := by omega
        simp only [heq]; omega
    intro t ht
    have h1 := hdown (τ - 2 - t) t (by omega)
    have heq : t + (τ - 2 - t) = τ - 2 := by omega
    simpa only [heq] using h1
  -- Step C: Endpoint capacity counting at `L = 0` and `R = τ - 1` forces balance & exact `Z` slots!
  let Lset : Finset ℕ := (Finset.range n).filter fun r ↦
    if hr : r < n then s (zJob r hr 0 (by omega)) = 0 else False
  let Rset : Finset ℕ := (Finset.range n).filter fun r ↦
    if hr : r < n then s (zJob r hr (τ - 2) (by omega)) = τ - 1 else False
  have hLR_cover : Lset ∪ Rset = Finset.range n := by
    ext r
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Lset, Rset]
    constructor
    · rintro (⟨hr, _⟩ | ⟨hr, _⟩) <;> exact hr
    · intro hr
      by_cases hL : s (zJob r hr 0 (by omega)) = 0
      · exact Or.inl ⟨hr, by simp [hr, hL]⟩
      · right; refine ⟨hr, ?_⟩
        simp only [hr, ↓reduceDIte]
        have h1 := hz_ge r hr (τ - 2) (by omega)
        have h2 := hsLt (zJob r hr (τ - 2) (by omega))
        omega
  -- At slot `0`: `m - n/2` fillers `bL` + `Lset.card` copy jobs `zJob r 0` ⇒ `Lset.card ≤ n/2`.
  have hL_le : Lset.card ≤ n / 2 := by
    let embL : ℕ ⊕ ℕ → IOCJob inst := fun x ↦
      match x with
      | Sum.inl i =>
        if hi : i < m - n / 2 then
          let h := exists_chainIdx_of_mem_labeledChains (mem_labeledChains_bL hi)
          ⟨h.choose, ⟨0, by rw [h.choose_spec.1]; dsimp only; omega⟩⟩
        else crit 0 (by omega)
      | Sum.inr r =>
        if hr : r < n then zJob r hr 0 (by omega) else crit 0 (by omega)
    let domL : Finset (ℕ ⊕ ℕ) :=
      (Finset.range (m - n / 2)).image Sum.inl ∪ Lset.image Sum.inr
    have hdom_card : domL.card = (m - n / 2) + Lset.card := by
      rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ Sum.inl_injective,
        Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_range]
      rw [Finset.disjoint_left]; intro x hx1 hx2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨_, _, he⟩ := Finset.mem_image.mp hx2; cases he
    have hmaps : ∀ x ∈ domL, embL x ∈ running (fun _ ↦ 1) s 0 := by
      intro x hx
      rw [hmem_run]
      rcases Finset.mem_union.mp hx with h1 | h2
      · obtain ⟨i, hiR, rfl⟩ := Finset.mem_image.mp h1
        have hi : i < m - n / 2 := Finset.mem_range.mp hiR
        dsimp only [embL]; simp only [hi, ↓reduceDIte]
        set h := exists_chainIdx_of_mem_labeledChains (mem_labeledChains_bL hi)
        have hle := hforced_le ⟨h.choose, ⟨0, by rw [h.choose_spec.1]; dsimp only; omega⟩⟩
          0 (by omega) (by rw [h.choose_spec.1]; norm_num)
        omega
      · obtain ⟨r, hrL, rfl⟩ := Finset.mem_image.mp h2
        obtain ⟨hrR, hsr⟩ := Finset.mem_filter.mp hrL
        have hr : r < n := Finset.mem_range.mp hrR
        simp only [hr, ↓reduceDIte] at hsr
        dsimp only [embL]; simp only [hr, ↓reduceDIte]; exact hsr
    have hinj : Set.InjOn embL domL := by
      intro x₁ hx₁ x₂ hx₂ heq
      rcases Finset.mem_union.mp hx₁ with h1 | h1 <;> rcases Finset.mem_union.mp hx₂ with h2 | h2
      · obtain ⟨i₁, hi₁, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨i₂, hi₂, rfl⟩ := Finset.mem_image.mp h2
        have h1lt := Finset.mem_range.mp hi₁; have h2lt := Finset.mem_range.mp hi₂
        dsimp only [embL] at heq; simp only [h1lt, h2lt, ↓reduceDIte] at heq
        have hfst := congrArg Sigma.fst heq
        have hlbl₁ :=
          (exists_chainIdx_of_mem_labeledChains (mem_labeledChains_bL h1lt)).choose_spec.2
        have hlbl₂ :=
          (exists_chainIdx_of_mem_labeledChains (mem_labeledChains_bL h2lt)).choose_spec.2
        have h2 := congrArg (iocLabelOf F) hfst
        rw [hlbl₁, hlbl₂] at h2; cases h2; rfl
      · obtain ⟨i₁, hi₁, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨r₂, hr₂, rfl⟩ := Finset.mem_image.mp h2
        have h1lt := Finset.mem_range.mp hi₁
        have h2lt := Finset.mem_range.mp (Finset.mem_filter.mp hr₂).1
        dsimp only [embL] at heq; simp only [h1lt, h2lt, ↓reduceDIte] at heq
        have hfst := congrArg Sigma.fst heq
        have hlbl₁ :=
          (exists_chainIdx_of_mem_labeledChains (mem_labeledChains_bL h1lt)).choose_spec.2
        have h2 := congrArg (iocLabelOf F) hfst
        rw [hlbl₁, hzLbl r₂ h2lt 0 (by omega)] at h2; cases h2
      · obtain ⟨r₁, hr₁, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨i₂, hi₂, rfl⟩ := Finset.mem_image.mp h2
        have h1lt := Finset.mem_range.mp (Finset.mem_filter.mp hr₁).1
        have h2lt := Finset.mem_range.mp hi₂
        dsimp only [embL] at heq; simp only [h1lt, h2lt, ↓reduceDIte] at heq
        have hfst := congrArg Sigma.fst heq
        have hlbl₂ :=
          (exists_chainIdx_of_mem_labeledChains (mem_labeledChains_bL h2lt)).choose_spec.2
        have h2 := congrArg (iocLabelOf F) hfst
        rw [hzLbl r₁ h1lt 0 (by omega), hlbl₂] at h2; cases h2
      · obtain ⟨r₁, hr₁, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨r₂, hr₂, rfl⟩ := Finset.mem_image.mp h2
        have h1lt := Finset.mem_range.mp (Finset.mem_filter.mp hr₁).1
        have h2lt := Finset.mem_range.mp (Finset.mem_filter.mp hr₂).1
        dsimp only [embL] at heq; simp only [h1lt, h2lt, ↓reduceDIte] at heq
        have hfst := congrArg Sigma.fst heq
        have h2 := congrArg (iocLabelOf F) hfst
        rw [hzLbl r₁ h1lt 0 (by omega), hzLbl r₂ h2lt 0 (by omega)] at h2; cases h2; rfl
    have hle := (Finset.card_le_card_of_injOn embL hmaps hinj).trans (hfeas.card_running_le 0)
    rw [hdom_card, hinstM] at hle; omega
  -- At slot `τ - 1`: `m - n/2` fillers `bR` + `Rset.card` copy jobs ⇒ `Rset.card ≤ n/2`.
  have hR_le : Rset.card ≤ n / 2 := by
    let embR : ℕ ⊕ ℕ → IOCJob inst := fun x ↦
      match x with
      | Sum.inl i =>
        if hi : i < m - n / 2 then
          let h := exists_chainIdx_of_mem_labeledChains (mem_labeledChains_bR hi)
          ⟨h.choose, ⟨0, by rw [h.choose_spec.1]; dsimp only; omega⟩⟩
        else crit 0 (by omega)
      | Sum.inr r =>
        if hr : r < n then zJob r hr (τ - 2) (by omega) else crit 0 (by omega)
    let domR : Finset (ℕ ⊕ ℕ) :=
      (Finset.range (m - n / 2)).image Sum.inl ∪ Rset.image Sum.inr
    have hdom_card : domR.card = (m - n / 2) + Rset.card := by
      rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ Sum.inl_injective,
        Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_range]
      rw [Finset.disjoint_left]; intro x hx1 hx2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨_, _, he⟩ := Finset.mem_image.mp hx2; cases he
    have hmaps : ∀ x ∈ domR, embR x ∈ running (fun _ ↦ 1) s (τ - 1) := by
      intro x hx
      rw [hmem_run]
      rcases Finset.mem_union.mp hx with h1 | h2
      · obtain ⟨i, hiR, rfl⟩ := Finset.mem_image.mp h1
        have hi : i < m - n / 2 := Finset.mem_range.mp hiR
        dsimp only [embR]; simp only [hi, ↓reduceDIte]
        set h := exists_chainIdx_of_mem_labeledChains (mem_labeledChains_bR hi)
        have hge := hforced_ge ⟨h.choose, ⟨0, by rw [h.choose_spec.1]; dsimp only; omega⟩⟩
          (τ - 1) (by omega) (by rw [h.choose_spec.1])
        have hlt := hsLt ⟨h.choose, ⟨0, by rw [h.choose_spec.1]; dsimp only; omega⟩⟩
        omega
      · obtain ⟨r, hrR, rfl⟩ := Finset.mem_image.mp h2
        obtain ⟨hrRng, hsr⟩ := Finset.mem_filter.mp hrR
        have hr : r < n := Finset.mem_range.mp hrRng
        simp only [hr, ↓reduceDIte] at hsr
        dsimp only [embR]; simp only [hr, ↓reduceDIte]; exact hsr
    have hinj : Set.InjOn embR domR := by
      intro x₁ hx₁ x₂ hx₂ heq
      rcases Finset.mem_union.mp hx₁ with h1 | h1 <;> rcases Finset.mem_union.mp hx₂ with h2 | h2
      · obtain ⟨i₁, hi₁, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨i₂, hi₂, rfl⟩ := Finset.mem_image.mp h2
        have h1lt := Finset.mem_range.mp hi₁; have h2lt := Finset.mem_range.mp hi₂
        dsimp only [embR] at heq; simp only [h1lt, h2lt, ↓reduceDIte] at heq
        have hfst := congrArg Sigma.fst heq
        have hlbl₁ :=
          (exists_chainIdx_of_mem_labeledChains (mem_labeledChains_bR h1lt)).choose_spec.2
        have hlbl₂ :=
          (exists_chainIdx_of_mem_labeledChains (mem_labeledChains_bR h2lt)).choose_spec.2
        have h2 := congrArg (iocLabelOf F) hfst
        rw [hlbl₁, hlbl₂] at h2; cases h2; rfl
      · obtain ⟨i₁, hi₁, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨r₂, hr₂, rfl⟩ := Finset.mem_image.mp h2
        have h1lt := Finset.mem_range.mp hi₁
        have h2lt := Finset.mem_range.mp (Finset.mem_filter.mp hr₂).1
        dsimp only [embR] at heq; simp only [h1lt, h2lt, ↓reduceDIte] at heq
        have hfst := congrArg Sigma.fst heq
        have hlbl₁ :=
          (exists_chainIdx_of_mem_labeledChains (mem_labeledChains_bR h1lt)).choose_spec.2
        have h2 := congrArg (iocLabelOf F) hfst
        rw [hlbl₁, hzLbl r₂ h2lt (τ - 2) (by omega)] at h2; cases h2
      · obtain ⟨r₁, hr₁, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨i₂, hi₂, rfl⟩ := Finset.mem_image.mp h2
        have h1lt := Finset.mem_range.mp (Finset.mem_filter.mp hr₁).1
        have h2lt := Finset.mem_range.mp hi₂
        dsimp only [embR] at heq; simp only [h1lt, h2lt, ↓reduceDIte] at heq
        have hfst := congrArg Sigma.fst heq
        have hlbl₂ :=
          (exists_chainIdx_of_mem_labeledChains (mem_labeledChains_bR h2lt)).choose_spec.2
        have h2 := congrArg (iocLabelOf F) hfst
        rw [hzLbl r₁ h1lt (τ - 2) (by omega), hlbl₂] at h2; cases h2
      · obtain ⟨r₁, hr₁, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨r₂, hr₂, rfl⟩ := Finset.mem_image.mp h2
        have h1lt := Finset.mem_range.mp (Finset.mem_filter.mp hr₁).1
        have h2lt := Finset.mem_range.mp (Finset.mem_filter.mp hr₂).1
        dsimp only [embR] at heq; simp only [h1lt, h2lt, ↓reduceDIte] at heq
        have hfst := congrArg Sigma.fst heq
        have h2 := congrArg (iocLabelOf F) hfst
        rw [hzLbl r₁ h1lt (τ - 2) (by omega), hzLbl r₂ h2lt (τ - 2) (by omega)] at h2; cases h2; rfl
    have hle := (Finset.card_le_card_of_injOn embR hmaps hinj).trans (hfeas.card_running_le (τ - 1))
    rw [hdom_card, hinstM] at hle; omega
  have hLR_exact : Lset.card = n / 2 ∧ Rset.card = n / 2 ∧ Disjoint Lset Rset := by
    have hunion : (Lset ∪ Rset).card = n := by rw [hLR_cover, Finset.card_range]
    have hcard_add := Finset.card_union_add_card_inter Lset Rset
    have hL_eq : Lset.card = n / 2 := by omega
    have hR_eq : Rset.card = n / 2 := by omega
    have hinter : (Lset ∩ Rset).card = 0 := by omega
    exact ⟨hL_eq, hR_eq, Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hinter)⟩
  -- Extracted truth assignment `σ r := decide (r ∈ Rset)`.
  let σ : ℕ → Bool := fun r ↦ decide (r ∈ Rset)
  have hσ_bal : ((Finset.range n).filter fun r ↦ σ r = true).card = n / 2 := by
    have heq : (Finset.range n).filter (fun r ↦ σ r = true) = Rset := by
      ext r; simp only [Finset.mem_filter, Finset.mem_range, σ, decide_eq_true_eq]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_range.mp (Finset.mem_filter.mp h).1, h⟩⟩
    rw [heq]; exact hLR_exact.2.1
  have hz_exact : ∀ (r : ℕ) (hr : r < n) (t : ℕ) (ht : t < τ - 1),
      s (zJob r hr t ht) = if σ r then t + 1 else t := by
    intro r hr t ht
    cases hσr : σ r
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hnotR : r ∉ Rset := by simpa [σ] using hσr
      have hltEnd : s (zJob r hr (τ - 2) (by omega)) < τ - 1 := by
        have hlt := hsLt (zJob r hr (τ - 2) (by omega))
        have hne : s (zJob r hr (τ - 2) (by omega)) ≠ τ - 1 := fun heq ↦
          hnotR (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr, by simp [hr, heq]⟩)
        omega
      have h1 := hz_ge r hr t ht
      have h2 := hz_le r hr t ht
      omega
    · simp only [↓reduceIte]
      have hinR : r ∈ Rset := by simpa [σ] using hσr
      have hnotL : r ∉ Lset := Finset.disjoint_right.mp hLR_exact.2.2 hinR
      have hpos0 : 1 ≤ s (zJob r hr 0 (by omega)) := by
        have hne : s (zJob r hr 0 (by omega)) ≠ 0 := fun heq ↦
          hnotL (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr, by simp [hr, heq]⟩)
        omega
      have h1 := hz_ge r hr t ht
      have h2 := hz_le r hr t ht
      have h3 := hsLt (zJob r hr (τ - 2) (by omega))
      omega
  -- Step D: Every clause `c < F.clauses.length` must be satisfied by `σ`!
  have hσ_sat : F.clauses.eval σ = true := by
    rw [CNF.eval_eq_true_iff]
    intro cl hcl
    obtain ⟨c, hc, rfl⟩ := List.mem_iff_getElem.mp hcl
    by_contra hunsat
    have hnoLit : ∀ l ∈ F.clauses[c], σ l.1 ≠ l.2 := by
      intro l hl hEq
      exact hunsat ((Clause.eval_eq_true_iff σ _).mpr ⟨l, hl, hEq⟩)
    set ac := clauseSlot F c
    have hacB := clauseSlot_bounds F hc
    have hnc_le : (F.clauses[c]).length ≤ n := hclLen _ (List.getElem_mem hc)
    set occsC := ((orderedOccs F).filter fun occ ↦ decide (occ.2.2.2 = ac)).toFinset
    have hoccsC_card : occsC.card = (F.clauses[c]).length := by
      have hnd : ((orderedOccs F).filter fun occ ↦ decide (occ.2.2.2 = ac)).Nodup :=
        ((pairwise_lt_orderedOccs F).nodup.of_map Prod.fst).filter _
      rw [List.toFinset_card_of_nodup hnd, length_filter_orderedOccs_clauseSlot F hc]
    -- Build `m + 1` distinct jobs running at slot `ac`: fillers `bC`, `Z` jobs, and `Y` jobs!
    let embC : ℕ ⊕ (ℕ ⊕ (ℕ × ℕ × Bool × ℕ)) → IOCJob inst := fun x ↦
      match x with
      | Sum.inl i =>
        if hi : i < m - n - (F.clauses[c]).length + 1 then
          let h := exists_chainIdx_of_mem_labeledChains (mem_labeledChains_bC hc hi)
          ⟨h.choose, ⟨0, by rw [h.choose_spec.1]; dsimp only; omega⟩⟩
        else crit 0 (by omega)
      | Sum.inr (Sum.inl r) =>
        if hr : r < n then
          if σ r then zJob r hr (ac - 1) (by omega) else zJob r hr ac (by omega)
        else crit 0 (by omega)
      | Sum.inr (Sum.inr occ) =>
        if hocc : occ ∈ orderedOccs F then
          let h := exists_chainIdx_of_mem_labeledChains (mem_labeledChains_clauseY hocc)
          have hb := orderedOccs_bounds hocc
          if hp : occ.2.2.1 = true then
            ⟨h.choose, ⟨0, by
              rw [h.choose_spec.1]; simp only [hp, ↓reduceIte]
              have := hb.2.2.2.1 hp; omega⟩⟩
          else
            ⟨h.choose, ⟨occ.2.2.2 - occ.1 - 1, by
              have hpf : occ.2.2.1 = false := Bool.eq_false_iff.mpr hp
              rw [h.choose_spec.1]; simp only [hpf, Bool.false_eq_true, ↓reduceIte]
              have := hb.2.2.1 hpf; omega⟩⟩
        else crit 0 (by omega)
    let domC : Finset (ℕ ⊕ (ℕ ⊕ (ℕ × ℕ × Bool × ℕ))) :=
      (Finset.range (m - n - (F.clauses[c]).length + 1)).image Sum.inl ∪
      ((Finset.range n).image (fun r ↦ Sum.inr (Sum.inl r)) ∪
        occsC.image (fun occ ↦ Sum.inr (Sum.inr occ)))
    have hdom_card : domC.card = (m - n - (F.clauses[c]).length + 1) + (n + occsC.card) := by
      have hd2 : Disjoint
          ((Finset.range n).image (fun r ↦
            (Sum.inr (Sum.inl r) : ℕ ⊕ (ℕ ⊕ (ℕ × ℕ × Bool × ℕ)))))
          (occsC.image (fun occ ↦
            (Sum.inr (Sum.inr occ) : ℕ ⊕ (ℕ ⊕ (ℕ × ℕ × Bool × ℕ))))) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨_, _, he⟩ := Finset.mem_image.mp h2; cases he
      have hd1 : Disjoint
          ((Finset.range (m - n - (F.clauses[c]).length + 1)).image Sum.inl)
          ((Finset.range n).image (fun r ↦ Sum.inr (Sum.inl r)) ∪
            occsC.image (fun occ ↦ Sum.inr (Sum.inr occ))) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
        rcases Finset.mem_union.mp h2 with h2a | h2b
        · obtain ⟨_, _, he⟩ := Finset.mem_image.mp h2a; cases he
        · obtain ⟨_, _, he⟩ := Finset.mem_image.mp h2b; cases he
      rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2,
        Finset.card_image_of_injective _ Sum.inl_injective,
        Finset.card_image_of_injective _ (fun _ _ h ↦ Sum.inl_injective (Sum.inr_injective h)),
        Finset.card_image_of_injective _ (fun _ _ h ↦ Sum.inr_injective (Sum.inr_injective h)),
        Finset.card_range, Finset.card_range]
    have hmaps : ∀ x ∈ domC, embC x ∈ running (fun _ ↦ 1) s ac := by
      intro x hx
      rw [hmem_run]
      rcases Finset.mem_union.mp hx with h1 | h23
      · obtain ⟨i, hiR, rfl⟩ := Finset.mem_image.mp h1
        have hi := Finset.mem_range.mp hiR
        dsimp only [embC]; simp only [hi, ↓reduceDIte]
        set h := exists_chainIdx_of_mem_labeledChains (mem_labeledChains_bC hc hi)
        have hge := hforced_ge ⟨h.choose, ⟨0, by rw [h.choose_spec.1]; dsimp only; omega⟩⟩
          ac (by omega) (by rw [h.choose_spec.1])
        have hle := hforced_le ⟨h.choose, ⟨0, by rw [h.choose_spec.1]; dsimp only; omega⟩⟩
          ac (by omega) (by rw [h.choose_spec.1]; dsimp only; omega)
        omega
      · rcases Finset.mem_union.mp h23 with h2 | h3
        · obtain ⟨r, hrR, rfl⟩ := Finset.mem_image.mp h2
          have hr := Finset.mem_range.mp hrR
          dsimp only [embC]; simp only [hr, ↓reduceDIte]
          cases hσr : σ r
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hz_exact r hr ac (by omega), hσr]; rfl
          · simp only [↓reduceIte]
            rw [hz_exact r hr (ac - 1) (by omega), hσr]; simp only [↓reduceIte]; omega
        · obtain ⟨occ, hoccC, rfl⟩ := Finset.mem_image.mp h3
          obtain ⟨hocc, hacEq'⟩ := List.mem_filter.mp (List.mem_toFinset.mp hoccC)
          have hacEq : occ.2.2.2 = ac := of_decide_eq_true hacEq'
          have hb := orderedOccs_bounds hocc
          obtain ⟨c', hc', hac', _, _, hlit'⟩ := hb.2.2.2.2.2
          have hcEq : c' = c := clauseSlot_inj F hc' hc (hac'.symm.trans hacEq)
          subst hcEq
          have hrltn : occ.2.1 < n := hvars _ (List.getElem_mem hc) _ hlit'
          have hσne : σ occ.2.1 ≠ occ.2.2.1 := hnoLit _ hlit'
          have hoccMono : ∀ (i₁ i₂ : ℕ) (h₁ : i₁ < (varOccPositions F occ.2.1).length)
              (h₂ : i₂ < (varOccPositions F occ.2.1).length), i₁ ≤ i₂ →
              (varOccPositions F occ.2.1)[i₁] ≤ (varOccPositions F occ.2.1)[i₂] := by
            intro i₁ i₂ h₁ h₂ hle
            rcases eq_or_lt_of_le hle with rfl | hlt
            · exact le_rfl
            · exact (List.pairwise_iff_getElem.mp (varOccPositions_spec F occ.2.1).1
                i₁ i₂ h₁ h₂ hlt).le
          dsimp only [embC]; simp only [hocc, ↓reduceDIte]
          set h := exists_chainIdx_of_mem_labeledChains (mem_labeledChains_clauseY hocc)
          by_cases hpol : occ.2.2.1 = false
          · -- Negated literal `pol = false`, unsatisfied ⇒ `σ r = true`, `a < ac`.
            have hnt : ¬(occ.2.2.1 = true) := by rw [hpol]; decide
            split_ifs
            have hσt : σ occ.2.1 = true := by cases hσ : σ occ.2.1 <;> simp [hσ, hpol] at hσne ⊢
            have hlt : occ.1 < ac := by rw [← hacEq]; exact hb.2.2.1 hpol
            have hmemZ := job_mem_labeledChains F (zJob occ.2.1 hrltn (occ.1 - 1) (by omega)).1
            rw [hzLbl occ.2.1 hrltn (occ.1 - 1) (by omega)] at hmemZ
            obtain ⟨_, hsegZ, hgetZ, _⟩ := of_labeledChains_copyZ hmemZ
            have hhi_le : zHi occ.2.1 hrltn (occ.1 - 1) (by omega) ≤ occ.1 := by
              have hmemP : occ.1 ∈ varOccPositions F occ.2.1 := by
                rw [varOccPositions_eq]
                exact List.mem_map.mpr ⟨occ, List.mem_filter.mpr ⟨hocc, by simp⟩, rfl⟩
              obtain ⟨j, hj, hjEq⟩ := List.mem_iff_getElem.mp hmemP
              have hsp := zZip_spec hτ2 (varOccPositions_spec F occ.2.1).1
                (varOccPositions_spec F occ.2.1).2
              set seg := zSeg occ.2.1 hrltn (occ.1 - 1) (by omega)
              have hloZ := hzLo occ.2.1 hrltn (occ.1 - 1) (by omega)
              have hseg_le : seg ≤ j := by
                by_contra hgt
                have hlo_eq := (hsp.2 seg hsegZ).2.2.2.2.1 (by omega)
                rw [hgetZ] at hlo_eq; dsimp only at hlo_eq
                have hge_occ : occ.1 ≤ (varOccPositions F occ.2.1)[seg - 1]'(by omega) := by
                  rw [← hjEq]
                  exact hoccMono j (seg - 1) hj (by omega) (by omega)
                omega
              have hhi_eq := (hsp.2 seg hsegZ).2.2.2.2.2.1 (by omega)
              rw [hgetZ] at hhi_eq; dsimp only at hhi_eq
              rw [hhi_eq, ← hjEq]
              exact hoccMono seg j (by omega) hj hseg_le
            have hlenY : (inst.chains[h.choose]).length = occ.2.2.2 - occ.1 := by
              rw [h.choose_spec.1]; simp only [hpol, Bool.false_eq_true, ↓reduceIte]
            have hprecZY : iocPrec inst (zJob occ.2.1 hrltn (occ.1 - 1) (by omega))
                ⟨h.choose, ⟨0, by rw [hlenY]; omega⟩⟩ := by
              rw [iocPrec_iff]; right
              rw [hzCh occ.2.1 hrltn (occ.1 - 1) (by omega), h.choose_spec.1]
              simp only [hpol, Bool.false_eq_true, ↓reduceIte]; omega
            have hstep1 := hfeas.prec_le _ _ hprecZY
            rw [hz_exact occ.2.1 hrltn (occ.1 - 1) (by omega), hσt] at hstep1
            simp only [↓reduceIte] at hstep1
            have hchainY : ∀ d (hd : d < occ.2.2.2 - occ.1),
                s ⟨h.choose, ⟨0, by rw [hlenY]; omega⟩⟩ + d ≤
                s ⟨h.choose, ⟨d, by rw [hlenY]; omega⟩⟩ := by
              intro d; induction d with
              | zero => intro _; simp
              | succ d ih =>
                intro hd
                have h1 := ih (by omega)
                have h2 := hfeas.prec_le
                  ⟨h.choose, ⟨d, by rw [hlenY]; omega⟩⟩
                  ⟨h.choose, ⟨d + 1, by rw [hlenY]; omega⟩⟩
                  ((iocPrec_iff _ _ _).mpr (Or.inl ⟨rfl, Nat.lt_succ_self d⟩))
                omega
            have hge := hchainY (occ.2.2.2 - occ.1 - 1) (by omega)
            have hle := hforced_le
              ⟨h.choose, ⟨occ.2.2.2 - occ.1 - 1, by rw [hlenY]; omega⟩⟩
              ac (by omega)
              (by rw [h.choose_spec.1]; simp only [hpol, Bool.false_eq_true, ↓reduceIte]; omega)
            omega
          · -- Positive literal `pol = true`, unsatisfied ⇒ `σ r = false`, `ac < a`.
            have hpol : occ.2.2.1 = true := Bool.eq_true_of_not_eq_false hpol
            split_ifs
            have hσf : σ occ.2.1 = false := by cases hσ : σ occ.2.1 <;> simp [hσ, hpol] at hσne ⊢
            have hlt : ac < occ.1 := by rw [← hacEq]; exact hb.2.2.2.1 hpol
            have hmemZ := job_mem_labeledChains F (zJob occ.2.1 hrltn occ.1 (by omega)).1
            rw [hzLbl occ.2.1 hrltn occ.1 (by omega)] at hmemZ
            obtain ⟨_, hsegZ, hgetZ, _⟩ := of_labeledChains_copyZ hmemZ
            have hlo_ge : occ.1 ≤ zLo occ.2.1 hrltn occ.1 (by omega) ∧
                0 < zSeg occ.2.1 hrltn occ.1 (by omega) := by
              have hmemP : occ.1 ∈ varOccPositions F occ.2.1 := by
                rw [varOccPositions_eq]
                exact List.mem_map.mpr ⟨occ, List.mem_filter.mpr ⟨hocc, by simp⟩, rfl⟩
              obtain ⟨j, hj, hjEq⟩ := List.mem_iff_getElem.mp hmemP
              have hsp := zZip_spec hτ2 (varOccPositions_spec F occ.2.1).1
                (varOccPositions_spec F occ.2.1).2
              set seg := zSeg occ.2.1 hrltn occ.1 (by omega)
              have hhiZ := hzHi occ.2.1 hrltn occ.1 (by omega)
              have hseg_gt : j < seg := by
                by_contra hle
                have hhi_eq := (hsp.2 seg hsegZ).2.2.2.2.2.1 (by omega)
                rw [hgetZ] at hhi_eq; dsimp only at hhi_eq
                have hle_occ : (varOccPositions F occ.2.1)[seg]'(by omega) ≤ occ.1 := by
                  rw [← hjEq]
                  exact hoccMono seg j (by omega) hj (by omega)
                omega
              have hlo_eq := (hsp.2 seg hsegZ).2.2.2.2.1 (by omega)
              rw [hgetZ] at hlo_eq; dsimp only at hlo_eq
              refine ⟨?_, by omega⟩
              rw [hlo_eq, ← hjEq]
              exact hoccMono j (seg - 1) hj (by omega) (by omega)
            have hlenY : (inst.chains[h.choose]).length = occ.1 - occ.2.2.2 := by
              rw [h.choose_spec.1]; simp only [hpol, ↓reduceIte]
            have hprecYZ : iocPrec inst
                ⟨h.choose, ⟨occ.1 - occ.2.2.2 - 1, by rw [hlenY]; omega⟩⟩
                (zJob occ.2.1 hrltn occ.1 (by omega)) := by
              rw [iocPrec_iff]; right
              rw [hzCh occ.2.1 hrltn occ.1 (by omega), h.choose_spec.1]
              have hne0 : zSeg occ.2.1 hrltn occ.1 (by omega) ≠ 0 := by omega
              simp only [hpol, hne0, ↓reduceIte]; omega
            have hstep1 := hfeas.prec_le _ _ hprecYZ
            rw [hz_exact occ.2.1 hrltn occ.1 (by omega), hσf] at hstep1
            simp only [Bool.false_eq_true, ↓reduceIte] at hstep1
            have hchainY : ∀ d (hd : d < occ.1 - occ.2.2.2),
                s ⟨h.choose, ⟨0, by rw [hlenY]; omega⟩⟩ + d ≤
                s ⟨h.choose, ⟨d, by rw [hlenY]; omega⟩⟩ := by
              intro d; induction d with
              | zero => intro _; simp
              | succ d ih =>
                intro hd
                have h1 := ih (by omega)
                have h2 := hfeas.prec_le
                  ⟨h.choose, ⟨d, by rw [hlenY]; omega⟩⟩
                  ⟨h.choose, ⟨d + 1, by rw [hlenY]; omega⟩⟩
                  ((iocPrec_iff _ _ _).mpr (Or.inl ⟨rfl, Nat.lt_succ_self d⟩))
                omega
            have hle := hchainY (occ.1 - occ.2.2.2 - 1) (by omega)
            have hge := hforced_ge
              ⟨h.choose, ⟨0, by rw [hlenY]; omega⟩⟩
              ac (by omega)
              (by rw [h.choose_spec.1]; simp only [hpol, ↓reduceIte]; omega)
            omega
    have hinj : Set.InjOn embC domC := by
      have hlbl_emb : ∀ x ∈ domC,
          ∃ lbl, iocLabelOf F (embC x).1 = lbl ∧
          match x with
          | Sum.inl i => lbl = IOCLabel.bC c ac i
          | Sum.inr (Sum.inl r) => ∃ lo hi seg, lbl = IOCLabel.copyZ r lo hi seg
          | Sum.inr (Sum.inr occ) => lbl = IOCLabel.clauseY occ.1 occ.2.1 occ.2.2.1 occ.2.2.2 := by
        intro x hx
        rcases Finset.mem_union.mp hx with h1 | h23
        · obtain ⟨i, hiR, rfl⟩ := Finset.mem_image.mp h1
          have hi := Finset.mem_range.mp hiR
          dsimp only [embC]; simp only [hi, ↓reduceDIte]
          refine ⟨IOCLabel.bC c ac i, ?_, rfl⟩
          exact (exists_chainIdx_of_mem_labeledChains (mem_labeledChains_bC hc hi)).choose_spec.2
        · rcases Finset.mem_union.mp h23 with h2 | h3
          · obtain ⟨r, hrR, rfl⟩ := Finset.mem_image.mp h2
            have hr := Finset.mem_range.mp hrR
            dsimp only [embC]; simp only [hr, ↓reduceDIte]
            cases σ r
            · simp only [Bool.false_eq_true, ↓reduceIte]
              exact ⟨_, hzLbl r hr ac (by omega), _, _, _, rfl⟩
            · simp only [↓reduceIte]
              exact ⟨_, hzLbl r hr (ac - 1) (by omega), _, _, _, rfl⟩
          · obtain ⟨occ, hoccC, rfl⟩ := Finset.mem_image.mp h3
            have hocc := (List.mem_filter.mp (List.mem_toFinset.mp hoccC)).1
            dsimp only [embC]; simp only [hocc, ↓reduceDIte]
            refine ⟨IOCLabel.clauseY occ.1 occ.2.1 occ.2.2.1 occ.2.2.2, ?_, rfl⟩
            split_ifs <;> exact
              (exists_chainIdx_of_mem_labeledChains (mem_labeledChains_clauseY hocc)).choose_spec.2
      intro x₁ hx₁ x₂ hx₂ heq
      obtain ⟨l₁, hl₁, hm₁⟩ := hlbl_emb x₁ hx₁
      obtain ⟨l₂, hl₂, hm₂⟩ := hlbl_emb x₂ hx₂
      have hfst := congrArg Sigma.fst heq
      have hlEq : l₁ = l₂ := by
        rw [← hl₁, ← hl₂]
        exact congrArg (iocLabelOf F) hfst
      subst hlEq
      rcases x₁ with i₁ | (r₁ | occ₁) <;> rcases x₂ with i₂ | (r₂ | occ₂)
      · rw [hm₁] at hm₂; cases hm₂; rfl
      · obtain ⟨_, _, _, h⟩ := hm₂; rw [hm₁] at h; cases h
      · rw [hm₁] at hm₂; cases hm₂
      · obtain ⟨_, _, _, h⟩ := hm₁; rw [hm₂] at h; cases h
      · obtain ⟨_, _, _, h1⟩ := hm₁; obtain ⟨_, _, _, h2⟩ := hm₂; rw [h1] at h2; cases h2; rfl
      · obtain ⟨_, _, _, h1⟩ := hm₁; rw [hm₂] at h1; cases h1
      · rw [hm₁] at hm₂; cases hm₂
      · obtain ⟨_, _, _, h2⟩ := hm₂; rw [hm₁] at h2; cases h2
      · rcases occ₁ with ⟨a1, b1, c1, d1⟩; rcases occ₂ with ⟨a2, b2, c2, d2⟩
        rw [hm₁] at hm₂; cases hm₂; rfl
    have hle := (Finset.card_le_card_of_injOn embC hmaps hinj).trans (hfeas.card_running_le ac)
    rw [hdom_card, hoccsC_card, hinstM] at hle
    omega
  rw [mem_balancedSAT_iff]
  exact ⟨⟨nh, hnh⟩, hvars, σ, hσ_sat, hσ_bal⟩

/-- **Exact equivalence of `balancedSATToIOC`** (combining Lemmas 11 and 12, `main.tex:1004`):
for every well-formed `BalancedSATInstance` `F`, `F ∈ BalancedSAT` iff
`balancedSATToIOC F ∈ IOCDecision`. -/
theorem balancedSATToIOC_mem_iff {F : BalancedSATInstance}
    (heven : Even F.numVars)
    (hvars : ∀ c ∈ F.clauses, ∀ l ∈ c, l.1 < F.numVars)
    (hclLen : ∀ c ∈ F.clauses, c.length ≤ F.numVars) :
    balancedSATToIOC F ∈ IOCDecision ↔ F ∈ BalancedSAT :=
  ⟨ioc_schedule_to_balancedSAT heven hvars hclLen,
    fun h ↦ ioc_balancedSAT_to_schedule heven hclLen (mem_balancedSAT_iff.mp h).2.2⟩

end Papers.arxiv_2608_29418
