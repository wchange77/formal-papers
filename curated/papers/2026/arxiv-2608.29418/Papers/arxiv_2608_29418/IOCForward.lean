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

public import Papers.arxiv_2608_29418.IOCDefs
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Appendix A: Forward Correctness of the Balanced SAT to IOC Reduction (Lemma 11)

Provides structural extraction and uniqueness lemmas for `labeledChains F` and proves the forward
direction (**Lemma 11**, `lem:np_balancedSAT_to_schedule`, `arXiv:2608.29418`, `main.tex:927–955`)
of the reduction from Balanced SAT to `P | ioc, p_j = 1 | C_max`.

## Main results

* `labeledChains_snd_nodup`: all chain labels in `labeledChains F` are pairwise distinct.
* `ioc_balancedSAT_to_schedule` (**Lemma 11**): a balanced satisfying truth assignment for `F`
  induces a feasible makespan-`τ` IOC schedule.
-/

public section

namespace Papers.arxiv_2608_29418

open Finset Cslib.Logic.PL Cslib.Algorithms.Lean.Scheduling.Precedence

/-! ### Extraction, uniqueness, and clause-count helpers on `labeledChains` -/

/-- Label of the `i`-th chain in `balancedSATToIOC F`. -/
def iocLabelOf (F : BalancedSATInstance) (i : Fin (balancedSATToIOC F).chains.length) : IOCLabel :=
  ((labeledChains F)[i.val]'(by rw [length_labeledChains]; exact i.isLt)).2

private lemma length_filter_neg_add_pos' (cl : Clause ℕ) :
    (cl.filter fun l ↦ !l.2).length + (cl.filter fun l ↦ l.2).length = cl.length := by
  induction cl with
  | nil => simp
  | cons l rest ih => cases hb : l.2 <;> simp [hb] <;> omega

/-- `clauseSlot F` is injective on valid clause indices `< F.clauses.length`. -/
theorem clauseSlot_inj (F : BalancedSATInstance) {c₁ c₂ : ℕ}
    (h1 : c₁ < F.clauses.length) (h2 : c₂ < F.clauses.length)
    (heq : clauseSlot F c₁ = clauseSlot F c₂) : c₁ = c₂ := by
  rcases lt_trichotomy c₁ c₂ with hlt | rfl | hgt
  · exact absurd heq (ne_of_lt (clauseSlot_strictMono F hlt h2))
  · rfl
  · exact absurd heq (ne_of_gt (clauseSlot_strictMono F hgt h1))

/-- The number of literal occurrences belonging to clause `c` equals `F.clauses[c].length`. -/
theorem length_filter_orderedOccs_clauseSlot (F : BalancedSATInstance) {c : ℕ}
    (hc : c < F.clauses.length) :
    ((orderedOccs F).filter fun occ ↦ decide (occ.2.2.2 = clauseSlot F c)).length =
      (F.clauses[c]).length := by
  rw [orderedOccs_eq, List.filter_flatMap]
  have hsingle : ∀ c' < F.clauses.length,
      let cl := F.clauses.getD c' []
      let b := clauseBase F c'
      let negs := cl.filter fun l ↦ !l.2
      let poss := cl.filter fun l ↦ l.2
      let ac := b + negs.length
      (((negs.zipIdx.map fun p ↦ (b + p.2, p.1.1, false, ac)) ++
          (poss.zipIdx.map fun p ↦ (ac + 1 + p.2, p.1.1, true, ac))).filter
        fun occ ↦ decide (occ.2.2.2 = clauseSlot F c)).length =
      if c' = c then (F.clauses[c]).length else 0 := by
    intro c' hc'
    dsimp only
    have hget : F.clauses.getD c' [] = F.clauses[c'] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc', Option.getD_some]
    have hac :
        clauseBase F c' + ((F.clauses[c']).filter fun l ↦ !l.2).length = clauseSlot F c' := by
      rw [clauseSlot_eq, hget]
    rw [hget, hac]
    by_cases heq : c' = c
    · subst heq
      simp only [↓reduceIte]
      have hall : ∀ occ ∈ ((F.clauses[c'].filter fun l ↦ !l.2).zipIdx.map fun p ↦
            (clauseBase F c' + p.2, p.1.1, false, clauseSlot F c')) ++
          ((F.clauses[c'].filter fun l ↦ l.2).zipIdx.map fun p ↦
            (clauseSlot F c' + 1 + p.2, p.1.1, true, clauseSlot F c')),
          decide (occ.2.2.2 = clauseSlot F c') = true := by
        intro occ hocc
        rcases List.mem_append.mp hocc with h1 | h2
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; simp
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h2; simp
      rw [List.filter_eq_self.mpr hall]
      simp [length_filter_neg_add_pos']
    · simp only [heq, ↓reduceIte]
      have hne : clauseSlot F c' ≠ clauseSlot F c := fun h ↦ heq (clauseSlot_inj F hc' hc h)
      have hnil : (((F.clauses[c'].filter fun l ↦ !l.2).zipIdx.map fun p ↦
            (clauseBase F c' + p.2, p.1.1, false, clauseSlot F c')) ++
          ((F.clauses[c'].filter fun l ↦ l.2).zipIdx.map fun p ↦
            (clauseSlot F c' + 1 + p.2, p.1.1, true, clauseSlot F c'))).filter
          (fun occ ↦ decide (occ.2.2.2 = clauseSlot F c)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro occ hocc
        rcases List.mem_append.mp hocc with h1 | h2
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; simp [hne]
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h2; simp [hne]
      rw [hnil]; rfl
  rw [List.length_flatMap]
  have hmap : ((List.range F.clauses.length).map fun c' ↦
      (((let cl := F.clauses.getD c' []
         let b := clauseBase F c'
         let negs := cl.filter fun l ↦ !l.2
         let poss := cl.filter fun l ↦ l.2
         let ac := b + negs.length
         (negs.zipIdx.map fun p ↦ (b + p.2, p.1.1, false, ac)) ++
           (poss.zipIdx.map fun p ↦ (ac + 1 + p.2, p.1.1, true, ac))).filter
        fun occ ↦ decide (occ.2.2.2 = clauseSlot F c)).length)) =
      (List.range F.clauses.length).map fun c' ↦ if c' = c then (F.clauses[c]).length else 0 := by
    refine List.map_congr_left fun c' hc' ↦ hsingle c' (List.mem_range.mp hc')
  rw [hmap, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  simp [Finset.sum_ite_eq', hc]

/-- Extraction lemma for left boundary fillers `bL` in `labeledChains F`. -/
theorem of_labeledChains_bL {F : BalancedSATInstance} {ch : IOCChain} {i : ℕ}
    (h : (ch, IOCLabel.bL i) ∈ labeledChains F) :
    i < iocMachines F - F.numVars / 2 ∧ ch = ⟨1, 0, 0⟩ := by
  rw [labeledChains_eq] at h; simp only [List.mem_append] at h
  rcases h with ((((hL | hR) | hC) | hX) | hY) | hZ
  · obtain ⟨j, hj, he⟩ := List.mem_map.mp hL; cases he; exact ⟨List.mem_range.mp hj, rfl⟩
  · obtain ⟨_, _, he⟩ := List.mem_map.mp hR; cases he
  · obtain ⟨_, _, h1⟩ := List.mem_flatMap.mp hC; obtain ⟨_, _, he⟩ := List.mem_map.mp h1; cases he
  · obtain ⟨_, _, he⟩ := List.mem_map.mp hX; cases he
  · obtain ⟨_, _, he⟩ := List.mem_map.mp hY; cases he
  · obtain ⟨_, _, h1⟩ := List.mem_flatMap.mp hZ; obtain ⟨_, _, he⟩ := List.mem_map.mp h1; cases he

/-- Extraction lemma for right boundary fillers `bR` in `labeledChains F`. -/
theorem of_labeledChains_bR {F : BalancedSATInstance} {ch : IOCChain} {i : ℕ}
    (h : (ch, IOCLabel.bR i) ∈ labeledChains F) :
    i < iocMachines F - F.numVars / 2 ∧
    ch = ⟨1, 2 * ((iocTau F - 1 : ℕ) : ℤ), 2 * ((iocTau F - 1 : ℕ) : ℤ)⟩ := by
  rw [labeledChains_eq] at h; simp only [List.mem_append] at h
  rcases h with ((((hL | hR) | hC) | hX) | hY) | hZ
  · obtain ⟨_, _, he⟩ := List.mem_map.mp hL; cases he
  · obtain ⟨j, hj, he⟩ := List.mem_map.mp hR; cases he; exact ⟨List.mem_range.mp hj, rfl⟩
  · obtain ⟨_, _, h1⟩ := List.mem_flatMap.mp hC; obtain ⟨_, _, he⟩ := List.mem_map.mp h1; cases he
  · obtain ⟨_, _, he⟩ := List.mem_map.mp hX; cases he
  · obtain ⟨_, _, he⟩ := List.mem_map.mp hY; cases he
  · obtain ⟨_, _, h1⟩ := List.mem_flatMap.mp hZ; obtain ⟨_, _, he⟩ := List.mem_map.mp h1; cases he

/-- Extraction lemma for clause-slot fillers `bC` in `labeledChains F`. -/
theorem of_labeledChains_bC {F : BalancedSATInstance} {ch : IOCChain} {c ac i : ℕ}
    (h : (ch, IOCLabel.bC c ac i) ∈ labeledChains F) :
    ∃ hc : c < F.clauses.length, ac = clauseSlot F c ∧
      i < iocMachines F - F.numVars - (F.clauses[c]).length + 1 ∧
      ch = ⟨1, 2 * (ac : ℤ), 2 * (ac : ℤ)⟩ := by
  rw [labeledChains_eq] at h; simp only [List.mem_append] at h
  rcases h with ((((hL | hR) | hC) | hX) | hY) | hZ
  · obtain ⟨_, _, he⟩ := List.mem_map.mp hL; cases he
  · obtain ⟨_, _, he⟩ := List.mem_map.mp hR; cases he
  · obtain ⟨c', hc'R, h1⟩ := List.mem_flatMap.mp hC
    obtain ⟨j, hjR, he⟩ := List.mem_map.mp h1
    cases he
    have hc : c < F.clauses.length := List.mem_range.mp hc'R
    have hget : F.clauses.getD c [] = F.clauses[c] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc, Option.getD_some]
    rw [hget] at hjR
    exact ⟨hc, rfl, List.mem_range.mp hjR, rfl⟩
  · obtain ⟨_, _, he⟩ := List.mem_map.mp hX; cases he
  · obtain ⟨_, _, he⟩ := List.mem_map.mp hY; cases he
  · obtain ⟨_, _, h1⟩ := List.mem_flatMap.mp hZ; obtain ⟨_, _, he⟩ := List.mem_map.mp h1; cases he

/-- Extraction lemma for variable gadgets `varX` in `labeledChains F`. -/
theorem of_labeledChains_varX {F : BalancedSATInstance} {ch : IOCChain}
    {a v : ℕ} {pol : Bool} {ac : ℕ} (h : (ch, IOCLabel.varX a v pol ac) ∈ labeledChains F) :
    (a, v, pol, ac) ∈ orderedOccs F ∧ ch = ⟨1, 2 * (a : ℤ), 2 * (a : ℤ) + 1⟩ := by
  rw [labeledChains_eq] at h; simp only [List.mem_append] at h
  rcases h with ((((hL | hR) | hC) | hX) | hY) | hZ
  · obtain ⟨_, _, he⟩ := List.mem_map.mp hL; cases he
  · obtain ⟨_, _, he⟩ := List.mem_map.mp hR; cases he
  · obtain ⟨_, _, h1⟩ := List.mem_flatMap.mp hC; obtain ⟨_, _, he⟩ := List.mem_map.mp h1; cases he
  · obtain ⟨occ, hocc, he⟩ := List.mem_map.mp hX
    cases he; exact ⟨hocc, rfl⟩
  · obtain ⟨_, _, he⟩ := List.mem_map.mp hY; cases he
  · obtain ⟨_, _, h1⟩ := List.mem_flatMap.mp hZ; obtain ⟨_, _, he⟩ := List.mem_map.mp h1; cases he

/-- Extraction lemma for clause gadgets `clauseY` in `labeledChains F`. -/
theorem of_labeledChains_clauseY {F : BalancedSATInstance} {ch : IOCChain}
    {a v : ℕ} {pol : Bool} {ac : ℕ} (h : (ch, IOCLabel.clauseY a v pol ac) ∈ labeledChains F) :
    (a, v, pol, ac) ∈ orderedOccs F ∧
    ch = (if pol then ⟨a - ac, 2 * (ac : ℤ), 2 * (a : ℤ)⟩
      else ⟨ac - a, 2 * (a : ℤ) + 1, 2 * (ac : ℤ)⟩) := by
  rw [labeledChains_eq] at h; simp only [List.mem_append] at h
  rcases h with ((((hL | hR) | hC) | hX) | hY) | hZ
  · obtain ⟨_, _, he⟩ := List.mem_map.mp hL; cases he
  · obtain ⟨_, _, he⟩ := List.mem_map.mp hR; cases he
  · obtain ⟨_, _, h1⟩ := List.mem_flatMap.mp hC; obtain ⟨_, _, he⟩ := List.mem_map.mp h1; cases he
  · obtain ⟨_, _, he⟩ := List.mem_map.mp hX; cases he
  · obtain ⟨occ, hocc, he⟩ := List.mem_map.mp hY
    cases he; exact ⟨hocc, rfl⟩
  · obtain ⟨_, _, h1⟩ := List.mem_flatMap.mp hZ; obtain ⟨_, _, he⟩ := List.mem_map.mp h1; cases he

/-- Extraction lemma for copy gadgets `copyZ` in `labeledChains F`. -/
theorem of_labeledChains_copyZ {F : BalancedSATInstance} {ch : IOCChain}
    {r lo hi seg : ℕ} (h : (ch, IOCLabel.copyZ r lo hi seg) ∈ labeledChains F) :
    r < F.numVars ∧
    ∃ (hseg : seg < (varOccPositions F r).length + 1),
      ((0 :: varOccPositions F r).zip (varOccPositions F r ++ [iocTau F - 1])).zipIdx[seg]'(by
        simp [List.length_zip]; omega) = ((lo, hi), seg) ∧
      ch = ⟨hi - lo, if seg = 0 then 0 else 2 * (lo : ℤ) + 1, 2 * (hi : ℤ)⟩ := by
  have hτ2 : 2 ≤ iocTau F := by rw [iocTau_eq]; omega
  rw [labeledChains_eq] at h; simp only [List.mem_append] at h
  rcases h with ((((hL | hR) | hC) | hX) | hY) | hZ
  · obtain ⟨_, _, he⟩ := List.mem_map.mp hL; cases he
  · obtain ⟨_, _, he⟩ := List.mem_map.mp hR; cases he
  · obtain ⟨_, _, h1⟩ := List.mem_flatMap.mp hC; obtain ⟨_, _, he⟩ := List.mem_map.mp h1; cases he
  · obtain ⟨_, _, he⟩ := List.mem_map.mp hX; cases he
  · obtain ⟨_, _, he⟩ := List.mem_map.mp hY; cases he
  · obtain ⟨r', hr'R, h1⟩ := List.mem_flatMap.mp hZ
    obtain ⟨p, hp, he⟩ := List.mem_map.mp h1
    cases he
    obtain ⟨k, hk, hpk⟩ := List.mem_iff_getElem.mp hp
    have hsp := zZip_spec hτ2 (varOccPositions_spec F r).1 (varOccPositions_spec F r).2
    have hkl : k < (varOccPositions F r).length + 1 := by simpa [hsp.1] using hk
    have hspk := hsp.2 k hkl; rw [hpk] at hspk
    have hkeq : p.2 = k := hspk.1
    subst hkeq
    refine ⟨List.mem_range.mp hr'R, hkl, ?_, rfl⟩
    rw [hpk]

/-- All chain labels appearing in `labeledChains F` are pairwise distinct. -/
theorem labeledChains_snd_nodup (F : BalancedSATInstance) :
    ((labeledChains F).map Prod.snd).Nodup := by
  rw [labeledChains_eq]
  simp only [List.map_append, List.map_flatMap, List.map_map, Function.comp_def]
  have h1 : ((List.range (iocMachines F - F.numVars / 2)).map IOCLabel.bL).Nodup :=
    List.nodup_range.map fun _ _ h ↦ by cases h; rfl
  have h2 : ((List.range (iocMachines F - F.numVars / 2)).map IOCLabel.bR).Nodup :=
    List.nodup_range.map fun _ _ h ↦ by cases h; rfl
  have h3 : ((List.range F.clauses.length).flatMap fun c ↦
      (List.range (iocMachines F - F.numVars - (F.clauses.getD c []).length + 1)).map
        fun i ↦ IOCLabel.bC c (clauseSlot F c) i).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun c _ ↦ List.nodup_range.map (fun _ _ h ↦ by cases h; rfl),
      List.nodup_range.imp fun {c₁ c₂} hne x hx₁ hx₂ ↦ ?_⟩
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx₁
    obtain ⟨_, _, heq⟩ := List.mem_map.mp hx₂
    cases heq; exact hne rfl
  have hndOcc : ((orderedOccs F).map Prod.fst).Nodup := (pairwise_lt_orderedOccs F).nodup
  have hoccNd : (orderedOccs F).Nodup := hndOcc.of_map Prod.fst
  have h4 : ((orderedOccs F).map fun occ ↦
      IOCLabel.varX occ.1 occ.2.1 occ.2.2.1 occ.2.2.2).Nodup :=
    hoccNd.map fun a b h ↦ by
      rcases a with ⟨a1, a2, a3, a4⟩; rcases b with ⟨b1, b2, b3, b4⟩; cases h; rfl
  have h5 : ((orderedOccs F).map fun occ ↦
      IOCLabel.clauseY occ.1 occ.2.1 occ.2.2.1 occ.2.2.2).Nodup :=
    hoccNd.map fun a b h ↦ by
      rcases a with ⟨a1, a2, a3, a4⟩; rcases b with ⟨b1, b2, b3, b4⟩; cases h; rfl
  have h6 : ((List.range F.numVars).flatMap fun r ↦
      (((0 :: varOccPositions F r).zip (varOccPositions F r ++ [iocTau F - 1])).zipIdx).map
        fun p ↦ IOCLabel.copyZ r p.1.1 p.1.2 p.2).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun r _ ↦ ?_, List.nodup_range.imp fun {r₁ r₂} hne x hx₁ hx₂ ↦ ?_⟩
    · rw [List.nodup_iff_injective_getElem]
      intro ⟨a, ha⟩ ⟨b, hb⟩ hab
      simp only [List.getElem_map, List.getElem_zipIdx, IOCLabel.copyZ.injEq] at hab
      exact Fin.ext (by dsimp only; omega)
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx₁
      obtain ⟨_, _, heq⟩ := List.mem_map.mp hx₂
      simp only [IOCLabel.copyZ.injEq] at heq
      exact hne heq.1.symm
  have hdisj : ∀ (l₁ l₂ : List IOCLabel), l₁.Nodup → l₂.Nodup →
      (∀ x ∈ l₁, ∀ y ∈ l₂, x ≠ y) → (l₁ ++ l₂).Nodup :=
    fun _ _ h₁ h₂ hd ↦ List.nodup_append.mpr ⟨h₁, h₂, hd⟩
  have h12 := hdisj _ _ h1 h2 fun x hx y hy h ↦ by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy; cases h
  have h123 := hdisj _ _ h12 h3 fun x hx y hy h ↦ by
    obtain ⟨_, _, h1'⟩ := List.mem_flatMap.mp hy; obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1'
    rcases List.mem_append.mp hx with hx1 | hx2
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx1; cases h
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx2; cases h
  have h1234 := hdisj _ _ h123 h4 fun x hx y hy h ↦ by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
    rcases List.mem_append.mp hx with hx12 | hx3
    · rcases List.mem_append.mp hx12 with hx1 | hx2
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx1; cases h
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx2; cases h
    · obtain ⟨_, _, h1'⟩ := List.mem_flatMap.mp hx3
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1'; cases h
  have h12345 := hdisj _ _ h1234 h5 fun x hx y hy h ↦ by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
    rcases List.mem_append.mp hx with hx123 | hx4
    · rcases List.mem_append.mp hx123 with hx12 | hx3
      · rcases List.mem_append.mp hx12 with hx1 | hx2
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx1; cases h
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx2; cases h
      · obtain ⟨_, _, h1'⟩ := List.mem_flatMap.mp hx3
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1'; cases h
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx4; cases h
  exact hdisj _ _ h12345 h6 fun x hx y hy h ↦ by
    obtain ⟨_, _, h1'⟩ := List.mem_flatMap.mp hy
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1'
    rcases List.mem_append.mp hx with hx1234 | hx5
    · rcases List.mem_append.mp hx1234 with hx123 | hx4
      · rcases List.mem_append.mp hx123 with hx12 | hx3
        · rcases List.mem_append.mp hx12 with hx1 | hx2
          · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx1; cases h
          · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx2; cases h
        · obtain ⟨_, _, h1''⟩ := List.mem_flatMap.mp hx3
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1''; cases h
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx4; cases h
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx5; cases h

/-- Equal labels force equal chain indices in `balancedSATToIOC F`. -/
theorem labeledChains_idx_eq_of_snd_eq {F : BalancedSATInstance}
    {i j : Fin (balancedSATToIOC F).chains.length}
    (h : iocLabelOf F i = iocLabelOf F j) : i = j := by
  have hnd := labeledChains_snd_nodup F
  have hi : i.val < ((labeledChains F).map Prod.snd).length := by
    rw [List.length_map, length_labeledChains]; exact i.isLt
  have hj : j.val < ((labeledChains F).map Prod.snd).length := by
    rw [List.length_map, length_labeledChains]; exact j.isLt
  have hfin : (⟨i.val, hi⟩ : Fin ((labeledChains F).map Prod.snd).length) = ⟨j.val, hj⟩ :=
    List.nodup_iff_injective_getElem.mp hnd (by
      simpa only [List.getElem_map, iocLabelOf] using h)
  exact Fin.ext (congrArg (Fin.val (n := ((labeledChains F).map Prod.snd).length)) hfin)

/-- Every `(ch, lbl) ∈ labeledChains F` realizes a chain index `i` with matching chain and
label. -/
theorem exists_chainIdx_of_mem_labeledChains {F : BalancedSATInstance}
    {ch : IOCChain} {lbl : IOCLabel} (h : (ch, lbl) ∈ labeledChains F) :
    ∃ i : Fin (balancedSATToIOC F).chains.length,
      (balancedSATToIOC F).chains[i] = ch ∧ iocLabelOf F i = lbl := by
  obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp h
  have hidx' : idx < (balancedSATToIOC F).chains.length := by rwa [← length_labeledChains]
  have hch : (balancedSATToIOC F).chains[idx]'hidx' = ch := by
    have := congrArg (fun l ↦ l[idx]?) (map_fst_labeledChains F)
    rw [List.getElem?_map, List.getElem?_eq_getElem hidx, List.getElem?_eq_getElem hidx'] at this
    simpa [hget] using this.symm
  exact ⟨⟨idx, hidx'⟩, hch, by dsimp only [iocLabelOf]; rw [hget]⟩

/-- The first coordinate of `(labeledChains F)[i]` equals `(balancedSATToIOC F).chains[i]`. -/
theorem labeledChains_fst_eq (F : BalancedSATInstance)
    (i : Fin (balancedSATToIOC F).chains.length) :
    ((labeledChains F)[i.val]'(by rw [length_labeledChains]; exact i.isLt)).1 =
      (balancedSATToIOC F).chains[i] := by
  have hidx : i.val < (labeledChains F).length := by rw [length_labeledChains]; exact i.isLt
  have := congrArg (fun l ↦ l[i.val]?) (map_fst_labeledChains F)
  rw [List.getElem?_map, List.getElem?_eq_getElem hidx, List.getElem?_eq_getElem i.isLt] at this
  simpa using this

/-- Backbone position uniquely identifies an element of `orderedOccs F`. -/
theorem occ_unique_of_fst_eq {F : BalancedSATInstance} {occ₁ occ₂ : ℕ × ℕ × Bool × ℕ}
    (h1 : occ₁ ∈ orderedOccs F) (h2 : occ₂ ∈ orderedOccs F) (hfst : occ₁.1 = occ₂.1) :
    occ₁ = occ₂ := by
  have hnd : ((orderedOccs F).map Prod.fst).Nodup := (pairwise_lt_orderedOccs F).nodup
  obtain ⟨i, hi, hiEq⟩ := List.mem_iff_getElem.mp h1
  obtain ⟨j, hj, hjEq⟩ := List.mem_iff_getElem.mp h2
  have hij : i = j := by
    have hfin : (⟨i, by simpa using hi⟩ : Fin ((orderedOccs F).map Prod.fst).length) =
        ⟨j, by simpa using hj⟩ :=
      List.nodup_iff_injective_getElem.mp hnd (by simp [hiEq, hjEq, hfst])
    exact congrArg Fin.val hfin
  subst hij
  exact hiEq.symm.trans hjEq

/-- Every chain index `i` pairs `(balancedSATToIOC F).chains[i]` with `iocLabelOf F i` in
`labeledChains F`. -/
theorem job_mem_labeledChains (F : BalancedSATInstance)
    (i : Fin (balancedSATToIOC F).chains.length) :
    ((balancedSATToIOC F).chains[i], iocLabelOf F i) ∈ labeledChains F := by
  have hidx : i.val < (labeledChains F).length := by rw [length_labeledChains]; exact i.isLt
  dsimp only [iocLabelOf]
  rw [← labeledChains_fst_eq F i]
  exact List.getElem_mem hidx

/-- Membership of left boundary filler `bL i` in `labeledChains F`. -/
theorem mem_labeledChains_bL {F : BalancedSATInstance} {i : ℕ}
    (hi : i < iocMachines F - F.numVars / 2) : (⟨1, 0, 0⟩, IOCLabel.bL i) ∈ labeledChains F := by
  rw [labeledChains_eq]
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ ?_))))
  exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩

/-- Membership of right boundary filler `bR i` in `labeledChains F`. -/
theorem mem_labeledChains_bR {F : BalancedSATInstance} {i : ℕ}
    (hi : i < iocMachines F - F.numVars / 2) :
    (⟨1, 2 * ((iocTau F - 1 : ℕ) : ℤ), 2 * ((iocTau F - 1 : ℕ) : ℤ)⟩, IOCLabel.bR i) ∈
      labeledChains F := by
  rw [labeledChains_eq]
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_right _ ?_))))
  exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩

/-- Membership of clause-slot filler `bC c (clauseSlot F c) i` in `labeledChains F`. -/
theorem mem_labeledChains_bC {F : BalancedSATInstance} {c i : ℕ}
    (hc : c < F.clauses.length)
    (hi : i < iocMachines F - F.numVars - (F.clauses[c]).length + 1) :
    (⟨1, 2 * (clauseSlot F c : ℤ), 2 * (clauseSlot F c : ℤ)⟩,
      IOCLabel.bC c (clauseSlot F c) i) ∈ labeledChains F := by
  rw [labeledChains_eq]
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ ?_)))
  refine List.mem_flatMap.mpr ⟨c, List.mem_range.mpr hc, ?_⟩
  have hget : F.clauses.getD c [] = F.clauses[c] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc, Option.getD_some]
  rw [hget]
  exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩

/-- Membership of variable gadget `varX` in `labeledChains F`. -/
theorem mem_labeledChains_varX {F : BalancedSATInstance} {occ : ℕ × ℕ × Bool × ℕ}
    (hocc : occ ∈ orderedOccs F) :
    (⟨1, 2 * (occ.1 : ℤ), 2 * (occ.1 : ℤ) + 1⟩,
      IOCLabel.varX occ.1 occ.2.1 occ.2.2.1 occ.2.2.2) ∈ labeledChains F := by
  rw [labeledChains_eq]
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
  exact List.mem_map.mpr ⟨occ, hocc, rfl⟩

/-- Membership of clause gadget `clauseY` in `labeledChains F`. -/
theorem mem_labeledChains_clauseY {F : BalancedSATInstance} {occ : ℕ × ℕ × Bool × ℕ}
    (hocc : occ ∈ orderedOccs F) :
    (if occ.2.2.1 then ⟨occ.1 - occ.2.2.2, 2 * (occ.2.2.2 : ℤ), 2 * (occ.1 : ℤ)⟩
     else ⟨occ.2.2.2 - occ.1, 2 * (occ.1 : ℤ) + 1, 2 * (occ.2.2.2 : ℤ)⟩,
      IOCLabel.clauseY occ.1 occ.2.1 occ.2.2.1 occ.2.2.2) ∈ labeledChains F := by
  rw [labeledChains_eq]
  refine List.mem_append_left _ (List.mem_append_right _ ?_)
  exact List.mem_map.mpr ⟨occ, hocc, rfl⟩

/-- Membership of copy gadget `copyZ` in `labeledChains F`. -/
theorem mem_labeledChains_copyZ {F : BalancedSATInstance} {r seg : ℕ}
    (hr : r < F.numVars) (hseg : seg < (varOccPositions F r).length + 1) :
    let p :=
      ((0 :: varOccPositions F r).zip (varOccPositions F r ++ [iocTau F - 1])).zipIdx[seg]'(by
        simp [List.length_zip]; omega)
    (⟨p.1.2 - p.1.1, if p.2 = 0 then 0 else 2 * (p.1.1 : ℤ) + 1, 2 * (p.1.2 : ℤ)⟩,
      IOCLabel.copyZ r p.1.1 p.1.2 p.2) ∈ labeledChains F := by
  rw [labeledChains_eq]
  refine List.mem_append_right _ ?_
  refine List.mem_flatMap.mpr ⟨r, List.mem_range.mpr hr, ?_⟩
  exact List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩

/-! ### Lemma 11: Balanced satisfying assignment → feasible makespan-`τ` IOC schedule -/

private def fwdSched (F : BalancedSATInstance) (σ : ℕ → Bool)
    (job : IOCJob (balancedSATToIOC F)) : ℕ :=
  match iocLabelOf F job.1 with
  | IOCLabel.bL _ => 0
  | IOCLabel.bR _ => iocTau F - 1
  | IOCLabel.bC _ ac _ => ac
  | IOCLabel.varX a _ _ _ => a
  | IOCLabel.clauseY a v pol ac =>
    if pol then (if σ v then ac + 1 + job.2.val else ac + job.2.val)
    else (if σ v then a + 1 + job.2.val else a + job.2.val)
  | IOCLabel.copyZ r lo _ _ => if σ r then lo + 1 + job.2.val else lo + job.2.val

private theorem fwdSched_spec (F : BalancedSATInstance) (σ : ℕ → Bool) :
    ∀ job : IOCJob (balancedSATToIOC F),
      fwdSched F σ job < iocTau F ∧
      ((balancedSATToIOC F).chains[job.1]).left ≤ slotPhi F σ (fwdSched F σ job) ∧
      slotPhi F σ (fwdSched F σ job) ≤ ((balancedSATToIOC F).chains[job.1]).right := by
  set inst := balancedSATToIOC F
  set τ := iocTau F
  have hτ2 : 2 ≤ τ := by dsimp only [τ]; rw [iocTau_eq]; omega
  intro job
  have hmem := job_mem_labeledChains F job.1
  have hphiB := (slotPhi_bounds_and_strictMono F σ).1
  dsimp only [fwdSched]
  cases hl : iocLabelOf F job.1 with
  | bL i =>
    dsimp only; rw [hl] at hmem
    obtain ⟨_, hch⟩ := of_labeledChains_bL hmem
    have hL : (inst.chains[job.1]).left = 0 := congrArg IOCChain.left hch
    have hR : (inst.chains[job.1]).right = 0 := congrArg IOCChain.right hch
    have hphi0 : slotPhi F σ 0 = 0 := by
      rw [slotPhi_of_not_occ F σ fun occ hocc ↦ by have := (orderedOccs_bounds hocc).1; omega]
      norm_num
    rw [hL, hR, hphi0]; exact ⟨by omega, le_rfl, le_rfl⟩
  | bR i =>
    dsimp only; rw [hl] at hmem
    obtain ⟨_, hch⟩ := of_labeledChains_bR hmem
    have hL : (inst.chains[job.1]).left = 2 * ((τ - 1 : ℕ) : ℤ) := congrArg IOCChain.left hch
    have hR : (inst.chains[job.1]).right = 2 * ((τ - 1 : ℕ) : ℤ) := congrArg IOCChain.right hch
    have hphiR : slotPhi F σ (τ - 1) = 2 * ((τ - 1 : ℕ) : ℤ) :=
      slotPhi_of_not_occ F σ fun occ hocc ↦ by have := (orderedOccs_bounds hocc).2.1; omega
    rw [hL, hR, hphiR]; exact ⟨by omega, le_rfl, le_rfl⟩
  | bC c ac i =>
    dsimp only; rw [hl] at hmem
    obtain ⟨hc, rfl, _, hch⟩ := of_labeledChains_bC hmem
    have hL : (inst.chains[job.1]).left = 2 * (clauseSlot F c : ℤ) := congrArg IOCChain.left hch
    have hR : (inst.chains[job.1]).right = 2 * (clauseSlot F c : ℤ) := congrArg IOCChain.right hch
    have hphiC : slotPhi F σ (clauseSlot F c) = 2 * (clauseSlot F c : ℤ) :=
      slotPhi_of_not_occ F σ fun occ hocc ↦ (orderedOccs_bounds hocc).2.2.2.2.1 c hc
    have hcb := clauseSlot_bounds F hc
    rw [hL, hR, hphiC]; exact ⟨by omega, le_rfl, le_rfl⟩
  | varX a v pol ac =>
    dsimp only; rw [hl] at hmem
    obtain ⟨hocc, hch⟩ := of_labeledChains_varX hmem
    have hL : (inst.chains[job.1]).left = 2 * (a : ℤ) := congrArg IOCChain.left hch
    have hR : (inst.chains[job.1]).right = 2 * (a : ℤ) + 1 := congrArg IOCChain.right hch
    have hb := orderedOccs_bounds hocc; dsimp only at hb
    have hp := hphiB a
    rw [hL, hR]; exact ⟨by omega, hp.1, hp.2⟩
  | clauseY a v pol ac =>
    dsimp only; rw [hl] at hmem
    obtain ⟨hocc, hch⟩ := of_labeledChains_clauseY hmem
    have hb := orderedOccs_bounds hocc; dsimp only at hb
    obtain ⟨c, hc, hac, _, _, _⟩ := hb.2.2.2.2.2
    have hcb := clauseSlot_bounds F hc
    have hlen : (inst.chains[job.1]).length = if pol then a - ac else ac - a := by
      have := congrArg IOCChain.length hch
      cases pol <;> simp only [↓reduceIte, Bool.false_eq_true] at this ⊢ <;> exact this
    have hjlt : job.2.val < if pol then a - ac else ac - a := by rw [← hlen]; exact job.2.isLt
    have hphiC : slotPhi F σ ac = 2 * (ac : ℤ) := by
      rw [hac]; exact slotPhi_of_not_occ F σ fun occ' hocc' ↦
        (orderedOccs_bounds hocc').2.2.2.2.1 c hc
    cases pol
    · simp only [Bool.false_eq_true, ↓reduceIte] at hch hjlt ⊢
      have hlt : a < ac := hb.2.2.1 rfl
      have hL : (inst.chains[job.1]).left = 2 * (a : ℤ) + 1 := congrArg IOCChain.left hch
      have hR : (inst.chains[job.1]).right = 2 * (ac : ℤ) := congrArg IOCChain.right hch
      rw [hL, hR]
      cases hσv : σ v
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨by omega, ?_, ?_⟩
        · by_cases hu0 : job.2.val = 0
          · rw [hu0, add_zero, slotPhi_of_occ F σ hocc]; simp [hσv]
          · have := (hphiB (a + job.2.val)).1; omega
        · have := (hphiB (a + job.2.val)).2; omega
      · simp only [↓reduceIte]
        refine ⟨by omega, ?_, ?_⟩
        · have := (hphiB (a + 1 + job.2.val)).1; omega
        · by_cases hlast : a + 1 + job.2.val = ac
          · rw [hlast, hphiC]
          · have := (hphiB (a + 1 + job.2.val)).2; omega
    · simp only [↓reduceIte] at hch hjlt ⊢
      have hlt : ac < a := hb.2.2.2.1 rfl
      have hL : (inst.chains[job.1]).left = 2 * (ac : ℤ) := congrArg IOCChain.left hch
      have hR : (inst.chains[job.1]).right = 2 * (a : ℤ) := congrArg IOCChain.right hch
      rw [hL, hR]
      cases hσv : σ v
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨by omega, ?_, ?_⟩
        · have := (hphiB (ac + job.2.val)).1; omega
        · have := (hphiB (ac + job.2.val)).2; omega
      · simp only [↓reduceIte]
        refine ⟨by omega, ?_, ?_⟩
        · have := (hphiB (ac + 1 + job.2.val)).1; omega
        · by_cases hlast : ac + 1 + job.2.val = a
          · rw [hlast, slotPhi_of_occ F σ hocc]; simp [hσv]
          · have := (hphiB (ac + 1 + job.2.val)).2; omega
  | copyZ r lo hi seg =>
    dsimp only; rw [hl] at hmem
    obtain ⟨_, hseg, hget, hch⟩ := of_labeledChains_copyZ hmem
    have hsp := zZip_spec hτ2 (varOccPositions_spec F r).1 (varOccPositions_spec F r).2
    have hspk := hsp.2 seg hseg; rw [hget] at hspk; dsimp only at hspk
    have hlen : (inst.chains[job.1]).length = hi - lo := congrArg IOCChain.length hch
    have hjlt : job.2.val < hi - lo := by rw [← hlen]; exact job.2.isLt
    have hL : (inst.chains[job.1]).left = if seg = 0 then 0 else 2 * (lo : ℤ) + 1 :=
      congrArg IOCChain.left hch
    have hR : (inst.chains[job.1]).right = 2 * (hi : ℤ) := congrArg IOCChain.right hch
    rw [hL, hR]
    cases hσr : σ r
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨by omega, ?_, ?_⟩
      · split_ifs with hs0
        · have := (hphiB (lo + job.2.val)).1; omega
        · by_cases hu0 : job.2.val = 0
          · have hlo_eq := hspk.2.2.2.2.1 (by omega)
            have hmem_pos : lo ∈ varOccPositions F r := hlo_eq ▸ List.getElem_mem _
            rw [varOccPositions_eq] at hmem_pos
            obtain ⟨occ, hoccF, hocc1⟩ := List.mem_map.mp hmem_pos
            have hocc := (List.mem_filter.mp hoccF).1
            have hv_eq : occ.2.1 = r := of_decide_eq_true (List.mem_filter.mp hoccF).2
            rw [hu0, add_zero, ← hocc1, slotPhi_of_occ F σ hocc, hv_eq]; simp [hσr]
          · have := (hphiB (lo + job.2.val)).1; omega
      · have := (hphiB (lo + job.2.val)).2; omega
    · simp only [↓reduceIte]
      refine ⟨by omega, ?_, ?_⟩
      · split_ifs <;> have := (hphiB (lo + 1 + job.2.val)).1 <;> omega
      · by_cases hlast : lo + 1 + job.2.val = hi
        · rw [hlast]
          by_cases hkend : seg < (varOccPositions F r).length
          · have hhi_eq := hspk.2.2.2.2.2.1 hkend
            have hmem_pos : hi ∈ varOccPositions F r := hhi_eq ▸ List.getElem_mem _
            rw [varOccPositions_eq] at hmem_pos
            obtain ⟨occ, hoccF, hocc1⟩ := List.mem_map.mp hmem_pos
            have hocc := (List.mem_filter.mp hoccF).1
            have hv_eq : occ.2.1 = r := of_decide_eq_true (List.mem_filter.mp hoccF).2
            rw [← hocc1, slotPhi_of_occ F σ hocc, hv_eq]; simp [hσr]
          · have hhi_end := hspk.2.2.2.2.2.2 (by omega)
            rw [hhi_end, slotPhi_of_not_occ F σ fun occ hocc ↦ by
              have := (orderedOccs_bounds hocc).2.1; omega]
        · have := (hphiB (lo + 1 + job.2.val)).2; omega

private theorem fwdSched_prec (F : BalancedSATInstance) (σ : ℕ → Bool)
    {a b : IOCJob (balancedSATToIOC F)} (hab : iocPrec (balancedSATToIOC F) a b) :
    fwdSched F σ a + 1 ≤ fwdSched F σ b := by
  rcases a with ⟨ia, ua⟩
  rcases b with ⟨ib, ub⟩
  rcases (iocPrec_iff (balancedSATToIOC F) ⟨ia, ua⟩ ⟨ib, ub⟩).mp hab with ⟨h1, h2⟩ | hright
  · dsimp only at h1 h2; subst h1
    have hmem := job_mem_labeledChains F ia
    dsimp only [fwdSched]
    cases hl : iocLabelOf F ia with
    | bL i =>
      rw [hl] at hmem
      obtain ⟨_, hch⟩ := of_labeledChains_bL hmem
      have := ub.isLt; have hlen := congrArg IOCChain.length hch; dsimp only at hlen; omega
    | bR i =>
      rw [hl] at hmem
      obtain ⟨_, hch⟩ := of_labeledChains_bR hmem
      have := ub.isLt; have hlen := congrArg IOCChain.length hch; dsimp only at hlen; omega
    | bC c ac i =>
      rw [hl] at hmem
      obtain ⟨_, _, _, hch⟩ := of_labeledChains_bC hmem
      have := ub.isLt; have hlen := congrArg IOCChain.length hch; dsimp only at hlen; omega
    | varX a v pol ac =>
      rw [hl] at hmem
      obtain ⟨_, hch⟩ := of_labeledChains_varX hmem
      have := ub.isLt; have hlen := congrArg IOCChain.length hch; dsimp only at hlen; omega
    | clauseY _ v pol _ =>
      cases pol <;> cases hσ : σ v <;> simp only [hσ, ↓reduceIte, Bool.false_eq_true] <;> omega
    | copyZ r _ _ _ =>
      cases hσ : σ r <;> simp only [hσ, ↓reduceIte, Bool.false_eq_true] <;> omega
  · have ha := (fwdSched_spec F σ ⟨ia, ua⟩).2.2
    have hb := (fwdSched_spec F σ ⟨ib, ub⟩).2.1
    have hphiLt : slotPhi F σ (fwdSched F σ ⟨ia, ua⟩) <
        slotPhi F σ (fwdSched F σ ⟨ib, ub⟩) := by omega
    have hlt := (slotPhi_bounds_and_strictMono F σ).2.lt_iff_lt.mp hphiLt
    omega

/-- **Lemma 11 (`lem:np_balancedSAT_to_schedule`, `main.tex:927–955`)**: If a well-formed
`BalancedSATInstance` `F` (even `numVars`, clauses of length `≤ numVars`) admits a balanced
satisfying truth assignment, then `balancedSATToIOC F ∈ IOCDecision`. -/
theorem ioc_balancedSAT_to_schedule {F : BalancedSATInstance}
    (heven : Even F.numVars)
    (hclLen : ∀ c ∈ F.clauses, c.length ≤ F.numVars)
    (hsat : ∃ σ : ℕ → Bool, F.clauses.eval σ = true ∧
      ((Finset.range F.numVars).filter fun v ↦ σ v = true).card = F.numVars / 2) :
    balancedSATToIOC F ∈ IOCDecision := by
  classical
  obtain ⟨σ, hσEval, hσBal⟩ := hsat
  set inst := balancedSATToIOC F
  set n := F.numVars
  set m := iocMachines F
  set τ := iocTau F
  have hm_eq : m = 2 * n + 2 := iocMachines_eq F
  have hτ2 : 2 ≤ τ := by dsimp only [τ]; rw [iocTau_eq]; omega
  obtain ⟨nh, hnh⟩ := heven
  let s : IOCJob inst → ℕ := fwdSched F σ
  let kindOf : IOCJob inst → Fin 6 := fun job ↦
    match iocLabelOf F job.1 with
    | IOCLabel.bL _ => 0 | IOCLabel.bR _ => 1 | IOCLabel.bC _ _ _ => 2
    | IOCLabel.varX _ _ _ _ => 3 | IOCLabel.clauseY _ _ _ _ => 4 | IOCLabel.copyZ _ _ _ _ => 5
  have hmem_run : ∀ t (job : IOCJob inst), job ∈ running (fun _ ↦ 1) s t ↔ s job = t := by
    intro t job; rw [mem_running]; omega
  have hcard_le : ∀ t, #(running (fun _ ↦ 1) s t) ≤ m := by
    intro t
    set R := running (fun _ ↦ 1) s t
    let Rk : Fin 6 → Finset (IOCJob inst) := fun k ↦ R.filter fun job ↦ kindOf job = k
    have hsum6 : R.card = ∑ k : Fin 6, (Rk k).card := by
      simpa [Rk] using Finset.card_eq_sum_card_fiberwise (f := kindOf) (s := R) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)
    -- `Rk 0` (`bL`).
    have hR0 : (Rk 0).card ≤ if t = 0 then m - n / 2 else 0 := by
      let f0 : IOCJob inst → ℕ := fun job ↦
        match iocLabelOf F job.1 with | IOCLabel.bL i => i | _ => 0
      refine (Finset.card_le_card_of_injOn (t := if t = 0 then Finset.range (m - n / 2) else ∅) f0
        (fun job hjob ↦ ?_) (fun j₁ h₁ j₂ h₂ heq ↦ ?_)).trans (by split_ifs <;> simp)
      · obtain ⟨hr, hk⟩ := Finset.mem_filter.mp hjob
        have hst := (hmem_run t job).mp hr; have hmem := job_mem_labeledChains F job.1
        dsimp only [kindOf, s, fwdSched, f0] at hk hst ⊢
        cases hl : iocLabelOf F job.1 <;> simp only [hl] at hk hst hmem ⊢ <;> try simp at hk
        obtain ⟨hi, _⟩ := of_labeledChains_bL hmem
        simp only [hst.symm, ↓reduceIte]; exact Finset.mem_range.mpr hi
      · obtain ⟨_, hk1⟩ := Finset.mem_filter.mp h₁; obtain ⟨_, hk2⟩ := Finset.mem_filter.mp h₂
        have hm1 := job_mem_labeledChains F j₁.1
        dsimp only [kindOf, f0] at hk1 hk2 heq
        cases hl1 : iocLabelOf F j₁.1 <;> simp only [hl1] at hk1 heq hm1 <;> try simp at hk1
        cases hl2 : iocLabelOf F j₂.1 <;> simp only [hl2] at hk2 heq <;> try simp at hk2
        subst heq
        have hchEq : j₁.1 = j₂.1 := labeledChains_idx_eq_of_snd_eq (by rw [hl1, hl2])
        obtain ⟨_, hch⟩ := of_labeledChains_bL hm1
        have hlen : (inst.chains[j₁.1]).length = 1 := congrArg IOCChain.length hch
        cases j₁ with | mk ia ua => cases j₂ with | mk ib ub =>
        dsimp only at hchEq hlen; subst hchEq
        congr 1; apply Fin.ext; have := ua.isLt; have := ub.isLt; omega
    -- `Rk 1` (`bR`).
    have hR1 : (Rk 1).card ≤ if t = τ - 1 then m - n / 2 else 0 := by
      let f1 : IOCJob inst → ℕ := fun job ↦
        match iocLabelOf F job.1 with | IOCLabel.bR i => i | _ => 0
      refine (Finset.card_le_card_of_injOn
        (t := if t = τ - 1 then Finset.range (m - n / 2) else ∅) f1
        (fun job hjob ↦ ?_) (fun j₁ h₁ j₂ h₂ heq ↦ ?_)).trans (by split_ifs <;> simp)
      · obtain ⟨hr, hk⟩ := Finset.mem_filter.mp hjob
        have hst := (hmem_run t job).mp hr; have hmem := job_mem_labeledChains F job.1
        dsimp only [kindOf, s, fwdSched, f1] at hk hst ⊢
        cases hl : iocLabelOf F job.1 <;> simp only [hl] at hk hst hmem ⊢ <;> try simp at hk
        obtain ⟨hi, _⟩ := of_labeledChains_bR hmem
        dsimp only [τ]; simp only [hst.symm, ↓reduceIte]; exact Finset.mem_range.mpr hi
      · obtain ⟨_, hk1⟩ := Finset.mem_filter.mp h₁; obtain ⟨_, hk2⟩ := Finset.mem_filter.mp h₂
        have hm1 := job_mem_labeledChains F j₁.1
        dsimp only [kindOf, f1] at hk1 hk2 heq
        cases hl1 : iocLabelOf F j₁.1 <;> simp only [hl1] at hk1 heq hm1 <;> try simp at hk1
        cases hl2 : iocLabelOf F j₂.1 <;> simp only [hl2] at hk2 heq <;> try simp at hk2
        subst heq
        have hchEq : j₁.1 = j₂.1 := labeledChains_idx_eq_of_snd_eq (by rw [hl1, hl2])
        obtain ⟨_, hch⟩ := of_labeledChains_bR hm1
        have hlen : (inst.chains[j₁.1]).length = 1 := congrArg IOCChain.length hch
        cases j₁ with | mk ia ua => cases j₂ with | mk ib ub =>
        dsimp only at hchEq hlen; subst hchEq
        congr 1; apply Fin.ext; have := ua.isLt; have := ub.isLt; omega
    -- Injectivity of `fZ : job ↦ r` on `Rk 5`.
    let fZ : IOCJob inst → ℕ := fun job ↦
      match iocLabelOf F job.1 with | IOCLabel.copyZ r _ _ _ => r | _ => 0
    have hR5_inj : Set.InjOn fZ (Rk 5) := by
      intro j₁ h₁ j₂ h₂ heq
      obtain ⟨hr1, hk1⟩ := Finset.mem_filter.mp h₁; obtain ⟨hr2, hk2⟩ := Finset.mem_filter.mp h₂
      have hs1 := (hmem_run t j₁).mp hr1; have hs2 := (hmem_run t j₂).mp hr2
      have hm1 := job_mem_labeledChains F j₁.1; have hm2 := job_mem_labeledChains F j₂.1
      dsimp only [kindOf, s, fwdSched, fZ] at hk1 hk2 hs1 hs2 heq
      cases hl1 : iocLabelOf F j₁.1 <;> simp only [hl1] at hk1 hs1 heq hm1 <;> try simp at hk1
      cases hl2 : iocLabelOf F j₂.1 <;> simp only [hl2] at hk2 hs2 heq hm2 <;> try simp at hk2
      rename_i r₁ lo₁ hi₁ seg₁ r₂ lo₂ hi₂ seg₂
      subst heq
      obtain ⟨_, hseg₁, hget₁, hch₁⟩ := of_labeledChains_copyZ hm1
      obtain ⟨_, hseg₂, hget₂, hch₂⟩ := of_labeledChains_copyZ hm2
      have hj1lt : j₁.2.val < hi₁ - lo₁ := by
        have := j₁.2.isLt; have : (inst.chains[j₁.1]).length = hi₁ - lo₁ :=
          congrArg IOCChain.length hch₁
        omega
      have hj2lt : j₂.2.val < hi₂ - lo₂ := by
        have := j₂.2.isLt; have : (inst.chains[j₂.1]).length = hi₂ - lo₂ :=
          congrArg IOCChain.length hch₂
        omega
      have hposEq : lo₁ + j₁.2.val = lo₂ + j₂.2.val := by
        cases hσ : σ r₁ <;> simp only [hσ, ↓reduceIte, Bool.false_eq_true] at hs1 hs2 <;> omega
      have hsp := zZip_spec hτ2 (varOccPositions_spec F r₁).1 (varOccPositions_spec F r₁).2
      have hdisj_seg : ∀ a b (hab : a < b) (hb : b < (varOccPositions F r₁).length + 1),
          (((0 :: varOccPositions F r₁).zip (varOccPositions F r₁ ++ [τ - 1])).zipIdx[a]'(by
            rw [hsp.1]; omega)).1.2 ≤
          (((0 :: varOccPositions F r₁).zip (varOccPositions F r₁ ++ [τ - 1])).zipIdx[b]'(by
            rw [hsp.1]; omega)).1.1 := by
        intro a b hab hb
        have ha := (hsp.2 a (by omega)).2.2.2.2.2.1 (by omega)
        have hb' := (hsp.2 b hb).2.2.2.2.1 (by omega)
        rw [ha, hb']
        by_cases h1 : a = b - 1
        · subst h1; exact le_rfl
        · exact (List.pairwise_iff_getElem.mp (varOccPositions_spec F r₁).1 a (b - 1)
            (by omega) (by omega) (by omega)).le
      have hseg_eq : seg₁ = seg₂ := by
        rcases lt_trichotomy seg₁ seg₂ with hlt | rfl | hgt
        · have hle := hdisj_seg seg₁ seg₂ hlt hseg₂
          rw [hget₁, hget₂] at hle; dsimp only at hle; omega
        · rfl
        · have hle := hdisj_seg seg₂ seg₁ hgt hseg₁
          rw [hget₁, hget₂] at hle; dsimp only at hle; omega
      subst hseg_eq; rw [hget₁] at hget₂; cases hget₂
      have hchEq : j₁.1 = j₂.1 := labeledChains_idx_eq_of_snd_eq (by rw [hl1, hl2])
      cases j₁ with | mk ia ua => cases j₂ with | mk ib ub =>
      dsimp only at hchEq hposEq; subst hchEq; congr 1; apply Fin.ext; omega
    -- Injectivity of `fY : job ↦ a` on `Rk 4`.
    let fY : IOCJob inst → ℕ := fun job ↦
      match iocLabelOf F job.1 with | IOCLabel.clauseY a _ _ _ => a | _ => 0
    have hR4_inj : Set.InjOn fY (Rk 4) := by
      intro j₁ h₁ j₂ h₂ heq
      obtain ⟨hr1, hk1⟩ := Finset.mem_filter.mp h₁; obtain ⟨hr2, hk2⟩ := Finset.mem_filter.mp h₂
      have hs1 := (hmem_run t j₁).mp hr1; have hs2 := (hmem_run t j₂).mp hr2
      have hm1 := job_mem_labeledChains F j₁.1; have hm2 := job_mem_labeledChains F j₂.1
      dsimp only [kindOf, s, fwdSched, fY] at hk1 hk2 hs1 hs2 heq
      cases hl1 : iocLabelOf F j₁.1 <;> simp only [hl1] at hk1 hs1 heq hm1 <;> try simp at hk1
      cases hl2 : iocLabelOf F j₂.1 <;> simp only [hl2] at hk2 hs2 heq hm2 <;> try simp at hk2
      rename_i a₁ v₁ pol₁ ac₁ a₂ v₂ pol₂ ac₂
      obtain ⟨hocc₁, _⟩ := of_labeledChains_clauseY hm1
      obtain ⟨hocc₂, _⟩ := of_labeledChains_clauseY hm2
      have hoccEq := occ_unique_of_fst_eq hocc₁ hocc₂ heq
      cases hoccEq
      have hchEq : j₁.1 = j₂.1 := labeledChains_idx_eq_of_snd_eq (by rw [hl1, hl2])
      cases j₁ with | mk ia ua => cases j₂ with | mk ib ub =>
      dsimp only at hchEq hs1 hs2; subst hchEq
      congr 1; apply Fin.ext
      cases pol₁ <;> cases hσ : σ v₁ <;>
        simp only [hσ, ↓reduceIte, Bool.false_eq_true] at hs1 hs2 <;> omega
    -- Case split on slot `t`: `L (0)`, `R (τ - 1)`, `≥ τ`, `clauseSlot F c`, or `occ.1`.
    by_cases ht0 : t = 0
    · have hR1z : (Rk 1).card = 0 := by
        have hne : t ≠ τ - 1 := by omega
        simp only [hne, ↓reduceIte] at hR1; omega
      have hR234 : (Rk 2).card = 0 ∧ (Rk 3).card = 0 ∧ (Rk 4).card = 0 := by
        refine ⟨Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun j hj ↦ ?_),
          Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun j hj ↦ ?_),
          Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun j hj ↦ ?_)⟩
        · obtain ⟨hr, hk⟩ := Finset.mem_filter.mp hj
          have hst := ht0 ▸ (hmem_run t j).mp hr; have hm := job_mem_labeledChains F j.1
          dsimp only [kindOf, s, fwdSched] at hk hst
          cases hl : iocLabelOf F j.1 <;> simp only [hl] at hk hst hm <;> try simp at hk
          obtain ⟨hc, rfl, _, _⟩ := of_labeledChains_bC hm
          have := (clauseSlot_bounds F hc).2.2.1; omega
        · obtain ⟨hr, hk⟩ := Finset.mem_filter.mp hj
          have hst := ht0 ▸ (hmem_run t j).mp hr; have hm := job_mem_labeledChains F j.1
          dsimp only [kindOf, s, fwdSched] at hk hst
          cases hl : iocLabelOf F j.1 <;> simp only [hl] at hk hst hm <;> try simp at hk
          obtain ⟨hocc, _⟩ := of_labeledChains_varX hm
          have := (orderedOccs_bounds hocc).1; omega
        · obtain ⟨hr, hk⟩ := Finset.mem_filter.mp hj
          have hst := ht0 ▸ (hmem_run t j).mp hr; have hm := job_mem_labeledChains F j.1
          dsimp only [kindOf, s, fwdSched] at hk hst
          cases hl : iocLabelOf F j.1 <;> simp only [hl] at hk hst hm <;> try simp at hk
          rename_i a v pol ac
          obtain ⟨hocc, _⟩ := of_labeledChains_clauseY hm
          have hb := orderedOccs_bounds hocc; dsimp only at hb
          obtain ⟨c, hc, hac, _, _, _⟩ := hb.2.2.2.2.2
          have := (clauseSlot_bounds F hc).2.2.1
          cases pol <;> cases hσ : σ v <;>
            simp only [hσ, ↓reduceIte, Bool.false_eq_true] at hst <;> omega
      have hR5 : (Rk 5).card ≤ n / 2 := by
        have hfalseCard : ((Finset.range n).filter fun r ↦ σ r = false).card = n / 2 := by
          have hpart := Finset.card_filter_add_card_filter_not (s := Finset.range n)
            (p := fun r ↦ σ r = true)
          have heq : (Finset.range n).filter (fun r ↦ ¬ σ r = true) =
              (Finset.range n).filter (fun r ↦ σ r = false) :=
            Finset.filter_congr fun r _ ↦ by cases σ r <;> simp
          rw [heq, Finset.card_range, hσBal] at hpart; omega
        rw [← hfalseCard]
        refine Finset.card_le_card_of_injOn fZ (fun j hj ↦ ?_) hR5_inj
        obtain ⟨hr, hk⟩ := Finset.mem_filter.mp hj
        have hst := ht0 ▸ (hmem_run t j).mp hr; have hm := job_mem_labeledChains F j.1
        dsimp only [kindOf, s, fwdSched, fZ] at hk hst ⊢
        cases hl : iocLabelOf F j.1 <;> simp only [hl] at hk hst hm ⊢ <;> try simp at hk
        rename_i r lo hi seg
        obtain ⟨hrlt, _⟩ := of_labeledChains_copyZ hm
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hrlt, ?_⟩
        cases hσr : σ r
        · rfl
        · simp [hσr] at hst
      simp only [ht0, ↓reduceIte] at hR0
      rw [hsum6, Fin.sum_univ_six]; omega
    · by_cases htR : t = τ - 1
      · have hR0z : (Rk 0).card = 0 := by simp only [ht0, ↓reduceIte] at hR0; omega
        have hR234 : (Rk 2).card = 0 ∧ (Rk 3).card = 0 ∧ (Rk 4).card = 0 := by
          refine ⟨Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun j hj ↦ ?_),
            Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun j hj ↦ ?_),
            Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun j hj ↦ ?_)⟩
          · obtain ⟨hr, hk⟩ := Finset.mem_filter.mp hj
            have hst := htR ▸ (hmem_run t j).mp hr; have hm := job_mem_labeledChains F j.1
            dsimp only [kindOf, s, fwdSched] at hk hst
            cases hl : iocLabelOf F j.1 <;> simp only [hl] at hk hst hm <;> try simp at hk
            obtain ⟨hc, rfl, _, _⟩ := of_labeledChains_bC hm
            have := (clauseSlot_bounds F hc).2.2.2; omega
          · obtain ⟨hr, hk⟩ := Finset.mem_filter.mp hj
            have hst := htR ▸ (hmem_run t j).mp hr; have hm := job_mem_labeledChains F j.1
            dsimp only [kindOf, s, fwdSched] at hk hst
            cases hl : iocLabelOf F j.1 <;> simp only [hl] at hk hst hm <;> try simp at hk
            obtain ⟨hocc, _⟩ := of_labeledChains_varX hm
            have := (orderedOccs_bounds hocc).2.1; omega
          · obtain ⟨hr, hk⟩ := Finset.mem_filter.mp hj
            have hst := htR ▸ (hmem_run t j).mp hr; have hm := job_mem_labeledChains F j.1
            dsimp only [kindOf, s, fwdSched] at hk hst
            cases hl : iocLabelOf F j.1 <;> simp only [hl] at hk hst hm <;> try simp at hk
            rename_i a v pol ac
            obtain ⟨hocc, hch⟩ := of_labeledChains_clauseY hm
            have hb := orderedOccs_bounds hocc; dsimp only at hb
            obtain ⟨c, hc, hac, _, _, _⟩ := hb.2.2.2.2.2
            have := (clauseSlot_bounds F hc).2.2.2
            have hlen : (inst.chains[j.1]).length = if pol then a - ac else ac - a := by
              have := congrArg IOCChain.length hch
              cases pol <;> simp only [↓reduceIte, Bool.false_eq_true] at this ⊢ <;> exact this
            have hjlt : j.2.val < if pol then a - ac else ac - a := by rw [← hlen]; exact j.2.isLt
            dsimp only [τ] at hst
            cases pol <;> simp only [↓reduceIte, Bool.false_eq_true] at hjlt hst
            · have := hb.2.2.1 rfl
              cases hσ : σ v <;> simp only [hσ, ↓reduceIte, Bool.false_eq_true] at hst <;> omega
            · have := hb.2.2.2.1 rfl
              cases hσ : σ v <;> simp only [hσ, ↓reduceIte, Bool.false_eq_true] at hst <;> omega
        have hR5 : (Rk 5).card ≤ n / 2 := by
          rw [← hσBal]
          refine Finset.card_le_card_of_injOn fZ (fun j hj ↦ ?_) hR5_inj
          obtain ⟨hr, hk⟩ := Finset.mem_filter.mp hj
          have hst := htR ▸ (hmem_run t j).mp hr; have hm := job_mem_labeledChains F j.1
          dsimp only [kindOf, s, fwdSched, fZ] at hk hst ⊢
          cases hl : iocLabelOf F j.1 <;> simp only [hl] at hk hst hm ⊢ <;> try simp at hk
          rename_i r lo hi seg
          obtain ⟨hrlt, hseg, hget, hch⟩ := of_labeledChains_copyZ hm
          have hsp := (zZip_spec hτ2 (varOccPositions_spec F r).1
            (varOccPositions_spec F r).2).2 seg hseg
          rw [hget] at hsp; dsimp only at hsp
          have hjlt : j.2.val < hi - lo := by
            have := j.2.isLt; have : (inst.chains[j.1]).length = hi - lo :=
              congrArg IOCChain.length hch
            omega
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hrlt, ?_⟩
          cases hσr : σ r
          · simp [hσr] at hst; omega
          · rfl
        simp only [htR, ↓reduceIte] at hR1
        rw [hsum6, Fin.sum_univ_six]; omega
      · by_cases htGe : τ ≤ t
        · have hRemp : R = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun j hj ↦ by
            have := (fwdSched_spec F σ j).1; have := (hmem_run t j).mp hj
            dsimp only [s] at *; omega
          rw [hRemp]; simp
        · have hR0z : (Rk 0).card = 0 := by simp only [ht0, ↓reduceIte] at hR0; omega
          have hR1z : (Rk 1).card = 0 := by simp only [htR, ↓reduceIte] at hR1; omega
          have hR5 : (Rk 5).card ≤ n := by
            refine (Finset.card_le_card_of_injOn (t := Finset.range n) fZ
              (fun j hj ↦ ?_) hR5_inj).trans (by simp)
            obtain ⟨_, hk⟩ := Finset.mem_filter.mp hj; have hm := job_mem_labeledChains F j.1
            dsimp only [kindOf, fZ] at hk ⊢
            cases hl : iocLabelOf F j.1 <;> simp only [hl] at hk hm ⊢ <;> try simp at hk
            exact Finset.mem_range.mpr (of_labeledChains_copyZ hm).1
          have htLt : t < iocTau F - 1 := by dsimp only [τ] at htR htGe; omega
          rcases backbone_partition F (by omega) htLt with ⟨c, hc, rfl⟩ | ⟨occ, hocc, rfl⟩
          · -- Inner clause slot `t = clauseSlot F c`.
            have hnc_le : (F.clauses[c]).length ≤ n := hclLen _ (List.getElem_mem hc)
            have hR2 : (Rk 2).card ≤ m - n - (F.clauses[c]).length + 1 := by
              let f2 : IOCJob inst → ℕ := fun j ↦
                match iocLabelOf F j.1 with | IOCLabel.bC _ _ i => i | _ => 0
              refine (Finset.card_le_card_of_injOn
                (t := Finset.range (m - n - (F.clauses[c]).length + 1)) f2
                (fun j hj ↦ ?_) (fun j₁ h₁ j₂ h₂ heq ↦ ?_)).trans (by simp)
              · obtain ⟨hr, hk⟩ := Finset.mem_filter.mp hj
                have hst := (hmem_run _ j).mp hr; have hm := job_mem_labeledChains F j.1
                dsimp only [kindOf, s, fwdSched, f2] at hk hst ⊢
                cases hl : iocLabelOf F j.1 <;> simp only [hl] at hk hst hm ⊢ <;> try simp at hk
                obtain ⟨hc', rfl, hi', _⟩ := of_labeledChains_bC hm
                have hcEq := clauseSlot_inj F hc' hc hst; subst hcEq
                exact Finset.mem_range.mpr hi'
              · obtain ⟨hr1, hk1⟩ := Finset.mem_filter.mp h₁
                obtain ⟨hr2, hk2⟩ := Finset.mem_filter.mp h₂
                have hs1 := (hmem_run _ j₁).mp hr1; have hs2 := (hmem_run _ j₂).mp hr2
                have hm1 := job_mem_labeledChains F j₁.1; have hm2 := job_mem_labeledChains F j₂.1
                dsimp only [kindOf, s, fwdSched, f2] at hk1 hk2 hs1 hs2 heq
                cases hl1 : iocLabelOf F j₁.1 <;> simp only [hl1] at hk1 hs1 heq hm1 <;>
                  try simp at hk1
                cases hl2 : iocLabelOf F j₂.1 <;> simp only [hl2] at hk2 hs2 heq hm2 <;>
                  try simp at hk2
                subst heq
                obtain ⟨hc1, rfl, _, hch1⟩ := of_labeledChains_bC hm1
                obtain ⟨hc2, rfl, _, _⟩ := of_labeledChains_bC hm2
                have hcEq1 := clauseSlot_inj F hc1 hc hs1
                have hcEq2 := clauseSlot_inj F hc2 hc hs2
                subst hcEq1; subst hcEq2
                have hchEq : j₁.1 = j₂.1 := labeledChains_idx_eq_of_snd_eq (by rw [hl1, hl2])
                have hlen1 : (inst.chains[j₁.1]).length = 1 := congrArg IOCChain.length hch1
                cases j₁ with | mk ia ua => cases j₂ with | mk ib ub =>
                dsimp only at hchEq hlen1; subst hchEq
                congr 1; apply Fin.ext; have := ua.isLt; have := ub.isLt; omega
            have hR3z : (Rk 3).card = 0 := Finset.card_eq_zero.mpr <|
              Finset.eq_empty_iff_forall_notMem.mpr fun j hj ↦ by
                obtain ⟨hr, hk⟩ := Finset.mem_filter.mp hj
                have hst := (hmem_run _ j).mp hr; have hm := job_mem_labeledChains F j.1
                dsimp only [kindOf, s, fwdSched] at hk hst
                cases hl : iocLabelOf F j.1 <;> simp only [hl] at hk hst hm <;> try simp at hk
                obtain ⟨hocc, _⟩ := of_labeledChains_varX hm
                exact (orderedOccs_bounds hocc).2.2.2.2.1 c hc hst
            have hclSat : (F.clauses[c]).eval σ = true :=
              (CNF.eval_eq_true_iff σ F.clauses).mp hσEval _ (List.getElem_mem hc)
            obtain ⟨lSat, hlSatMem, hlSatEq⟩ := (Clause.eval_eq_true_iff σ _).mp hclSat
            obtain ⟨occSat, hoccSat, hvSat, hpolSat, hacSat⟩ := exists_occ_of_mem_clause hc hlSatMem
            set clSlots := (((orderedOccs F).filter fun o ↦
              decide (o.2.2.2 = clauseSlot F c)).map Prod.fst).toFinset
            have hoccSatIn : occSat.1 ∈ clSlots := by
              rw [List.mem_toFinset]
              exact List.mem_map.mpr ⟨occSat, List.mem_filter.mpr ⟨hoccSat, by simp [hacSat]⟩, rfl⟩
            have hR4 : (Rk 4).card ≤ (F.clauses[c]).length - 1 := by
              have hcard_cl : clSlots.card ≤ (F.clauses[c]).length :=
                (List.toFinset_card_le _).trans (by
                  rw [List.length_map, length_filter_orderedOccs_clauseSlot F hc])
              have herase : (clSlots.erase occSat.1).card ≤ (F.clauses[c]).length - 1 := by
                rw [Finset.card_erase_of_mem hoccSatIn]; omega
              refine (Finset.card_le_card_of_injOn fY (fun j hj ↦ ?_) hR4_inj).trans herase
              obtain ⟨hr, hk⟩ := Finset.mem_filter.mp hj
              have hst := (hmem_run _ j).mp hr; have hm := job_mem_labeledChains F j.1
              dsimp only [kindOf, s, fwdSched, fY] at hk hst ⊢
              cases hl : iocLabelOf F j.1 <;> simp only [hl] at hk hst hm ⊢ <;> try simp at hk
              rename_i a' v' pol' ac'
              obtain ⟨hocc', hch'⟩ := of_labeledChains_clauseY hm
              have hb' := orderedOccs_bounds hocc'; dsimp only at hb'
              obtain ⟨c', hc', hac', hb1', hb2', _⟩ := hb'.2.2.2.2.2
              have hcb' := clauseSlot_bounds F hc'
              have hlen' : (inst.chains[j.1]).length = if pol' then a' - ac' else ac' - a' := by
                have := congrArg IOCChain.length hch'
                cases pol' <;> simp only [↓reduceIte, Bool.false_eq_true] at this ⊢ <;> exact this
              have hjlt' : j.2.val < if pol' then a' - ac' else ac' - a' := by
                rw [← hlen']; exact j.2.isLt
              have hst_in :
                  clauseBase F c' ≤ clauseSlot F c ∧ clauseSlot F c < clauseBase F (c' + 1) := by
                cases pol' <;> simp only [↓reduceIte, Bool.false_eq_true] at hjlt' hst
                · have := hb'.2.2.1 rfl
                  cases hσ' : σ v' <;>
                    simp only [hσ', ↓reduceIte, Bool.false_eq_true] at hst <;> omega
                · have := hb'.2.2.2.1 rfl
                  cases hσ' : σ v' <;>
                    simp only [hσ', ↓reduceIte, Bool.false_eq_true] at hst <;> omega
              have hc'eq : c' = c := by
                rcases lt_trichotomy c' c with hlt | rfl | hgt
                · have := (clauseSlot_bounds F hc).1
                  have := clauseBase_mono F (show c' + 1 ≤ c by omega) (by omega); omega
                · rfl
                · have := (clauseSlot_bounds F hc).2.1
                  have := clauseBase_mono F (show c + 1 ≤ c' by omega) (by omega); omega
              subst hc'eq
              have hunsat : σ v' ≠ pol' := by
                cases pol' <;> simp only [↓reduceIte, Bool.false_eq_true] at hjlt' hst
                · have := hb'.2.2.1 rfl
                  cases hσ' : σ v' <;> simp only [hσ', ↓reduceIte, Bool.false_eq_true] at hst
                  · omega
                  · decide
                · have := hb'.2.2.2.1 rfl
                  cases hσ' : σ v' <;> simp only [hσ', ↓reduceIte, Bool.false_eq_true] at hst
                  · decide
                  · omega
              have hneSat : a' ≠ occSat.1 := by
                intro hEq
                have heqOcc := occ_unique_of_fst_eq hocc' hoccSat hEq
                have hvEq : v' = occSat.2.1 := congrArg (fun x ↦ x.2.1) heqOcc
                have hpEq : pol' = occSat.2.2.1 := congrArg (fun x ↦ x.2.2.1) heqOcc
                rw [hvEq, hpEq, hvSat, hpolSat] at hunsat
                exact hunsat hlSatEq
              refine Finset.mem_erase.mpr ⟨hneSat, ?_⟩
              dsimp only [clSlots]; rw [List.mem_toFinset]
              exact List.mem_map.mpr
                ⟨(a', v', pol', ac'), List.mem_filter.mpr ⟨hocc', by simp [hac']⟩, rfl⟩
            have hclPos : 1 ≤ (F.clauses[c]).length :=
              List.length_pos_of_ne_nil fun h ↦ by simp [h] at hlSatMem
            rw [hsum6, Fin.sum_univ_six]; omega
          · -- Inner literal occurrence slot `t = occ.1` in clause `c`.
            have hb := orderedOccs_bounds hocc
            obtain ⟨c, hc, hac, hb1, hb2, _⟩ := hb.2.2.2.2.2
            have hnc_le : (F.clauses[c]).length ≤ n := hclLen _ (List.getElem_mem hc)
            have hR2z : (Rk 2).card = 0 := Finset.card_eq_zero.mpr <|
              Finset.eq_empty_iff_forall_notMem.mpr fun j hj ↦ by
                obtain ⟨hr, hk⟩ := Finset.mem_filter.mp hj
                have hst := (hmem_run _ j).mp hr; have hm := job_mem_labeledChains F j.1
                dsimp only [kindOf, s, fwdSched] at hk hst
                cases hl : iocLabelOf F j.1 <;> simp only [hl] at hk hst hm <;> try simp at hk
                obtain ⟨hc', rfl, _, _⟩ := of_labeledChains_bC hm
                exact hb.2.2.2.2.1 _ hc' hst.symm
            have hR3 : (Rk 3).card ≤ 1 := Finset.card_le_one.mpr fun j₁ h₁ j₂ h₂ ↦ by
              obtain ⟨hr1, hk1⟩ := Finset.mem_filter.mp h₁
              obtain ⟨hr2, hk2⟩ := Finset.mem_filter.mp h₂
              have hs1 := (hmem_run _ j₁).mp hr1; have hs2 := (hmem_run _ j₂).mp hr2
              have hm1 := job_mem_labeledChains F j₁.1; have hm2 := job_mem_labeledChains F j₂.1
              dsimp only [kindOf, s, fwdSched] at hk1 hk2 hs1 hs2
              cases hl1 : iocLabelOf F j₁.1 <;> simp only [hl1] at hk1 hs1 hm1 <;> try simp at hk1
              cases hl2 : iocLabelOf F j₂.1 <;> simp only [hl2] at hk2 hs2 hm2 <;> try simp at hk2
              obtain ⟨hocc₁, hch₁⟩ := of_labeledChains_varX hm1
              obtain ⟨hocc₂, _⟩ := of_labeledChains_varX hm2
              have hEq := occ_unique_of_fst_eq hocc₁ hocc₂ (hs1.trans hs2.symm)
              cases hEq
              have hchEq : j₁.1 = j₂.1 := labeledChains_idx_eq_of_snd_eq (by rw [hl1, hl2])
              have hlen1 : (inst.chains[j₁.1]).length = 1 := congrArg IOCChain.length hch₁
              cases j₁ with | mk ia ua => cases j₂ with | mk ib ub =>
              dsimp only at hchEq hlen1; subst hchEq
              congr 1; apply Fin.ext; have := ua.isLt; have := ub.isLt; omega
            set clSlots := (((orderedOccs F).filter fun o ↦
              decide (o.2.2.2 = clauseSlot F c)).map Prod.fst).toFinset
            have hR4 : (Rk 4).card ≤ (F.clauses[c]).length := by
              have hcard_cl : clSlots.card ≤ (F.clauses[c]).length :=
                (List.toFinset_card_le _).trans (by
                  rw [List.length_map, length_filter_orderedOccs_clauseSlot F hc])
              refine (Finset.card_le_card_of_injOn fY (fun j hj ↦ ?_) hR4_inj).trans hcard_cl
              obtain ⟨hr, hk⟩ := Finset.mem_filter.mp hj
              have hst := (hmem_run _ j).mp hr; have hm := job_mem_labeledChains F j.1
              dsimp only [kindOf, s, fwdSched, fY] at hk hst ⊢
              cases hl : iocLabelOf F j.1 <;> simp only [hl] at hk hst hm ⊢ <;> try simp at hk
              rename_i a' v' pol' ac'
              obtain ⟨hocc', hch'⟩ := of_labeledChains_clauseY hm
              have hb' := orderedOccs_bounds hocc'; dsimp only at hb'
              obtain ⟨c', hc', hac', hb1', hb2', _⟩ := hb'.2.2.2.2.2
              have hcb' := clauseSlot_bounds F hc'
              have hlen' : (inst.chains[j.1]).length = if pol' then a' - ac' else ac' - a' := by
                have := congrArg IOCChain.length hch'
                cases pol' <;> simp only [↓reduceIte, Bool.false_eq_true] at this ⊢ <;> exact this
              have hjlt' : j.2.val < if pol' then a' - ac' else ac' - a' := by
                rw [← hlen']; exact j.2.isLt
              have hst_in : clauseBase F c' ≤ occ.1 ∧ occ.1 < clauseBase F (c' + 1) := by
                cases pol' <;> simp only [↓reduceIte, Bool.false_eq_true] at hjlt' hst
                · have := hb'.2.2.1 rfl
                  cases hσ' : σ v' <;>
                    simp only [hσ', ↓reduceIte, Bool.false_eq_true] at hst <;> omega
                · have := hb'.2.2.2.1 rfl
                  cases hσ' : σ v' <;>
                    simp only [hσ', ↓reduceIte, Bool.false_eq_true] at hst <;> omega
              have hc'eq : c' = c := by
                rcases lt_trichotomy c' c with hlt | rfl | hgt
                · have := clauseBase_mono F (show c' + 1 ≤ c by omega) (by omega); omega
                · rfl
                · have := clauseBase_mono F (show c + 1 ≤ c' by omega) (by omega); omega
              subst hc'eq
              dsimp only [clSlots]; rw [Finset.mem_coe, List.mem_toFinset]
              exact List.mem_map.mpr
                ⟨(a', v', pol', ac'), List.mem_filter.mpr ⟨hocc', by simp [hac']⟩, rfl⟩
            rw [hsum6, Fin.sum_univ_six]; omega
  have hinstM : inst.machines = m := by dsimp only [inst, m]; rw [balancedSATToIOC_eq]
  have hinstT : inst.target = τ := by dsimp only [inst, τ]; rw [balancedSATToIOC_eq]
  rw [mem_iocDecision_iff]
  refine ⟨fun c hc ↦ (balancedSATToIOC_chains_valid F c hc).2, s,
    ⟨fun _ _ h ↦ fwdSched_prec F σ h, by rw [hinstM]; exact hcard_le⟩,
    makespan_le_iff.mpr fun job ↦ by
      rw [hinstT]; have := (fwdSched_spec F σ job).1; dsimp only [s, τ]; omega⟩

end Papers.arxiv_2608_29418
