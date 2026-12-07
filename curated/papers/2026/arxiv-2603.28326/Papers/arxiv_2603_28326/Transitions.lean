module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wannes Tas, Bart Jacobs, "Towards verifying
   unsafe Rust programs against Rust's pointer-aliasing restrictions", arXiv:2603.28326,
   https://arxiv.org/abs/2603.28326. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_28326.MachineState

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Qify

/-!
# Borrow-Transition Preservation Lemmas for `λ_PA`

Proves well-formedness (`MachineState.WF`) and canonical fractional-heap preservation
(`toFractionalHeap`) for the mutable-borrow (`doMutBorrow`), shared-borrow (`doShrBorrow`),
and borrow-ending (`endBorrow`) machine transitions of `λ_PA` (`arXiv:2603.28326`, Sections
3.1 and 3.2).

## Main results

- `MachineState.WF.doMutBorrow`, `MachineState.WF.doMutBorrow_toFractionalHeap`:
  preservation for `&mut *p`.
- `MachineState.WF.doShrBorrow`, `MachineState.WF.doShrBorrow_toFractionalHeap`:
  preservation for `&*p` with fractional permission splitting `q ↦ q/2 + q/2`.
- `MachineState.WF.endBorrow`, `MachineState.WF.endBorrow_toFractionalHeap`:
  preservation for ghost borrow-ending (`reference-end`).
-/

public section

namespace Papers.arxiv_2603_28326

open scoped Papers.arxiv_2603_28326

/-- Mutable borrow `doMutBorrow p` preserves well-formedness. -/
theorem MachineState.WF.doMutBorrow {σ : MachineState} (hσ : σ.WF) {p : Pointer}
    (h1 : σ.perm p = 1) : (σ.doMutBorrow p).WF := by
  have hp_spec := hσ.perm_spec p (by rw [h1]; exact zero_lt_one)
  have hp'_id : (σ.freshMutPtr p.address).prov.id = σ.nextProv := σ.freshMutPtr_prov_id p.address
  have hp'_ne : σ.freshMutPtr p.address ≠ p := by
    intro heq
    have hid := congrArg (fun x ↦ x.prov.id) heq
    omega
  have hp'_perm0 := hσ.fresh_perm_zero (p := σ.freshMutPtr p.address) (by omega)
  have hp'_in0 := hσ.fresh_inBorrow_zero (p := σ.freshMutPtr p.address) (by omega)
  have hp'_out0 := hσ.fresh_outBorrow_zero (p := σ.freshMutPtr p.address) (by omega)
  have hp'_own : σ.owner p.address ≠ some (σ.freshMutPtr p.address) := by
    simpa [MachineState.freshMutPtr_address] using
      hσ.fresh_owner_ne (p := σ.freshMutPtr p.address) (by omega)
  refine
    { mem_iff_owner := fun a ↦ by simp [hσ.mem_iff_owner a]
      mem_lt_nextAddr := fun a v hv ↦ by
        rw [MachineState.doMutBorrow_mem] at hv
        rw [MachineState.doMutBorrow_nextAddr]
        exact hσ.mem_lt_nextAddr a v hv
      owner_spec := fun a q hq ↦ by
        rw [MachineState.doMutBorrow_owner] at hq
        rw [MachineState.doMutBorrow_nextProv]
        have hs := hσ.owner_spec a q hq
        exact ⟨hs.1, hs.2.1, Nat.lt_succ_of_lt hs.2.2⟩
      perm_spec := fun q hq ↦ ?_
      borrows_spec := fun q₁ q₂ hq ↦ ?_
      kirchhoff := fun q ↦ ?_
      outBorrow_le_one := fun q ↦ ?_
      shared_outBorrow_lt_one := fun q hs ↦ ?_ }
  · simp only [MachineState.doMutBorrow_mem, MachineState.doMutBorrow_nextProv,
      MachineState.doMutBorrow_perm, Finsupp.add_apply, Finsupp.tsub_apply,
      Finsupp.single_apply] at hq ⊢
    by_cases hqp' : σ.freshMutPtr p.address = q
    · subst hqp'
      rw [MachineState.freshMutPtr_address]
      exact ⟨hp_spec.1, by omega⟩
    · simp only [hqp', ↓reduceIte, add_zero] at hq
      by_cases hqp : p = q
      · subst hqp; simp [h1] at hq
      · simp only [hqp, ↓reduceIte, tsub_zero] at hq
        have hs := hσ.perm_spec q hq
        exact ⟨hs.1, Nat.lt_succ_of_lt hs.2⟩
  · simp only [MachineState.doMutBorrow_mem, MachineState.doMutBorrow_nextProv,
      MachineState.doMutBorrow_borrows, Finsupp.add_apply, Finsupp.single_apply] at hq ⊢
    by_cases hpair : (σ.freshMutPtr p.address, p) = (q₁, q₂)
    · cases hpair
      rw [MachineState.freshMutPtr_address]
      exact ⟨hp_spec.1, rfl, σ.freshMutPtr_not_isOwning p.address, by omega, by omega⟩
    · simp only [hpair, ↓reduceIte, add_zero] at hq
      have hs := hσ.borrows_spec q₁ q₂ hq
      exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, Nat.lt_succ_of_lt hs.2.2.2.2⟩
  · rw [MachineState.doMutBorrow_perm, MachineState.inBorrow_doMutBorrow,
      MachineState.outBorrow_doMutBorrow, MachineState.doMutBorrow_owner,
      Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply, Finsupp.single_apply]
    by_cases hqp : p = q
    · subst hqp
      simp only [↓reduceIte, hp'_ne, add_zero, h1, tsub_self, zero_add]
      have hk := hσ.kirchhoff p
      rw [h1] at hk
      qify at hk ⊢
      linarith
    · by_cases hqp' : σ.freshMutPtr p.address = q
      · subst hqp'
        simp [Ne.symm hp'_ne, hp'_perm0, hp'_in0, hp'_out0, hp'_own]
      · simp only [hqp, hqp', ↓reduceIte, tsub_zero, add_zero]
        exact hσ.kirchhoff q
  · rw [MachineState.outBorrow_doMutBorrow]
    by_cases hqp' : σ.freshMutPtr p.address = q
    · subst hqp'
      simp [hp'_out0]
    · simp [hqp', hσ.outBorrow_le_one q]
  · rw [MachineState.outBorrow_doMutBorrow]
    have hqp' : σ.freshMutPtr p.address ≠ q := by
      intro h; subst h
      exact σ.freshMutPtr_not_isSharedRef p.address hs
    simp [hqp', hσ.shared_outBorrow_lt_one q hs]

/-- Fractional heap produced by `doMutBorrow p`. -/
theorem MachineState.WF.doMutBorrow_toFractionalHeap {σ : MachineState} (hσ : σ.WF) {p : Pointer}
    {v : Value} {h_f : FractionalHeap}
    (h1 : σ.perm p = 1) (hmem : σ.mem p.address = some v)
    (hsplit : σ.toFractionalHeap = Finsupp.single (.pointsTo p v) 1 + h_f) :
    (σ.doMutBorrow p).toFractionalHeap =
      Finsupp.single (.pointsTo (σ.freshMutPtr p.address) v) 1 +
        Finsupp.single (.refEnd (σ.freshMutPtr p.address) p) 1 + h_f := by
  have hp_spec := hσ.perm_spec p (by rw [h1]; exact zero_lt_one)
  have hp'_id : (σ.freshMutPtr p.address).prov.id = σ.nextProv := σ.freshMutPtr_prov_id p.address
  have hp'_ne : σ.freshMutPtr p.address ≠ p := by
    intro heq
    have hid := congrArg (fun x ↦ x.prov.id) heq
    omega
  have hp'_perm0 := hσ.fresh_perm_zero (p := σ.freshMutPtr p.address) (by omega)
  refine Finsupp.ext fun c ↦ ?_
  cases c with
  | pointsTo q w =>
    have hsp := congrArg (fun f : FractionalHeap ↦ f (.pointsTo q w)) hsplit
    rw [MachineState.toFractionalHeap_pointsTo, Finsupp.add_apply, Finsupp.single_apply] at hsp
    rw [MachineState.toFractionalHeap_pointsTo, MachineState.doMutBorrow_mem,
      MachineState.doMutBorrow_perm, Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
      Finsupp.tsub_apply, Finsupp.single_apply, Finsupp.single_apply,
      Finsupp.single_apply, Finsupp.single_apply]
    have href0 : Chunk.refEnd (σ.freshMutPtr p.address) p ≠ Chunk.pointsTo q w := by simp
    simp only [href0, ↓reduceIte, add_zero]
    by_cases hqp' : σ.freshMutPtr p.address = q
    · rw [← hqp'] at hsp ⊢
      have hne_c : Chunk.pointsTo p v ≠ Chunk.pointsTo (σ.freshMutPtr p.address) w := by
        intro h
        exact hp'_ne (Chunk.pointsTo.inj h).1.symm
      simp only [hp'_perm0, hne_c, ↓reduceIte, zero_add] at hsp
      have hfw : h_f (.pointsTo (σ.freshMutPtr p.address) w) = 0 := by
        split_ifs at hsp <;> exact hsp.symm
      simp only [hfw, add_zero, Ne.symm hp'_ne, ↓reduceIte, tsub_zero, hp'_perm0, zero_add,
        MachineState.freshMutPtr_address, hmem]
      by_cases hvw : v = w
      · subst hvw; simp
      · have hne : Chunk.pointsTo (σ.freshMutPtr p.address) v ≠
            Chunk.pointsTo (σ.freshMutPtr p.address) w := by
          intro h; cases h; exact hvw rfl
        simp [hvw, hne]
    · have hne_p'c : Chunk.pointsTo (σ.freshMutPtr p.address) v ≠ Chunk.pointsTo q w := by
        intro h; cases h; exact hqp' rfl
      simp only [hne_p'c, hqp', ↓reduceIte, zero_add, add_zero]
      by_cases hqp : p = q
      · subst hqp
        simp only [↓reduceIte, h1, tsub_self, ite_self]
        rw [hmem, h1] at hsp
        by_cases hvw : v = w
        · subst hvw
          simp only [↓reduceIte] at hsp
          qify at hsp ⊢
          linarith
        · have hne : Chunk.pointsTo p v ≠ Chunk.pointsTo p w := by
            intro h; cases h; exact hvw rfl
          simp only [Option.some.injEq, hvw, ↓reduceIte, hne, zero_add] at hsp
          exact hsp
      · have hne_pc : Chunk.pointsTo p v ≠ Chunk.pointsTo q w := by
          intro h; cases h; exact hqp rfl
        simp only [hqp, ↓reduceIte, tsub_zero]
        simp only [hne_pc, ↓reduceIte, zero_add] at hsp
        exact hsp
  | refEnd q₁ q₂ =>
    have hsp := congrArg (fun f : FractionalHeap ↦ f (.refEnd q₁ q₂)) hsplit
    rw [MachineState.toFractionalHeap_refEnd, Finsupp.add_apply, Finsupp.single_apply] at hsp
    rw [MachineState.toFractionalHeap_refEnd, MachineState.doMutBorrow_borrows,
      Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
      Finsupp.single_apply, Finsupp.single_apply, Finsupp.single_apply]
    have hpt1 : Chunk.pointsTo p v ≠ Chunk.refEnd q₁ q₂ := by simp
    have hpt2 : Chunk.pointsTo (σ.freshMutPtr p.address) v ≠ Chunk.refEnd q₁ q₂ := by simp
    simp only [hpt1, ↓reduceIte, zero_add] at hsp
    simp only [hpt2, ↓reduceIte, zero_add, hsp]
    rw [add_comm]
    congr 1
    by_cases h : (σ.freshMutPtr p.address, p) = (q₁, q₂)
    · cases h; simp
    · have hne : Chunk.refEnd (σ.freshMutPtr p.address) p ≠ Chunk.refEnd q₁ q₂ := by
        intro heq; cases heq; exact h rfl
      simp [h, hne]

/-- Shared borrow `doShrBorrow p q` preserves well-formedness. -/
theorem MachineState.WF.doShrBorrow {σ : MachineState} (hσ : σ.WF) {p : Pointer} {q : ℚ≥0}
    (hq : 0 < q) (hle : q ≤ σ.perm p) : (σ.doShrBorrow p q).WF := by
  have hp_spec := hσ.perm_spec p (lt_of_lt_of_le hq hle)
  have hperm_le1 : σ.perm p ≤ 1 := hσ.perm_le_one p
  have hq₂_add : q / (2 : ℚ≥0) + q / (2 : ℚ≥0) = q := add_halves q
  have hq₂_le_q : q / (2 : ℚ≥0) ≤ q := by
    qify at hq₂_add hq ⊢
    linarith
  have hq₂_le_perm : q / (2 : ℚ≥0) ≤ σ.perm p := le_trans hq₂_le_q hle
  have hq₂_lt1 : q / (2 : ℚ≥0) < 1 := by
    qify at hq₂_add hle hperm_le1 ⊢
    linarith [NNRat.coe_nonneg (q / (2 : ℚ≥0))]
  have hp'_id : (σ.freshShrPtr p.address).prov.id = σ.nextProv := σ.freshShrPtr_prov_id p.address
  have hp'_ne : σ.freshShrPtr p.address ≠ p := by
    intro heq
    have hid := congrArg (fun x ↦ x.prov.id) heq
    omega
  have hp'_perm0 := hσ.fresh_perm_zero (p := σ.freshShrPtr p.address) (by omega)
  have hp'_in0 := hσ.fresh_inBorrow_zero (p := σ.freshShrPtr p.address) (by omega)
  have hp'_out0 := hσ.fresh_outBorrow_zero (p := σ.freshShrPtr p.address) (by omega)
  have hp'_own : σ.owner p.address ≠ some (σ.freshShrPtr p.address) := by
    simpa [MachineState.freshShrPtr_address] using
      hσ.fresh_owner_ne (p := σ.freshShrPtr p.address) (by omega)
  refine
    { mem_iff_owner := fun a ↦ by simp [hσ.mem_iff_owner a]
      mem_lt_nextAddr := fun a v hv ↦ by
        rw [MachineState.doShrBorrow_mem] at hv
        rw [MachineState.doShrBorrow_nextAddr]
        exact hσ.mem_lt_nextAddr a v hv
      owner_spec := fun a r hr ↦ by
        rw [MachineState.doShrBorrow_owner] at hr
        rw [MachineState.doShrBorrow_nextProv]
        have hs := hσ.owner_spec a r hr
        exact ⟨hs.1, hs.2.1, Nat.lt_succ_of_lt hs.2.2⟩
      perm_spec := fun r hr ↦ ?_
      borrows_spec := fun r₁ r₂ hr ↦ ?_
      kirchhoff := fun r ↦ ?_
      outBorrow_le_one := fun r ↦ ?_
      shared_outBorrow_lt_one := fun r hs ↦ ?_ }
  · simp only [MachineState.doShrBorrow_mem, MachineState.doShrBorrow_nextProv,
      MachineState.doShrBorrow_perm, Finsupp.add_apply, Finsupp.tsub_apply,
      Finsupp.single_apply] at hr ⊢
    by_cases hrp' : σ.freshShrPtr p.address = r
    · subst hrp'
      rw [MachineState.freshShrPtr_address]
      exact ⟨hp_spec.1, by omega⟩
    · simp only [hrp', ↓reduceIte, add_zero] at hr
      by_cases hrp : p = r
      · subst hrp
        exact ⟨hp_spec.1, Nat.lt_succ_of_lt hp_spec.2⟩
      · simp only [hrp, ↓reduceIte, tsub_zero] at hr
        have hs := hσ.perm_spec r hr
        exact ⟨hs.1, Nat.lt_succ_of_lt hs.2⟩
  · simp only [MachineState.doShrBorrow_mem, MachineState.doShrBorrow_nextProv,
      MachineState.doShrBorrow_borrows, Finsupp.add_apply, Finsupp.single_apply] at hr ⊢
    by_cases hpair : (σ.freshShrPtr p.address, p) = (r₁, r₂)
    · cases hpair
      rw [MachineState.freshShrPtr_address]
      exact ⟨hp_spec.1, rfl, σ.freshShrPtr_not_isOwning p.address, by omega, by omega⟩
    · simp only [hpair, ↓reduceIte, add_zero] at hr
      have hs := hσ.borrows_spec r₁ r₂ hr
      exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, Nat.lt_succ_of_lt hs.2.2.2.2⟩
  · rw [MachineState.doShrBorrow_perm, MachineState.inBorrow_doShrBorrow,
      MachineState.outBorrow_doShrBorrow, MachineState.doShrBorrow_owner,
      Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply, Finsupp.single_apply]
    by_cases hrp : p = r
    · subst hrp
      simp only [↓reduceIte, hp'_ne, add_zero]
      have hk := hσ.kirchhoff p
      have hsub : σ.perm p - q / (2 : ℚ≥0) + q / (2 : ℚ≥0) = σ.perm p :=
        tsub_add_cancel_of_le hq₂_le_perm
      qify at hk hsub ⊢
      linarith
    · by_cases hrp' : σ.freshShrPtr p.address = r
      · subst hrp'
        simp [Ne.symm hp'_ne, hp'_perm0, hp'_in0, hp'_out0, hp'_own]
      · simp only [hrp, hrp', ↓reduceIte, tsub_zero, add_zero]
        exact hσ.kirchhoff r
  · rw [MachineState.outBorrow_doShrBorrow]
    by_cases hrp' : σ.freshShrPtr p.address = r
    · subst hrp'
      simp [hp'_out0, le_of_lt hq₂_lt1]
    · simp [hrp', hσ.outBorrow_le_one r]
  · rw [MachineState.outBorrow_doShrBorrow]
    by_cases hrp' : σ.freshShrPtr p.address = r
    · subst hrp'
      simp [hp'_out0, hq₂_lt1]
    · simp [hrp', hσ.shared_outBorrow_lt_one r hs]

/-- Fractional heap produced by `doShrBorrow p q`. -/
theorem MachineState.WF.doShrBorrow_toFractionalHeap {σ : MachineState} (hσ : σ.WF)
    {p : Pointer} {q : ℚ≥0} {v : Value} {h_f : FractionalHeap}
    (hq : 0 < q) (hmem : σ.mem p.address = some v)
    (hsplit : σ.toFractionalHeap = Finsupp.single (.pointsTo p v) q + h_f) :
    (σ.doShrBorrow p q).toFractionalHeap =
      Finsupp.single (.pointsTo p v) (q / (2 : ℚ≥0)) +
        Finsupp.single (.pointsTo (σ.freshShrPtr p.address) v) (q / (2 : ℚ≥0)) +
        Finsupp.single (.refEnd (σ.freshShrPtr p.address) p) (q / (2 : ℚ≥0)) + h_f := by
  have hsp_pv := congrArg (fun f : FractionalHeap ↦ f (.pointsTo p v)) hsplit
  rw [MachineState.toFractionalHeap_pointsTo, Finsupp.add_apply, Finsupp.single_eq_same] at hsp_pv
  simp only [hmem, ↓reduceIte] at hsp_pv
  have hle : q ≤ σ.perm p := by
    qify at hsp_pv ⊢
    linarith [NNRat.coe_nonneg (h_f (.pointsTo p v))]
  have hp_spec := hσ.perm_spec p (lt_of_lt_of_le hq hle)
  have hq₂_add : q / (2 : ℚ≥0) + q / (2 : ℚ≥0) = q := add_halves q
  have hp'_id : (σ.freshShrPtr p.address).prov.id = σ.nextProv := σ.freshShrPtr_prov_id p.address
  have hp'_ne : σ.freshShrPtr p.address ≠ p := by
    intro heq
    have hid := congrArg (fun x ↦ x.prov.id) heq
    omega
  have hp'_perm0 := hσ.fresh_perm_zero (p := σ.freshShrPtr p.address) (by omega)
  refine Finsupp.ext fun c ↦ ?_
  cases c with
  | pointsTo r w =>
    have hsp := congrArg (fun f : FractionalHeap ↦ f (.pointsTo r w)) hsplit
    rw [MachineState.toFractionalHeap_pointsTo, Finsupp.add_apply, Finsupp.single_apply] at hsp
    rw [MachineState.toFractionalHeap_pointsTo, MachineState.doShrBorrow_mem,
      MachineState.doShrBorrow_perm, Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
      Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply, Finsupp.single_apply,
      Finsupp.single_apply, Finsupp.single_apply, Finsupp.single_apply]
    have href0 : Chunk.refEnd (σ.freshShrPtr p.address) p ≠ Chunk.pointsTo r w := by simp
    simp only [href0, ↓reduceIte, add_zero]
    by_cases hrp' : σ.freshShrPtr p.address = r
    · rw [← hrp'] at hsp ⊢
      have hne_pc : Chunk.pointsTo p v ≠ Chunk.pointsTo (σ.freshShrPtr p.address) w := by
        intro h
        exact hp'_ne (Chunk.pointsTo.inj h).1.symm
      simp only [hp'_perm0, hne_pc, ↓reduceIte, zero_add] at hsp
      have hfw : h_f (.pointsTo (σ.freshShrPtr p.address) w) = 0 := by
        split_ifs at hsp <;> exact hsp.symm
      simp only [hfw, add_zero, hne_pc, ↓reduceIte, zero_add, Ne.symm hp'_ne, tsub_zero,
        hp'_perm0, MachineState.freshShrPtr_address, hmem]
      by_cases hvw : v = w
      · subst hvw; simp
      · have hne : Chunk.pointsTo (σ.freshShrPtr p.address) v ≠
            Chunk.pointsTo (σ.freshShrPtr p.address) w := by
          intro h; cases h; exact hvw rfl
        simp [hvw, hne]
    · have hne_p'c : Chunk.pointsTo (σ.freshShrPtr p.address) v ≠ Chunk.pointsTo r w := by
        intro h; cases h; exact hrp' rfl
      simp only [hne_p'c, hrp', ↓reduceIte, add_zero]
      by_cases hrp : p = r
      · subst hrp
        simp only [↓reduceIte, hmem]
        rw [hmem] at hsp
        by_cases hvw : v = w
        · subst hvw
          simp only [↓reduceIte] at hsp ⊢
          apply tsub_eq_of_eq_add
          qify at hsp hq₂_add ⊢
          linarith
        · have hne : Chunk.pointsTo p v ≠ Chunk.pointsTo p w := by
            intro h; cases h; exact hvw rfl
          simp only [Option.some.injEq, hvw, ↓reduceIte, hne, zero_add] at hsp ⊢
          exact hsp
      · have hne_pc : Chunk.pointsTo p v ≠ Chunk.pointsTo r w := by
          intro h; cases h; exact hrp rfl
        simp only [hrp, ↓reduceIte, tsub_zero, hne_pc, zero_add]
        simp only [hne_pc, ↓reduceIte, zero_add] at hsp
        exact hsp
  | refEnd r₁ r₂ =>
    have hsp := congrArg (fun f : FractionalHeap ↦ f (.refEnd r₁ r₂)) hsplit
    rw [MachineState.toFractionalHeap_refEnd, Finsupp.add_apply, Finsupp.single_apply] at hsp
    rw [MachineState.toFractionalHeap_refEnd, MachineState.doShrBorrow_borrows,
      Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
      Finsupp.single_apply, Finsupp.single_apply, Finsupp.single_apply, Finsupp.single_apply]
    have hpt1 : Chunk.pointsTo p v ≠ Chunk.refEnd r₁ r₂ := by simp
    have hpt2 : Chunk.pointsTo (σ.freshShrPtr p.address) v ≠ Chunk.refEnd r₁ r₂ := by simp
    simp only [hpt1, ↓reduceIte, zero_add] at hsp
    simp only [hpt1, hpt2, ↓reduceIte, zero_add, hsp]
    rw [add_comm]
    congr 1
    by_cases h : (σ.freshShrPtr p.address, p) = (r₁, r₂)
    · cases h; simp
    · have hne : Chunk.refEnd (σ.freshShrPtr p.address) p ≠ Chunk.refEnd r₁ r₂ := by
        intro heq; cases heq; exact h rfl
      simp [h, hne]

/-- Ghost transition `endBorrow p' p q` preserves well-formedness. -/
theorem MachineState.WF.endBorrow {σ : MachineState} (hσ : σ.WF) {p' p : Pointer} {q : ℚ≥0}
    (hq : 0 < q) (hperm : q ≤ σ.perm p') (hbor : q ≤ σ.borrows (p', p)) :
    (σ.endBorrow p' p q).WF := by
  have hspec := hσ.borrows_spec p' p (lt_of_lt_of_le hq hbor)
  have hne : p' ≠ p := by
    intro heq
    have hid := congrArg (fun x ↦ x.prov.id) heq
    omega
  refine
    { mem_iff_owner := fun a ↦ by simp [hσ.mem_iff_owner a]
      mem_lt_nextAddr := fun a v hv ↦ by
        rw [MachineState.endBorrow_mem] at hv
        rw [MachineState.endBorrow_nextAddr]
        exact hσ.mem_lt_nextAddr a v hv
      owner_spec := fun a r hr ↦ by
        rw [MachineState.endBorrow_owner] at hr
        rw [MachineState.endBorrow_nextProv]
        exact hσ.owner_spec a r hr
      perm_spec := fun r hr ↦ ?_
      borrows_spec := fun r₁ r₂ hr ↦ ?_
      kirchhoff := fun r ↦ ?_
      outBorrow_le_one := fun r ↦ ?_
      shared_outBorrow_lt_one := fun r hs ↦ ?_ }
  · simp only [MachineState.endBorrow_mem, MachineState.endBorrow_nextProv,
      MachineState.endBorrow_perm, Finsupp.add_apply, Finsupp.tsub_apply,
      Finsupp.single_apply] at hr ⊢
    by_cases hrp : p = r
    · subst hrp
      exact ⟨by rw [← hspec.2.1]; exact hspec.1, lt_trans hspec.2.2.2.1 hspec.2.2.2.2⟩
    · simp only [hrp, ↓reduceIte, add_zero] at hr
      by_cases hrp' : p' = r
      · subst hrp'
        exact ⟨hspec.1, hspec.2.2.2.2⟩
      · simp only [hrp', ↓reduceIte, tsub_zero] at hr
        exact hσ.perm_spec r hr
  · simp only [MachineState.endBorrow_mem, MachineState.endBorrow_nextProv,
      MachineState.endBorrow_borrows, Finsupp.tsub_apply, Finsupp.single_apply] at hr ⊢
    have hpos : 0 < σ.borrows (r₁, r₂) := lt_of_lt_of_le hr tsub_le_self
    exact hσ.borrows_spec r₁ r₂ hpos
  · rw [MachineState.endBorrow_perm, MachineState.endBorrow_owner,
      Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply, Finsupp.single_apply]
    have hin_eq := σ.inBorrow_endBorrow_add r hbor
    have hout_eq := σ.outBorrow_endBorrow_add r hbor
    have hk := hσ.kirchhoff r
    by_cases hrp' : p' = r
    · subst hrp'
      simp only [↓reduceIte, Ne.symm hne, add_zero] at hin_eq hout_eq ⊢
      have hsub : σ.perm p' - q + q = σ.perm p' := tsub_add_cancel_of_le hperm
      qify at hk hsub hin_eq hout_eq ⊢
      linarith
    · by_cases hrp : p = r
      · subst hrp
        simp only [hrp', ↓reduceIte, tsub_zero, add_zero] at hin_eq hout_eq ⊢
        qify at hk hin_eq hout_eq ⊢
        linarith
      · simp only [hrp', hrp, ↓reduceIte, tsub_zero, add_zero] at hin_eq hout_eq ⊢
        qify at hk hin_eq hout_eq ⊢
        linarith
  · have hout_eq := σ.outBorrow_endBorrow_add r hbor
    have hle := hσ.outBorrow_le_one r
    qify at hout_eq hle ⊢
    linarith [NNRat.coe_nonneg (if p' = r then q else 0)]
  · have hout_eq := σ.outBorrow_endBorrow_add r hbor
    have hlt := hσ.shared_outBorrow_lt_one r hs
    qify at hout_eq hlt ⊢
    linarith [NNRat.coe_nonneg (if p' = r then q else 0)]

/-- Fractional heap produced by `endBorrow p' p q`. -/
theorem MachineState.WF.endBorrow_toFractionalHeap {σ : MachineState} (hσ : σ.WF)
    {p' p : Pointer} {q : ℚ≥0} {v : Value} {h_f : FractionalHeap}
    (hq : 0 < q)
    (hsplit : σ.toFractionalHeap =
      Finsupp.single (.pointsTo p' v) q + Finsupp.single (.refEnd p' p) q + h_f) :
    (σ.endBorrow p' p q).toFractionalHeap = Finsupp.single (.pointsTo p v) q + h_f := by
  have hsp_pt := congrArg (fun f : FractionalHeap ↦ f (.pointsTo p' v)) hsplit
  rw [MachineState.toFractionalHeap_pointsTo, Finsupp.add_apply, Finsupp.add_apply,
    Finsupp.single_eq_same, Finsupp.single_apply] at hsp_pt
  have h0_pt : Chunk.refEnd p' p ≠ Chunk.pointsTo p' v := by simp
  simp only [h0_pt, ↓reduceIte, add_zero] at hsp_pt
  have hmem' : σ.mem p'.address = some v := by
    by_contra hne
    simp only [hne, ↓reduceIte] at hsp_pt
    qify at hsp_pt hq
    linarith [NNRat.coe_nonneg (h_f (.pointsTo p' v))]
  have hperm : q ≤ σ.perm p' := by
    simp only [hmem', ↓reduceIte] at hsp_pt
    qify at hsp_pt ⊢
    linarith [NNRat.coe_nonneg (h_f (.pointsTo p' v))]
  have hsp_re := congrArg (fun f : FractionalHeap ↦ f (.refEnd p' p)) hsplit
  rw [MachineState.toFractionalHeap_refEnd, Finsupp.add_apply, Finsupp.add_apply,
    Finsupp.single_apply, Finsupp.single_eq_same] at hsp_re
  have h0_re : Chunk.pointsTo p' v ≠ Chunk.refEnd p' p := by simp
  simp only [h0_re, ↓reduceIte, zero_add] at hsp_re
  have hbor : q ≤ σ.borrows (p', p) := by
    qify at hsp_re ⊢
    linarith [NNRat.coe_nonneg (h_f (.refEnd p' p))]
  have hspec := hσ.borrows_spec p' p (lt_of_lt_of_le hq hbor)
  have hmem : σ.mem p.address = some v := by rw [← hspec.2.1]; exact hmem'
  have hne : p' ≠ p := by
    intro heq
    have hid := congrArg (fun x ↦ x.prov.id) heq
    omega
  refine Finsupp.ext fun c ↦ ?_
  cases c with
  | pointsTo r w =>
    have hsp := congrArg (fun f : FractionalHeap ↦ f (.pointsTo r w)) hsplit
    rw [MachineState.toFractionalHeap_pointsTo, Finsupp.add_apply, Finsupp.add_apply,
      Finsupp.single_apply, Finsupp.single_apply] at hsp
    have hre0 : Chunk.refEnd p' p ≠ Chunk.pointsTo r w := by simp
    simp only [hre0, ↓reduceIte, add_zero] at hsp
    rw [MachineState.toFractionalHeap_pointsTo, MachineState.endBorrow_mem,
      MachineState.endBorrow_perm, Finsupp.add_apply, Finsupp.add_apply, Finsupp.tsub_apply,
      Finsupp.single_apply, Finsupp.single_apply, Finsupp.single_apply]
    by_cases hrp' : p' = r
    · subst hrp'
      have hne_pc : Chunk.pointsTo p v ≠ Chunk.pointsTo p' w := by
        intro h; cases h; exact hne rfl
      simp only [↓reduceIte, Ne.symm hne, add_zero, hmem', hne_pc, zero_add]
      rw [hmem'] at hsp
      by_cases hvw : v = w
      · subst hvw
        simp only [↓reduceIte] at hsp ⊢
        apply tsub_eq_of_eq_add
        qify at hsp ⊢
        linarith
      · have hne_c : Chunk.pointsTo p' v ≠ Chunk.pointsTo p' w := by
          intro h; cases h; exact hvw rfl
        simp only [Option.some.injEq, hvw, ↓reduceIte, hne_c, zero_add] at hsp ⊢
        exact hsp
    · have hne_p'c : Chunk.pointsTo p' v ≠ Chunk.pointsTo r w := by
        intro h; cases h; exact hrp' rfl
      simp only [hrp', ↓reduceIte, tsub_zero]
      simp only [hne_p'c, ↓reduceIte, zero_add] at hsp
      by_cases hrp : p = r
      · subst hrp
        simp only [↓reduceIte, hmem]
        rw [hmem] at hsp
        by_cases hvw : v = w
        · subst hvw
          simp only [↓reduceIte] at hsp ⊢
          qify at hsp ⊢
          linarith
        · have hne_c : Chunk.pointsTo p v ≠ Chunk.pointsTo p w := by
            intro h; cases h; exact hvw rfl
          simp only [Option.some.injEq, hvw, ↓reduceIte, hne_c, zero_add] at hsp ⊢
          exact hsp
      · have hne_pc : Chunk.pointsTo p v ≠ Chunk.pointsTo r w := by
          intro h; cases h; exact hrp rfl
        simp only [hrp, ↓reduceIte, add_zero, hne_pc, zero_add]
        exact hsp
  | refEnd r₁ r₂ =>
    have hsp := congrArg (fun f : FractionalHeap ↦ f (.refEnd r₁ r₂)) hsplit
    rw [MachineState.toFractionalHeap_refEnd, Finsupp.add_apply, Finsupp.add_apply,
      Finsupp.single_apply, Finsupp.single_apply] at hsp
    have hpt1 : Chunk.pointsTo p' v ≠ Chunk.refEnd r₁ r₂ := by simp
    have hpt2 : Chunk.pointsTo p v ≠ Chunk.refEnd r₁ r₂ := by simp
    simp only [hpt1, ↓reduceIte, zero_add] at hsp
    rw [MachineState.toFractionalHeap_refEnd, MachineState.endBorrow_borrows,
      Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply, Finsupp.single_apply]
    simp only [hpt2, ↓reduceIte, zero_add]
    by_cases hpair : (p', p) = (r₁, r₂)
    · cases hpair
      simp only [↓reduceIte] at hsp ⊢
      apply tsub_eq_of_eq_add
      qify at hsp ⊢
      linarith
    · have hne_c : Chunk.refEnd p' p ≠ Chunk.refEnd r₁ r₂ := by
        intro h; cases h; exact hpair rfl
      simp only [hpair, ↓reduceIte, tsub_zero, hne_c, zero_add] at hsp ⊢
      exact hsp

end Papers.arxiv_2603_28326

end
