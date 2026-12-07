module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhengyi Jiang, Hao Shi, Zhongyi Huang, Bo
   Bai, Gong Zhang, Hanxu Hou, "Generalized Simple Regenerating Codes: Trading Sub-packetization
   and Fault Tolerance", arXiv:2309.01963 (v1), https://arxiv.org/abs/2309.01963v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_01963.MultiNodeRepair
public import TauCeti.InformationTheory.Coding.Puncture.Basic

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Sort
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.InformationTheory.Coding.InformationSet
import TauCeti.InformationTheory.Coding.Reindex

/-!
# Generalized Simple Regenerating Codes: General Fault Tolerance (`a ≥ 1`)

This module formalizes Section 2.4, Appendix 2, and Section 1.1
examples of Jiang, Shi, Huang, Bai, Zhang, and Hou (`arXiv:2309.01963v1`), together with
constructive counterexamples for `README.md#formalization-notes`:

* Single-coordinate puncturing preserves the MDS property on `(m + 1, m)` linear codes with
  `2 ≤ m` (`isMDS_punctureAt`).
* Inductive multi-node erasure recoverability for `generalGsrcArrayCode` under the high-rate
  condition `k + r > (r + a) * max m (a - 1)` (`generalGsrcArrayCode_correctable_of_high_rate`).
* Unrecoverability of erasing the first `a + 1` and last `r` nodes (`\label{app.2}`,
  `first_add_last_erasure_not_correctable`) and exact node fault tolerance `(n - k) + a` in
  Theorem 11 (`\label{th11}`, `theorem11`).
* Concrete non-vacuity examples from Section 1.1: `(18, 16, 4, 2)` over `ZMod 23` (`α = 5`, fault
  tolerance `4`) and `(18, 16, 2, 1)` (fault tolerance `3` and an explicit 4-node uncorrectable
  erasure).
* Constructive counterexamples documenting the two source discrepancies in
  `README.md#formalization-notes`
  (`erratum_eq2_not_mds_zmod11`, `erratum_eq2_not_mds_zmod29`,
  `erratum_app2_converse_count_lt_false`).

## Source correspondence

* `GSRC.tex` (`arXiv:2309.01963v1`), Section 1.1, Section 2.4, and Appendix 2.
-/

public section

open TauCeti

namespace Papers.arxiv_2309_01963

/-! ### Single-coordinate puncturing preserves the MDS property -/

section PunctureMDS

private lemma isMDS_punctureAt_of_le {F : Type*} [Field F] [DecidableEq F] {L k : ℕ}
    (hk1 : 1 ≤ k) (hkL : k ≤ L)
    {C : LinearCode F (Fin (L + 1))} (hmds : IsMDS C) (hfin : Module.finrank F C = k)
    (p : Fin (L + 1)) :
    IsMDS (punctureAt C p) ∧ Module.finrank F (punctureAt C p) = k := by
  have hsingle : (Pi.single p (1 : F) : Fin (L + 1) → F) ∉ C := by
    intro hmem
    have hne : (Pi.single p (1 : F) : Fin (L + 1) → F) ≠ 0 := by
      intro h0
      have hp := congrFun h0 p
      simp at hp
    have hgt := (isMDS_iff_forall_ncard_support_gt hmds.ne_bot).mp hmds
      (Pi.single p (1 : F)) hmem hne
    rw [Fintype.card_fin, hfin] at hgt
    have hsub :
        Function.support (Pi.single p (1 : F) : Fin (L + 1) → F) ⊆
          ({p} : Set (Fin (L + 1))) := by
      intro j hj
      by_contra hjp
      exact Function.mem_support.mp hj (Pi.single_eq_of_ne hjp _)
    have hle : (Function.support (Pi.single p (1 : F) : Fin (L + 1) → F)).ncard ≤ 1 := by
      calc
        (Function.support (Pi.single p (1 : F) : Fin (L + 1) → F)).ncard ≤
            ({p} : Set (Fin (L + 1))).ncard := Set.ncard_le_ncard hsub
        _ = 1 := Set.ncard_singleton p
    omega
  have hfin_p : Module.finrank F (punctureAt C p) = k := by
    rw [finrank_punctureAt_of_single_notMem C hsingle, hfin]
  have hp_ne_bot : punctureAt C p ≠ ⊥ := by
    intro hbot
    have hd := hfin_p
    rw [hbot, finrank_bot] at hd
    omega
  refine ⟨?_, hfin_p⟩
  rw [isMDS_iff_forall_isInformationSet hp_ne_bot]
  intro s hs
  rw [hfin_p] at hs
  let s' : Set (Fin (L + 1)) := Subtype.val '' s
  have hs'_card : s'.ncard = Module.finrank F C := by
    rw [Set.ncard_image_of_injective _ Subtype.val_injective, hs, hfin]
  have hinfo : IsInformationSet C s' :=
    (isMDS_iff_forall_isInformationSet hmds.ne_bot).mp hmds s' hs'_card
  rw [isInformationSet_iff_existsUnique]
  intro y
  let e_ss' : s ≃ s' :=
    { toFun := fun u ↦ ⟨u.1.1, ⟨u.1, u.2, rfl⟩⟩
      invFun := fun v ↦ ⟨v.2.choose, v.2.choose_spec.1⟩
      left_inv := fun u ↦ Subtype.ext (Subtype.ext
        (⟨u.1, u.2, rfl⟩ : ∃ w ∈ s, w.1 = u.1.1).choose_spec.2)
      right_inv := fun v ↦ Subtype.ext v.2.choose_spec.2 }
  let x : C := hinfo.equiv.symm (y ∘ e_ss'.symm)
  let xp : ({p}ᶜ : Set (Fin (L + 1))) → F := fun j ↦ (x : Fin (L + 1) → F) j.1
  have hxp_mem : xp ∈ punctureAt C p :=
    mem_punctureAt.mpr ⟨(x : Fin (L + 1) → F), x.2, fun _ ↦ rfl⟩
  refine ⟨⟨xp, hxp_mem⟩, fun u ↦ ?_, fun z hz ↦ ?_⟩
  · have h1 := hinfo.equiv_symm_apply (y ∘ e_ss'.symm) (e_ss' u)
    change (x : Fin (L + 1) → F) u.1.1 = y (e_ss'.symm (e_ss' u)) at h1
    simpa [xp, e_ss'.symm_apply_apply] using h1
  · obtain ⟨w, hwC, hw_eq⟩ := mem_punctureAt.mp z.2
    have hw_x : (⟨w, hwC⟩ : C) = x := by
      apply hinfo.ext
      intro v
      have hu : (z : ({p}ᶜ : Set (Fin (L + 1))) → F) (e_ss'.symm v).1 = y (e_ss'.symm v) :=
        hz (e_ss'.symm v)
      have hv_val : (e_ss'.symm v).1.1 = v.1 := v.2.choose_spec.2
      have h1 := hinfo.equiv_symm_apply (y ∘ e_ss'.symm) v
      change (x : Fin (L + 1) → F) v.1 = y (e_ss'.symm v) at h1
      change w v.1 = (x : Fin (L + 1) → F) v.1
      rw [← hv_val, hw_eq (e_ss'.symm v).1, hu, hv_val]
      exact h1.symm
    ext j
    have hw_x' := congrArg (fun c : C ↦ (c : Fin (L + 1) → F) j.1) hw_x
    exact (hw_eq j).symm.trans hw_x'

/-- Single-coordinate puncturing of an `(m + 1, m)` MDS linear code (`2 ≤ m`) produces an
`(m, m)` MDS linear code. -/
theorem isMDS_punctureAt {F : Type*} [Field F] [DecidableEq F] {m : ℕ} (hm : 2 ≤ m)
    {C : LinearCode F (Fin (m + 1))} (hmds : IsMDS C) (hfin : Module.finrank F C = m)
    (p : Fin (m + 1)) :
    IsMDS (punctureAt C p) ∧ Module.finrank F (punctureAt C p) = m :=
  isMDS_punctureAt_of_le (by omega) le_rfl hmds hfin p

end PunctureMDS

/-! ### Helper lemmas for cyclic distances, MDS codes, and puncturing equivalences -/

section Helpers

private lemma card_filter_lt_fin (m d : ℕ) (hdm : d ≤ m) :
    (Finset.univ.filter fun u : Fin m ↦ (u : ℕ) < d).card = d := by
  have himg : (Finset.univ.filter fun u : Fin m ↦ (u : ℕ) < d) =
      (Finset.range d).attachFin (fun x hx ↦ lt_of_lt_of_le (Finset.mem_range.mp hx) hdm) := by
    ext u; simp [Finset.mem_attachFin]
  rw [himg, Finset.card_attachFin, Finset.card_range]

private lemma card_filter_ge_fin (m d : ℕ) :
    (Finset.univ.filter fun u : Fin m ↦ d ≤ (u : ℕ)).card = m - d := by
  have himg : (Finset.univ.filter fun u : Fin m ↦ d ≤ (u : ℕ)) =
      (Finset.Ico d m).attachFin (fun x hx ↦ (Finset.mem_Ico.mp hx).2) := by
    ext u; simp [Finset.mem_attachFin]
  rw [himg, Finset.card_attachFin, Nat.card_Ico]

private lemma card_filter_Ico_fin (m a b : ℕ) (hbm : b ≤ m) :
    (Finset.univ.filter fun u : Fin m ↦ a ≤ (u : ℕ) ∧ (u : ℕ) < b).card = b - a := by
  have himg : (Finset.univ.filter fun u : Fin m ↦ a ≤ (u : ℕ) ∧ (u : ℕ) < b) =
      (Finset.Ico a b).attachFin (fun x hx ↦ lt_of_lt_of_le (Finset.mem_Ico.mp hx).2 hbm) := by
    ext u; simp [Finset.mem_attachFin]
  rw [himg, Finset.card_attachFin, Nat.card_Ico]

private lemma eq_zero_of_isMDS_col {F : Type*} [Field F] [DecidableEq F] {n k : ℕ}
    {C_col : LinearCode F (Fin n)} (hmds : IsMDS C_col) (hfin : Module.finrank F C_col = k)
    {w : Fin n → F} (hw : w ∈ C_col) {S : Finset (Fin n)} (hS : S.card ≤ n - k)
    (hw0 : ∀ j ∉ S, w j = 0) : w = 0 := by
  by_contra hne
  have hgt := (isMDS_iff_forall_ncard_support_gt hmds.ne_bot).mp hmds w hw hne
  rw [Fintype.card_fin, hfin] at hgt
  have hsub : Function.support w ⊆ (S : Set (Fin n)) := by
    intro j hj
    by_contra hjS
    exact Function.mem_support.mp hj (hw0 j hjS)
  have hncard_le : (Function.support w).ncard ≤ S.card := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hsub
  omega

private lemma eq_zero_of_isMDS_diag {F : Type*} [Field F] [DecidableEq F] {m a : ℕ}
    {C : LinearCode F (Fin (m + a))} (hmds : IsMDS C) (hfin : Module.finrank F C = m)
    {w : Fin (m + a) → F} (hw : w ∈ C)
    (hzeros : m ≤ (Finset.univ.filter fun idx : Fin (m + a) ↦ w idx = 0).card) :
    w = 0 := by
  by_contra hne
  have hgt := (isMDS_iff_forall_ncard_support_gt hmds.ne_bot).mp hmds w hw hne
  rw [Fintype.card_fin, hfin] at hgt
  have hsupp_eq : (Function.support w).ncard =
      (Finset.univ.filter fun idx : Fin (m + a) ↦ ¬ w idx = 0).card := by
    have hset : Function.support w =
        ((Finset.univ.filter fun idx : Fin (m + a) ↦ ¬ w idx = 0 : Finset (Fin (m + a))) :
          Set (Fin (m + a))) := by
      ext idx; simp [Function.mem_support]
    rw [hset, Set.ncard_coe_finset]
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (m + a)))) (p := fun idx ↦ w idx = 0)
  rw [Finset.card_univ, Fintype.card_fin] at hpart
  omega

private lemma filter_fin_add_card {m a : ℕ} (p : Fin (m + a) → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card =
      (Finset.univ.filter fun t : Fin m ↦ p (Fin.castAdd a t)).card +
        (Finset.univ.filter fun i : Fin a ↦ p (Fin.natAdd m i)).card := by
  rw [Finset.card_filter, Fin.sum_univ_add, Finset.card_filter, Finset.card_filter]

private def diagWord {F : Type*} {n m a : ℕ} [NeZero n]
    (c : Fin n → Fin (m + a) → F) (j : Fin n) : Fin (m + a) → F :=
  Fin.addCases
    (fun t : Fin m ↦ c (gsrcShiftBack j ((t : ℕ) + 1)) (Fin.castAdd a t))
    (fun i : Fin a ↦ c (gsrcShiftFwd j (i : ℕ)) (Fin.natAdd m i))

private lemma diagWord_castAdd {F : Type*} {n m a : ℕ} [NeZero n]
    (c : Fin n → Fin (m + a) → F) (j : Fin n) (t : Fin m) :
    diagWord c j (Fin.castAdd a t) = c (gsrcShiftBack j ((t : ℕ) + 1)) (Fin.castAdd a t) := by
  simp [diagWord]

private lemma diagWord_natAdd {F : Type*} {n m a : ℕ} [NeZero n]
    (c : Fin n → Fin (m + a) → F) (j : Fin n) (i : Fin a) :
    diagWord c j (Fin.natAdd m i) = c (gsrcShiftFwd j (i : ℕ)) (Fin.natAdd m i) := by
  simp [diagWord]

private lemma eq_zero_of_data_eq_zero {F : Type*} [Field F] [DecidableEq F] {n m a : ℕ} [NeZero n]
    {C_col : Fin m → LinearCode F (Fin n)} {C_diag : Fin n → LinearCode F (Fin (m + a))}
    (hmds_diag : ∀ j : Fin n, IsMDS (C_diag j))
    (hfin_diag : ∀ j : Fin n, Module.finrank F (C_diag j) = m)
    {c : Fin n → Fin (m + a) → F} (hc : c ∈ generalGsrcArrayCode C_col C_diag)
    (hdata : ∀ (v : Fin n) (t : Fin m), c v (Fin.castAdd a t) = 0) :
    c = 0 := by
  have hpar : ∀ (r : ℕ) (hr : r < a) (v : Fin n), c v (Fin.natAdd m ⟨r, hr⟩) = 0 := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro hr v
      let j₀ := gsrcShiftBack v r
      have hw_mem : diagWord c j₀ ∈ C_diag j₀ := (mem_generalGsrcArrayCode_iff.mp hc).2 j₀
      have hzeros :
          m ≤ (Finset.univ.filter fun idx : Fin (m + a) ↦ diagWord c j₀ idx = 0).card := by
        rw [filter_fin_add_card]
        have hleft :
            m ≤ (Finset.univ.filter fun t : Fin m ↦ diagWord c j₀ (Fin.castAdd a t) = 0).card := by
          have hsub : (Finset.univ : Finset (Fin m)) ⊆
              Finset.univ.filter fun t : Fin m ↦ diagWord c j₀ (Fin.castAdd a t) = 0 := by
            intro t _
            rw [Finset.mem_filter, diagWord_castAdd]
            exact ⟨Finset.mem_univ t, hdata _ t⟩
          calc
            m = (Finset.univ : Finset (Fin m)).card := (Fintype.card_fin m).symm
            _ ≤ (Finset.univ.filter fun t : Fin m ↦ diagWord c j₀ (Fin.castAdd a t) = 0).card :=
              Finset.card_le_card hsub
        omega
      have hw0 := eq_zero_of_isMDS_diag (hmds_diag j₀) (hfin_diag j₀) hw_mem hzeros
      have h0 := congrFun hw0 (Fin.natAdd m ⟨r, hr⟩)
      rw [diagWord_natAdd, Pi.zero_apply] at h0
      have hfwd : gsrcShiftFwd j₀ r = v := gsrcShiftFwd_gsrcShiftBack v r
      rwa [hfwd] at h0
  ext v col
  rw [Pi.zero_apply, Pi.zero_apply]
  refine Fin.addCases (fun t ↦ hdata v t) (fun i ↦ ?_) col
  have hi : (⟨(i : ℕ), i.isLt⟩ : Fin a) = i := by ext; rfl
  rw [← hi]
  exact hpar (i : ℕ) i.isLt v

private def fwdDist (n : ℕ) (j v : Fin n) : ℕ :=
  (((v : ℕ) : ZMod n) - ((j : ℕ) : ZMod n)).val

private lemma fwdDist_lt (n : ℕ) [NeZero n] (j v : Fin n) : fwdDist n j v < n :=
  ZMod.val_lt _

private lemma gsrcShiftFwd_fwdDist {n : ℕ} [NeZero n] (j v : Fin n) :
    gsrcShiftFwd j (fwdDist n j v) = v := by
  ext
  simp only [gsrcShiftFwd_def, fwdDist, ZMod.natCast_zmod_val, add_sub_cancel, ZMod.val_natCast,
    Nat.mod_eq_of_lt v.isLt]

private lemma fwdDist_gsrcShiftFwd {n : ℕ} [NeZero n] (j : Fin n) {d : ℕ} (hd : d < n) :
    fwdDist n j (gsrcShiftFwd j d) = d := by
  have h1 : gsrcShiftFwd j (fwdDist n j (gsrcShiftFwd j d)) = gsrcShiftFwd j d :=
    gsrcShiftFwd_fwdDist j _
  exact (gsrcShiftFwd_eq_iff_of_lt j (fwdDist_lt n j _) hd).mp h1

private lemma fwdDist_inj {n : ℕ} [NeZero n] (j : Fin n) : Function.Injective (fwdDist n j) := by
  intro v₁ v₂ h
  calc
    v₁ = gsrcShiftFwd j (fwdDist n j v₁) := (gsrcShiftFwd_fwdDist j v₁).symm
    _ = gsrcShiftFwd j (fwdDist n j v₂) := by rw [h]
    _ = v₂ := gsrcShiftFwd_fwdDist j v₂

private lemma gsrcShiftFwd_self_period {n : ℕ} [NeZero n] (j : Fin n) :
    gsrcShiftFwd j n = j := by
  ext
  simp only [gsrcShiftFwd_def, ZMod.natCast_self, add_zero, ZMod.val_natCast,
    Nat.mod_eq_of_lt j.isLt]

private lemma gsrcShiftBack_sub_eq_gsrcShiftFwd {n : ℕ} [NeZero n] (j : Fin n) {d : ℕ}
    (hd : d ≤ n) :
    gsrcShiftBack j (n - d) = gsrcShiftFwd j d := by
  have hadd : d + (n - d) = n := Nat.add_sub_cancel' hd
  have h1 : gsrcShiftFwd (gsrcShiftFwd j d) (n - d) = j := by
    rw [← gsrcShiftFwd_add, hadd, gsrcShiftFwd_self_period]
  have h2 := congrArg (fun x ↦ gsrcShiftBack x (n - d)) h1
  simpa [gsrcShiftBack_gsrcShiftFwd] using h2.symm

private lemma gsrcShiftBack_gsrcShiftFwd_of_le {n : ℕ} [NeZero n] (j : Fin n) {a b : ℕ}
    (hab : b ≤ a) :
    gsrcShiftBack (gsrcShiftFwd j a) b = gsrcShiftFwd j (a - b) := by
  have hadd : (a - b) + b = a := Nat.sub_add_cancel hab
  calc
    gsrcShiftBack (gsrcShiftFwd j a) b =
        gsrcShiftBack (gsrcShiftFwd j ((a - b) + b)) b := by rw [hadd]
    _ = gsrcShiftFwd j (a - b) := by rw [gsrcShiftFwd_add, gsrcShiftBack_gsrcShiftFwd]

private lemma gsrcShiftBack_gsrcShiftFwd_of_ge {n : ℕ} [NeZero n] (j : Fin n) {a b : ℕ}
    (hab : a ≤ b) :
    gsrcShiftBack (gsrcShiftFwd j a) b = gsrcShiftBack j (b - a) := by
  have hadd : a + (b - a) = b := Nat.add_sub_cancel' hab
  calc
    gsrcShiftBack (gsrcShiftFwd j a) b =
        gsrcShiftBack (gsrcShiftFwd j a) (a + (b - a)) := by rw [hadd]
    _ = gsrcShiftBack j (b - a) := by rw [gsrcShiftBack_add, gsrcShiftBack_gsrcShiftFwd]

private def punctureLastEquiv (m N : ℕ) :
    Fin (m + N) ≃ ({Fin.natAdd m (Fin.last N)}ᶜ : Set (Fin (m + (N + 1)))) where
  toFun idx :=
    Fin.addCases
      (fun t : Fin m ↦ ⟨Fin.castAdd (N + 1) t, by
        intro h
        have hv := congrArg Fin.val (Set.mem_singleton_iff.mp h)
        simp at hv
        omega⟩)
      (fun i : Fin N ↦ ⟨Fin.natAdd m i.castSucc, by
        intro h
        have hv := congrArg Fin.val (Set.mem_singleton_iff.mp h)
        simp only [Fin.val_natAdd, Fin.val_castSucc, Fin.val_last] at hv
        omega⟩) idx
  invFun q :=
    if h : (q.1 : ℕ) < m then
      Fin.castAdd N ⟨(q.1 : ℕ), h⟩
    else
      Fin.natAdd m ⟨(q.1 : ℕ) - m, by
        have hq := q.1.isLt
        have hval_ne : (q.1 : ℕ) ≠ m + N := by
          intro heq
          apply q.2
          ext
          simp only [Fin.val_natAdd, Fin.val_last]
          exact heq
        omega⟩
  left_inv idx := by
    refine Fin.addCases (fun t : Fin m ↦ ?_) (fun i : Fin N ↦ ?_) idx
    · simp only [Fin.addCases_left, Fin.val_castAdd, t.isLt, ↓reduceDIte, Fin.eta]
    · have hnot : ¬ m + (i : ℕ) < m := by omega
      simp only [Fin.addCases_right, Fin.val_natAdd, Fin.val_castSucc, hnot, ↓reduceDIte,
        add_tsub_cancel_left, Fin.eta]
  right_inv q := by
    ext
    dsimp only
    by_cases h : (q.1 : ℕ) < m
    · simp only [h, ↓reduceDIte, Fin.addCases_left, Fin.val_castAdd]
    · have hne : (q.1 : ℕ) ≠ m + N := by
        intro heq
        apply q.2
        ext
        simp only [Fin.val_natAdd, Fin.val_last]
        exact heq
      have hlt : (q.1 : ℕ) < m + (N + 1) := q.1.isLt
      simp only [h, ↓reduceDIte, Fin.addCases_right, Fin.val_natAdd, Fin.val_castSucc]
      omega

private def skipIdxMap {N : ℕ} (i₀ : Fin N) (i : Fin N) : Fin (N + 1) :=
  if i = i₀ then Fin.last N else i.castSucc

private lemma skipIdxMap_ne {N : ℕ} (i₀ i : Fin N) : skipIdxMap i₀ i ≠ i₀.castSucc := by
  dsimp [skipIdxMap]
  split_ifs with h
  · intro heq
    have hv := congrArg Fin.val heq
    simp only [Fin.val_last, Fin.val_castSucc] at hv
    omega
  · exact fun heq ↦ h (Fin.castSucc_inj.mp heq)

private def punctureSkipInv (m : ℕ) {N : ℕ} (i₀ : Fin N)
    (q : ({Fin.natAdd m i₀.castSucc}ᶜ : Set (Fin (m + (N + 1))))) : Fin (m + N) :=
  if h : (q.1 : ℕ) < m then
    Fin.castAdd N ⟨(q.1 : ℕ), h⟩
  else if hlast : (q.1 : ℕ) = m + N then
    Fin.natAdd m i₀
  else
    Fin.natAdd m ⟨(q.1 : ℕ) - m, by
      have hq := q.1.isLt
      omega⟩

private def punctureSkipEquiv (m : ℕ) {N : ℕ} (i₀ : Fin N) :
    Fin (m + N) ≃ ({Fin.natAdd m i₀.castSucc}ᶜ : Set (Fin (m + (N + 1)))) where
  toFun idx :=
    Fin.addCases (motive := fun _ ↦ ({Fin.natAdd m i₀.castSucc}ᶜ : Set (Fin (m + (N + 1)))))
      (fun t : Fin m ↦ ⟨Fin.castAdd (N + 1) t, by
        intro h
        have hv := congrArg Fin.val (Set.mem_singleton_iff.mp h)
        simp at hv
        omega⟩)
      (fun i : Fin N ↦ ⟨Fin.natAdd m (skipIdxMap i₀ i), by
        intro h
        have hv := congrArg Fin.val (Set.mem_singleton_iff.mp h)
        simp only [Fin.val_natAdd, add_right_inj] at hv
        exact skipIdxMap_ne i₀ i (Fin.ext hv)⟩) idx
  invFun := punctureSkipInv m i₀
  left_inv idx := by
    refine Fin.addCases (fun t : Fin m ↦ ?_) (fun i : Fin N ↦ ?_) idx
    · dsimp [punctureSkipInv]
      simp only [Fin.addCases_left, Fin.val_castAdd, t.isLt, ↓reduceDIte]
      rfl
    · by_cases hi : i = i₀
      · dsimp [punctureSkipInv]
        simp only [Fin.addCases_right, skipIdxMap, hi, ↓reduceIte, Fin.val_natAdd, Fin.val_last]
        have hnot : ¬ m + N < m := by omega
        simp only [hnot, ↓reduceDIte]
      · dsimp [punctureSkipInv]
        simp only [Fin.addCases_right, skipIdxMap, hi, ↓reduceIte, Fin.val_natAdd, Fin.val_castSucc]
        have hnot : ¬ m + (i : ℕ) < m := by omega
        have hne_last : m + (i : ℕ) ≠ m + N := by omega
        simp only [hnot, hne_last, ↓reduceDIte, add_tsub_cancel_left]
        rfl
  right_inv q := by
    ext
    dsimp only
    by_cases h : (q.1 : ℕ) < m
    · have hinv : punctureSkipInv m i₀ q = Fin.castAdd N ⟨(q.1 : ℕ), h⟩ := by
        dsimp [punctureSkipInv]; simp only [h, ↓reduceDIte]
      rw [hinv, Fin.addCases_left, Fin.val_castAdd]
    · by_cases hlast : (q.1 : ℕ) = m + N
      · have hnot : ¬ m + N < m := by omega
        have hinv : punctureSkipInv m i₀ q = Fin.natAdd m i₀ := by
          dsimp [punctureSkipInv]; simp only [hlast, hnot, ↓reduceDIte]
        rw [hinv, Fin.addCases_right]
        simp only [skipIdxMap, ↓reduceIte, Fin.val_natAdd, Fin.val_last]
        omega
      · have hinv : punctureSkipInv m i₀ q =
            Fin.natAdd m ⟨(q.1 : ℕ) - m, by have := q.1.isLt; omega⟩ := by
          dsimp [punctureSkipInv]; simp only [h, hlast, ↓reduceDIte]
        rw [hinv, Fin.addCases_right, Fin.val_natAdd]
        have hne_i₀ : (⟨(q.1 : ℕ) - m, by have := q.1.isLt; omega⟩ : Fin N) ≠ i₀ := by
          intro heq
          apply q.2
          ext
          have hv := congrArg Fin.val heq
          dsimp at hv
          simp only [Fin.val_natAdd, Fin.val_castSucc]
          omega
        simp only [skipIdxMap, hne_i₀, ↓reduceIte, Fin.val_castSucc]
        omega

private lemma punctureLastEquiv_castAdd (m N : ℕ) (t : Fin m) :
    (punctureLastEquiv m N (Fin.castAdd N t)).1 = Fin.castAdd (N + 1) t := by
  simp [punctureLastEquiv]

private lemma punctureLastEquiv_natAdd (m N : ℕ) (i : Fin N) :
    (punctureLastEquiv m N (Fin.natAdd m i)).1 = Fin.natAdd m i.castSucc := by
  simp [punctureLastEquiv]

private lemma punctureSkipEquiv_castAdd (m : ℕ) {N : ℕ} (i₀ : Fin N) (t : Fin m) :
    (punctureSkipEquiv m i₀ (Fin.castAdd N t)).1 = Fin.castAdd (N + 1) t := by
  simp [punctureSkipEquiv]

private lemma punctureSkipEquiv_natAdd (m : ℕ) {N : ℕ} (i₀ : Fin N) (i : Fin N) :
    (punctureSkipEquiv m i₀ (Fin.natAdd m i)).1 = Fin.natAdd m (skipIdxMap i₀ i) := by
  simp [punctureSkipEquiv]

end Helpers

/-! ### Sufficient fault tolerance for `generalGsrcArrayCode` (`a ≥ 1`) -/

section SufficientFaultTolerance

private lemma exist_large_interval_node {n k a : ℕ} (ha1 : 1 ≤ a) (hkn : k < n)
    (M : ℕ) (hM : ((n - k) + a) * M < k + (n - k))
    (f : Fin ((n - k) + a) ↪o Fin n) :
    ∃ u₀ : Fin ((n - k) + a), M ≤ gsrcIntervalValues (by omega) f u₀ := by
  let s := (n - k) + a
  have hs : 1 ≤ s := by omega
  have hsum := sum_gsrcIntervalValues_eq_sub (k := k) (n := n) (a' := a) ha1 hkn.le f
  rcases Nat.eq_zero_or_pos M with rfl | hMpos
  · exact ⟨⟨0, hs⟩, Nat.zero_le _⟩
  · by_contra hall
    push Not at hall
    have hsum_le :
        ∑ u : Fin s, gsrcIntervalValues hs f u ≤ s * (M - 1) := by
      calc
        ∑ u : Fin s, gsrcIntervalValues hs f u ≤ ∑ _u : Fin s, (M - 1) :=
          Finset.sum_le_sum fun u _ ↦ Nat.le_sub_one_of_lt (hall u)
        _ = s * (M - 1) := by simp
    rw [hsum] at hsum_le
    have hmul : s * (M - 1) + s = s * M := by
      calc
        s * (M - 1) + s = s * ((M - 1) + 1) := by ring
        _ = s * M := by rw [Nat.sub_add_cancel hMpos]
    dsimp [s] at hsum_le hmul
    omega

private lemma diagWord_fwd_eq_zero_of_ge_sub_a {F : Type*} [Field F] [DecidableEq F]
    {n m a s : ℕ} [NeZero n] (hs : 1 ≤ s)
    {C_col : Fin m → LinearCode F (Fin n)} {C_diag : Fin n → LinearCode F (Fin (m + a))}
    (hmds_diag : ∀ j : Fin n, IsMDS (C_diag j))
    (hfin_diag : ∀ j : Fin n, Module.finrank F (C_diag j) = m)
    {c : Fin n → Fin (m + a) → F} (hc : c ∈ generalGsrcArrayCode C_col C_diag)
    (f : Fin s ↪o Fin n) (hc0 : ∀ v ∉ Set.range f, c v = 0)
    (u₀ : Fin s) (hu₀ : m ≤ gsrcIntervalValues hs f u₀)
    {δ : ℕ} (hδm : δ < m) (hδ_ge : m - a ≤ δ) :
    diagWord c (gsrcShiftFwd (f u₀) (δ + 1)) = 0 := by
  let jStar := f u₀
  let j₀ := gsrcShiftFwd jStar (δ + 1)
  have hw_mem : diagWord c j₀ ∈ C_diag j₀ := (mem_generalGsrcArrayCode_iff.mp hc).2 j₀
  have hzeros : m ≤ (Finset.univ.filter fun idx : Fin (m + a) ↦ diagWord c j₀ idx = 0).card := by
    rw [filter_fin_add_card]
    have hleft : δ ≤
        (Finset.univ.filter fun u : Fin m ↦ diagWord c j₀ (Fin.castAdd a u) = 0).card := by
      have hsub : (Finset.univ.filter fun u : Fin m ↦ (u : ℕ) < δ) ⊆
          Finset.univ.filter fun u : Fin m ↦ diagWord c j₀ (Fin.castAdd a u) = 0 := by
        intro u hu
        have hlt : (u : ℕ) < δ := (Finset.mem_filter.mp hu).2
        rw [Finset.mem_filter, diagWord_castAdd]
        refine ⟨Finset.mem_univ u, ?_⟩
        dsimp [j₀]
        rw [gsrcShiftBack_gsrcShiftFwd_of_le jStar (by omega)]
        have hnot : gsrcShiftFwd jStar (δ + 1 - ((u : ℕ) + 1)) ∉ Set.range f :=
          gsrcShiftFwd_notMem_range_of_le_intervalValue hs f u₀ (by omega)
            (le_trans (by omega) hu₀)
        exact congrFun (hc0 _ hnot) (Fin.castAdd a u)
      calc
        δ = (Finset.univ.filter fun u : Fin m ↦ (u : ℕ) < δ).card :=
          (card_filter_lt_fin m δ hδm.le).symm
        _ ≤ (Finset.univ.filter fun u : Fin m ↦ diagWord c j₀ (Fin.castAdd a u) = 0).card :=
          Finset.card_le_card hsub
    have hright : m - δ ≤
        (Finset.univ.filter fun t : Fin a ↦ diagWord c j₀ (Fin.natAdd m t) = 0).card := by
      have hsub : (Finset.univ.filter fun t : Fin a ↦ (t : ℕ) < m - δ) ⊆
          Finset.univ.filter fun t : Fin a ↦ diagWord c j₀ (Fin.natAdd m t) = 0 := by
        intro t ht
        have hlt : (t : ℕ) < m - δ := (Finset.mem_filter.mp ht).2
        rw [Finset.mem_filter, diagWord_natAdd]
        refine ⟨Finset.mem_univ t, ?_⟩
        dsimp [j₀]
        rw [← gsrcShiftFwd_add]
        have hnot : gsrcShiftFwd jStar (δ + 1 + (t : ℕ)) ∉ Set.range f :=
          gsrcShiftFwd_notMem_range_of_le_intervalValue hs f u₀ (by omega)
            (le_trans (by omega) hu₀)
        exact congrFun (hc0 _ hnot) (Fin.natAdd m t)
      calc
        m - δ = (Finset.univ.filter fun t : Fin a ↦ (t : ℕ) < m - δ).card :=
          (card_filter_lt_fin a (m - δ) (by omega)).symm
        _ ≤ (Finset.univ.filter fun t : Fin a ↦ diagWord c j₀ (Fin.natAdd m t) = 0).card :=
          Finset.card_le_card hsub
    omega
  exact eq_zero_of_isMDS_diag (hmds_diag j₀) (hfin_diag j₀) hw_mem hzeros

private lemma recover_anchor_data_of_m_le_a {F : Type*} [Field F] [DecidableEq F]
    {n m a s : ℕ} [NeZero n] (hma : m ≤ a) (hs : 1 ≤ s)
    {C_col : Fin m → LinearCode F (Fin n)} {C_diag : Fin n → LinearCode F (Fin (m + a))}
    (hmds_diag : ∀ j : Fin n, IsMDS (C_diag j))
    (hfin_diag : ∀ j : Fin n, Module.finrank F (C_diag j) = m)
    {c : Fin n → Fin (m + a) → F} (hc : c ∈ generalGsrcArrayCode C_col C_diag)
    (f : Fin s ↪o Fin n) (hc0 : ∀ v ∉ Set.range f, c v = 0)
    (u₀ : Fin s) (hu₀ : max m (a - 1) ≤ gsrcIntervalValues hs f u₀) :
    ∀ δ : Fin m, c (f u₀) (Fin.castAdd a δ) = 0 := by
  intro δ
  have hw0 := diagWord_fwd_eq_zero_of_ge_sub_a hs hmds_diag hfin_diag hc f hc0 u₀
    (le_trans (le_max_left _ _) hu₀) δ.isLt (by omega)
  have h0 := congrFun hw0 (Fin.castAdd a δ)
  rw [diagWord_castAdd, Pi.zero_apply, gsrcShiftBack_gsrcShiftFwd] at h0
  exact h0

private lemma diagWord_fwd_eq_zero_of_upper_zero {F : Type*} [Field F] [DecidableEq F]
    {n m a s τ : ℕ} [NeZero n] (ha1 : 1 ≤ a) (hs : 1 ≤ s)
    {C_col : Fin m → LinearCode F (Fin n)} {C_diag : Fin n → LinearCode F (Fin (m + a))}
    (hmds_diag : ∀ j : Fin n, IsMDS (C_diag j))
    (hfin_diag : ∀ j : Fin n, Module.finrank F (C_diag j) = m)
    {c : Fin n → Fin (m + a) → F} (hc : c ∈ generalGsrcArrayCode C_col C_diag)
    (f : Fin s ↪o Fin n) (hc0 : ∀ v ∉ Set.range f, c v = 0)
    (u₀ : Fin s) (hu₀ : m ≤ gsrcIntervalValues hs f u₀)
    (hbad_back_le :
      ((Finset.Ico 1 τ).filter fun b ↦ gsrcShiftBack (f u₀) b ∈ Set.range f).card ≤ a - 1)
    {δ K : ℕ} (hδK : δ < K) (hKm : K ≤ m) (hδa : δ + a ≤ m) (hKτ : K - δ ≤ τ)
    (hupper : ∀ u' : Fin m, K ≤ (u' : ℕ) →
      diagWord c (gsrcShiftFwd (f u₀) (δ + 1)) (Fin.castAdd a u') = 0) :
    diagWord c (gsrcShiftFwd (f u₀) (δ + 1)) = 0 := by
  let jStar := f u₀
  let j₀ := gsrcShiftFwd jStar (δ + 1)
  have hw_mem : diagWord c j₀ ∈ C_diag j₀ := (mem_generalGsrcArrayCode_iff.mp hc).2 j₀
  have hzeros : m ≤ (Finset.univ.filter fun idx : Fin (m + a) ↦ diagWord c j₀ idx = 0).card := by
    rw [filter_fin_add_card]
    have hright : a ≤
        (Finset.univ.filter fun t : Fin a ↦ diagWord c j₀ (Fin.natAdd m t) = 0).card := by
      have hall_t : (Finset.univ : Finset (Fin a)) ⊆
          Finset.univ.filter fun t : Fin a ↦ diagWord c j₀ (Fin.natAdd m t) = 0 := by
        intro t _
        rw [Finset.mem_filter, diagWord_natAdd]
        refine ⟨Finset.mem_univ t, ?_⟩
        dsimp [j₀]
        rw [← gsrcShiftFwd_add]
        have hnot : gsrcShiftFwd jStar (δ + 1 + (t : ℕ)) ∉ Set.range f :=
          gsrcShiftFwd_notMem_range_of_le_intervalValue hs f u₀ (by omega)
            (le_trans (by omega) hu₀)
        exact congrFun (hc0 _ hnot) (Fin.natAdd m t)
      calc
        a = (Finset.univ : Finset (Fin a)).card := (Fintype.card_fin a).symm
        _ ≤ (Finset.univ.filter fun t : Fin a ↦ diagWord c j₀ (Fin.natAdd m t) = 0).card :=
          Finset.card_le_card hall_t
    let S₁ : Finset (Fin m) := Finset.univ.filter fun u' : Fin m ↦ (u' : ℕ) < δ
    let S₂ : Finset (Fin m) := Finset.univ.filter fun u' : Fin m ↦ K ≤ (u' : ℕ)
    let S₃ : Finset (Fin m) := Finset.univ.filter fun u' : Fin m ↦
      δ < (u' : ℕ) ∧ (u' : ℕ) < K ∧ gsrcShiftBack jStar ((u' : ℕ) - δ) ∉ Set.range f
    let S₃_all : Finset (Fin m) := Finset.univ.filter fun u' : Fin m ↦
      δ + 1 ≤ (u' : ℕ) ∧ (u' : ℕ) < K
    let S₃_bad : Finset (Fin m) := Finset.univ.filter fun u' : Fin m ↦
      δ < (u' : ℕ) ∧ (u' : ℕ) < K ∧ gsrcShiftBack jStar ((u' : ℕ) - δ) ∈ Set.range f
    have hS₁_card : S₁.card = δ := card_filter_lt_fin m δ (by omega)
    have hS₂_card : S₂.card = m - K := card_filter_ge_fin m K
    have hS₃_all_card : S₃_all.card = K - 1 - δ := by
      rw [card_filter_Ico_fin m (δ + 1) K hKm]
      omega
    have hS₃_bad_le : S₃_bad.card ≤ a - 1 := by
      let badB := (Finset.Ico 1 τ).filter fun b ↦ gsrcShiftBack jStar b ∈ Set.range f
      have himg_sub : S₃_bad.image (fun u' : Fin m ↦ (u' : ℕ) - δ) ⊆ badB := by
        intro b hb
        obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hb
        obtain ⟨hgt, hlt, hmem_r⟩ := (Finset.mem_filter.mp hu').2
        rw [Finset.mem_filter, Finset.mem_Ico]
        exact ⟨⟨by omega, by omega⟩, hmem_r⟩
      have hinj_u : Set.InjOn (fun u' : Fin m ↦ (u' : ℕ) - δ) (S₃_bad : Set (Fin m)) := by
        intro u₁ hu₁ u₂ hu₂ heq
        have h1 := (Finset.mem_filter.mp hu₁).2.1
        have h2 := (Finset.mem_filter.mp hu₂).2.1
        dsimp at heq
        ext; omega
      calc
        S₃_bad.card = (S₃_bad.image (fun u' : Fin m ↦ (u' : ℕ) - δ)).card :=
          (Finset.card_image_of_injOn hinj_u).symm
        _ ≤ badB.card := Finset.card_le_card himg_sub
        _ ≤ a - 1 := hbad_back_le
    have hS₃_part : S₃.card + S₃_bad.card = S₃_all.card := by
      have hunion : S₃ ∪ S₃_bad = S₃_all := by
        ext u'
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          S₃, S₃_bad, S₃_all]
        constructor
        · rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) <;> exact ⟨by omega, h2⟩
        · rintro ⟨h1, h2⟩
          by_cases hmem : gsrcShiftBack jStar ((u' : ℕ) - δ) ∈ Set.range f
          · exact Or.inr ⟨by omega, h2, hmem⟩
          · exact Or.inl ⟨by omega, h2, hmem⟩
      have hdisj : Disjoint S₃ S₃_bad := by
        rw [Finset.disjoint_left]
        intro u' hu1 hu2
        exact (Finset.mem_filter.mp hu1).2.2.2 (Finset.mem_filter.mp hu2).2.2.2
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    have hunion_sub : S₁ ∪ (S₂ ∪ S₃) ⊆
        Finset.univ.filter fun u' : Fin m ↦ diagWord c j₀ (Fin.castAdd a u') = 0 := by
      refine Finset.union_subset ?_ (Finset.union_subset ?_ ?_)
      · intro u' hu'
        have hlt : (u' : ℕ) < δ := (Finset.mem_filter.mp hu').2
        rw [Finset.mem_filter, diagWord_castAdd]
        refine ⟨Finset.mem_univ u', ?_⟩
        dsimp [j₀]
        rw [gsrcShiftBack_gsrcShiftFwd_of_le jStar (by omega)]
        have hnot : gsrcShiftFwd jStar (δ + 1 - ((u' : ℕ) + 1)) ∉ Set.range f :=
          gsrcShiftFwd_notMem_range_of_le_intervalValue hs f u₀ (by omega)
            (le_trans (by omega) hu₀)
        exact congrFun (hc0 _ hnot) (Fin.castAdd a u')
      · intro u' hu'
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ u', hupper u' (Finset.mem_filter.mp hu').2⟩
      · intro u' hu'
        obtain ⟨hgt, _, hnot⟩ := (Finset.mem_filter.mp hu').2
        rw [Finset.mem_filter, diagWord_castAdd]
        refine ⟨Finset.mem_univ u', ?_⟩
        dsimp [j₀]
        rw [gsrcShiftBack_gsrcShiftFwd_of_ge jStar (by omega)]
        have hsub_eq : (u' : ℕ) + 1 - (δ + 1) = (u' : ℕ) - δ := by omega
        rw [hsub_eq]
        exact congrFun (hc0 _ hnot) (Fin.castAdd a u')
    have hdisj23 : Disjoint S₂ S₃ := by
      rw [Finset.disjoint_left]
      intro u' hu2 hu3
      have h2 := (Finset.mem_filter.mp hu2).2
      have h3 := (Finset.mem_filter.mp hu3).2.2.1
      omega
    have hdisj1_23 : Disjoint S₁ (S₂ ∪ S₃) := by
      rw [Finset.disjoint_left]
      intro u' hu1 hu23
      have h1 := (Finset.mem_filter.mp hu1).2
      rcases Finset.mem_union.mp hu23 with hu2 | hu3
      · have h2 := (Finset.mem_filter.mp hu2).2; omega
      · have h3 := (Finset.mem_filter.mp hu3).2.1; omega
    have hleft_ge : S₁.card + (S₂.card + S₃.card) ≤
        (Finset.univ.filter fun u' : Fin m ↦ diagWord c j₀ (Fin.castAdd a u') = 0).card := by
      rw [← Finset.card_union_of_disjoint hdisj23,
        ← Finset.card_union_of_disjoint hdisj1_23]
      exact Finset.card_le_card hunion_sub
    omega
  exact eq_zero_of_isMDS_diag (hmds_diag j₀) (hfin_diag j₀) hw_mem hzeros

private lemma recover_anchor_data_of_a_lt_m {F : Type*} [Field F] [DecidableEq F]
    {n k m a : ℕ} [NeZero n] (ha2 : 2 ≤ a) (ham : a < m) (hkn : k < n)
    {C_col : Fin m → LinearCode F (Fin n)}
    (hmds_col : ∀ t : Fin m, IsMDS (C_col t))
    (hfin_col : ∀ t : Fin m, Module.finrank F (C_col t) = k)
    {C_diag : Fin n → LinearCode F (Fin (m + a))}
    (hmds_diag : ∀ j : Fin n, IsMDS (C_diag j))
    (hfin_diag : ∀ j : Fin n, Module.finrank F (C_diag j) = m)
    {c : Fin n → Fin (m + a) → F} (hc : c ∈ generalGsrcArrayCode C_col C_diag)
    (f : Fin ((n - k) + a) ↪o Fin n) (hc0 : ∀ v ∉ Set.range f, c v = 0)
    (u₀ : Fin ((n - k) + a)) (hu₀ : max m (a - 1) ≤ gsrcIntervalValues (by omega) f u₀) :
    ∀ δ : Fin m, c (f u₀) (Fin.castAdd a δ) = 0 := by
  let r := n - k
  let s := r + a
  have hs : 1 ≤ s := by omega
  let jStar := f u₀
  have hmax_eq : max m (a - 1) = m := Nat.max_eq_left (by omega)
  rw [hmax_eq] at hu₀
  let S_other : Finset (Fin n) := (Finset.univ.image f).erase jStar
  have hjStar_mem : jStar ∈ Finset.univ.image f := Finset.mem_image_of_mem f (Finset.mem_univ u₀)
  have hS_other_card : S_other.card = s - 1 := by
    rw [Finset.card_erase_of_mem hjStar_mem, Finset.card_image_of_injective _ f.injective,
      Finset.card_univ, Fintype.card_fin]
  let D_set : Finset ℕ := S_other.image (fwdDist n jStar)
  have hD_card : D_set.card = s - 1 := by
    rw [Finset.card_image_of_injective _ (fwdDist_inj jStar), hS_other_card]
  have hD_bounds : ∀ d ∈ D_set, m + 1 ≤ d ∧ d < n := by
    intro d hd
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hv_ne, hv_img⟩ := Finset.mem_erase.mp hv
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hv_img
    refine ⟨?_, fwdDist_lt n jStar (f w)⟩
    by_contra hle
    have hd_pos : 1 ≤ fwdDist n jStar (f w) := by
      by_contra h0
      have hz : fwdDist n jStar (f w) = 0 := by omega
      apply hv_ne
      calc
        f w = gsrcShiftFwd jStar (fwdDist n jStar (f w)) := (gsrcShiftFwd_fwdDist jStar (f w)).symm
        _ = gsrcShiftFwd jStar 0 := by rw [hz]
        _ = jStar := gsrcShiftFwd_zero jStar
    have hnot := gsrcShiftFwd_notMem_range_of_le_intervalValue hs f u₀ hd_pos
      (le_trans (by omega) hu₀)
    rw [gsrcShiftFwd_fwdDist] at hnot
    exact hnot (Set.mem_range_self w)
  let d_emb : Fin (s - 1) ↪o ℕ := D_set.orderEmbOfFin hD_card
  have hrange_d : Set.range d_emb = (D_set : Set ℕ) := D_set.range_orderEmbOfFin hD_card
  have hr_lt_s1 : r - 1 < s - 1 := by dsimp [s, r]; omega
  let dr := d_emb ⟨r - 1, hr_lt_s1⟩
  let τ := n - dr
  have hdr_mem : dr ∈ D_set := by
    have : dr ∈ Set.range d_emb := Set.mem_range_self _
    rwa [hrange_d, Finset.mem_coe] at this
  obtain ⟨hdr_ge, hdr_lt⟩ := hD_bounds dr hdr_mem
  have hτ_pos : 1 ≤ τ := by dsimp [τ]; omega
  have hτ_lt_n : τ < n := by dsimp [τ]; omega
  have ha_le_τ : a ≤ τ := by
    have hlast_idx : r + a - 2 < s - 1 := by dsimp [s, r]; omega
    have hmono : dr + (a - 1) ≤ d_emb ⟨r + a - 2, hlast_idx⟩ := by
      have h1 : ∀ (t : ℕ) (ht : (r - 1) + t < s - 1),
          dr + t ≤ d_emb ⟨(r - 1) + t, ht⟩ := by
        intro t
        induction t with
        | zero => intro _; simp [dr]
        | succ t iht =>
          intro ht
          have ht' : (r - 1) + t < s - 1 := by omega
          have hlt_emb : d_emb ⟨(r - 1) + t, ht'⟩ < d_emb ⟨(r - 1) + (t + 1), ht⟩ :=
            d_emb.strictMono (Fin.lt_def.mpr (by dsimp; omega))
          have hprev := iht ht'
          omega
      have h2 := h1 (a - 1) (by dsimp [s, r]; omega)
      have heq_idx :
          (⟨(r - 1) + (a - 1), by dsimp [s, r]; omega⟩ : Fin (s - 1)) =
            ⟨r + a - 2, hlast_idx⟩ := by
        ext; dsimp; dsimp [r] at *; omega
      rwa [heq_idx] at h2
    have hlast_lt : d_emb ⟨r + a - 2, hlast_idx⟩ < n := by
      have hm : d_emb ⟨r + a - 2, hlast_idx⟩ ∈ D_set := by
        have : d_emb ⟨r + a - 2, hlast_idx⟩ ∈ Set.range d_emb := Set.mem_range_self _
        rwa [hrange_d, Finset.mem_coe] at this
      exact (hD_bounds _ hm).2
    dsimp [τ]
    omega
  have hbad_back_le :
      ((Finset.Ico 1 τ).filter fun b ↦ gsrcShiftBack jStar b ∈ Set.range f).card ≤ a - 1 := by
    let badB := (Finset.Ico 1 τ).filter fun b ↦ gsrcShiftBack jStar b ∈ Set.range f
    let highIdx : Finset (Fin (s - 1)) :=
      Finset.univ.filter fun idx : Fin (s - 1) ↦ r ≤ (idx : ℕ)
    have hhigh_card : highIdx.card = a - 1 := by
      rw [card_filter_ge_fin (s - 1) r]
      dsimp [s]; omega
    have hmap_mem : ∀ b ∈ badB, ∃ idx ∈ highIdx, d_emb idx = n - b := by
      intro b hb
      obtain ⟨hb_ico, hb_range⟩ := Finset.mem_filter.mp hb
      obtain ⟨hb1, hbτ⟩ := Finset.mem_Ico.mp hb_ico
      have hbn : b < n := lt_trans hbτ hτ_lt_n
      have hback_ne : gsrcShiftBack jStar b ≠ jStar := gsrcShiftBack_ne_self hb1 hbn
      have hback_eq : gsrcShiftBack jStar b = gsrcShiftFwd jStar (n - b) := by
        have h1 := gsrcShiftBack_sub_eq_gsrcShiftFwd jStar (d := n - b) (by omega)
        rwa [Nat.sub_sub_self hbn.le] at h1
      have hmem_other : gsrcShiftFwd jStar (n - b) ∈ S_other := by
        rw [← hback_eq]
        refine Finset.mem_erase.mpr ⟨hback_ne, ?_⟩
        obtain ⟨w, hw⟩ := hb_range
        rw [← hw]
        exact Finset.mem_image_of_mem f (Finset.mem_univ w)
      have hmem_D : n - b ∈ D_set := by
        refine Finset.mem_image.mpr ⟨gsrcShiftFwd jStar (n - b), hmem_other, ?_⟩
        exact fwdDist_gsrcShiftFwd jStar (by omega)
      have hmem_rng : n - b ∈ Set.range d_emb := by
        rwa [hrange_d, Finset.mem_coe]
      obtain ⟨idx, hidx⟩ := hmem_rng
      refine ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ idx, ?_⟩, hidx⟩
      by_contra hlt_r
      have hle_idx : idx ≤ ⟨r - 1, hr_lt_s1⟩ := Fin.le_def.mpr (by dsimp; omega)
      have hd_le : d_emb idx ≤ dr := d_emb.monotone hle_idx
      dsimp [τ] at hbτ
      omega
    let g : badB → Fin (s - 1) := fun b ↦ (hmap_mem b.1 b.2).choose
    have hg_mem : ∀ b : badB, g b ∈ highIdx := fun b ↦ (hmap_mem b.1 b.2).choose_spec.1
    have hg_inj : Function.Injective g := by
      intro b₁ b₂ heq
      have hb₁_lt : b₁.1 < n := lt_trans (Finset.mem_Ico.mp (Finset.mem_filter.mp b₁.2).1).2 hτ_lt_n
      have hb₂_lt : b₂.1 < n := lt_trans (Finset.mem_Ico.mp (Finset.mem_filter.mp b₂.2).1).2 hτ_lt_n
      have h1 : d_emb (g b₁) = n - b₁.1 := (hmap_mem b₁.1 b₁.2).choose_spec.2
      have h2 : d_emb (g b₂) = n - b₂.1 := (hmap_mem b₂.1 b₂.2).choose_spec.2
      rw [heq, h2] at h1
      exact Subtype.ext (by omega)
    calc
      badB.card = badB.attach.card := (Finset.card_attach).symm
      _ = (badB.attach.image g).card := (Finset.card_image_of_injective _ hg_inj).symm
      _ ≤ highIdx.card := Finset.card_le_card (Finset.image_subset_iff.mpr fun b _ ↦ hg_mem b)
      _ = a - 1 := hhigh_card
  have hphaseA : ∀ (δ : ℕ) (hδm : δ < m), m - τ ≤ δ →
      diagWord c (gsrcShiftFwd jStar (δ + 1)) = 0 := by
    intro δ hδm hδ_low
    by_cases hδ_ge : m - a ≤ δ
    · exact diagWord_fwd_eq_zero_of_ge_sub_a hs hmds_diag hfin_diag hc f hc0 u₀ hu₀ hδm hδ_ge
    · exact diagWord_fwd_eq_zero_of_upper_zero (by omega) hs hmds_diag hfin_diag hc f hc0 u₀ hu₀
        hbad_back_le (δ := δ) (K := m) (by omega) le_rfl (by omega) (by omega)
        (fun u' hu' ↦ absurd hu' (not_le.mpr u'.isLt))
  have hall_diag : ∀ (δ : ℕ) (hδm : δ < m), diagWord c (gsrcShiftFwd jStar (δ + 1)) = 0 := by
    by_cases hτm : m ≤ τ
    · intro δ hδm
      exact hphaseA δ hδm (by omega)
    · have hphaseB : ∀ (step : ℕ) (hstep : step ≤ m - τ),
          diagWord c (gsrcShiftFwd jStar (m - τ - step + 1)) = 0 ∧
            ∀ v : Fin n, c v (Fin.castAdd a ⟨m - 1 - step, by omega⟩) = 0 := by
        intro step
        induction step using Nat.strong_induction_on with
        | ind step ih =>
          intro hstep
          let δ := m - τ - step
          have hδm : δ < m := by dsimp [δ]; omega
          have hδτ_le : δ + τ ≤ m := by dsimp [δ]; omega
          have hw_step : diagWord c (gsrcShiftFwd jStar (δ + 1)) = 0 := by
            refine diagWord_fwd_eq_zero_of_upper_zero (by omega) hs hmds_diag hfin_diag hc f hc0 u₀
              hu₀ hbad_back_le (K := δ + τ) (by omega) hδτ_le (by omega) (by omega) ?_
            intro u' hu'
            let step' := m - 1 - (u' : ℕ)
            have hstep'_lt : step' < step := by dsimp [step', δ] at hu' ⊢; omega
            have hu'_eq : (⟨m - 1 - step', by omega⟩ : Fin m) = u' := by
              ext; dsimp [step']; omega
            have hcol0 := (ih step' hstep'_lt (by omega)).2
              (gsrcShiftBack (gsrcShiftFwd jStar (δ + 1)) ((u' : ℕ) + 1))
            rw [diagWord_castAdd]
            rwa [hu'_eq] at hcol0
          let u := m - 1 - step
          have hu_lt : u < m := by dsimp [u]; omega
          have hcol_u : ∀ v : Fin n, c v (Fin.castAdd a ⟨u, hu_lt⟩) = 0 := by
            let E_all : Finset (Fin n) := Finset.univ.image f
            let E_clear : Finset (Fin n) :=
              (Finset.range τ).image (fun b ↦ gsrcShiftBack jStar b)
            let E_rem : Finset (Fin n) := E_all \ E_clear
            have hclear_zero : ∀ b : ℕ, b < τ →
                c (gsrcShiftBack jStar b) (Fin.castAdd a ⟨u, hu_lt⟩) = 0 := by
              intro b hbτ
              let δ' := u - b
              have hδ'm : δ' < m := by dsimp [δ', u]; omega
              have hw' : diagWord c (gsrcShiftFwd jStar (δ' + 1)) = 0 := by
                by_cases hge_mt : m - τ ≤ δ'
                · exact hphaseA δ' hδ'm hge_mt
                · have hstep'_le : m - τ - δ' ≤ step := by dsimp [δ', u] at hge_mt ⊢; omega
                  have hsub_eq : m - τ - (m - τ - δ') = δ' := by omega
                  rcases lt_or_eq_of_le hstep'_le with hlt_s | heq_s
                  · have hrec := (ih (m - τ - δ') hlt_s (by omega)).1
                    rwa [hsub_eq] at hrec
                  · have hδ_eq : δ = δ' := by dsimp [δ]; omega
                    rw [← hδ_eq]
                    exact hw_step
              have h0 := congrFun hw' (Fin.castAdd a ⟨u, hu_lt⟩)
              rw [diagWord_castAdd, Pi.zero_apply] at h0
              rw [gsrcShiftBack_gsrcShiftFwd_of_ge jStar (by dsimp [δ']; omega)] at h0
              have hb_eq : u + 1 - (δ' + 1) = b := by dsimp [δ', u] at hbτ ⊢; omega
              rwa [hb_eq] at h0
            have hrem_card : E_rem.card ≤ n - k := by
              have hmap_rem : ∀ v ∈ E_rem, ∃ idx : Fin r, d_emb ⟨(idx : ℕ), by omega⟩ =
                  fwdDist n jStar v := by
                intro v hv
                obtain ⟨hv_all, hv_not_clear⟩ := Finset.mem_sdiff.mp hv
                obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hv_all
                have hne_jStar : f w ≠ jStar := by
                  intro heq
                  apply hv_not_clear
                  refine Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hτ_pos, ?_⟩
                  rw [gsrcShiftBack_zero, heq]
                have hv_other : f w ∈ S_other :=
                  Finset.mem_erase.mpr ⟨hne_jStar, Finset.mem_image_of_mem f (Finset.mem_univ w)⟩
                have hd_mem : fwdDist n jStar (f w) ∈ D_set :=
                  Finset.mem_image_of_mem (fwdDist n jStar) hv_other
                have hd_rng : fwdDist n jStar (f w) ∈ Set.range d_emb := by
                  rwa [hrange_d, Finset.mem_coe]
                obtain ⟨idx, hidx⟩ := hd_rng
                have hidx_lt : (idx : ℕ) < r := by
                  by_contra hge_r
                  have hgt_dr : dr < fwdDist n jStar (f w) := by
                    rw [← hidx]
                    exact d_emb.strictMono (Fin.lt_def.mpr (by dsimp; omega))
                  have hd_lt_n : fwdDist n jStar (f w) < n := fwdDist_lt n jStar (f w)
                  let b := n - fwdDist n jStar (f w)
                  have hb_lt : b < τ := by dsimp [b, τ]; omega
                  apply hv_not_clear
                  refine Finset.mem_image.mpr ⟨b, Finset.mem_range.mpr hb_lt, ?_⟩
                  dsimp [b]
                  rw [gsrcShiftBack_sub_eq_gsrcShiftFwd jStar hd_lt_n.le, gsrcShiftFwd_fwdDist]
                exact ⟨⟨(idx : ℕ), hidx_lt⟩, hidx⟩
              let g_rem : E_rem → Fin r := fun v ↦ (hmap_rem v.1 v.2).choose
              have hg_rem_inj : Function.Injective g_rem := by
                intro v₁ v₂ heq
                have h1 : d_emb ⟨(g_rem v₁ : ℕ), by omega⟩ = fwdDist n jStar v₁.1 :=
                  (hmap_rem v₁.1 v₁.2).choose_spec
                have h2 : d_emb ⟨(g_rem v₂ : ℕ), by omega⟩ = fwdDist n jStar v₂.1 :=
                  (hmap_rem v₂.1 v₂.2).choose_spec
                have hval_eq : (g_rem v₁ : ℕ) = (g_rem v₂ : ℕ) := congrArg Fin.val heq
                have hfin_eq : (⟨(g_rem v₁ : ℕ), by omega⟩ : Fin (s - 1)) =
                    ⟨(g_rem v₂ : ℕ), by omega⟩ := Fin.ext hval_eq
                rw [hfin_eq, h2] at h1
                exact Subtype.ext (fwdDist_inj jStar h1.symm)
              calc
                E_rem.card = E_rem.attach.card := (Finset.card_attach).symm
                _ = (E_rem.attach.image g_rem).card :=
                  (Finset.card_image_of_injective _ hg_rem_inj).symm
                _ ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_le_univ _
                _ = n - k := Fintype.card_fin r
            intro v
            refine congrFun (eq_zero_of_isMDS_col (hmds_col ⟨u, hu_lt⟩) (hfin_col ⟨u, hu_lt⟩)
              ((mem_generalGsrcArrayCode_iff.mp hc).1 ⟨u, hu_lt⟩) hrem_card fun w hw ↦ ?_) v
            by_cases hw_all : w ∈ E_all
            · have hw_clear : w ∈ E_clear := by
                by_contra hw_not
                exact hw (Finset.mem_sdiff.mpr ⟨hw_all, hw_not⟩)
              obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hw_clear
              exact hclear_zero b (Finset.mem_range.mp hb)
            · have hw_not : w ∉ Set.range f := by
                rintro ⟨idx_f, rfl⟩
                exact hw_all (Finset.mem_image_of_mem f (Finset.mem_univ idx_f))
              exact congrFun (hc0 w hw_not) (Fin.castAdd a ⟨u, hu_lt⟩)
          exact ⟨hw_step, hcol_u⟩
      intro δ hδm
      by_cases hge_mt : m - τ ≤ δ
      · exact hphaseA δ hδm hge_mt
      · have hstep : m - τ - δ ≤ m - τ := by omega
        have hsub_eq : m - τ - (m - τ - δ) = δ := by omega
        have hres := (hphaseB (m - τ - δ) hstep).1
        rwa [hsub_eq] at hres
  intro δ
  have h0 := congrFun (hall_diag (δ : ℕ) δ.isLt) (Fin.castAdd a δ)
  rw [diagWord_castAdd, Pi.zero_apply, gsrcShiftBack_gsrcShiftFwd] at h0
  exact h0

/-- **Inductive multi-node erasure recoverability** for `generalGsrcArrayCode`:
when `1 ≤ m`, `1 ≤ a`, `1 ≤ k`, `k < n`, `m + a ≤ n`, all column codes are `(n, k)` MDS, all
diagonal codes are `(m + a, m)` MDS, and `k + r > (r + a) * max m (a - 1)` (`r = n - k`), any
erasure of at most `(n - k) + a` nodes is correctable. -/
theorem generalGsrcArrayCode_correctable_of_high_rate {F : Type*} [Field F] [DecidableEq F]
    {n k m a : ℕ} [NeZero n]
    (hm1 : 1 ≤ m) (ha1 : 1 ≤ a) (hk1 : 1 ≤ k) (hkn : k < n) (hman : m + a ≤ n)
    {C_col : Fin m → LinearCode F (Fin n)}
    (hmds_col : ∀ t : Fin m, IsMDS (C_col t))
    (hfin_col : ∀ t : Fin m, Module.finrank F (C_col t) = k)
    {C_diag : Fin n → LinearCode F (Fin (m + a))}
    (hmds_diag : ∀ j : Fin n, IsMDS (C_diag j))
    (hfin_diag : ∀ j : Fin n, Module.finrank F (C_diag j) = m)
    (hcond : ((n - k) + a) * max m (a - 1) < k + (n - k))
    {E : Set (Fin n)} (hE : E.ncard ≤ (n - k) + a) :
    IsCorrectableNodeErasure (generalGsrcArrayCode C_col C_diag) E := by
  classical
  induction a generalizing E with
  | zero => omega
  | succ N ih =>
    rcases Nat.eq_zero_or_pos N with rfl | hNpos
    · let s := (n - k) + 1
      have hs : 1 ≤ s := by omega
      have hE_fin : E.toFinset.card ≤ s := by rwa [← Set.ncard_eq_toFinset_card']
      have hsn : s ≤ n := by dsimp [s]; omega
      obtain ⟨S, hsub_S, hcard_S⟩ := Finset.exists_superset_card_eq hE_fin
        (by rw [Fintype.card_fin]; exact hsn)
      let f : Fin s ↪o Fin n := S.orderEmbOfFin hcard_S
      have hrange_f : Set.range f = (S : Set (Fin n)) := S.range_orderEmbOfFin hcard_S
      have hcorr_f :
          IsCorrectableNodeErasure (generalGsrcArrayCode C_col C_diag) (Set.range f) := by
        rw [isCorrectableNodeErasure_iff]
        intro c hc hc0
        obtain ⟨u₀, hu₀⟩ := exist_large_interval_node (by omega) hkn (max m 0) hcond f
        let jStar := f u₀
        have hstep_data : ∀ (d : ℕ) (hdm : d < m) (v : Fin n),
            c v (Fin.castAdd 1 ⟨m - 1 - d, by omega⟩) = 0 := by
          intro d
          induction d using Nat.strong_induction_on with
          | ind d ihd =>
            intro hdm v
            let δ := m - 1 - d
            have hδm : δ < m := by dsimp [δ]; omega
            have hjStar_δ : c jStar (Fin.castAdd 1 ⟨δ, hδm⟩) = 0 := by
              have hw0 := diagWord_fwd_eq_zero_of_upper_zero (a := 1) (τ := 1) le_rfl hs
                hmds_diag hfin_diag hc f hc0 u₀ (le_trans (le_max_left _ _) hu₀) (by simp)
                (δ := δ) (K := δ + 1) (by omega) (by omega) (by omega) (by omega) fun u' hu' ↦ by
                let d' := m - 1 - (u' : ℕ)
                have hd'_lt : d' < d := by dsimp [d', δ] at hu' ⊢; omega
                have hu_eq : (⟨m - 1 - d', by omega⟩ : Fin m) = u' := by
                  ext; dsimp [d']; omega
                have hcol0 := ihd d' hd'_lt (by omega)
                  (gsrcShiftBack (gsrcShiftFwd jStar (δ + 1)) ((u' : ℕ) + 1))
                rw [diagWord_castAdd]
                rwa [hu_eq] at hcol0
              have h0 := congrFun hw0 (Fin.castAdd 1 ⟨δ, hδm⟩)
              rw [diagWord_castAdd, Pi.zero_apply, gsrcShiftBack_gsrcShiftFwd] at h0
              exact h0
            let E_rem : Finset (Fin n) := (Finset.univ.image f).erase jStar
            have hjStar_mem : jStar ∈ Finset.univ.image f :=
              Finset.mem_image_of_mem f (Finset.mem_univ u₀)
            have hE_rem_card : E_rem.card ≤ n - k := by
              rw [Finset.card_erase_of_mem hjStar_mem, Finset.card_image_of_injective _ f.injective,
                Finset.card_univ, Fintype.card_fin]
              dsimp [s]; omega
            have hcol0 : (fun w ↦ c w (Fin.castAdd 1 ⟨δ, hδm⟩)) = 0 := by
              refine eq_zero_of_isMDS_col (hmds_col ⟨δ, hδm⟩) (hfin_col ⟨δ, hδm⟩)
                ((mem_generalGsrcArrayCode_iff.mp hc).1 ⟨δ, hδm⟩) hE_rem_card fun w hw ↦ ?_
              by_cases hw_jStar : w = jStar
              · subst hw_jStar; exact hjStar_δ
              · have hw_not_rng : w ∉ Set.range f := by
                  rintro ⟨u, rfl⟩
                  apply hw
                  exact Finset.mem_erase.mpr
                    ⟨hw_jStar, Finset.mem_image_of_mem f (Finset.mem_univ u)⟩
                exact congrFun (hc0 w hw_not_rng) (Fin.castAdd 1 ⟨δ, hδm⟩)
            exact congrFun hcol0 v
        have hall_data : ∀ (v : Fin n) (t : Fin m), c v (Fin.castAdd 1 t) = 0 := by
          intro v t
          have ht_eq : (⟨m - 1 - (m - 1 - (t : ℕ)), by omega⟩ : Fin m) = t := by ext; simp; omega
          have h0 := hstep_data (m - 1 - (t : ℕ)) (by omega) v
          rwa [ht_eq] at h0
        exact eq_zero_of_data_eq_zero hmds_diag hfin_diag hc hall_data
      refine hcorr_f.mono ?_
      rw [hrange_f]
      intro x hx
      exact Finset.mem_coe.mpr (hsub_S (Set.mem_toFinset.mpr hx))
    · let a := N + 1
      have ha2 : 2 ≤ a := by omega
      let s := (n - k) + a
      have hs : 1 ≤ s := by omega
      have hE_fin : E.toFinset.card ≤ s := by rwa [← Set.ncard_eq_toFinset_card']
      have hsn : s ≤ n := by
        have h1 : ((n - k) + (N + 1)) * 1 ≤ ((n - k) + (N + 1)) * max m (N + 1 - 1) :=
          Nat.mul_le_mul_left _ (le_trans hm1 (le_max_left _ _))
        dsimp [s, a]; omega
      obtain ⟨S, hsub_S, hcard_S⟩ := Finset.exists_superset_card_eq hE_fin
        (by rw [Fintype.card_fin]; exact hsn)
      let f : Fin s ↪o Fin n := S.orderEmbOfFin hcard_S
      have hrange_f : Set.range f = (S : Set (Fin n)) := S.range_orderEmbOfFin hcard_S
      have hcorr_f :
          IsCorrectableNodeErasure (generalGsrcArrayCode C_col C_diag) (Set.range f) := by
        rw [isCorrectableNodeErasure_iff]
        intro c hc hc0
        obtain ⟨u₀, hu₀⟩ := exist_large_interval_node (by omega) hkn (max m (a - 1)) hcond f
        let jStar := f u₀
        have hjStar_data : ∀ δ : Fin m, c jStar (Fin.castAdd a δ) = 0 := by
          by_cases hma : m ≤ a
          · exact recover_anchor_data_of_m_le_a hma hs hmds_diag hfin_diag hc f hc0 u₀ hu₀
          · exact recover_anchor_data_of_a_lt_m ha2 (by omega) hkn hmds_col hfin_col
              hmds_diag hfin_diag hc f hc0 u₀ hu₀
        let c' : Fin n → Fin (m + N) → F := fun v idx ↦
          Fin.addCases
            (fun t : Fin m ↦ c v (Fin.castAdd (N + 1) t))
            (fun i : Fin N ↦
              if v = jStar then
                c (gsrcShiftFwd jStar (N - (i : ℕ))) (Fin.natAdd m (Fin.last N))
              else
                c v (Fin.natAdd m i.castSucc)) idx
        have hc'_jStar : c' jStar = 0 := by
          ext idx
          rw [Pi.zero_apply]
          refine Fin.addCases (fun t : Fin m ↦ ?_) (fun i : Fin N ↦ ?_) idx
          · simp only [c', Fin.addCases_left]
            exact hjStar_data t
          · simp only [c', Fin.addCases_right, ↓reduceIte]
            have hnot : gsrcShiftFwd jStar (N - (i : ℕ)) ∉ Set.range f :=
              gsrcShiftFwd_notMem_range_of_le_intervalValue hs f u₀ (by omega)
                (le_trans (by dsimp [a]; omega) hu₀)
            exact congrFun (hc0 _ hnot) (Fin.natAdd m (Fin.last N))
        let has_hit (j : Fin n) : Prop := ∃ i : Fin N, gsrcShiftFwd j (i : ℕ) = jStar
        let C_diag' : Fin n → LinearCode F (Fin (m + N)) := fun j ↦
          if h : has_hit j then
            reindex (punctureAt (C_diag j) (Fin.natAdd m h.choose.castSucc))
              (punctureSkipEquiv m h.choose)
          else
            reindex (punctureAt (C_diag j) (Fin.natAdd m (Fin.last N)))
              (punctureLastEquiv m N)
        have hpunc_j : ∀ j : Fin n, IsMDS (C_diag' j) ∧ Module.finrank F (C_diag' j) = m := by
          intro j
          by_cases h : has_hit j
          · have hC : C_diag' j =
                reindex (punctureAt (C_diag j) (Fin.natAdd m h.choose.castSucc))
                  (punctureSkipEquiv m h.choose) := by simp only [C_diag', h, ↓reduceDIte]
            rw [hC, isMDS_reindex_iff, finrank_reindex]
            exact isMDS_punctureAt_of_le hm1 (Nat.le_add_right m N) (hmds_diag j) (hfin_diag j) _
          · have hC : C_diag' j =
                reindex (punctureAt (C_diag j) (Fin.natAdd m (Fin.last N)))
                  (punctureLastEquiv m N) := by simp only [C_diag', h, ↓reduceDIte]
            rw [hC, isMDS_reindex_iff, finrank_reindex]
            exact isMDS_punctureAt_of_le hm1 (Nat.le_add_right m N) (hmds_diag j) (hfin_diag j) _
        have hc'_mem : c' ∈ generalGsrcArrayCode C_col C_diag' := by
          rw [mem_generalGsrcArrayCode_iff]
          refine ⟨fun t ↦ ?_, fun j ↦ ?_⟩
          · have hcol_eq : (fun v ↦ c' v (Fin.castAdd N t)) =
                (fun v ↦ c v (Fin.castAdd (N + 1) t)) := by
              ext v; simp [c']
            rw [hcol_eq]
            exact (mem_generalGsrcArrayCode_iff.mp hc).1 t
          · have hw_old_mem : diagWord c j ∈ C_diag j := (mem_generalGsrcArrayCode_iff.mp hc).2 j
            have hpunc_mem :
                ∀ p : Fin (m + (N + 1)), (fun q : ({p}ᶜ : Set _) ↦ diagWord c j q.1) ∈
                  punctureAt (C_diag j) p :=
              fun p ↦ mem_punctureAt.mpr ⟨diagWord c j, hw_old_mem, fun _ ↦ rfl⟩
            by_cases h : has_hit j
            · simp only [C_diag', h, ↓reduceDIte, mem_reindex]
              refine ⟨_, hpunc_mem _, fun idx ↦ ?_⟩
              refine Fin.addCases (fun t : Fin m ↦ ?_) (fun i : Fin N ↦ ?_) idx
              · rw [punctureSkipEquiv_castAdd, diagWord_castAdd c j t]
                simp only [c', Fin.addCases_left]
              · rw [punctureSkipEquiv_natAdd, diagWord_natAdd c j (skipIdxMap h.choose i)]
                by_cases hi_eq : i = h.choose
                · simp only [c', Fin.addCases_right, skipIdxMap, hi_eq, ↓reduceIte]
                  have hlast_eq : (Fin.last N : ℕ) = (h.choose : ℕ) + (N - (h.choose : ℕ)) := by
                    simp
                  rw [hlast_eq, gsrcShiftFwd_add j (h.choose : ℕ) (N - (h.choose : ℕ)),
                    h.choose_spec]
                  simp only [↓reduceIte]
                · have hfwd_ne : gsrcShiftFwd j (i : ℕ) ≠ jStar := by
                    intro hfwd_eq
                    apply hi_eq
                    have h1 : gsrcShiftFwd j (i : ℕ) = gsrcShiftFwd j (h.choose : ℕ) :=
                      Eq.trans hfwd_eq h.choose_spec.symm
                    ext
                    exact (gsrcShiftFwd_eq_iff_of_lt j (by omega) (by omega)).mp h1
                  simp only [c', Fin.addCases_right, skipIdxMap, hi_eq, ↓reduceIte,
                    ite_eq_right_iff.mpr (fun heq ↦ absurd heq hfwd_ne), Fin.val_castSucc]
            · simp only [C_diag', h, ↓reduceDIte, mem_reindex]
              refine ⟨_, hpunc_mem _, fun idx ↦ ?_⟩
              refine Fin.addCases (fun t : Fin m ↦ ?_) (fun i : Fin N ↦ ?_) idx
              · rw [punctureLastEquiv_castAdd, diagWord_castAdd c j t]
                simp only [c', Fin.addCases_left]
              · rw [punctureLastEquiv_natAdd, diagWord_natAdd c j i.castSucc]
                simp only [c', Fin.addCases_right, Fin.val_castSucc]
                have hne_jStar : gsrcShiftFwd j (i : ℕ) ≠ jStar := fun heq ↦ h ⟨i, heq⟩
                rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq hne_jStar)]
        let E' : Set (Fin n) := Set.range f \ {jStar}
        have hE'_card : E'.ncard ≤ (n - k) + N := by
          have hjStar_in : jStar ∈ Set.range f := Set.mem_range_self u₀
          rw [Set.ncard_sdiff_singleton_of_mem hjStar_in, hrange_f, Set.ncard_coe_finset, hcard_S]
          dsimp [s, a]; omega
        have hcond' : ((n - k) + N) * max m (N - 1) < k + (n - k) := by
          have hle1 : (n - k) + N ≤ (n - k) + a := by dsimp [a]; omega
          have hle2 : max m (N - 1) ≤ max m (a - 1) := by
            have : N - 1 ≤ a - 1 := by dsimp [a]; omega
            exact max_le_max_left m this
          exact lt_of_le_of_lt (Nat.mul_le_mul hle1 hle2) hcond
        have hc'_zero : c' = 0 := by
          have hih := isCorrectableNodeErasure_iff.mp
            (ih hNpos (by omega) (fun j ↦ (hpunc_j j).1) (fun j ↦ (hpunc_j j).2) hcond' hE'_card)
          refine hih c' hc'_mem fun v hv ↦ ?_
          by_cases hv_jStar : v = jStar
          · subst hv_jStar; exact hc'_jStar
          · have hv_not_f : v ∉ Set.range f := fun hvf ↦ hv ⟨hvf, hv_jStar⟩
            ext idx
            rw [Pi.zero_apply]
            refine Fin.addCases (fun t : Fin m ↦ ?_) (fun i : Fin N ↦ ?_) idx
            · simp only [c', Fin.addCases_left]
              exact congrFun (hc0 v hv_not_f) (Fin.castAdd (N + 1) t)
            · simp only [c', Fin.addCases_right,
                ite_eq_right_iff.mpr (fun heq ↦ absurd heq hv_jStar)]
              exact congrFun (hc0 v hv_not_f) (Fin.natAdd m i.castSucc)
        have hall_data : ∀ (v : Fin n) (t : Fin m), c v (Fin.castAdd (N + 1) t) = 0 := by
          intro v t
          have h0 := congrFun (congrFun hc'_zero v) (Fin.castAdd N t)
          simpa [c'] using h0
        exact eq_zero_of_data_eq_zero hmds_diag hfin_diag hc hall_data
      refine hcorr_f.mono ?_
      rw [hrange_f]
      intro x hx
      exact Finset.mem_coe.mpr (hsub_S (Set.mem_toFinset.mpr hx))

end SufficientFaultTolerance

/-! ### Appendix 2 and Theorem 11: Exact fault tolerance `(n - k) + a` -/

section Theorem11Section

/-- **Appendix 2**: in `(n, k, m, a)`-GSRC (`1 ≤ m`, `1 ≤ a`, `a < k`, `k < n`,
`m + a ≤ n`), erasing the first `a + 1` nodes `{0, ..., a}` and the last `r = n - k` nodes
`{k, ..., n - 1}` (a total of `(n - k) + a + 1` nodes) is uncorrectable. -/
theorem first_add_last_erasure_not_correctable {F : Type*} [Field F] [DecidableEq F]
    {n k m a : ℕ} [NeZero n]
    (hm1 : 1 ≤ m) (ha1 : 1 ≤ a) (hak : a < k) (hkn : k < n) (hman : m + a ≤ n)
    {C_col : LinearCode F (Fin n)} (hmds : IsMDS C_col) (hfin : Module.finrank F C_col = k)
    (α : F) :
    let E_bad : Set (Fin n) := { j : Fin n | (j : ℕ) ≤ a ∨ k ≤ (j : ℕ) }
    E_bad.ncard = (n - k) + a + 1 ∧
      ¬ IsCorrectableNodeErasure (gsrcArrayCode (m := m) (a := a) C_col α) E_bad := by
  intro E_bad
  have hk1 : 1 ≤ k := by omega
  have hn1 : 1 ≤ n := by omega
  have hcard : E_bad.ncard = (n - k) + a + 1 := by
    let S_low : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < a + 1
    let S_high : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ k ≤ (j : ℕ)
    have hE_fin : E_bad = ((S_low ∪ S_high : Finset (Fin n)) : Set (Fin n)) := by
      ext j; simp only [E_bad, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_union,
        Finset.mem_filter, Finset.mem_univ, true_and, S_low, S_high]; omega
    have hdisj : Disjoint S_low S_high := Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
      have h1 := (Finset.mem_filter.mp hj1).2; have h2 := (Finset.mem_filter.mp hj2).2; omega
    rw [hE_fin, Set.ncard_coe_finset, Finset.card_union_of_disjoint hdisj,
      card_filter_lt_fin n (a + 1) (by omega), card_filter_ge_fin n k]
    omega
  refine ⟨hcard, ?_⟩
  rw [isCorrectableNodeErasure_iff]
  push Not
  let s : Set (Fin n) := { v : Fin n | (v : ℕ) < k }
  have hs_card : s.ncard = k := by
    have hs_eq : s = (Fin.castLE hkn.le '' Set.univ : Set (Fin n)) := by
      ext v
      simp only [s, Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ, true_and]
      constructor
      · intro hv; exact ⟨⟨v.1, hv⟩, rfl⟩
      · rintro ⟨u, rfl⟩; exact u.isLt
    rw [hs_eq, Set.ncard_image_of_injective _ (Fin.castLE_injective hkn.le),
      Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hinfo : IsInformationSet C_col s :=
    (isMDS_iff_forall_isInformationSet hmds.ne_bot).mp hmds s (by rw [hfin, hs_card])
  let y₀ : s → F := fun v ↦ if (v.1 : ℕ) = 0 then 1 else 0
  let col₀ : C_col := hinfo.equiv.symm y₀
  have hcol₀_sys : ∀ (j : Fin n) (hj : (j : ℕ) < k),
      (col₀ : Fin n → F) j = if (j : ℕ) = 0 then 1 else 0 := by
    intro j hj
    have h1 := hinfo.equiv_symm_apply y₀ ⟨j, hj⟩
    simpa [col₀, y₀] using h1
  let x_data : Fin n → Fin m → F := fun r t ↦
    if t = ⟨0, hm1⟩ then (col₀ : Fin n → F) r else 0
  let c : Fin n → Fin (m + a) → F := fun j col ↦
    Fin.addCases (fun t : Fin m ↦ x_data j t)
      (fun i : Fin a ↦ gsrcParitySymbol α x_data j i) col
  have hc_mem : c ∈ gsrcArrayCode (m := m) (a := a) C_col α := by
    rw [mem_gsrcArrayCode_iff]
    refine ⟨fun t ↦ ?_, fun j i ↦ ?_⟩
    · simp only [c, Fin.addCases_left, x_data]
      split_ifs with ht
      · exact col₀.2
      · exact C_col.zero_mem
    · simp only [c, Fin.addCases_right, Fin.addCases_left, gsrcParitySymbol_def]
  have hc_ne : c ≠ 0 := by
    intro h0
    have hv := congrFun (congrFun h0 ⟨0, hn1⟩) (Fin.castAdd a ⟨0, hm1⟩)
    simp only [c, Fin.addCases_left, x_data, ↓reduceIte, Pi.zero_apply] at hv
    rw [hcol₀_sys ⟨0, hn1⟩ hk1] at hv
    simp at hv
  refine ⟨c, hc_mem, ?_, hc_ne⟩
  intro j hj
  simp only [E_bad, Set.mem_ofPred_eq, not_or, not_le] at hj
  obtain ⟨hj_low, hj_high⟩ := hj
  ext col
  rw [Pi.zero_apply]
  refine Fin.addCases (fun t : Fin m ↦ ?_) (fun i : Fin a ↦ ?_) col
  · simp only [c, Fin.addCases_left, x_data]
    split_ifs with ht
    · rw [hcol₀_sys j hj_high, ite_eq_right_iff.mpr (fun h ↦ by omega)]
    · rfl
  · simp only [c, Fin.addCases_right]
    rw [gsrcParitySymbol_def]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    dsimp [x_data]
    split_ifs with ht0
    · let v := gsrcShiftBack j ((t : ℕ) + 1 + (i : ℕ))
      have hv_val : (v : ℕ) = (j : ℕ) - (1 + (i : ℕ)) := by
        have ht_val : (t : ℕ) = 0 := congrArg Fin.val ht0
        have h01 : (t : ℕ) + 1 + (i : ℕ) = 1 + (i : ℕ) := by omega
        have hadd : ((j : ℕ) - (1 + (i : ℕ))) + (1 + (i : ℕ)) = (j : ℕ) := by omega
        have hc_cast := congrArg (Nat.cast (R := ZMod n)) hadd
        push_cast at hc_cast
        have hsub_cast :
            (((j : ℕ) : ZMod n) - (((t : ℕ) + 1 + (i : ℕ) : ℕ) : ZMod n)) =
              (((j : ℕ) - (1 + (i : ℕ)) : ℕ) : ZMod n) := by
          rw [h01, ← hc_cast, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
        simp only [v, gsrcShiftBack_def, hsub_cast, ZMod.val_natCast]
        exact Nat.mod_eq_of_lt (by omega)
      have hv_lt_k : (v : ℕ) < k := by omega
      rw [hcol₀_sys v hv_lt_k, ite_eq_right_iff.mpr (fun h ↦ by omega), mul_zero]
    · rw [mul_zero]

/-- **Theorem 11**: when `k + r > (r + a) * max m (a - 1)` (`r = n - k`) and
`eq2Code α m a` is MDS (cf. Eq. (2)), the node fault tolerance of
`(n, k, m, a)`-GSRC is `(n - k) + a`. -/
theorem theorem11 {F : Type*} [Field F] [DecidableEq F] {n k m a : ℕ} [NeZero n]
    (hm1 : 1 ≤ m) (ha1 : 1 ≤ a) (hk1 : 1 ≤ k) (hkn : k < n) (hman : m + a ≤ n)
    {C_col : LinearCode F (Fin n)} (hmds : IsMDS C_col) (hfin : Module.finrank F C_col = k)
    {α : F} (hmds_eq2 : IsMDS (eq2Code α m a))
    (hcond : ((n - k) + a) * max m (a - 1) < k + (n - k)) :
    HasNodeFaultTolerance (gsrcArrayCode (m := m) (a := a) C_col α) ((n - k) + a) := by
  rw [hasNodeFaultTolerance_def]
  refine ⟨fun E hE ↦ ?_, ?_⟩
  · rw [gsrcArrayCode_eq_generalGsrcArrayCode C_col α]
    exact generalGsrcArrayCode_correctable_of_high_rate hm1 ha1 hk1 hkn hman
      (fun _ ↦ hmds) (fun _ ↦ hfin) (fun _ ↦ hmds_eq2) (fun _ ↦ finrank_eq2Code α m a)
      hcond hE
  · have hak : a < k := by
      have h1 : ((n - k) + a) * 1 ≤ ((n - k) + a) * max m (a - 1) :=
        Nat.mul_le_mul_left _ (le_trans hm1 (le_max_left m (a - 1)))
      omega
    exact ⟨_, first_add_last_erasure_not_correctable hm1 ha1 hak hkn hman hmds hfin α⟩

end Theorem11Section

/-! ### Section 1.1 concrete non-vacuity examples -/

section Section11Examples

local instance instFactPrime23 : Fact (Nat.Prime 23) := ⟨by decide⟩

/-- In Section 1.1 (`(n, k, m, a) = (18, 16, 4, 2)`), `eq2Code (5 : ZMod 23) 4 2` is a `(6, 4)`
MDS code over `𝔽_{23}`. -/
theorem isMDS_eq2Code_zmod23_four_two : IsMDS (eq2Code (5 : ZMod 23) 4 2) := by
  refine isMDS_eq2Code_two (by decide) (by decide) ?_
  decide

/-- Section 1.1 concrete example (`(n, k, m, a) = (18, 16, 4, 2)` over `𝔽_{23}` with primitive
element `α = 5` and Vandermonde `(18, 16)` column code): exact node fault tolerance is `4`. -/
theorem sec11_gsrc_18_16_4_2_fault_tolerance :
    HasNodeFaultTolerance
      (gsrcArrayCode (m := 4) (a := 2) (vandermondeColCode (5 : ZMod 23) 2 18) (5 : ZMod 23))
      4 := by
  have hinj : Function.Injective (fun j : Fin 18 ↦ (5 : ZMod 23) ^ (j : ℕ)) := by decide
  have hmds_col : IsMDS (vandermondeColCode (5 : ZMod 23) 2 18) :=
    isMDS_vandermondeColCode hinj (by decide) (by decide)
  have hfin_col : Module.finrank (ZMod 23) (vandermondeColCode (5 : ZMod 23) 2 18) = 16 := by
    rw [finrank_vandermondeColCode hinj (by decide)]
  exact theorem11 (m := 4) (a := 2) (by decide) (by decide) (by decide) (by decide) (by decide)
    hmds_col hfin_col isMDS_eq2Code_zmod23_four_two (by decide)

/-- Section 1.1 & Section 2.4 (`L471`) concrete example (`(n, k, m, a) = (18, 16, 2, 1)` over
`𝔽_{23}`): exact node fault tolerance is `3`, and erasing `{0, 1, 16, 17}` (the first two and
last two nodes) is uncorrectable. -/
theorem sec11_src_18_16_2_fault_tolerance :
    HasNodeFaultTolerance
      (gsrcArrayCode (m := 2) (a := 1) (vandermondeColCode (5 : ZMod 23) 2 18) (5 : ZMod 23))
      3 ∧
    ¬ IsCorrectableNodeErasure
      (gsrcArrayCode (m := 2) (a := 1) (vandermondeColCode (5 : ZMod 23) 2 18) (5 : ZMod 23))
      ({0, 1, 16, 17} : Set (Fin 18)) := by
  have hinj : Function.Injective (fun j : Fin 18 ↦ (5 : ZMod 23) ^ (j : ℕ)) := by decide
  have hmds_col : IsMDS (vandermondeColCode (5 : ZMod 23) 2 18) :=
    isMDS_vandermondeColCode hinj (by decide) (by decide)
  have hfin_col : Module.finrank (ZMod 23) (vandermondeColCode (5 : ZMod 23) 2 18) = 16 := by
    rw [finrank_vandermondeColCode hinj (by decide)]
  refine ⟨theorem11 (m := 2) (a := 1) (by decide) (by decide) (by decide) (by decide) (by decide)
    hmds_col hfin_col (isMDS_eq2Code_one (5 : ZMod 23) (by decide)) (by decide), ?_⟩
  have h4 := (first_add_last_erasure_not_correctable (n := 18) (k := 16) (m := 2) (a := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    hmds_col hfin_col (5 : ZMod 23)).2
  have hset : ({ j : Fin 18 | (j : ℕ) ≤ 1 ∨ 16 ≤ (j : ℕ) } : Set (Fin 18)) =
      ({0, 1, 16, 17} : Set (Fin 18)) := by
    ext j
    fin_cases j <;> simp
  rwa [hset] at h4

end Section11Examples

/-! ### Constructive counterexamples for `README.md#formalization-notes` -/

section ErrataCounterexamples

local instance instFactPrime11 : Fact (Nat.Prime 11) := ⟨by decide⟩
local instance instFactPrime29 : Fact (Nat.Prime 29) := ⟨by decide⟩

/-- **Erratum 1 counterexample (small field `𝔽_{11}`)**: `α = 2` is a primitive element of `𝔽_{11}`
(`11 > 10 = 6 + 4`), yet `eq2Code (2 : ZMod 11) 6 4` is not MDS because `![1, 0, 0, 0, 0, 1, 2, 0,
2, 0]` is a nonzero codeword of Hamming weight `4 < 5`. -/
theorem erratum_eq2_not_mds_zmod11 :
    IsPrimitiveRoot (2 : ZMod 11) 10 ∧ ¬ IsMDS (eq2Code (2 : ZMod 11) 6 4) := by
  refine ⟨?_, ?_⟩
  · rw [IsPrimitiveRoot.iff_def]
    have h10 : (2 : ZMod 11) ^ 10 = 1 := by decide
    refine ⟨h10, fun l hl ↦ ?_⟩
    have hlmod : (2 : ZMod 11) ^ (l % 10) = 1 := by
      rw [← Nat.mod_add_div l 10, pow_add, pow_mul, h10, one_pow, mul_one] at hl
      exact hl
    have hlt : l % 10 < 10 := Nat.mod_lt l (by decide)
    apply Nat.dvd_of_mod_eq_zero
    interval_cases h : l % 10 <;> revert hlmod <;> decide
  · intro hmds
    let w : Fin (6 + 4) → ZMod 11 := ![1, 0, 0, 0, 0, 1, 2, 0, 2, 0]
    have hw_mem : w ∈ eq2Code (2 : ZMod 11) 6 4 := by
      rw [mem_eq2Code_iff]
      intro i
      fin_cases i <;> decide
    have hw_ne : w ≠ 0 := by decide
    have hgt := (isMDS_iff_forall_ncard_support_gt hmds.ne_bot).mp hmds w hw_mem hw_ne
    rw [Fintype.card_fin, finrank_eq2Code] at hgt
    have hsub : Function.support w ⊆ ({0, 5, 6, 8} : Finset (Fin 10)) := by
      intro j hj
      rw [Function.mem_support] at hj
      fin_cases j <;> simp_all [w]
    have hle : (Function.support w).ncard ≤ ({0, 5, 6, 8} : Finset (Fin 10)).card := by
      rw [← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard hsub
    have hcard : ({0, 5, 6, 8} : Finset (Fin 10)).card ≤ 4 := by decide
    omega

/-- **Erratum 1 counterexample under Theorem 11's high-rate hypothesis (`𝔽_{29}`)**: `α = 19` is a
primitive element of `𝔽_{29}` (`29 > 21 ≥ 4 + 4`), and `(n, k, m, a) = (21, 20, 4, 4)` satisfies
`20 + 1 > (1 + 4) * max 4 (4 - 1)`, yet `eq2Code (19 : ZMod 29) 4 4` is not MDS because `![3, 22, 0,
4, 0, 17, 0, 0]` is a nonzero codeword of Hamming weight `4 < 5`. -/
theorem erratum_eq2_not_mds_zmod29 :
    IsPrimitiveRoot (19 : ZMod 29) 28 ∧ ¬ IsMDS (eq2Code (19 : ZMod 29) 4 4) := by
  refine ⟨?_, ?_⟩
  · rw [IsPrimitiveRoot.iff_def]
    have h28 : (19 : ZMod 29) ^ 28 = 1 := by decide
    refine ⟨h28, fun l hl ↦ ?_⟩
    have hlmod : (19 : ZMod 29) ^ (l % 28) = 1 := by
      rw [← Nat.mod_add_div l 28, pow_add, pow_mul, h28, one_pow, mul_one] at hl
      exact hl
    have hlt : l % 28 < 28 := Nat.mod_lt l (by decide)
    apply Nat.dvd_of_mod_eq_zero
    interval_cases h : l % 28 <;> revert hlmod <;> decide
  · intro hmds
    let w : Fin (4 + 4) → ZMod 29 := ![3, 22, 0, 4, 0, 17, 0, 0]
    have hw_mem : w ∈ eq2Code (19 : ZMod 29) 4 4 := by
      rw [mem_eq2Code_iff]
      intro i
      fin_cases i <;> decide
    have hw_ne : w ≠ 0 := by decide
    have hgt := (isMDS_iff_forall_ncard_support_gt hmds.ne_bot).mp hmds w hw_mem hw_ne
    rw [Fintype.card_fin, finrank_eq2Code] at hgt
    have hsub : Function.support w ⊆ ({0, 1, 3, 5} : Finset (Fin 8)) := by
      intro j hj
      rw [Function.mem_support] at hj
      fin_cases j <;> simp_all [w]
    have hle : (Function.support w).ncard ≤ ({0, 1, 3, 5} : Finset (Fin 8)).card := by
      rw [← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard hsub
    have hcard : ({0, 1, 3, 5} : Finset (Fin 8)).card ≤ 4 := by decide
    omega

/-- **Erratum 2 counterexample (`\label{app.2}`, L831)**: for `m = 1` and `a = 4`, the number of
surviving coded symbols involving the remaining erased data symbols is `∑_{i=a+1}^{2a-1} (2a - i)
= 6 > 4 = (a + 1) * m - m * (m + 1) / 2`. -/
theorem erratum_app2_converse_count_lt_false :
    let m := 1
    let a := 4
    (Finset.Icc (a + 1) (2 * a - 1)).sum (fun i ↦ 2 * a - i) = 6 ∧
      (a + 1) * m - m * (m + 1) / 2 < (Finset.Icc (a + 1) (2 * a - 1)).sum (fun i ↦ 2 * a - i) := by
  decide

end ErrataCounterexamples

end Papers.arxiv_2309_01963
