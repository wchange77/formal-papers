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

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Cast.Defs
public import Papers.arxiv_2309_01963.Construction

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.Rat.Cast.Order
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generalized Simple Regenerating Codes: Multi-Node Repair for `a = 1`

This module formalizes Section 2.4 of Jiang, Shi, Huang, Bai, Zhang, and Hou
(`arXiv:2309.01963v1`) for `(n, k, m, a = 1)` Generalized Simple Regenerating Codes:

* Circular interval values `{I_2, ..., I_{r+a'+1}}` of `r + a'` sorted erased nodes and the
  sum identity Eq. (5) (`gsrcIntervalValues`, `sum_gsrcIntervalValues`).
* Sufficient condition for repairing `r + a'` erased nodes when at least `a'` interval values are
  at least `m` (`theorem4`, Theorem 4).
* Universal repairability of any `r + 1` erased nodes under `k + r > (r + 1) * m` (`corollary5`,
  Corollary 5).
* Exact node fault tolerance `r + 1` under `k + r > (r + 1) * m` via an explicit unrecoverable
  pattern of `r + 2` erased nodes (`theorem6`, Theorem 6).
* Counting and probability lower bounds for recovering `r + 2` erased nodes (`corollary7`,
  `corollary7_real`, Corollary 7).

## Source correspondence

* `GSRC.tex` (`arXiv:2309.01963v1`), Section 2.4:
  Eq. (5), Theorem 4, Corollary 5, Theorem 6, Eq. (6), and Corollary 7.
-/

public section

open TauCeti

namespace Papers.arxiv_2309_01963

/-! ### Interval values of erased nodes and Eq. (5) -/

section IntervalValues

/-- Circular interval values `(I_2, ..., I_{s+1})` of `s` strictly increasing erased nodes
`f : Fin s ↪o Fin n` (`1 ≤ s`), indexed by `u : Fin s`:
`I_{u+2} = f(u+1) - f(u) - 1` for `u + 1 < s`, and `I_{s+1} = n - 1 + f(0) - f(s-1)`. -/
def gsrcIntervalValues {n s : ℕ} (hs : 1 ≤ s) (f : Fin s ↪o Fin n) (u : Fin s) : ℕ :=
  if h : (u : ℕ) + 1 < s then
    (f ⟨(u : ℕ) + 1, h⟩ : ℕ) - (f u : ℕ) - 1
  else
    n - 1 + (f ⟨0, hs⟩ : ℕ) - (f u : ℕ)

/-- Defining formula for `gsrcIntervalValues`. -/
theorem gsrcIntervalValues_def {n s : ℕ} (hs : 1 ≤ s) (f : Fin s ↪o Fin n) (u : Fin s) :
    gsrcIntervalValues hs f u =
      if h : (u : ℕ) + 1 < s then
        (f ⟨(u : ℕ) + 1, h⟩ : ℕ) - (f u : ℕ) - 1
      else
        n - 1 + (f ⟨0, hs⟩ : ℕ) - (f u : ℕ) := by
  rfl

/-- Evaluation of `gsrcIntervalValues` at non-final index `(u : ℕ) + 1 < s`. -/
@[simp]
theorem gsrcIntervalValues_of_lt {n s : ℕ} (hs : 1 ≤ s) (f : Fin s ↪o Fin n)
    {u : Fin s} (hu : (u : ℕ) + 1 < s) :
    gsrcIntervalValues hs f u = (f ⟨(u : ℕ) + 1, hu⟩ : ℕ) - (f u : ℕ) - 1 := by
  rw [gsrcIntervalValues_def]
  split_ifs
  rfl

/-- Evaluation of `gsrcIntervalValues` at the final index `⟨s - 1, _⟩`. -/
@[simp]
theorem gsrcIntervalValues_last {n s : ℕ} (hs : 1 ≤ s) (f : Fin s ↪o Fin n) :
    gsrcIntervalValues hs f ⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩ =
      n - 1 + (f ⟨0, hs⟩ : ℕ) - (f ⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩ : ℕ) := by
  rw [gsrcIntervalValues_def]
  split_ifs with h
  · dsimp at h; omega
  · rfl

private lemma card_le_of_orderEmb {s n : ℕ} (f : Fin s ↪o Fin n) : s ≤ n := by
  simpa using Fintype.card_le_of_embedding f.toEmbedding

private lemma fin_val_strictMono {s n : ℕ} (f : Fin s ↪o Fin n) :
    StrictMono (fun u : Fin s ↦ (f u : ℕ)) :=
  fun _ _ huv ↦ f.strictMono huv

private lemma sum_sub_succ_int (g : ℕ → ℤ) (m' : ℕ) :
    ∑ i : Fin m', g ((i : ℕ) + 1) - ∑ i : Fin m', g (i : ℕ) = g m' - g 0 := by
  induction m' with
  | zero => simp
  | succ d ih =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    linarith

private lemma val_gsrcShiftFwd_of_lt {n : ℕ} [NeZero n] (j : Fin n) (d : ℕ)
    (h : (j : ℕ) + d < n) :
    (gsrcShiftFwd j d : ℕ) = (j : ℕ) + d := by
  have hcast : (((j : ℕ) : ZMod n) + (d : ZMod n)) = (((j : ℕ) + d : ℕ) : ZMod n) := by
    push_cast; rfl
  have hval : ((((j : ℕ) : ZMod n) + (d : ZMod n)).val) = (j : ℕ) + d := by
    rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt h]
  exact (congrArg Fin.val (gsrcShiftFwd_def j d)).trans hval

private lemma val_gsrcShiftFwd_of_ge {n : ℕ} [NeZero n] (j : Fin n) (d : ℕ)
    (hge : n ≤ (j : ℕ) + d) (hlt : (j : ℕ) + d - n < n) :
    (gsrcShiftFwd j d : ℕ) = (j : ℕ) + d - n := by
  have hcast : (((j : ℕ) : ZMod n) + (d : ZMod n)) = (((j : ℕ) + d - n : ℕ) : ZMod n) := by
    have hadd : ((j : ℕ) + d - n) + n = (j : ℕ) + d := Nat.sub_add_cancel hge
    have hc := congrArg (Nat.cast (R := ZMod n)) hadd
    simpa [Nat.cast_add, ZMod.natCast_self] using hc.symm
  have hval : ((((j : ℕ) : ZMod n) + (d : ZMod n)).val) = (j : ℕ) + d - n := by
    rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  exact (congrArg Fin.val (gsrcShiftFwd_def j d)).trans hval

private lemma val_gsrcShiftBack_of_le {n : ℕ} [NeZero n] (j : Fin n) (d : ℕ) (hd : d ≤ (j : ℕ)) :
    (gsrcShiftBack j d : ℕ) = (j : ℕ) - d := by
  have hlt : (j : ℕ) - d < n := lt_of_le_of_lt (Nat.sub_le _ _) j.isLt
  have hcast : (((j : ℕ) : ZMod n) - (d : ZMod n)) = (((j : ℕ) - d : ℕ) : ZMod n) := by
    have hadd : ((j : ℕ) - d) + d = (j : ℕ) := Nat.sub_add_cancel hd
    have hc := congrArg (Nat.cast (R := ZMod n)) hadd
    push_cast at hc
    calc
      (((j : ℕ) : ZMod n) - (d : ZMod n)) =
          ((((j : ℕ) - d : ℕ) : ZMod n) + (d : ZMod n)) - (d : ZMod n) := by rw [hc]
      _ = (((j : ℕ) - d : ℕ) : ZMod n) := add_sub_cancel_right _ _
  have hval : ((((j : ℕ) : ZMod n) - (d : ZMod n)).val) = (j : ℕ) - d := by
    rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  exact (congrArg Fin.val (gsrcShiftBack_def j d)).trans hval

/-- Eq. (5): the `s` circular interval values of `s` erased nodes sum to
`n - s`. -/
theorem sum_gsrcIntervalValues {n s : ℕ} (hs : 1 ≤ s) (f : Fin s ↪o Fin n) :
    ∑ u : Fin s, gsrcIntervalValues hs f u = n - s := by
  have hsn : s ≤ n := card_le_of_orderEmb f
  rcases s with _ | m'
  · omega
  rw [Fin.sum_univ_castSucc]
  have hlast_eq : (Fin.last m' : Fin (m' + 1)) = ⟨m' + 1 - 1, by omega⟩ := by
    ext; simp
  rw [hlast_eq, gsrcIntervalValues_last]
  have hcast : ∀ i : Fin m',
      gsrcIntervalValues hs f i.castSucc = (f i.succ : ℕ) - (f i.castSucc : ℕ) - 1 := by
    intro i
    have hi : ((i.castSucc : Fin (m' + 1)) : ℕ) + 1 < m' + 1 := by simp
    rw [gsrcIntervalValues_of_lt hs f hi]
    rfl
  simp_rw [hcast]
  have hmono : ∀ i : Fin m', (f i.castSucc : ℕ) + 1 ≤ (f i.succ : ℕ) := fun _ ↦
    fin_val_strictMono f Fin.castSucc_lt_succ
  have hfirst_le_last : (f ⟨0, hs⟩ : ℕ) ≤ (f ⟨m' + 1 - 1, by omega⟩ : ℕ) := by
    refine (fin_val_strictMono f).monotone ?_
    change 0 ≤ m' + 1 - 1
    omega
  have hn1 : 1 ≤ n := by omega
  have hlast_le_n1 : (f ⟨m' + 1 - 1, by omega⟩ : ℕ) ≤ n - 1 := by
    have := (f ⟨m' + 1 - 1, by omega⟩).isLt
    omega
  zify [hsn, hfirst_le_last, hn1, hlast_le_n1]
  have hcast_z : ∀ i : Fin m',
      (((f i.succ : ℕ) - (f i.castSucc : ℕ) - 1 : ℕ) : ℤ) =
        ((f i.succ : ℕ) : ℤ) - ((f i.castSucc : ℕ) : ℤ) - 1 := by
    intro i
    have hi := hmono i
    omega
  simp_rw [hcast_z]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul, mul_one]
  let g : ℕ → ℤ := fun idx ↦ if h : idx < m' + 1 then ((f ⟨idx, h⟩ : ℕ) : ℤ) else 0
  have htel := sum_sub_succ_int g m'
  have hg_succ : ∀ i : Fin m', g ((i : ℕ) + 1) = ((f i.succ : ℕ) : ℤ) := by
    intro i
    dsimp [g]
    split_ifs with h
    · rfl
    · exact absurd (Nat.succ_lt_succ i.isLt) h
  have hg_cast : ∀ i : Fin m', g (i : ℕ) = ((f i.castSucc : ℕ) : ℤ) := by
    intro i
    dsimp [g]
    split_ifs with h
    · rfl
    · exact absurd (Nat.lt_succ_of_lt i.isLt) h
  have hg_m : g m' = ((f ⟨m' + 1 - 1, by omega⟩ : ℕ) : ℤ) := by
    dsimp [g]
    split_ifs with h
    · have hfin : (⟨m', h⟩ : Fin (m' + 1)) = ⟨m' + 1 - 1, by omega⟩ := by ext; simp
      rw [hfin]
    · exact absurd (Nat.lt_succ_self m') h
  have hg_0 : g 0 = ((f ⟨0, hs⟩ : ℕ) : ℤ) := rfl
  simp_rw [hg_succ, hg_cast] at htel
  rw [hg_m, hg_0] at htel
  have hwrap_z : ((n - 1 + (f ⟨0, hs⟩ : ℕ) - (f ⟨m' + 1 - 1, by omega⟩ : ℕ) : ℕ) : ℤ) =
      (n : ℤ) - 1 + ((f ⟨0, hs⟩ : ℕ) : ℤ) - ((f ⟨m' + 1 - 1, by omega⟩ : ℕ) : ℤ) := by
    omega
  rw [hwrap_z]
  linarith

/-- Specialization of Eq. (5) to `s = r + a'` with `r = n - k`: the interval values sum to
`k - a'`. -/
theorem sum_gsrcIntervalValues_eq_sub {k n a' : ℕ} (ha' : 1 ≤ a') (hkn : k ≤ n)
    (f : Fin (n - k + a') ↪o Fin n) :
    ∑ u : Fin (n - k + a'), gsrcIntervalValues (by omega) f u = k - a' := by
  rw [sum_gsrcIntervalValues]
  omega

private lemma intervalValue_lt_of_orderEmb {n s : ℕ} (hs : 1 ≤ s) (f : Fin s ↪o Fin n)
    (u : Fin s) : gsrcIntervalValues hs f u < n := by
  have hsn : s ≤ n := card_le_of_orderEmb f
  have hle : gsrcIntervalValues hs f u ≤ ∑ v : Fin s, gsrcIntervalValues hs f v :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u)
  rw [sum_gsrcIntervalValues] at hle
  omega

/-- Any node `⟨f(u) + d⟩` with `1 ≤ d ≤ I_{u+2}` avoids the erased node set `Set.range f`. -/
theorem gsrcShiftFwd_notMem_range_of_le_intervalValue {n s : ℕ} [NeZero n] (hs : 1 ≤ s)
    (f : Fin s ↪o Fin n) (u : Fin s) {d : ℕ} (hd1 : 1 ≤ d)
    (hdd : d ≤ gsrcIntervalValues hs f u) :
    gsrcShiftFwd (f u) d ∉ Set.range f := by
  rintro ⟨v, hv⟩
  have hdn : d < n := lt_of_le_of_lt hdd (intervalValue_lt_of_orderEmb hs f u)
  by_cases hu : (u : ℕ) + 1 < s
  · rw [gsrcIntervalValues_of_lt hs f hu] at hdd
    have hsum_lt : (f u : ℕ) + d < n := by
      have hfu1 : (f ⟨(u : ℕ) + 1, hu⟩ : ℕ) < n := (f _).isLt
      omega
    have hfv_eq : (f v : ℕ) = (f u : ℕ) + d :=
      (congrArg Fin.val hv).trans (val_gsrcShiftFwd_of_lt (f u) d hsum_lt)
    have huv_lt : (u : ℕ) < (v : ℕ) := by
      by_contra hle
      have hvu : v ≤ u := Fin.le_def.mpr (by omega)
      have hfv_le : (f v : ℕ) ≤ (f u : ℕ) := (fin_val_strictMono f).monotone hvu
      omega
    have hu1_le_v : (⟨(u : ℕ) + 1, hu⟩ : Fin s) ≤ v := Fin.le_def.mpr (by dsimp; omega)
    have hfu1_le : (f ⟨(u : ℕ) + 1, hu⟩ : ℕ) ≤ (f v : ℕ) :=
      (fin_val_strictMono f).monotone hu1_le_v
    omega
  · have hu_eq : u = ⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩ := by
      ext; dsimp; omega
    subst hu_eq
    rw [gsrcIntervalValues_last] at hdd
    have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
    have hf0_lt : (f ⟨0, hs⟩ : ℕ) < n := (f ⟨0, hs⟩).isLt
    have hflast_lt : (f ⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩ : ℕ) < n := (f _).isLt
    by_cases hwrap : (f ⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩ : ℕ) + d < n
    · have hfv_eq : (f v : ℕ) = (f ⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩ : ℕ) + d :=
        (congrArg Fin.val hv).trans
          (val_gsrcShiftFwd_of_lt (f ⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩) d hwrap)
      have hv_le : v ≤ ⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩ :=
        Fin.le_def.mpr (by dsimp; omega)
      have hfv_le : (f v : ℕ) ≤ (f ⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩ : ℕ) :=
        (fin_val_strictMono f).monotone hv_le
      omega
    · have hge : n ≤ (f ⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩ : ℕ) + d := by omega
      have hsub_lt : (f ⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩ : ℕ) + d - n <
          (f ⟨0, hs⟩ : ℕ) := by omega
      have hsub_lt_n : (f ⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩ : ℕ) + d - n < n :=
        lt_trans hsub_lt hf0_lt
      have hfv_eq : (f v : ℕ) = (f ⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩ : ℕ) + d - n :=
        (congrArg Fin.val hv).trans
          (val_gsrcShiftFwd_of_ge (f ⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩) d hge hsub_lt_n)
      have h0_le : (⟨0, hs⟩ : Fin s) ≤ v := Fin.le_def.mpr (Nat.zero_le _)
      have hf0_le : (f ⟨0, hs⟩ : ℕ) ≤ (f v : ℕ) := (fin_val_strictMono f).monotone h0_le
      omega

end IntervalValues

/-! ### Theorem 4 and Corollary 5: Multi-node erasure repair for `a = 1` -/

section RepairForAOne

private lemma eq_zero_of_isMDS_of_ncard_compl_le {F : Type*} [Field F] [DecidableEq F] {n k : ℕ}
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

/-- **Theorem 4**: in `(n, k, m, a = 1)`-GSRC, if `r + a'` (`r = n - k`, `1 ≤ a'`)
erased nodes have at least `a'` circular interval values at least `m`, then all `r + a'` erased
nodes are recoverable. -/
theorem theorem4 {F : Type*} [Field F] [DecidableEq F] {n k m a' : ℕ} [NeZero n]
    (hm1 : 1 ≤ m) (ha' : 1 ≤ a')
    {C_col : LinearCode F (Fin n)} (hmds : IsMDS C_col) (hfin : Module.finrank F C_col = k)
    (α : F) (f : Fin (n - k + a') ↪o Fin n)
    (hint : a' ≤ (Finset.univ.filter fun u : Fin (n - k + a') ↦
      m ≤ gsrcIntervalValues (by omega) f u).card) :
    IsCorrectableNodeErasure (gsrcArrayCode (m := m) (a := 1) C_col α) (Set.range f) := by
  rw [isCorrectableNodeErasure_iff]
  intro c hc hc0
  let r := n - k
  have hs : 1 ≤ n - k + a' := by omega
  let good : Finset (Fin (n - k + a')) :=
    Finset.univ.filter fun u ↦ m ≤ gsrcIntervalValues hs f u
  have hgood_card : a' ≤ good.card := hint
  have hdata : ∀ d : ℕ, d < m → ∀ j : Fin n, c j (Fin.castAdd 1 ⟨m - 1 - d, by omega⟩) = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro hdm j
      let t₀ : Fin m := ⟨m - 1 - d, by omega⟩
      have hgood_col : ∀ u ∈ good, c (f u) (Fin.castAdd 1 t₀) = 0 := by
        intro u hu
        have hu_ge : m ≤ gsrcIntervalValues hs f u := (Finset.mem_filter.mp hu).2
        have hstep1 : 1 ≤ (t₀ : ℕ) + 1 := Nat.succ_pos _
        have hstepm : (t₀ : ℕ) + 1 ≤ gsrcIntervalValues hs f u := by
          dsimp [t₀]; omega
        let ju : Fin n := gsrcShiftFwd (f u) ((t₀ : ℕ) + 1)
        have hju_not : ju ∉ Set.range f :=
          gsrcShiftFwd_notMem_range_of_le_intervalValue hs f u hstep1 hstepm
        have hpar_ju : c ju (Fin.natAdd m 0) = 0 := congrFun (hc0 ju hju_not) (Fin.natAdd m 0)
        have hpar_eq := mem_gsrcArrayCode_parity hc ju 0
        rw [hpar_ju] at hpar_eq
        simp only [Fin.val_zero, zero_mul, pow_zero, one_mul, add_zero] at hpar_eq
        have hsum_single :
            ∑ t : Fin m, c (gsrcShiftBack ju ((t : ℕ) + 1)) (Fin.castAdd 1 t) =
              c (gsrcShiftBack ju ((t₀ : ℕ) + 1)) (Fin.castAdd 1 t₀) := by
          refine Finset.sum_eq_single t₀ ?_ (fun h ↦ absurd (Finset.mem_univ t₀) h)
          intro t _ hne
          have ht_ne : (t : ℕ) ≠ (t₀ : ℕ) := fun h ↦ hne (Fin.ext h)
          rcases Nat.lt_or_gt_of_ne ht_ne with hlt | hgt
          · have hdiff1 : 1 ≤ (t₀ : ℕ) - (t : ℕ) := by omega
            have hdiffm : (t₀ : ℕ) - (t : ℕ) ≤ gsrcIntervalValues hs f u := by
              dsimp [t₀] at hlt ⊢; omega
            have hshift_eq : gsrcShiftBack ju ((t : ℕ) + 1) =
                gsrcShiftFwd (f u) ((t₀ : ℕ) - (t : ℕ)) := by
              have hadd_eq : ((t : ℕ) + 1) + ((t₀ : ℕ) - (t : ℕ)) = (t₀ : ℕ) + 1 := by omega
              dsimp [ju]
              rw [← hadd_eq, gsrcShiftFwd_add, gsrcShiftFwd_comm_back, gsrcShiftBack_gsrcShiftFwd]
            have hnot_erased : gsrcShiftBack ju ((t : ℕ) + 1) ∉ Set.range f := by
              rw [hshift_eq]
              exact gsrcShiftFwd_notMem_range_of_le_intervalValue hs f u hdiff1 hdiffm
            exact congrFun (hc0 _ hnot_erased) (Fin.castAdd 1 t)
          · set d' : ℕ := m - 1 - (t : ℕ)
            have hd'_lt : d' < d := by dsimp [d', t₀] at hgt ⊢; omega
            have hd'_m : d' < m := by dsimp [d']; omega
            have ht_eq : (⟨m - 1 - d', by omega⟩ : Fin m) = t := by
              ext; dsimp [d']; omega
            have hih := ih d' hd'_lt hd'_m (gsrcShiftBack ju ((t : ℕ) + 1))
            rwa [ht_eq] at hih
        rw [hsum_single] at hpar_eq
        have hback_ju : gsrcShiftBack ju ((t₀ : ℕ) + 1) = f u :=
          gsrcShiftBack_gsrcShiftFwd (f u) ((t₀ : ℕ) + 1)
        rw [hback_ju] at hpar_eq
        exact hpar_eq.symm
      let E_all : Finset (Fin n) := Finset.univ.image f
      let E_rep : Finset (Fin n) := good.image f
      let E_rem : Finset (Fin n) := E_all \ E_rep
      have hsub_rep : E_rep ⊆ E_all := Finset.image_subset_image (Finset.subset_univ good)
      have hcard_all : E_all.card = r + a' := by
        rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ, Fintype.card_fin]
      have hcard_rep : E_rep.card = good.card :=
        Finset.card_image_of_injective _ f.injective
      have hcard_rem : E_rem.card ≤ r := by
        rw [Finset.card_sdiff_of_subset hsub_rep, hcard_all, hcard_rep]
        omega
      have hcol_zero : (fun j ↦ c j (Fin.castAdd 1 t₀)) = 0 := by
        refine eq_zero_of_isMDS_of_ncard_compl_le hmds hfin
          (mem_gsrcArrayCode_col hc t₀) hcard_rem fun j hj ↦ ?_
        by_cases hj_all : j ∈ E_all
        · have hj_rep : j ∈ E_rep := by
            by_contra hj_not
            exact hj (Finset.mem_sdiff.mpr ⟨hj_all, hj_not⟩)
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hj_rep
          exact hgood_col u hu
        · have hj_not_range : j ∉ Set.range f := by
            rintro ⟨u, rfl⟩
            exact hj_all (Finset.mem_image_of_mem f (Finset.mem_univ u))
          exact congrFun (hc0 j hj_not_range) (Fin.castAdd 1 t₀)
      exact congrFun hcol_zero j
  ext j col_idx
  rw [Pi.zero_apply, Pi.zero_apply]
  refine Fin.addCases (fun t : Fin m ↦ ?_) (fun i : Fin 1 ↦ ?_) col_idx
  · have ht_eq : (⟨m - 1 - (m - 1 - (t : ℕ)), by omega⟩ : Fin m) = t := by ext; simp; omega
    have h0 := hdata (m - 1 - (t : ℕ)) (by omega) j
    rwa [ht_eq] at h0
  · obtain ⟨_ | _, hi⟩ := i
    · have hi0 : (⟨0, hi⟩ : Fin 1) = 0 := rfl
      rw [hi0, mem_gsrcArrayCode_parity hc j 0]
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      have ht_eq : (⟨m - 1 - (m - 1 - (t : ℕ)), by omega⟩ : Fin m) = t := by ext; simp; omega
      have h0 := hdata (m - 1 - (t : ℕ)) (by omega) (gsrcShiftBack j ((t : ℕ) + 1))
      rw [ht_eq] at h0
      simp only [Fin.val_zero, zero_mul, pow_zero, one_mul, add_zero, h0]
    · omega

/-- **Corollary 5**: if `k + r > (r + 1) * m` (`r = n - k`), then
`(n, k, m, a = 1)`-GSRC repairs every erasure pattern of at most `r + 1` nodes. -/
theorem corollary5 {F : Type*} [Field F] [DecidableEq F] {n k m : ℕ} [NeZero n]
    (hk1 : 1 ≤ k) (hkn : k < n) (hm1 : 1 ≤ m)
    (hcond : (n - k + 1) * m < k + (n - k))
    {C_col : LinearCode F (Fin n)} (hmds : IsMDS C_col) (hfin : Module.finrank F C_col = k)
    (α : F) {E : Set (Fin n)} (hE : E.ncard ≤ n - k + 1) :
    IsCorrectableNodeErasure (gsrcArrayCode (m := m) (a := 1) C_col α) E := by
  classical
  let r := n - k
  have hE_fin : E.toFinset.card ≤ r + 1 := by
    rwa [← Set.ncard_eq_toFinset_card']
  have hr1_le_n : r + 1 ≤ n := by omega
  obtain ⟨S, hsub_S, hcard_S⟩ := Finset.exists_superset_card_eq hE_fin
    (by rw [Fintype.card_fin]; exact hr1_le_n)
  let f : Fin (n - k + 1) ↪o Fin n := S.orderEmbOfFin hcard_S
  have hrange_f : Set.range f = (S : Set (Fin n)) := S.range_orderEmbOfFin hcard_S
  have hsum := sum_gsrcIntervalValues_eq_sub (k := k) (n := n) (a' := 1) le_rfl hkn.le f
  have hex : ∃ u : Fin (n - k + 1), m ≤ gsrcIntervalValues (by omega) f u := by
    by_contra hall
    push Not at hall
    have hsum_le :
        ∑ u : Fin (n - k + 1), gsrcIntervalValues (by omega) f u ≤ (r + 1) * (m - 1) := by
      calc
        ∑ u : Fin (n - k + 1), gsrcIntervalValues (by omega) f u ≤
            ∑ _u : Fin (n - k + 1), (m - 1) :=
          Finset.sum_le_sum fun u _ ↦ Nat.le_sub_one_of_lt (hall u)
        _ = (r + 1) * (m - 1) := by simp [r]
    rw [hsum] at hsum_le
    have hmul_sub : (r + 1) * (m - 1) + (r + 1) = (r + 1) * m := by
      calc
        (r + 1) * (m - 1) + (r + 1) = (r + 1) * ((m - 1) + 1) := by ring
        _ = (r + 1) * m := by rw [Nat.sub_add_cancel hm1]
    dsimp [r] at hsum_le hmul_sub
    omega
  obtain ⟨u₀, hu₀⟩ := hex
  have hint : 1 ≤ (Finset.univ.filter fun u : Fin (n - k + 1) ↦
      m ≤ gsrcIntervalValues (by omega) f u).card :=
    Finset.card_pos.mpr ⟨u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, hu₀⟩⟩
  have hcorr_f : IsCorrectableNodeErasure (gsrcArrayCode (m := m) (a := 1) C_col α) (Set.range f) :=
    theorem4 hm1 le_rfl hmds hfin α f hint
  refine hcorr_f.mono ?_
  rw [hrange_f]
  intro x hx
  exact Finset.mem_coe.mpr (hsub_S (Set.mem_toFinset.mpr hx))

end RepairForAOne

/-! ### Theorem 6: Exact node fault tolerance `r + 1` for `a = 1` -/

section FaultToleranceForAOne

/-- **Theorem 6**: when `k + r > (r + 1) * m` (`r = n - k`), the node fault
tolerance of `(n, k, m, a = 1)`-GSRC is `r + 1`. -/
theorem theorem6 {F : Type*} [Field F] [DecidableEq F] {n k m : ℕ} [NeZero n]
    (hk1 : 1 ≤ k) (hkn : k < n) (hm1 : 1 ≤ m)
    (hcond : (n - k + 1) * m < k + (n - k))
    {C_col : LinearCode F (Fin n)} (hmds : IsMDS C_col) (hfin : Module.finrank F C_col = k)
    (α : F) :
    HasNodeFaultTolerance (gsrcArrayCode (m := m) (a := 1) C_col α) (n - k + 1) := by
  let r := n - k
  have hk2 : 2 ≤ k := by
    have hmul : (n - k + 1) * 1 ≤ (n - k + 1) * m := Nat.mul_le_mul_left (n - k + 1) hm1
    linarith
  rw [hasNodeFaultTolerance_def]
  refine ⟨fun E hE ↦ corollary5 hk1 hkn hm1 hcond hmds hfin α hE, ?_⟩
  let E_bad : Set (Fin n) := { j : Fin n | k - 2 ≤ (j : ℕ) }
  have hE_bad_eq : E_bad =
      Set.range (fun i : Fin (r + 2) ↦ (⟨k - 2 + (i : ℕ), by omega⟩ : Fin n)) := by
    ext j
    simp only [E_bad, Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · intro hj
      exact ⟨⟨(j : ℕ) - (k - 2), by omega⟩, by ext; dsimp; omega⟩
    · rintro ⟨i, rfl⟩
      dsimp; omega
  have hE_bad_card : E_bad.ncard = n - k + 1 + 1 := by
    rw [hE_bad_eq, Set.ncard_range_of_injective, Nat.card_eq_fintype_card, Fintype.card_fin]
    intro i₁ i₂ h
    ext
    have := congrArg Fin.val h
    dsimp at this
    omega
  refine ⟨E_bad, hE_bad_card, ?_⟩
  rw [isCorrectableNodeErasure_iff]
  push Not
  let resLow : (gsrcArrayCode (m := m) (a := 1) C_col α) →ₗ[F]
      (Fin (k - 2) → Fin m → F) :=
    { toFun := fun c i t ↦ c.1 ⟨(i : ℕ), by omega⟩ (Fin.castAdd 1 t)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hker_dim : 2 * m ≤ Module.finrank F (LinearMap.ker resLow) := by
    have hrk := LinearMap.finrank_range_add_finrank_ker resLow
    have hdom : Module.finrank F (gsrcArrayCode (m := m) (a := 1) C_col α) = k * m :=
      finrank_gsrcArrayCode (m := m) (a := 1) hmds hfin hkn.le α
    have hrng : Module.finrank F (LinearMap.range resLow) ≤ (k - 2) * m := by
      calc
        Module.finrank F (LinearMap.range resLow) ≤
            Module.finrank F (Fin (k - 2) → Fin m → F) := Submodule.finrank_le _
        _ = (k - 2) * m := by
          simp [Module.finrank_pi_fintype, Module.finrank_fintype_fun_eq_card]
    have hkm : k * m = (k - 2) * m + 2 * m := by
      calc
        k * m = ((k - 2) + 2) * m := by rw [Nat.sub_add_cancel hk2]
        _ = (k - 2) * m + 2 * m := by ring
    linarith
  have hmn : m < n := by
    have hmul : 1 * m ≤ (n - k + 1) * m := Nat.mul_le_mul_right m (Nat.succ_pos _)
    have hk_add : k + (n - k) = n := Nat.add_sub_of_le hkn.le
    linarith
  let parLow : LinearMap.ker resLow →ₗ[F] (Fin m → F) :=
    { toFun := fun c i ↦ c.1.1 (Fin.castLE hmn.le i) (Fin.natAdd m 0)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hpar_ker_nt : Nontrivial (LinearMap.ker parLow) := by
    have hrk := LinearMap.finrank_range_add_finrank_ker parLow
    have hrng : Module.finrank F (LinearMap.range parLow) ≤ m := by
      calc
        Module.finrank F (LinearMap.range parLow) ≤ Module.finrank F (Fin m → F) :=
          Submodule.finrank_le _
        _ = m := by simp [Module.finrank_fintype_fun_eq_card]
    have hker_pos : 0 < Module.finrank F (LinearMap.ker parLow) := by linarith
    have hker_ne_bot : LinearMap.ker parLow ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hker_pos
      exact Nat.lt_irrefl 0 hker_pos
    exact Submodule.nontrivial_iff_ne_bot.mpr hker_ne_bot
  obtain ⟨x, hx_ne⟩ := exists_ne (0 : LinearMap.ker parLow)
  let c : Fin n → Fin (m + 1) → F := x.1.1.1
  have hc : c ∈ gsrcArrayCode (m := m) (a := 1) C_col α := x.1.1.2
  have hc_low : resLow x.1.1 = 0 := x.1.2
  have hc_par : parLow x.1 = 0 := x.2
  refine ⟨c, hc, fun j hj ↦ ?_, fun h0 ↦ hx_ne (Subtype.ext (Subtype.ext (Subtype.ext h0)))⟩
  have hj_lt : (j : ℕ) < k - 2 := by
    simp only [E_bad, Set.mem_ofPred_eq, not_le] at hj
    exact hj
  have hc_low' : ∀ (i : Fin (k - 2)) (t : Fin m), c ⟨(i : ℕ), by omega⟩ (Fin.castAdd 1 t) = 0 :=
    fun i t ↦ congrFun (congrFun hc_low i) t
  have hc_par' : ∀ i : Fin m, c (Fin.castLE hmn.le i) (Fin.natAdd m 0) = 0 :=
    fun i ↦ congrFun hc_par i
  ext col_idx
  rw [Pi.zero_apply]
  refine Fin.addCases (fun t : Fin m ↦ ?_) (fun i : Fin 1 ↦ ?_) col_idx
  · exact hc_low' ⟨(j : ℕ), hj_lt⟩ t
  · obtain ⟨_ | _, hi⟩ := i
    · have hi0 : (⟨0, hi⟩ : Fin 1) = 0 := rfl
      rw [hi0]
      by_cases hjm : (j : ℕ) < m
      · exact hc_par' ⟨(j : ℕ), hjm⟩
      · rw [mem_gsrcArrayCode_parity hc j 0]
        refine Finset.sum_eq_zero fun t _ ↦ ?_
        have hback_lt : (gsrcShiftBack j ((t : ℕ) + 1) : ℕ) < k - 2 := by
          rw [val_gsrcShiftBack_of_le j ((t : ℕ) + 1) (by omega)]
          omega
        have h0 := hc_low' ⟨(gsrcShiftBack j ((t : ℕ) + 1) : ℕ), hback_lt⟩ t
        simp only [Fin.val_zero, zero_mul, pow_zero, one_mul, add_zero, h0]
    · omega

end FaultToleranceForAOne

/-! ### Corollary 7: Counting and probability bounds for `r + 2` erased nodes -/

section Corollary7Section

private lemma card_nondecreasing_le_choose {q m : ℕ} :
    ((Finset.univ : Finset (Fin q → Fin m)).filter Monotone).card ≤ Nat.choose (m + q - 1) q := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rcases Nat.eq_zero_or_pos q with rfl | hq
    · exact (Finset.card_filter_le _ _).trans (by simp)
    · have hemp : IsEmpty (Fin q → Fin 0) :=
        ⟨fun g ↦ Fin.elim0 (g ⟨0, hq⟩)⟩
      simp
  · let mkEmb : (Fin q → Fin m) → Fin q → Fin (m + q - 1) := fun g i ↦
      ⟨(g i : ℕ) + (i : ℕ), by
        have := (g i).isLt
        have := i.isLt
        omega⟩
    let phi : (Fin q → Fin m) → Finset (Fin (m + q - 1)) := fun g ↦
      Finset.univ.image (mkEmb g)
    have hstrict : ∀ g : Fin q → Fin m, Monotone g → StrictMono (mkEmb g) := by
      intro g hmg i j hij
      have hg : (g i : ℕ) ≤ (g j : ℕ) := hmg (le_of_lt hij)
      change (g i : ℕ) + (i : ℕ) < (g j : ℕ) + (j : ℕ)
      have hij_nat : (i : ℕ) < (j : ℕ) := hij
      omega
    have hinj : Set.InjOn phi ((Finset.univ.filter Monotone : Finset (Fin q → Fin m)) : Set _) := by
      intro g₁ hg₁ g₂ hg₂ heq
      have hm₁ : Monotone g₁ := (Finset.mem_filter.mp hg₁).2
      have hm₂ : Monotone g₂ := (Finset.mem_filter.mp hg₂).2
      let e₁ : Fin q ↪o Fin (m + q - 1) := OrderEmbedding.ofStrictMono (mkEmb g₁) (hstrict g₁ hm₁)
      let e₂ : Fin q ↪o Fin (m + q - 1) := OrderEmbedding.ofStrictMono (mkEmb g₂) (hstrict g₂ hm₂)
      have hcard_e₁ : (phi g₁).card = q := by
        rw [Finset.card_image_of_injective _ (hstrict g₁ hm₁).injective, Finset.card_univ,
          Fintype.card_fin]
      have hmem₁ : ∀ i : Fin q, e₁ i ∈ phi g₁ := fun i ↦
        Finset.mem_image_of_mem _ (Finset.mem_univ i)
      have hmem₂ : ∀ i : Fin q, e₂ i ∈ phi g₁ := fun i ↦ by
        rw [heq]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      have he_eq : e₁ = e₂ :=
        (Finset.orderEmbOfFin_unique' hcard_e₁ hmem₁).trans
          (Finset.orderEmbOfFin_unique' hcard_e₁ hmem₂).symm
      ext i
      have hval := congrArg (fun e : Fin q ↪o Fin (m + q - 1) ↦ (e i : ℕ)) he_eq
      dsimp [e₁, e₂, mkEmb] at hval
      omega
    have hsub : (Finset.univ.filter Monotone).image phi ⊆
        (Finset.univ : Finset (Fin (m + q - 1))).powersetCard q := by
      intro S hS
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hS
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      have hm_g : Monotone g := (Finset.mem_filter.mp hg).2
      rw [Finset.card_image_of_injective _ (hstrict g hm_g).injective, Finset.card_univ,
        Fintype.card_fin]
    calc
      (Finset.univ.filter Monotone).card = ((Finset.univ.filter Monotone).image phi).card :=
        (Finset.card_image_of_injOn hinj).symm
      _ ≤ ((Finset.univ : Finset (Fin (m + q - 1))).powersetCard q).card :=
        Finset.card_le_card hsub
      _ = Nat.choose (m + q - 1) q := by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma half_sub_two_add_one_le_ceil {k : ℕ} (hk2 : 2 ≤ k) :
    (k - 2) / 2 + 1 ≤ Nat.ceil (((k - 1 : ℕ) : ℚ) / 2) := by
  rw [Nat.add_one_le_ceil_iff]
  have hnat : 2 * ((k - 2) / 2) < k - 1 := by omega
  have hrat : (2 : ℚ) * (((k - 2) / 2 : ℕ) : ℚ) < ((k - 1 : ℕ) : ℚ) := by
    exact_mod_cast hnat
  linarith

private def decodeErase {n r k : ℕ} (hr2 : r + 2 ≤ n) :
    (Fin (r + 3) → Fin (k - 1)) × Equiv.Perm (Fin (r + 3)) → Finset (Fin n)
  | (x, σ) =>
    let t : Fin (r + 3) → ℕ := fun j ↦ (x (σ.symm j) : ℕ)
    let pos : ℕ → ℕ := Nat.rec (t ⟨r + 1, by omega⟩)
      (fun u acc ↦ acc + t ⟨min u r, by omega⟩ + 1)
    (Finset.univ : Finset (Fin (r + 2))).image
      (fun u : Fin (r + 2) ↦ ⟨min (pos (u : ℕ)) (n - 1), by omega⟩)

/-- **Corollary 7** (`\label{col7}`, counting and rational probability bounds): when `r + 2` nodes
of `(n, k, m, a = 1)`-GSRC are erased (`2 ≤ k < n`, `1 ≤ m`), the number of unrecoverable
`(r + 2)`-node erasure patterns is at most `(r + 3)! * ⌈(k - 1) / 2⌉ * C(m + r, r + 1)`, and the
fraction of correctable `(r + 2)`-node erasure patterns is at least
`1 - ((r + 3)! * ⌈(k - 1) / 2⌉ * C(m + r, r + 1)) / C(n, r + 2)`. -/
theorem corollary7 {F : Type*} [Field F] [DecidableEq F] {n k m : ℕ} [NeZero n]
    (hk2 : 2 ≤ k) (hkn : k < n) (hm1 : 1 ≤ m)
    {C_col : LinearCode F (Fin n)} (hmds : IsMDS C_col) (hfin : Module.finrank F C_col = k)
    (α : F) :
    let r := n - k
    let totalSet : Set (Finset (Fin n)) := { E | E.card = r + 2 }
    let correctableSet : Set (Finset (Fin n)) :=
      { E ∈ totalSet |
        IsCorrectableNodeErasure (gsrcArrayCode (m := m) (a := 1) C_col α) (E : Set (Fin n)) }
    (totalSet \ correctableSet).ncard ≤
        Nat.factorial (r + 3) * Nat.ceil (((k - 1 : ℕ) : ℚ) / 2) * Nat.choose (m + r) (r + 1) ∧
      (1 : ℚ) -
          ((Nat.factorial (r + 3) * Nat.ceil (((k - 1 : ℕ) : ℚ) / 2) *
            Nat.choose (m + r) (r + 1) : ℕ) : ℚ) / (Nat.choose n (r + 2) : ℚ) ≤
        (correctableSet.ncard : ℚ) / (totalSet.ncard : ℚ) := by
  classical
  intro r totalSet correctableSet
  let total : Finset (Finset (Fin n)) :=
    (Finset.univ : Finset (Finset (Fin n))).filter (fun E ↦ E.card = r + 2)
  let correctable : Finset (Finset (Fin n)) :=
    total.filter (fun E : Finset (Fin n) ↦
      IsCorrectableNodeErasure (gsrcArrayCode (m := m) (a := 1) C_col α) (E : Set (Fin n)))
  have htot_coe : (total : Set (Finset (Fin n))) = totalSet := by
    ext E; simp [total, totalSet]
  have hcorr_coe : (correctable : Set (Finset (Fin n))) = correctableSet := by
    ext E; simp [correctable, total, correctableSet, totalSet]
  have hsdiff_coe : ((total \ correctable : Finset (Finset (Fin n))) : Set (Finset (Fin n))) =
      totalSet \ correctableSet := by
    rw [Finset.coe_sdiff, htot_coe, hcorr_coe]
  rw [← hsdiff_coe, Set.ncard_coe_finset, ← hcorr_coe, Set.ncard_coe_finset, ← htot_coe,
    Set.ncard_coe_finset]
  have hr2 : r + 2 ≤ n := by omega
  let BadSorted : Finset (Fin (r + 3) → Fin (k - 1)) :=
    Finset.univ.filter fun x : Fin (r + 3) → Fin (k - 1) ↦
      Monotone x ∧ ∑ i : Fin (r + 3), (x i : ℕ) = k - 2 ∧ (x ⟨r, by omega⟩ : ℕ) ≤ m - 1
  let PrefSet : Finset (Fin (r + 1) → Fin m) :=
    Finset.univ.filter Monotone
  let proj : (Fin (r + 3) → Fin (k - 1)) →
      (Fin (r + 1) → Fin m) × Fin ((k - 2) / 2 + 1) := fun x ↦
    (fun j : Fin (r + 1) ↦ ⟨min (x ⟨(j : ℕ), by omega⟩ : ℕ) (m - 1), by omega⟩,
     ⟨min (x ⟨r + 1, by omega⟩ : ℕ) ((k - 2) / 2), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩)
  have hproj_mem : ∀ x ∈ BadSorted,
      proj x ∈ PrefSet ×ˢ (Finset.univ : Finset (Fin ((k - 2) / 2 + 1))) := by
    intro x hx
    obtain ⟨hmx, _, _⟩ := (Finset.mem_filter.mp hx).2
    rw [Finset.mem_product]
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j₁ j₂ hj ↦ ?_⟩, Finset.mem_univ _⟩
    have hx_le : (x ⟨(j₁ : ℕ), by omega⟩ : ℕ) ≤ (x ⟨(j₂ : ℕ), by omega⟩ : ℕ) :=
      hmx (Fin.le_def.mpr hj)
    change min (x ⟨(j₁ : ℕ), by omega⟩ : ℕ) (m - 1) ≤ min (x ⟨(j₂ : ℕ), by omega⟩ : ℕ) (m - 1)
    omega
  have hproj_inj : Set.InjOn proj (BadSorted : Set (Fin (r + 3) → Fin (k - 1))) := by
    intro x₁ hx₁ x₂ hx₂ heq
    obtain ⟨hm₁, hsum₁, hr₁⟩ := (Finset.mem_filter.mp hx₁).2
    obtain ⟨hm₂, hsum₂, hr₂_le⟩ := (Finset.mem_filter.mp hx₂).2
    have hlow : ∀ j : Fin (r + 1),
        (x₁ ⟨(j : ℕ), by omega⟩ : ℕ) = (x₂ ⟨(j : ℕ), by omega⟩ : ℕ) := by
      intro j
      have hj1 : (x₁ ⟨(j : ℕ), by omega⟩ : ℕ) ≤ m - 1 :=
        le_trans (hm₁ (Fin.le_def.mpr (by dsimp; omega))) hr₁
      have hj2 : (x₂ ⟨(j : ℕ), by omega⟩ : ℕ) ≤ m - 1 :=
        le_trans (hm₂ (Fin.le_def.mpr (by dsimp; omega))) hr₂_le
      have hfst := congrArg (fun p ↦ (p.1 j : ℕ)) heq
      dsimp [proj] at hfst
      rw [Nat.min_eq_left hj1, Nat.min_eq_left hj2] at hfst
      exact hfst
    have hsum_split : ∀ x : Fin (r + 3) → Fin (k - 1),
        ∑ i : Fin (r + 3), (x i : ℕ) =
          (∑ j : Fin (r + 1), (x ⟨(j : ℕ), by omega⟩ : ℕ)) +
            (x ⟨r + 1, by omega⟩ : ℕ) + (x ⟨r + 2, by omega⟩ : ℕ) := by
      intro x
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      rfl
    have hy1_le₁ : (x₁ ⟨r + 1, by omega⟩ : ℕ) ≤ (k - 2) / 2 := by
      have h12 : (x₁ ⟨r + 1, by omega⟩ : ℕ) ≤ (x₁ ⟨r + 2, by omega⟩ : ℕ) :=
        hm₁ (Fin.le_def.mpr (by dsimp; omega))
      have hs1 := hsum_split x₁
      rw [hsum₁] at hs1
      omega
    have hy1_le₂ : (x₂ ⟨r + 1, by omega⟩ : ℕ) ≤ (k - 2) / 2 := by
      have h12 : (x₂ ⟨r + 1, by omega⟩ : ℕ) ≤ (x₂ ⟨r + 2, by omega⟩ : ℕ) :=
        hm₂ (Fin.le_def.mpr (by dsimp; omega))
      have hs2 := hsum_split x₂
      rw [hsum₂] at hs2
      omega
    have hy1_eq : (x₁ ⟨r + 1, by omega⟩ : ℕ) = (x₂ ⟨r + 1, by omega⟩ : ℕ) := by
      have hsnd := congrArg (fun p ↦ (p.2 : ℕ)) heq
      dsimp [proj] at hsnd
      rw [Nat.min_eq_left hy1_le₁, Nat.min_eq_left hy1_le₂] at hsnd
      exact hsnd
    have hy2_eq : (x₁ ⟨r + 2, by omega⟩ : ℕ) = (x₂ ⟨r + 2, by omega⟩ : ℕ) := by
      have hs1 := hsum_split x₁
      have hs2 := hsum_split x₂
      have hsum_low : ∑ j : Fin (r + 1), (x₁ ⟨(j : ℕ), by omega⟩ : ℕ) =
          ∑ j : Fin (r + 1), (x₂ ⟨(j : ℕ), by omega⟩ : ℕ) :=
        Finset.sum_congr rfl fun j _ ↦ hlow j
      rw [hsum₁] at hs1
      rw [hsum₂, ← hsum_low] at hs2
      linarith [hs1, hs2, hy1_eq]
    funext i
    apply Fin.ext
    have hi_lt : (i : ℕ) < r + 3 := i.isLt
    by_cases hi1 : (i : ℕ) < r + 1
    · exact hlow ⟨(i : ℕ), hi1⟩
    · by_cases hi2 : (i : ℕ) = r + 1
      · have hi_eq : i = ⟨r + 1, by omega⟩ := Fin.ext hi2
        rw [hi_eq]; exact hy1_eq
      · have hi3 : (i : ℕ) = r + 2 := by
          have hge : r + 1 ≤ (i : ℕ) := Nat.not_lt.mp hi1
          have hgt : r + 1 < (i : ℕ) := lt_of_le_of_ne hge (Ne.symm hi2)
          linarith
        have hi_eq : i = ⟨r + 2, by omega⟩ := Fin.ext hi3
        rw [hi_eq]; exact hy2_eq
  have hBadSorted_le : BadSorted.card ≤
      Nat.choose (m + r) (r + 1) * Nat.ceil (((k - 1 : ℕ) : ℚ) / 2) := by
    have himg_sub : BadSorted.image proj ⊆
        PrefSet ×ˢ (Finset.univ : Finset (Fin ((k - 2) / 2 + 1))) := by
      intro p hp
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
      exact hproj_mem x hx
    have hpref_le : PrefSet.card ≤ Nat.choose (m + r) (r + 1) := by
      have h1 := card_nondecreasing_le_choose (q := r + 1) (m := m)
      have hmr : m + (r + 1) - 1 = m + r := by omega
      rwa [hmr] at h1
    have hceil_le : (k - 2) / 2 + 1 ≤ Nat.ceil (((k - 1 : ℕ) : ℚ) / 2) :=
      half_sub_two_add_one_le_ceil hk2
    calc
      BadSorted.card = (BadSorted.image proj).card :=
        (Finset.card_image_of_injOn hproj_inj).symm
      _ ≤ (PrefSet ×ˢ (Finset.univ : Finset (Fin ((k - 2) / 2 + 1)))).card :=
        Finset.card_le_card himg_sub
      _ = PrefSet.card * ((k - 2) / 2 + 1) := by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
      _ ≤ Nat.choose (m + r) (r + 1) * Nat.ceil (((k - 1 : ℕ) : ℚ) / 2) :=
        Nat.mul_le_mul hpref_le hceil_le
  have hsurj : total \ correctable ⊆
      (BadSorted ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin (r + 3))))).image
        (decodeErase hr2) := by
    intro E hE
    rw [Finset.mem_sdiff] at hE
    obtain ⟨hE_tot, hE_not_corr⟩ := hE
    have hE_card : E.card = r + 2 := (Finset.mem_filter.mp hE_tot).2
    have hE_unrec :
        ¬ IsCorrectableNodeErasure (gsrcArrayCode (m := m) (a := 1) C_col α) (E : Set (Fin n)) := by
      intro hcorr
      exact hE_not_corr (Finset.mem_filter.mpr ⟨hE_tot, hcorr⟩)
    let f : Fin (r + 2) ↪o Fin n := E.orderEmbOfFin hE_card
    have hrange_f : Set.range f = (E : Set (Fin n)) := E.range_orderEmbOfFin hE_card
    have hbad_count : (Finset.univ.filter fun u : Fin (r + 2) ↦
        m ≤ gsrcIntervalValues (by omega) f u).card ≤ 1 := by
      by_contra hgt
      have hge2 : 2 ≤ (Finset.univ.filter fun u : Fin (r + 2) ↦
          m ≤ gsrcIntervalValues (by omega) f u).card := by omega
      have hcorr_f := theorem4 hm1 (by omega : 1 ≤ 2) hmds hfin α f hge2
      rw [hrange_f] at hcorr_f
      exact hE_unrec hcorr_f
    let t : Fin (r + 3) → ℕ := fun j ↦
      if h : (j : ℕ) < r + 1 then
        gsrcIntervalValues (by omega) f ⟨(j : ℕ), by omega⟩
      else if (j : ℕ) = r + 1 then
        (f ⟨0, by omega⟩ : ℕ)
      else
        n - 1 - (f ⟨r + 1, by omega⟩ : ℕ)
    have ht_low : ∀ u : Fin (r + 1),
        t ⟨(u : ℕ), by omega⟩ = gsrcIntervalValues (by omega) f ⟨(u : ℕ), by omega⟩ := by
      intro u
      dsimp [t]
      split_ifs with h1 h2
      · rfl
      · exact absurd u.isLt h1
      · exact absurd u.isLt h1
    have ht_y1 : t ⟨r + 1, by omega⟩ = (f ⟨0, by omega⟩ : ℕ) := by
      dsimp [t]
      split_ifs with h1 h2
      · omega
      · rfl
      · omega
    have ht_y2 : t ⟨r + 2, by omega⟩ = n - 1 - (f ⟨r + 1, by omega⟩ : ℕ) := by
      dsimp [t]
      split_ifs with h1 h2
      · omega
      · omega
      · rfl
    have ht_last_sum : t ⟨r + 1, by omega⟩ + t ⟨r + 2, by omega⟩ =
        gsrcIntervalValues (by omega) f ⟨r + 1, by omega⟩ := by
      rw [ht_y1, ht_y2]
      have hlast := gsrcIntervalValues_last (by omega : 1 ≤ r + 2) f
      have hidx : (⟨r + 2 - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ : Fin (r + 2)) =
          ⟨r + 1, by omega⟩ := by ext; simp
      rw [hidx] at hlast
      rw [hlast]
      have hflast_le : (f ⟨r + 1, by omega⟩ : ℕ) ≤ n - 1 := by
        have := (f ⟨r + 1, by omega⟩).isLt
        omega
      omega
    have ht_sum : ∑ j : Fin (r + 3), t j = k - 2 := by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      have h1 : (Fin.last (r + 2) : Fin (r + 3)) = ⟨r + 2, by omega⟩ := by ext; simp
      have h2 : ((Fin.last (r + 1) : Fin (r + 2)).castSucc : Fin (r + 3)) =
          ⟨r + 1, by omega⟩ := by ext; simp
      rw [h1, h2, add_assoc, ht_last_sum]
      have hlow_sum : ∑ u : Fin (r + 1), t u.castSucc.castSucc =
          ∑ u : Fin (r + 1), gsrcIntervalValues (by omega) f u.castSucc :=
        Finset.sum_congr rfl fun u _ ↦ ht_low u
      rw [hlow_sum]
      have hlast' : (⟨r + 1, by omega⟩ : Fin (r + 2)) = Fin.last (r + 1) := by ext; simp
      rw [hlast', ← Fin.sum_univ_castSucc (f := gsrcIntervalValues (by omega) f),
        sum_gsrcIntervalValues_eq_sub (k := k) (n := n) (a' := 2) (by omega) hkn.le f]
    have ht_lt : ∀ j : Fin (r + 3), t j < k - 1 := by
      intro j
      have hle : t j ≤ ∑ i : Fin (r + 3), t i :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
      omega
    have ht_ge_m_le2 : (Finset.univ.filter fun j : Fin (r + 3) ↦ m ≤ t j).card ≤ 2 := by
      have hsplit : (Finset.univ.filter fun j : Fin (r + 3) ↦ m ≤ t j).card =
          (Finset.univ.filter fun u : Fin (r + 1) ↦
            m ≤ gsrcIntervalValues (by omega) f u.castSucc).card +
          (if m ≤ t ⟨r + 1, by omega⟩ then 1 else 0) +
          (if m ≤ t ⟨r + 2, by omega⟩ then 1 else 0) := by
        rw [Finset.card_filter, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Finset.card_filter]
        have h1 : (Fin.last (r + 2) : Fin (r + 3)) = ⟨r + 2, by omega⟩ := by ext; simp
        have h2 : ((Fin.last (r + 1) : Fin (r + 2)).castSucc : Fin (r + 3)) =
            ⟨r + 1, by omega⟩ := by ext; simp
        rw [h1, h2]
        have hsum_eq : ∑ u : Fin (r + 1), (if m ≤ t u.castSucc.castSucc then 1 else 0) =
            ∑ u : Fin (r + 1), (if m ≤ gsrcIntervalValues (by omega) f u.castSucc then 1 else 0) :=
          Finset.sum_congr rfl fun u _ ↦ by
            have hu_eq : u.castSucc.castSucc = (⟨(u : ℕ), by omega⟩ : Fin (r + 3)) := by ext; rfl
            rw [hu_eq, ht_low u]
            rfl
        rw [hsum_eq]
      have hsplit_I : (Finset.univ.filter fun u : Fin (r + 2) ↦
          m ≤ gsrcIntervalValues (by omega) f u).card =
          (Finset.univ.filter fun u : Fin (r + 1) ↦
            m ≤ gsrcIntervalValues (by omega) f u.castSucc).card +
          (if m ≤ gsrcIntervalValues (by omega) f ⟨r + 1, by omega⟩ then 1 else 0) := by
        rw [Finset.card_filter, Fin.sum_univ_castSucc, Finset.card_filter]
        have hlast : (Fin.last (r + 1) : Fin (r + 2)) = ⟨r + 1, by omega⟩ := by ext; simp
        rw [hlast]
      by_cases hlast_m : m ≤ gsrcIntervalValues (by omega) f ⟨r + 1, by omega⟩
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlast_m h)] at hsplit_I
        have hlow0 : (Finset.univ.filter fun u : Fin (r + 1) ↦
            m ≤ gsrcIntervalValues (by omega) f u.castSucc).card = 0 := by omega
        rw [hsplit, hlow0]
        split_ifs <;> omega
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlast_m)] at hsplit_I
        have hy1_not : ¬ (m ≤ t ⟨r + 1, by omega⟩) := by omega
        have hy2_not : ¬ (m ≤ t ⟨r + 2, by omega⟩) := by omega
        rw [hsplit, ite_eq_right_iff.mpr (fun h ↦ absurd h hy1_not),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hy2_not)]
        omega
    let σ : Equiv.Perm (Fin (r + 3)) := Tuple.sort t
    let x : Fin (r + 3) → Fin (k - 1) := fun i ↦ ⟨t (σ i), ht_lt (σ i)⟩
    have hx_mem : x ∈ BadSorted := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
      · intro i j hij
        exact Tuple.monotone_sort t hij
      · have hcomp := Equiv.sum_comp σ t
        dsimp [x]
        rw [hcomp, ht_sum]
      · by_contra hgt_m
        have hge_m : m ≤ (x ⟨r, by omega⟩ : ℕ) := by omega
        have h3 : ({⟨r, by omega⟩, ⟨r + 1, by omega⟩, ⟨r + 2, by omega⟩} :
            Finset (Fin (r + 3))) ⊆
            Finset.univ.filter (fun i : Fin (r + 3) ↦ m ≤ t (σ i)) := by
          intro i hi
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          have hr_le_i : (⟨r, by omega⟩ : Fin (r + 3)) ≤ i := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hi
            rcases hi with rfl | rfl | rfl <;> exact Fin.le_def.mpr (by dsimp; omega)
          exact le_trans hge_m (Tuple.monotone_sort t hr_le_i)
        have hcard3 : ({⟨r, by omega⟩, ⟨r + 1, by omega⟩, ⟨r + 2, by omega⟩} :
            Finset (Fin (r + 3))).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [Fin.ext_iff]
          · simp [Fin.ext_iff]
        have hcard_perm : (Finset.univ.filter (fun i : Fin (r + 3) ↦ m ≤ t (σ i))).card =
            (Finset.univ.filter (fun j : Fin (r + 3) ↦ m ≤ t j)).card := by
          rw [Finset.card_filter, Finset.card_filter]
          exact Equiv.sum_comp σ (fun j ↦ if m ≤ t j then 1 else 0)
        have h3_le := Finset.card_le_card h3
        omega
    refine Finset.mem_image.mpr ⟨(x, σ), Finset.mem_product.mpr ⟨hx_mem, Finset.mem_univ σ⟩, ?_⟩
    have ht_rec : ∀ j : Fin (r + 3), (x (σ.symm j) : ℕ) = t j := fun j ↦ by
      simp [x]
    let pos : ℕ → ℕ := Nat.rec (t ⟨r + 1, by omega⟩)
      (fun u acc ↦ acc + t ⟨min u r, by omega⟩ + 1)
    have hpos_eq : ∀ (u : ℕ) (hu : u < r + 2), pos u = (f ⟨u, hu⟩ : ℕ) := by
      intro u
      induction u with
      | zero =>
        intro hu
        change t ⟨r + 1, by omega⟩ = (f ⟨0, hu⟩ : ℕ)
        exact ht_y1
      | succ u ih =>
        intro hu
        have hu_r : u ≤ r := by omega
        have hmin : min u r = u := Nat.min_eq_left hu_r
        have hstep : pos (u + 1) = pos u + t ⟨min u r, by omega⟩ + 1 := rfl
        rw [hstep, ih (by omega)]
        have hmin_idx : (⟨min u r, by omega⟩ : Fin (r + 3)) = ⟨u, by omega⟩ := Fin.ext hmin
        rw [hmin_idx, ht_low ⟨u, by omega⟩, gsrcIntervalValues_of_lt (by omega) f hu]
        have hmono_u : (f ⟨u, by omega⟩ : ℕ) + 1 ≤ (f ⟨u + 1, hu⟩ : ℕ) :=
          fin_val_strictMono f (Fin.lt_def.mpr (by dsimp; omega))
        dsimp
        omega
    have hdecode_eq : decodeErase hr2 (x, σ) = Finset.univ.image f := by
      have hfun : decodeErase hr2 (x, σ) =
          (Finset.univ : Finset (Fin (r + 2))).image
            (fun u : Fin (r + 2) ↦ ⟨min (pos (u : ℕ)) (n - 1), by omega⟩) := by
        dsimp only [decodeErase]
        simp only [ht_rec]
        rfl
      rw [hfun]
      ext a
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨u, rfl⟩
        refine ⟨u, ?_⟩
        ext
        dsimp
        rw [hpos_eq u.1 u.2, Nat.min_eq_left (Nat.le_sub_one_of_lt (f u).isLt)]
      · rintro ⟨u, rfl⟩
        refine ⟨u, ?_⟩
        ext
        dsimp
        rw [hpos_eq u.1 u.2, Nat.min_eq_left (Nat.le_sub_one_of_lt (f u).isLt)]
    rw [hdecode_eq]
    ext a
    simp [Finset.mem_image, ← Set.mem_range, hrange_f]
  have hcount : (total \ correctable).card ≤
      Nat.factorial (r + 3) * Nat.ceil (((k - 1 : ℕ) : ℚ) / 2) * Nat.choose (m + r) (r + 1) := by
    calc
      (total \ correctable).card ≤
          ((BadSorted ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin (r + 3))))).image
            (decodeErase hr2)).card := Finset.card_le_card hsurj
      _ ≤ (BadSorted ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin (r + 3))))).card :=
          Finset.card_image_le
      _ = BadSorted.card * Nat.factorial (r + 3) := by
          rw [Finset.card_product, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
      _ ≤ (Nat.choose (m + r) (r + 1) * Nat.ceil (((k - 1 : ℕ) : ℚ) / 2)) *
            Nat.factorial (r + 3) :=
          Nat.mul_le_mul_right _ hBadSorted_le
      _ = Nat.factorial (r + 3) * Nat.ceil (((k - 1 : ℕ) : ℚ) / 2) *
            Nat.choose (m + r) (r + 1) := by ring
  refine ⟨hcount, ?_⟩
  have htot_eq : total = (Finset.univ : Finset (Fin n)).powersetCard (r + 2) := by
    ext E
    simp [total, Finset.mem_powersetCard]
  have htot_card : total.card = Nat.choose n (r + 2) := by
    rw [htot_eq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hsub_corr : correctable ⊆ total := Finset.filter_subset _ _
  have hsdiff_card : (total \ correctable).card = total.card - correctable.card :=
    Finset.card_sdiff_of_subset hsub_corr
  have hcorr_le_tot : correctable.card ≤ total.card := Finset.card_le_card hsub_corr
  have htot_pos_nat : 0 < Nat.choose n (r + 2) := Nat.choose_pos hr2
  have htot_pos : (0 : ℚ) < (Nat.choose n (r + 2) : ℚ) := by exact_mod_cast htot_pos_nat
  set B : ℕ :=
    Nat.factorial (r + 3) * Nat.ceil (((k - 1 : ℕ) : ℚ) / 2) * Nat.choose (m + r) (r + 1)
  have hnat_ineq : Nat.choose n (r + 2) ≤ correctable.card + B := by
    omega
  have hrat_ineq : ((Nat.choose n (r + 2) : ℕ) : ℚ) ≤
      (correctable.card : ℚ) + (B : ℚ) := by
    exact_mod_cast hnat_ineq
  rw [htot_card]
  have hdiv : (1 : ℚ) ≤
      (B : ℚ) / (Nat.choose n (r + 2) : ℚ) +
        (correctable.card : ℚ) / (Nat.choose n (r + 2) : ℚ) := by
    rw [← add_div, one_le_div htot_pos]
    linarith
  linarith

/-- Real-valued version of **Corollary 7**: lower bound in `ℝ` on the fraction of
correctable `(r + 2)`-node erasure patterns in `(n, k, m, a = 1)`-GSRC. -/
theorem corollary7_real {F : Type*} [Field F] [DecidableEq F] {n k m : ℕ} [NeZero n]
    (hk2 : 2 ≤ k) (hkn : k < n) (hm1 : 1 ≤ m)
    {C_col : LinearCode F (Fin n)} (hmds : IsMDS C_col) (hfin : Module.finrank F C_col = k)
    (α : F) :
    let r := n - k
    let totalSet : Set (Finset (Fin n)) := { E | E.card = r + 2 }
    let correctableSet : Set (Finset (Fin n)) :=
      { E ∈ totalSet |
        IsCorrectableNodeErasure (gsrcArrayCode (m := m) (a := 1) C_col α) (E : Set (Fin n)) }
    (1 : ℝ) -
        ((Nat.factorial (r + 3) * Nat.ceil (((k - 1 : ℕ) : ℚ) / 2) *
          Nat.choose (m + r) (r + 1) : ℕ) : ℝ) / (Nat.choose n (r + 2) : ℝ) ≤
      (correctableSet.ncard : ℝ) / (totalSet.ncard : ℝ) := by
  intro r totalSet correctableSet
  have hq : (1 : ℚ) -
      ((Nat.factorial (r + 3) * Nat.ceil (((k - 1 : ℕ) : ℚ) / 2) *
        Nat.choose (m + r) (r + 1) : ℕ) : ℚ) / (Nat.choose n (r + 2) : ℚ) ≤
    (correctableSet.ncard : ℚ) / (totalSet.ncard : ℚ) :=
    (corollary7 hk2 hkn hm1 hmds hfin α).2
  have hr : (((1 : ℚ) -
      ((Nat.factorial (r + 3) * Nat.ceil (((k - 1 : ℕ) : ℚ) / 2) *
        Nat.choose (m + r) (r + 1) : ℕ) : ℚ) / (Nat.choose n (r + 2) : ℚ) : ℚ) : ℝ) ≤
    (((correctableSet.ncard : ℚ) / (totalSet.ncard : ℚ) : ℚ) : ℝ) :=
    Rat.cast_le.mpr hq
  simpa only [Rat.cast_sub, Rat.cast_one, Rat.cast_div, Rat.cast_natCast] using hr

end Corollary7Section

end Papers.arxiv_2309_01963
