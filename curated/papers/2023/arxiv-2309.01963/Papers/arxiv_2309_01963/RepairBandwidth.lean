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

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2309_01963.Construction

/-!
# Generalized Simple Regenerating Codes: Single-Node Repair Bandwidth and Locality

This module formalizes Section 2.5 of Jiang, Shi, Huang, Bai, Zhang, and Hou
(`arXiv:2309.01963v1`), establishing the single-node repair locality, per-node download profile,
linear exact-repair scheme (`TauCeti.HasLinearRepair`), and average repair bandwidth ratio of
`(n, k, m, a)` Generalized Simple Regenerating Codes (GSRCs), together with the `(18, 16, 4, 2)`
concrete example.

## Main declarations

* `Papers.arxiv_2309_01963.gsrcRepairHelpers`,
  `Papers.arxiv_2309_01963.card_gsrcRepairHelpers`,
  `Papers.arxiv_2309_01963.ncard_gsrcRepairHelpers`: the single-node helper set
  `{⟨f + i⟩}_{i=1}^m ∪ {⟨f - i⟩}_{i=1}^{m+a-1}` of cardinality `min (2 * m + a - 1) (n - 1)`.
* `Papers.arxiv_2309_01963.gsrcRepairDownloadCoords`,
  `Papers.arxiv_2309_01963.gsrcRepairCols`,
  `Papers.arxiv_2309_01963.gsrcRepairBeta`: the `m * (m + a)` downloaded coordinates and the
  per-helper download count `β v ≤ m + a` summing to `m * (m + a)`.
* `Papers.arxiv_2309_01963.theorem10_hasLinearRepair`,
  `Papers.arxiv_2309_01963.theorem10_avg_bandwidth_ratio_rat`,
  `Papers.arxiv_2309_01963.theorem10_avg_bandwidth_ratio`,
  `Papers.arxiv_2309_01963.theorem10`: Theorem 10 instantiating
  `TauCeti.HasLinearRepair` on `gsrcArrayCode` with total repair bandwidth `m * (m + a)`,
  average repair bandwidth ratio `(m + a) / k`, and repair locality `min (2 * m + a - 1) (n - 1)`.
* `Papers.arxiv_2309_01963.sec25_example_locality`,
  `Papers.arxiv_2309_01963.sec25_example_bandwidth`,
  `Papers.arxiv_2309_01963.sec25_example_hasLinearRepair`,
  `Papers.arxiv_2309_01963.sec25_example_avg_bandwidth_ratio`: verification of the
  `(18, 16, 4, 2)` repair example from Section 2.5.

## Source correspondence

* `GSRC.tex` (`arXiv:2309.01963v1`), Section 2.5:
  Theorem 10 and the `(18, 16, 4, 2)` single-node repair example.

## Formalization Notes

None for Section 2.5.
-/

public section

open TauCeti

namespace Papers.arxiv_2309_01963

/-! ### Single-node helper set and repair locality -/

section HelperLocality

/-- Helper node set `D(f) = {⟨f + d⟩}_{d=1}^m ∪ {⟨f - d⟩}_{d=1}^{m+a-1}` contacted to repair a
single erased node `f : Fin n` in an `(n, k, m, a)`-GSRC. -/
@[expose] def gsrcRepairHelpers (n m a : ℕ) [NeZero n] (f : Fin n) : Finset (Fin n) :=
  ((Finset.Icc 1 m).image fun d ↦ gsrcShiftFwd f d) ∪
    ((Finset.Icc 1 (m + a - 1)).image fun d ↦ gsrcShiftBack f d)

/-- Defining formula for `gsrcRepairHelpers`. -/
theorem gsrcRepairHelpers_def (n m a : ℕ) [NeZero n] (f : Fin n) :
    gsrcRepairHelpers n m a f =
      ((Finset.Icc 1 m).image fun d ↦ gsrcShiftFwd f d) ∪
        ((Finset.Icc 1 (m + a - 1)).image fun d ↦ gsrcShiftBack f d) :=
  rfl

/-- Membership characterization for `gsrcRepairHelpers`. -/
@[simp, grind =]
theorem mem_gsrcRepairHelpers_iff {n m a : ℕ} [NeZero n] {f v : Fin n} :
    v ∈ gsrcRepairHelpers n m a f ↔
      (∃ d ∈ Finset.Icc 1 m, gsrcShiftFwd f d = v) ∨
        (∃ d ∈ Finset.Icc 1 (m + a - 1), gsrcShiftBack f d = v) := by
  simp [gsrcRepairHelpers_def]

theorem gsrcShiftFwd_mem_gsrcRepairHelpers {n m a : ℕ} [NeZero n] (f : Fin n)
    {d : ℕ} (hd1 : 1 ≤ d) (hdm : d ≤ m) :
    gsrcShiftFwd f d ∈ gsrcRepairHelpers n m a f :=
  mem_gsrcRepairHelpers_iff.mpr (Or.inl ⟨d, Finset.mem_Icc.mpr ⟨hd1, hdm⟩, rfl⟩)

theorem gsrcShiftBack_mem_gsrcRepairHelpers {n m a : ℕ} [NeZero n] (f : Fin n)
    {d : ℕ} (hd1 : 1 ≤ d) (hdma : d ≤ m + a - 1) :
    gsrcShiftBack f d ∈ gsrcRepairHelpers n m a f :=
  mem_gsrcRepairHelpers_iff.mpr (Or.inr ⟨d, Finset.mem_Icc.mpr ⟨hd1, hdma⟩, rfl⟩)

/-- The failed node `f` is never among its own repair helpers when `1 ≤ m`, `1 ≤ a`, and
`m + a ≤ n`. -/
theorem self_notMem_gsrcRepairHelpers {n m a : ℕ} [NeZero n]
    (hm : 1 ≤ m) (ha : 1 ≤ a) (hma : m + a ≤ n) (f : Fin n) :
    f ∉ gsrcRepairHelpers n m a f := by
  rw [mem_gsrcRepairHelpers_iff]
  rintro (⟨d, hd, hfd⟩ | ⟨d, hd, hbd⟩)
  · rcases Finset.mem_Icc.mp hd with ⟨hd1, hdm⟩
    exact gsrcShiftFwd_ne_self hd1 (by omega) hfd
  · rcases Finset.mem_Icc.mp hd with ⟨hd1, hdma⟩
    exact gsrcShiftBack_ne_self hd1 (by omega) hbd

private lemma gsrcShiftFwd_sub_eq_gsrcShiftBack {n : ℕ} [NeZero n] (f : Fin n)
    {d : ℕ} (hd : d ≤ n) :
    gsrcShiftFwd f (n - d) = gsrcShiftBack f d := by
  rw [gsrcShiftFwd_def, gsrcShiftBack_def]
  congr 1
  rw [Nat.cast_sub hd, ZMod.natCast_self, zero_sub, ← sub_eq_add_neg]

/-- The single-node repair locality of an `(n, k, m, a)`-GSRC is `min (2 * m + a - 1) (n - 1)`. -/
theorem card_gsrcRepairHelpers {n m a : ℕ} [NeZero n]
    (hm : 1 ≤ m) (ha : 1 ≤ a) (hma : m + a ≤ n) (f : Fin n) :
    (gsrcRepairHelpers n m a f).card = min (2 * m + a - 1) (n - 1) := by
  by_cases hlt : 2 * m + a - 1 < n
  · rw [gsrcRepairHelpers_def, Finset.card_union_of_disjoint]
    · have hinj1 : Set.InjOn (fun d ↦ gsrcShiftFwd f d) (Finset.Icc 1 m : Set ℕ) := by
        intro d₁ hd₁ d₂ hd₂ heq
        rcases Finset.mem_Icc.mp hd₁ with ⟨_, h1⟩
        rcases Finset.mem_Icc.mp hd₂ with ⟨_, h2⟩
        exact (gsrcShiftFwd_eq_iff_of_lt f (by omega) (by omega)).mp heq
      have hinj2 : Set.InjOn (fun d ↦ gsrcShiftBack f d) (Finset.Icc 1 (m + a - 1) : Set ℕ) := by
        intro d₁ hd₁ d₂ hd₂ heq
        rcases Finset.mem_Icc.mp hd₁ with ⟨_, h1⟩
        rcases Finset.mem_Icc.mp hd₂ with ⟨_, h2⟩
        exact (gsrcShiftBack_eq_iff_of_lt f (by omega) (by omega)).mp heq
      rw [Finset.card_image_of_injOn hinj1, Finset.card_image_of_injOn hinj2,
        Nat.card_Icc, Nat.card_Icc]
      omega
    · rw [Finset.disjoint_left]
      intro v hv1 hv2
      rcases Finset.mem_image.mp hv1 with ⟨d₁, hd₁, rfl⟩
      rcases Finset.mem_image.mp hv2 with ⟨d₂, hd₂, hEq⟩
      rcases Finset.mem_Icc.mp hd₁ with ⟨hd₁_1, hd₁_m⟩
      rcases Finset.mem_Icc.mp hd₂ with ⟨hd₂_1, hd₂_ma⟩
      exact gsrcShiftFwd_ne_gsrcShiftBack hd₁_1 hd₂_1 (by omega) hEq.symm
  · have heq : gsrcRepairHelpers n m a f = Finset.univ.erase f := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · intro hj hjf
        exact self_notMem_gsrcRepairHelpers hm ha hma f (hjf ▸ hj)
      · intro hjf
        let d : ℕ := (((f : ℕ) : ZMod n) - ((j : ℕ) : ZMod n)).val
        have hdn : d < n := ZMod.val_lt _
        have hback : gsrcShiftBack f d = j := by
          rw [gsrcShiftBack_def]
          have hdcast : ((d : ℕ) : ZMod n) = ((f : ℕ) : ZMod n) - ((j : ℕ) : ZMod n) :=
            ZMod.natCast_zmod_val _
          have hval : (((f : ℕ) : ZMod n) - ((d : ℕ) : ZMod n)).val = (j : ℕ) := by
            rw [hdcast, sub_sub_cancel, ZMod.val_natCast, Nat.mod_eq_of_lt j.isLt]
          exact Fin.ext hval
        have hd1 : 1 ≤ d := by
          by_contra hd0
          have hdz : d = 0 := by omega
          rw [hdz, gsrcShiftBack_zero] at hback
          exact hjf hback.symm
        by_cases hdma : d ≤ m + a - 1
        · exact hback ▸ gsrcShiftBack_mem_gsrcRepairHelpers f hd1 hdma
        · have hfwd : gsrcShiftFwd f (n - d) = j := by
            rw [gsrcShiftFwd_sub_eq_gsrcShiftBack f hdn.le, hback]
          exact hfwd ▸ gsrcShiftFwd_mem_gsrcRepairHelpers f (by omega) (by omega)
    rw [heq, Finset.card_erase_of_mem (Finset.mem_univ f), Finset.card_univ, Fintype.card_fin]
    omega

/-- `Set.ncard` version of `card_gsrcRepairHelpers`. -/
theorem ncard_gsrcRepairHelpers {n m a : ℕ} [NeZero n]
    (hm : 1 ≤ m) (ha : 1 ≤ a) (hma : m + a ≤ n) (f : Fin n) :
    ((gsrcRepairHelpers n m a f : Set (Fin n))).ncard = min (2 * m + a - 1) (n - 1) := by
  rw [Set.ncard_coe_finset, card_gsrcRepairHelpers hm ha hma f]

end HelperLocality

/-! ### Downloaded coordinate sets and per-helper bandwidth profile -/

section DownloadCoordinates

private def gsrcRepairCoordMap (n m a : ℕ) [NeZero n] (ha : 1 ≤ a) (f : Fin n) :
    (Fin m × Fin m) ⊕ (Fin a × Fin m) → Fin n × Fin (m + a)
  | Sum.inl (t, s) =>
      if s = t then
        (gsrcShiftFwd f ((t : ℕ) + 1), Fin.natAdd m ⟨0, ha⟩)
      else
        (gsrcShiftBack (gsrcShiftFwd f ((t : ℕ) + 1)) ((s : ℕ) + 1), Fin.castAdd a s)
  | Sum.inr (i, s) =>
      (gsrcShiftBack f ((s : ℕ) + 1 + (i : ℕ)), Fin.castAdd a s)

private lemma natAdd_ne_castAdd {m a : ℕ} (i : Fin a) (s : Fin m) :
    Fin.natAdd m i ≠ Fin.castAdd a s := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
  omega

private lemma gsrcShiftBack_gsrcShiftFwd_ne_gsrcShiftBack {n m a : ℕ} [NeZero n]
    (hma : m + a ≤ n) (f : Fin n) (t : Fin m) (i : Fin a) (s : Fin m) :
    gsrcShiftBack (gsrcShiftFwd f ((t : ℕ) + 1)) ((s : ℕ) + 1) ≠
      gsrcShiftBack f ((s : ℕ) + 1 + (i : ℕ)) := by
  intro h
  have h1 := congrArg (fun x ↦ gsrcShiftFwd x ((s : ℕ) + 1)) h
  rw [gsrcShiftFwd_gsrcShiftBack] at h1
  have hadd : (s : ℕ) + 1 + (i : ℕ) = (i : ℕ) + ((s : ℕ) + 1) := by omega
  rw [hadd, gsrcShiftBack_add, gsrcShiftFwd_gsrcShiftBack] at h1
  by_cases hi0 : (i : ℕ) = 0
  · rw [hi0, gsrcShiftBack_zero] at h1
    exact gsrcShiftFwd_ne_self (by omega) (by omega) h1
  · exact gsrcShiftFwd_ne_gsrcShiftBack (by omega) (by omega) (by omega) h1

private lemma gsrcRepairCoordMap_injective {n m a : ℕ} [NeZero n]
    (ha : 1 ≤ a) (hma : m + a ≤ n) (f : Fin n) :
    Function.Injective (gsrcRepairCoordMap n m a ha f) := by
  rintro (⟨t₁, s₁⟩ | ⟨i₁, s₁⟩) (⟨t₂, s₂⟩ | ⟨i₂, s₂⟩) h
  · simp only [gsrcRepairCoordMap] at h
    split_ifs at h with h1 h2 h2
    · subst s₁ s₂
      have hf := congrArg Prod.fst h
      have ht : (t₁ : ℕ) + 1 = (t₂ : ℕ) + 1 :=
        (gsrcShiftFwd_eq_iff_of_lt f (by omega) (by omega)).mp hf
      obtain rfl : t₁ = t₂ := Fin.ext (by omega)
      rfl
    · exact absurd (congrArg Prod.snd h) (natAdd_ne_castAdd ⟨0, ha⟩ s₂)
    · exact absurd (congrArg Prod.snd h).symm (natAdd_ne_castAdd ⟨0, ha⟩ s₁)
    · have hs : s₁ = s₂ := Fin.castAdd_injective m a (congrArg Prod.snd h)
      subst hs
      have hf := congrArg (fun p ↦ gsrcShiftFwd p.1 ((s₁ : ℕ) + 1)) h
      simp only [gsrcShiftFwd_gsrcShiftBack] at hf
      have ht : (t₁ : ℕ) + 1 = (t₂ : ℕ) + 1 :=
        (gsrcShiftFwd_eq_iff_of_lt f (by omega) (by omega)).mp hf
      obtain rfl : t₁ = t₂ := Fin.ext (by omega)
      rfl
  · simp only [gsrcRepairCoordMap] at h
    split_ifs at h with h1
    · exact absurd (congrArg Prod.snd h) (natAdd_ne_castAdd ⟨0, ha⟩ s₂)
    · have hs : s₁ = s₂ := Fin.castAdd_injective m a (congrArg Prod.snd h)
      subst hs
      exact absurd (congrArg Prod.fst h)
        (gsrcShiftBack_gsrcShiftFwd_ne_gsrcShiftBack hma f t₁ i₂ s₁)
  · simp only [gsrcRepairCoordMap] at h
    split_ifs at h with h2
    · exact absurd (congrArg Prod.snd h).symm (natAdd_ne_castAdd ⟨0, ha⟩ s₁)
    · have hs : s₁ = s₂ := Fin.castAdd_injective m a (congrArg Prod.snd h)
      subst hs
      exact absurd (congrArg Prod.fst h).symm
        (gsrcShiftBack_gsrcShiftFwd_ne_gsrcShiftBack hma f t₂ i₁ s₁)
  · simp only [gsrcRepairCoordMap, Prod.mk.injEq] at h
    obtain ⟨hf, hs⟩ := h
    obtain rfl : s₁ = s₂ := Fin.castAdd_injective m a hs
    have hi : (s₁ : ℕ) + 1 + (i₁ : ℕ) = (s₁ : ℕ) + 1 + (i₂ : ℕ) :=
      (gsrcShiftBack_eq_iff_of_lt f (by omega) (by omega)).mp hf
    obtain rfl : i₁ = i₂ := Fin.ext (by omega)
    rfl

private lemma gsrcShiftBack_gsrcShiftFwd_mem_gsrcRepairHelpers {n m a : ℕ} [NeZero n]
    (f : Fin n) {t s : Fin m} (hst : s ≠ t) :
    gsrcShiftBack (gsrcShiftFwd f ((t : ℕ) + 1)) ((s : ℕ) + 1) ∈ gsrcRepairHelpers n m a f := by
  have hne : (s : ℕ) ≠ (t : ℕ) := Fin.val_ne_of_ne hst
  by_cases hlt : (s : ℕ) < (t : ℕ)
  · have hstep : (t : ℕ) + 1 = ((s : ℕ) + 1) + ((t : ℕ) - (s : ℕ)) := by omega
    rw [hstep, gsrcShiftFwd_add, gsrcShiftFwd_comm_back, gsrcShiftBack_gsrcShiftFwd]
    exact gsrcShiftFwd_mem_gsrcRepairHelpers f (by omega) (by omega)
  · have hstep : (s : ℕ) + 1 = ((t : ℕ) + 1) + ((s : ℕ) - (t : ℕ)) := by omega
    rw [hstep, gsrcShiftBack_add, gsrcShiftBack_gsrcShiftFwd]
    exact gsrcShiftBack_mem_gsrcRepairHelpers f (by omega) (by omega)

private lemma gsrcRepairCoordMap_fst_mem {n m a : ℕ} [NeZero n]
    (ha : 1 ≤ a) (f : Fin n) (x : (Fin m × Fin m) ⊕ (Fin a × Fin m)) :
    (gsrcRepairCoordMap n m a ha f x).1 ∈ gsrcRepairHelpers n m a f := by
  rcases x with ⟨t, s⟩ | ⟨i, s⟩
  · simp only [gsrcRepairCoordMap]
    split_ifs with hst
    · exact gsrcShiftFwd_mem_gsrcRepairHelpers f (by omega) (by omega)
    · exact gsrcShiftBack_gsrcShiftFwd_mem_gsrcRepairHelpers f hst
  · simp only [gsrcRepairCoordMap]
    exact gsrcShiftBack_mem_gsrcRepairHelpers f (by omega) (by omega)

/-- The finite set of `(node, column)` coordinates in `Fin n × Fin (m + a)` downloaded by the
Section 2.5 repair scheme to reconstruct node `f`. -/
def gsrcRepairDownloadCoords (n m a : ℕ) [NeZero n] (f : Fin n) :
    Finset (Fin n × Fin (m + a)) :=
  if ha : 1 ≤ a then Finset.univ.image (gsrcRepairCoordMap n m a ha f) else ∅

private lemma mem_gsrcRepairDownloadCoords_of_coordMap {n m a : ℕ} [NeZero n]
    (ha : 1 ≤ a) (f : Fin n) (x : (Fin m × Fin m) ⊕ (Fin a × Fin m)) :
    gsrcRepairCoordMap n m a ha f x ∈ gsrcRepairDownloadCoords n m a f := by
  simp only [gsrcRepairDownloadCoords, ha, ↓reduceDIte]
  exact Finset.mem_image_of_mem _ (Finset.mem_univ x)

/-- Exactly `m * (m + a)` distinct array entries are downloaded to repair node `f`. -/
theorem card_gsrcRepairDownloadCoords {n m a : ℕ} [NeZero n]
    (ha : 1 ≤ a) (hma : m + a ≤ n) (f : Fin n) :
    (gsrcRepairDownloadCoords n m a f).card = m * (m + a) := by
  simp only [gsrcRepairDownloadCoords, ha, ↓reduceDIte]
  rw [Finset.card_image_of_injective _ (gsrcRepairCoordMap_injective ha hma f),
    Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]
  ring

/-- Every coordinate in `gsrcRepairDownloadCoords n m a f` belongs to a helper node in
`gsrcRepairHelpers n m a f`. -/
theorem fst_mem_gsrcRepairHelpers_of_mem_gsrcRepairDownloadCoords {n m a : ℕ} [NeZero n]
    {f : Fin n} {p : Fin n × Fin (m + a)} (hp : p ∈ gsrcRepairDownloadCoords n m a f) :
    p.1 ∈ gsrcRepairHelpers n m a f := by
  rw [gsrcRepairDownloadCoords] at hp
  split_ifs at hp with ha
  · rcases Finset.mem_image.mp hp with ⟨x, _, rfl⟩
    exact gsrcRepairCoordMap_fst_mem ha f x
  · simp at hp

/-- The set of subpacket column indices in `Fin (m + a)` requested from node `v` when repairing
failed node `f`. -/
@[expose] def gsrcRepairCols (n m a : ℕ) [NeZero n] (f v : Fin n) : Finset (Fin (m + a)) :=
  Finset.univ.filter fun col : Fin (m + a) ↦ (v, col) ∈ gsrcRepairDownloadCoords n m a f

/-- Defining formula for `gsrcRepairCols`. -/
theorem gsrcRepairCols_def (n m a : ℕ) [NeZero n] (f v : Fin n) :
    gsrcRepairCols n m a f v =
      Finset.univ.filter fun col : Fin (m + a) ↦ (v, col) ∈ gsrcRepairDownloadCoords n m a f :=
  rfl

/-- Membership characterization for `gsrcRepairCols`. -/
@[simp, grind =]
theorem mem_gsrcRepairCols_iff {n m a : ℕ} [NeZero n] {f v : Fin n} {col : Fin (m + a)} :
    col ∈ gsrcRepairCols n m a f v ↔ (v, col) ∈ gsrcRepairDownloadCoords n m a f := by
  simp [gsrcRepairCols_def]

/-- Number of symbols `β(v)` downloaded from helper node `v ∈ gsrcRepairHelpers n m a f` to repair
node `f`. -/
@[expose] def gsrcRepairBeta (n m a : ℕ) [NeZero n] (f : Fin n)
    (v : (gsrcRepairHelpers n m a f : Set (Fin n))) : ℕ :=
  (gsrcRepairCols n m a f v.1).card

/-- Defining formula for `gsrcRepairBeta`. -/
theorem gsrcRepairBeta_def (n m a : ℕ) [NeZero n] (f : Fin n)
    (v : (gsrcRepairHelpers n m a f : Set (Fin n))) :
    gsrcRepairBeta n m a f v = (gsrcRepairCols n m a f v.1).card :=
  rfl

/-- Each helper node sends at most the `m + a` symbols stored in its column. -/
theorem gsrcRepairBeta_le (n m a : ℕ) [NeZero n] (f : Fin n)
    (v : (gsrcRepairHelpers n m a f : Set (Fin n))) :
    gsrcRepairBeta n m a f v ≤ m + a := by
  rw [gsrcRepairBeta_def]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin (m + a))

/-- The per-helper downloads sum to the single-node repair bandwidth `m * (m + a)`. -/
theorem sum_gsrcRepairBeta {n m a : ℕ} [NeZero n]
    (ha : 1 ≤ a) (hma : m + a ≤ n) (f : Fin n) :
    ∑ v : (gsrcRepairHelpers n m a f : Set (Fin n)), gsrcRepairBeta n m a f v = m * (m + a) := by
  have hpart : gsrcRepairDownloadCoords n m a f =
      (gsrcRepairHelpers n m a f).biUnion
        (fun v ↦ (gsrcRepairCols n m a f v).image fun col ↦ (v, col)) := by
    ext ⟨v, col⟩
    simp only [Finset.mem_biUnion, Finset.mem_image, mem_gsrcRepairCols_iff, Prod.mk.injEq,
      exists_eq_right_right]
    exact ⟨fun hp ↦ ⟨fst_mem_gsrcRepairHelpers_of_mem_gsrcRepairDownloadCoords hp, hp⟩,
      fun ⟨_, hp⟩ ↦ hp⟩
  have hdisj : Set.PairwiseDisjoint (gsrcRepairHelpers n m a f : Set (Fin n))
      (fun v ↦ (gsrcRepairCols n m a f v).image fun col ↦ (v, col)) := by
    intro v₁ _ v₂ _ hne
    change Disjoint ((gsrcRepairCols n m a f v₁).image fun col ↦ (v₁, col))
      ((gsrcRepairCols n m a f v₂).image fun col ↦ (v₂, col))
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    rcases Finset.mem_image.mp hp₁ with ⟨c₁, _, rfl⟩
    rcases Finset.mem_image.mp hp₂ with ⟨c₂, _, hEq⟩
    exact hne (congrArg Prod.fst hEq).symm
  have hcard_eq : (gsrcRepairDownloadCoords n m a f).card =
      ∑ v ∈ gsrcRepairHelpers n m a f, (gsrcRepairCols n m a f v).card := by
    rw [hpart, Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    exact Finset.card_image_of_injective _ fun _ _ h ↦ congrArg Prod.snd h
  rw [← card_gsrcRepairDownloadCoords ha hma f, hcard_eq]
  simp only [gsrcRepairBeta_def]
  exact Finset.sum_coe_sort (gsrcRepairHelpers n m a f)
    (fun v ↦ (gsrcRepairCols n m a f v).card)

end DownloadCoordinates

/-! ### Linear exact-repair maps and Theorem 10 -/

section Theorem10

/-- Explicit `F`-linear helper encoder at helper node `v` projecting onto the requested column
coordinates `gsrcRepairCols n m a f v.1`. -/
noncomputable def gsrcRepairHelperMap {F : Type*} [Semiring F] (n m a : ℕ) [NeZero n]
    (f : Fin n) (v : (gsrcRepairHelpers n m a f : Set (Fin n))) :
    (Fin (m + a) → F) →ₗ[F] (Fin (gsrcRepairBeta n m a f v) → F) where
  toFun row k := row ((gsrcRepairCols n m a f v.1).equivFin.symm k).1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def gsrcRepairReadCoord {F : Type*} [Semiring F] (n m a : ℕ) [NeZero n]
    (f : Fin n) (p : Fin n × Fin (m + a)) (hp : p ∈ gsrcRepairDownloadCoords n m a f) :
    (∀ v : (gsrcRepairHelpers n m a f : Set (Fin n)),
      Fin (gsrcRepairBeta n m a f v) → F) →ₗ[F] F where
  toFun msg :=
    msg ⟨p.1, fst_mem_gsrcRepairHelpers_of_mem_gsrcRepairDownloadCoords hp⟩
      ((gsrcRepairCols n m a f p.1).equivFin ⟨p.2, mem_gsrcRepairCols_iff.mpr hp⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma gsrcRepairReadCoord_apply_helper {F : Type*} [Semiring F] (n m a : ℕ) [NeZero n]
    (f : Fin n) (p : Fin n × Fin (m + a)) (hp : p ∈ gsrcRepairDownloadCoords n m a f)
    (c : Fin n → (Fin (m + a) → F)) :
    gsrcRepairReadCoord n m a f p hp
      (fun v ↦ gsrcRepairHelperMap n m a f v (c v.1)) = c p.1 p.2 := by
  simp only [gsrcRepairReadCoord, gsrcRepairHelperMap, LinearMap.coe_mk, AddHom.coe_mk,
    Equiv.symm_apply_apply]

private noncomputable def gsrcRepairRecoverFun {F : Type*} [CommRing F] (n m a : ℕ) [NeZero n]
    (ha : 1 ≤ a) (f : Fin n) (α : F)
    (msg : ∀ v : (gsrcRepairHelpers n m a f : Set (Fin n)),
      Fin (gsrcRepairBeta n m a f v) → F) : Fin (m + a) → F :=
  Fin.addCases
    (fun t : Fin m ↦
      gsrcRepairReadCoord n m a f
          (gsrcShiftFwd f ((t : ℕ) + 1), Fin.natAdd m ⟨0, ha⟩)
          (by
            have h := mem_gsrcRepairDownloadCoords_of_coordMap ha f (Sum.inl (t, t))
            simpa [gsrcRepairCoordMap] using h) msg -
        ∑ s ∈ (Finset.univ.erase t).attach,
          gsrcRepairReadCoord n m a f
            (gsrcShiftBack (gsrcShiftFwd f ((t : ℕ) + 1)) ((s.1 : ℕ) + 1), Fin.castAdd a s.1)
            (by
              have hst : s.1 ≠ t := (Finset.mem_erase.mp s.2).1
              have h := mem_gsrcRepairDownloadCoords_of_coordMap ha f (Sum.inl (t, s.1))
              simpa [gsrcRepairCoordMap, hst] using h) msg)
    (fun i : Fin a ↦
      ∑ s : Fin m, α ^ ((i : ℕ) * (s : ℕ)) *
        gsrcRepairReadCoord n m a f
          (gsrcShiftBack f ((s : ℕ) + 1 + (i : ℕ)), Fin.castAdd a s)
          (by
            have h := mem_gsrcRepairDownloadCoords_of_coordMap ha f (Sum.inr (i, s))
            simpa [gsrcRepairCoordMap] using h) msg)

/-- Explicit `F`-linear recovery map reconstructing the `m + a` symbols of failed node `f` from
the messages downloaded from `gsrcRepairHelpers n m a f`. -/
noncomputable def gsrcRepairRecoverMap {F : Type*} [CommRing F] (n m a : ℕ) [NeZero n]
    (ha : 1 ≤ a) (f : Fin n) (α : F) :
    (∀ v : (gsrcRepairHelpers n m a f : Set (Fin n)),
      Fin (gsrcRepairBeta n m a f v) → F) →ₗ[F] (Fin (m + a) → F) where
  toFun := gsrcRepairRecoverFun n m a ha f α
  map_add' msg₁ msg₂ := by
    ext col
    simp only [gsrcRepairRecoverFun, Pi.add_apply]
    refine Fin.addCases (fun t ↦ ?_) (fun i ↦ ?_) col
    · simp only [Fin.addCases_left, map_add, Finset.sum_add_distrib]
      abel
    · simp only [Fin.addCases_right, map_add, mul_add, Finset.sum_add_distrib]
  map_smul' r msg := by
    ext col
    simp only [gsrcRepairRecoverFun, Pi.smul_apply, RingHom.id_apply]
    refine Fin.addCases (fun t ↦ ?_) (fun i ↦ ?_) col
    · simp only [Fin.addCases_left, map_smul, smul_eq_mul, Finset.mul_sum, mul_sub]
    · simp only [Fin.addCases_right, map_smul, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      ring

/-- Correctness of `gsrcRepairRecoverMap` on every codeword of `gsrcArrayCode C_col α`. -/
theorem gsrcRepairRecoverMap_apply_helper {F : Type*} [Field F] {n m a : ℕ} [NeZero n]
    (ha : 1 ≤ a) (f : Fin n) (C_col : LinearCode F (Fin n)) (α : F)
    {c : Fin n → (Fin (m + a) → F)} (hc : c ∈ gsrcArrayCode (m := m) (a := a) C_col α) :
    gsrcRepairRecoverMap n m a ha f α
      (fun v ↦ gsrcRepairHelperMap n m a f v (c v.1)) = c f := by
  ext col
  simp only [gsrcRepairRecoverMap, LinearMap.coe_mk, AddHom.coe_mk, gsrcRepairRecoverFun]
  refine Fin.addCases (fun t ↦ ?_) (fun i ↦ ?_) col
  · simp only [Fin.addCases_left, gsrcRepairReadCoord_apply_helper]
    rw [Finset.sum_attach (Finset.univ.erase t)
      (fun s ↦ c (gsrcShiftBack (gsrcShiftFwd f ((t : ℕ) + 1)) ((s : ℕ) + 1))
        (Fin.castAdd a s))]
    have hpar := mem_gsrcArrayCode_parity hc (gsrcShiftFwd f ((t : ℕ) + 1)) ⟨0, ha⟩
    simp only [zero_mul, pow_zero, one_mul] at hpar
    rw [hpar, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ t),
      gsrcShiftBack_gsrcShiftFwd]
    abel
  · simp only [Fin.addCases_right, gsrcRepairReadCoord_apply_helper]
    exact (mem_gsrcArrayCode_parity hc f i).symm

/-- **Theorem 10 (`\label{th10}`, linear exact repair)**: Every single erased node `f` of an
`(n, k, m, a)`-GSRC is linearly repairable from `gsrcRepairHelpers n m a f` with download
profile `gsrcRepairBeta n m a f`. -/
theorem theorem10_hasLinearRepair {F : Type*} [Field F] {n m a : ℕ} [NeZero n]
    (hm : 1 ≤ m) (ha : 1 ≤ a) (hma : m + a ≤ n)
    (C_col : LinearCode F (Fin n)) (α : F) (f : Fin n) :
    HasLinearRepair (gsrcArrayCode (m := m) (a := a) C_col α) f
      (gsrcRepairHelpers n m a f : Set (Fin n)) (gsrcRepairBeta n m a f) :=
  ⟨self_notMem_gsrcRepairHelpers hm ha hma f,
    gsrcRepairHelperMap n m a f,
    gsrcRepairRecoverMap n m a ha f α,
    fun _ hc ↦ gsrcRepairRecoverMap_apply_helper ha f C_col α hc⟩

/-- Rational average repair bandwidth ratio `(∑_f ∑_{v ∈ D(f)} β(v)) / (n * k * m)` from
Section 2.5. -/
noncomputable def gsrcAvgRepairBandwidthRatioRat (n k m a : ℕ) [NeZero n] : ℚ :=
  ((∑ f : Fin n,
      ∑ v : (gsrcRepairHelpers n m a f : Set (Fin n)), gsrcRepairBeta n m a f v : ℕ) : ℚ) /
    ((n * (k * m) : ℕ) : ℚ)

/-- Real-valued average repair bandwidth ratio `(∑_f ∑_{v ∈ D(f)} β(v)) / (n * k * m)` from
Section 2.5. -/
noncomputable def gsrcAvgRepairBandwidthRatio (n k m a : ℕ) [NeZero n] : ℝ :=
  ((∑ f : Fin n,
      ∑ v : (gsrcRepairHelpers n m a f : Set (Fin n)), gsrcRepairBeta n m a f v : ℕ) : ℝ) /
    ((n * (k * m) : ℕ) : ℝ)

/-- **Theorem 10 (`\label{th10}`, rational average repair bandwidth ratio)**: For `1 ≤ k`,
`1 ≤ m`, `1 ≤ a`, and `m + a ≤ n`, the average repair bandwidth ratio over `ℚ` equals
`(m + a) / k`. -/
theorem theorem10_avg_bandwidth_ratio_rat {n k m a : ℕ} [NeZero n]
    (hk : 1 ≤ k) (hm : 1 ≤ m) (ha : 1 ≤ a) (hma : m + a ≤ n) :
    gsrcAvgRepairBandwidthRatioRat n k m a = ((m + a : ℕ) : ℚ) / (k : ℚ) := by
  have hsum :
      (∑ f : Fin n,
        ∑ v : (gsrcRepairHelpers n m a f : Set (Fin n)), gsrcRepairBeta n m a f v) =
        n * (m * (m + a)) := by
    simp only [sum_gsrcRepairBeta ha hma, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
  rw [gsrcAvgRepairBandwidthRatioRat, hsum]
  have hn0 : ((n : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hm0 : ((m : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk0 : ((k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast
  field_simp [hn0, hm0, hk0]

/-- **Theorem 10 (`\label{th10}`, real average repair bandwidth ratio)**: For `1 ≤ k`, `1 ≤ m`,
`1 ≤ a`, and `m + a ≤ n`, the average repair bandwidth ratio equals `(m + a) / k`. -/
theorem theorem10_avg_bandwidth_ratio {n k m a : ℕ} [NeZero n]
    (hk : 1 ≤ k) (hm : 1 ≤ m) (ha : 1 ≤ a) (hma : m + a ≤ n) :
    gsrcAvgRepairBandwidthRatio n k m a = ((m + a : ℕ) : ℝ) / (k : ℝ) := by
  have hrat := theorem10_avg_bandwidth_ratio_rat (n := n) hk hm ha hma
  have hcast := congrArg (Rat.cast : ℚ → ℝ) hrat
  simpa [gsrcAvgRepairBandwidthRatio, gsrcAvgRepairBandwidthRatioRat] using hcast

/-- **Theorem 10**: In an `(n, k, m, a)`-GSRC (`1 ≤ k`, `1 ≤ m`, `1 ≤ a`,
`m + a ≤ n`), every node `f` has repair locality `min (2 * m + a - 1) (n - 1)`, admits a
linear exact-repair scheme downloading at most `m + a` symbols per helper and `m * (m + a)`
symbols in total, and achieves average repair bandwidth ratio `(m + a) / k`. -/
theorem theorem10 {F : Type*} [Field F] {n k m a : ℕ} [NeZero n]
    (hk : 1 ≤ k) (hm : 1 ≤ m) (ha : 1 ≤ a) (hma : m + a ≤ n)
    (C_col : LinearCode F (Fin n)) (α : F) :
    (∀ f : Fin n,
      ((gsrcRepairHelpers n m a f : Set (Fin n))).ncard = min (2 * m + a - 1) (n - 1)) ∧
    (∀ f : Fin n,
      HasLinearRepair (gsrcArrayCode (m := m) (a := a) C_col α) f
        (gsrcRepairHelpers n m a f : Set (Fin n)) (gsrcRepairBeta n m a f) ∧
      (∀ v, gsrcRepairBeta n m a f v ≤ m + a) ∧
      (∑ v, gsrcRepairBeta n m a f v = m * (m + a))) ∧
    gsrcAvgRepairBandwidthRatioRat n k m a = ((m + a : ℕ) : ℚ) / (k : ℚ) ∧
    gsrcAvgRepairBandwidthRatio n k m a = ((m + a : ℕ) : ℝ) / (k : ℝ) :=
  ⟨fun f ↦ ncard_gsrcRepairHelpers hm ha hma f,
   fun f ↦ ⟨theorem10_hasLinearRepair hm ha hma C_col α f,
     gsrcRepairBeta_le n m a f,
     sum_gsrcRepairBeta ha hma f⟩,
   theorem10_avg_bandwidth_ratio_rat hk hm ha hma,
   theorem10_avg_bandwidth_ratio hk hm ha hma⟩

end Theorem10

/-! ### Section 2.5 `(18, 16, 4, 2)` concrete repair example -/

section Section25Example

/-- In the `(18, 16, 4, 2)`-GSRC example of Section 2.5, repairing node `f = 0` contacts
`min (2 * 4 + 2 - 1) (18 - 1) = 9` helper nodes. -/
theorem sec25_example_locality :
    ((gsrcRepairHelpers 18 4 2 (0 : Fin 18) : Set (Fin 18))).ncard = 9 := by
  rw [ncard_gsrcRepairHelpers (by omega) (by omega) (by omega)]
  norm_num

/-- In the `(18, 16, 4, 2)`-GSRC example of Section 2.5, repairing node `f = 0` downloads
`4 * (4 + 2) = 24` symbols in total. -/
theorem sec25_example_bandwidth :
    ∑ v : (gsrcRepairHelpers 18 4 2 (0 : Fin 18) : Set (Fin 18)),
      gsrcRepairBeta 18 4 2 (0 : Fin 18) v = 24 :=
  sum_gsrcRepairBeta (by omega) (by omega) 0

/-- Instantiation of `HasLinearRepair` on the `(18, 16, 4, 2)`-GSRC example at node `f = 0`. -/
theorem sec25_example_hasLinearRepair {F : Type*} [Field F]
    (C_col : LinearCode F (Fin 18)) (α : F) :
    HasLinearRepair (gsrcArrayCode (m := 4) (a := 2) C_col α) (0 : Fin 18)
      (gsrcRepairHelpers 18 4 2 (0 : Fin 18) : Set (Fin 18))
      (gsrcRepairBeta 18 4 2 (0 : Fin 18)) :=
  theorem10_hasLinearRepair (by omega) (by omega) (by omega) C_col α 0

/-- The average repair bandwidth ratio of the `(18, 16, 4, 2)`-GSRC example is `(4 + 2) / 16 =
3 / 8`. -/
theorem sec25_example_avg_bandwidth_ratio :
    gsrcAvgRepairBandwidthRatio 18 16 4 2 = (3 : ℝ) / 8 := by
  rw [theorem10_avg_bandwidth_ratio (by omega) (by omega) (by omega) (by omega)]
  norm_num

end Section25Example

end Papers.arxiv_2309_01963
