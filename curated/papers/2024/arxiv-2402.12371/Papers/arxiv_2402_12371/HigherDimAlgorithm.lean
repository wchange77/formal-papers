module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Gärtner, Fatime Rasiti, Patrick
   Schnider, "Computing Enclosing Depth", arXiv:2402.12371, https://arxiv.org/abs/2402.12371.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2402_12371.HigherDimRotation

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Higher-Dimensional $O(n^{d^2})$ Algorithm (`arXiv:2402.12371`, Theorem 2)

Candidate halfspace enumeration `ℋ`, `TimeM ℕ ℕ` algorithm `higherDimEnclosingDepthAlg`,
and proofs of exactness (`higherDimEnclosingDepthAlg_correct`) and $O(n^{d^2})$ runtime
(`higherDimEnclosingDepthAlg_time`, `higherDimEnclosingDepthAlg_time_le_pow_sq`,
`main.tex:266-275`).
-/

public section

namespace Papers.arxiv_2402_12371

open scoped BigOperators RealInnerProductSpace
open Cslib.Algorithms.Lean (TimeM)

section HigherDimAlgorithm

/-- Given `q` and a subset `T` of `ℝ^d`, returns the two opposite closed halfspaces defined by a
nonzero vector orthogonal to `span {x - q | x ∈ T}` (if one exists), or `[]` otherwise. -/
noncomputable def halfspacesFromSubset {d : ℕ} (q : EuclideanSpace ℝ (Fin d))
    (T : Finset (EuclideanSpace ℝ (Fin d))) : List (ClosedHalfspace d q) := by
  classical
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    Submodule.span ℝ ((fun x ↦ x - q) '' (T : Set _))
  exact if h : Wᗮ ≠ ⊥ then
    let v := (Submodule.exists_mem_ne_zero_of_ne_bot h).choose
    have hv : v ≠ 0 := (Submodule.exists_mem_ne_zero_of_ne_bot h).choose_spec.2
    [⟨v, hv⟩, ⟨-v, neg_ne_zero.mpr hv⟩]
  else []

/-- The candidate set `ℋ` of at most `2 * C(n, d - 1)` closed halfspaces defined by hyperplanes
through `q` and `d - 1` points of `S` (`main.tex:267`). -/
noncomputable def candidateHalfspaces (d : ℕ)
    (S : Finset (EuclideanSpace ℝ (Fin d))) (q : EuclideanSpace ℝ (Fin d)) :
    List (ClosedHalfspace d q) :=
  ((S.powersetCard (d - 1)).toList).flatMap (halfspacesFromSubset q)

theorem candidateHalfspaces_length_le (d : ℕ)
    (S : Finset (EuclideanSpace ℝ (Fin d))) (q : EuclideanSpace ℝ (Fin d)) :
    (candidateHalfspaces d S q).length ≤ 2 * Nat.choose S.card (d - 1) := by
  have hsub : ∀ T : Finset (EuclideanSpace ℝ (Fin d)), (halfspacesFromSubset q T).length ≤ 2 := by
    intro T; dsimp [halfspacesFromSubset]; split_ifs <;> simp
  have hflat : ∀ L : List (Finset (EuclideanSpace ℝ (Fin d))),
      (L.flatMap (halfspacesFromSubset q)).length ≤ 2 * L.length := by
    intro L
    induction L with
    | nil => simp
    | cons a as ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have := hsub a
      omega
  calc
    (candidateHalfspaces d S q).length
      ≤ 2 * ((S.powersetCard (d - 1)).toList).length := hflat _
    _ = 2 * Nat.choose S.card (d - 1) := by
      rw [Finset.length_toList, Finset.card_powersetCard]

/-- Under general position (`q ∉ S`), every closed halfspace with `d - 1` points of `S`
on its boundary has the exact same carrier as some halfspace in `candidateHalfspaces d S q`. -/
theorem exists_mem_candidateHalfspaces_carrier_eq {d : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin d))} {q : EuclideanSpace ℝ (Fin d)}
    (hgp : InGeneralPositionSet (insert q (S : Set (EuclideanSpace ℝ (Fin d)))))
    (hq : q ∉ S) {H : ClosedHalfspace d q} (hbdy : BoundaryContainsPoints H S) :
    ∃ H' ∈ candidateHalfspaces d S q, H'.carrier = H.carrier := by
  classical
  have hd : 1 ≤ d := by
    by_contra hlt
    have hd0 : d = 0 := by omega
    subst hd0
    exact H.normal_ne_zero (Subsingleton.elim _ _)
  rcases boundaryContainsPoints_iff.mp hbdy with ⟨T, hTS, hTcard, hTbdy⟩
  have hT_pow : T ∈ (S.powersetCard (d - 1)).toList := by
    rw [Finset.mem_toList, Finset.mem_powersetCard]
    exact ⟨hTS, hTcard⟩
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    Submodule.span ℝ ((fun x ↦ x - q) '' (T : Set _))
  have hH_orth : H.normal ∈ Wᗮ := by
    rw [Submodule.mem_orthogonal']
    intro u hu
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨x, hx, rfl⟩
      exact (ClosedHalfspace.mem_boundary_iff H).mp (hTbdy x hx)
    · simp
    · intro a b _ _ ha hb; rw [inner_add_right, ha, hb, add_zero]
    · intro c a _ ha; rw [inner_smul_right, ha, mul_zero]
  have hW_ne : Wᗮ ≠ ⊥ := fun hbot ↦ by
    rw [hbot, Submodule.mem_bot] at hH_orth
    exact H.normal_ne_zero hH_orth
  have hli_T : LinearIndependent ℝ (fun x : T ↦ x.1 - q) :=
    linearIndependent_sub_of_inGeneralPosition hgp hq
      (by rw [Fintype.card_coe, hTcard]; omega) (p := Subtype.val)
      (fun x ↦ Finset.mem_coe.mpr (hTS x.2)) Subtype.val_injective
  have hW_eq : W = Submodule.span ℝ (Set.range (fun x : T ↦ x.1 - q)) := by
    dsimp [W]; congr 1; ext y; simp
  have hW_dim : Module.finrank ℝ W = d - 1 := by
    rw [hW_eq, finrank_span_eq_card hli_T, Fintype.card_coe, hTcard]
  have hW_orth_dim : Module.finrank ℝ Wᗮ = 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal W
    rw [hW_dim, finrank_euclideanSpace_fin] at hsum; omega
  let v := (Submodule.exists_mem_ne_zero_of_ne_bot hW_ne).choose
  have hv_mem : v ∈ Wᗮ := (Submodule.exists_mem_ne_zero_of_ne_bot hW_ne).choose_spec.1
  have hv_ne : v ≠ 0 := (Submodule.exists_mem_ne_zero_of_ne_bot hW_ne).choose_spec.2
  -- Since `dim Wᗮ = 1` and `v ∈ Wᗮ` is nonzero, `H.normal = c • v` for some `c ≠ 0`!
  have hspan_v : Submodule.span ℝ ({⟨v, hv_mem⟩} : Set Wᗮ) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [finrank_span_singleton (show (⟨v, hv_mem⟩ : Wᗮ) ≠
      0 by intro h; exact hv_ne (congrArg Subtype.val h)),
      hW_orth_dim]
  have hmem_span : (⟨H.normal, hH_orth⟩ : Wᗮ) ∈ Submodule.span ℝ ({⟨v, hv_mem⟩} : Set Wᗮ) := by
    rw [hspan_v]; trivial
  rcases Submodule.mem_span_singleton.mp hmem_span with ⟨c, hc⟩
  have hc_eq : c • v = H.normal := congrArg Subtype.val hc
  have hc_ne : c ≠ 0 := fun h ↦ H.normal_ne_zero (by rw [← hc_eq, h, zero_smul])
  have hmem_list : ∀ H' ∈ halfspacesFromSubset q T, H' ∈ candidateHalfspaces d S q := fun H' hH' ↦
    List.mem_flatMap.mpr ⟨T, hT_pow, hH'⟩
  rcases lt_or_gt_of_ne hc_ne with hc_neg | hc_pos
  · refine ⟨⟨-v, neg_ne_zero.mpr hv_ne⟩, hmem_list _ ?_, ?_⟩
    · simp [halfspacesFromSubset, W, hW_ne, v]
    · have h1 := ClosedHalfspace.carrier_smul_pos (q := q)
        (⟨-v, neg_ne_zero.mpr hv_ne⟩ : ClosedHalfspace d q) (neg_pos.mpr hc_neg)
      rw [← h1]
      congr 1; apply ClosedHalfspace.ext
      change (-c) • (-v) = H.normal
      simp only [smul_neg, neg_smul, neg_neg, hc_eq]
  · refine ⟨⟨v, hv_ne⟩, hmem_list _ ?_, ?_⟩
    · simp [halfspacesFromSubset, W, hW_ne, v]
    · have h1 := ClosedHalfspace.carrier_smul_pos (q := q)
        (⟨v, hv_ne⟩ : ClosedHalfspace d q) hc_pos
      rw [← h1]
      congr 1; exact ClosedHalfspace.ext hc_eq

/-- Evaluate one `(d + 1)`-tuple of halfspaces `H` in `TimeM ℕ ℕ` (`main.tex:267`):
checks if `⋂ i, (H i).carrier = {q}` (cost `1`), and if so counts `|S ∩ ⋂_{j ≠ i} H_j|` for each
`i` (cost `S.card`) and returns their minimum. -/
noncomputable def evalHalfspaceTupleM {d : ℕ}
    (S : Finset (EuclideanSpace ℝ (Fin d))) (q : EuclideanSpace ℝ (Fin d))
    (H : Fin (d + 1) → ClosedHalfspace d q) : TimeM ℕ ℕ := by
  classical
  exact do
    TimeM.tick 1
    if (⋂ i, (H i).carrier) = {q} then
      TimeM.tick S.card
      let counts : Fin (d + 1) → ℕ :=
        fun i ↦ (S.filter (fun x ↦ ∀ j ≠ i, x ∈ (H j).carrier)).card
      pure ((Finset.univ : Finset (Fin (d + 1))).inf' Finset.univ_nonempty counts)
    else
      pure 0

private theorem evalHalfspaceTupleM_time {d : ℕ}
    (S : Finset (EuclideanSpace ℝ (Fin d))) (q : EuclideanSpace ℝ (Fin d))
    (H : Fin (d + 1) → ClosedHalfspace d q) :
    (evalHalfspaceTupleM S q H).time ≤ S.card + 1 := by
  classical
  dsimp [evalHalfspaceTupleM]
  split_ifs
  · simp; omega
  · simp

/-- Iterate over all `m`-tuples drawn from a list `L` in `TimeM ℕ ℕ`, returning the maximum value
computed by `f`. -/
noncomputable def maxOverTuplesM {α : Type*} (L : List α) :
    (m : ℕ) → ((Fin m → α) → TimeM ℕ ℕ) → TimeM ℕ ℕ
  | 0, f => f Fin.elim0
  | m + 1, f =>
    let rec go : List α → TimeM ℕ ℕ
      | [] => pure 0
      | x :: xs => do
        let a ← maxOverTuplesM L m (fun g ↦ f (Fin.cons x g))
        let b ← go xs
        pure (max a b)
    go L

private theorem maxOverTuplesM_time_le {α : Type*} (L : List α) :
    ∀ (m : ℕ) (f : (Fin m → α) → TimeM ℕ ℕ) (T : ℕ),
      (∀ g, (f g).time ≤ T) → (maxOverTuplesM L m f).time ≤ L.length ^ m * T
  | 0, f, T, hf => by simpa [maxOverTuplesM] using hf Fin.elim0
  | m + 1, f, T, hf => by
    have hgo : ∀ xs : List α,
        (maxOverTuplesM.go L m f xs).time ≤ xs.length * (L.length ^ m * T) := by
      intro xs
      induction xs with
      | nil => simp [maxOverTuplesM.go]
      | cons x xs ih =>
        simp only [maxOverTuplesM.go, TimeM.time_bind, TimeM.time_pure, add_zero, List.length_cons]
        have h1 := maxOverTuplesM_time_le L m (fun g ↦ f (Fin.cons x g)) T (fun g ↦ hf _)
        calc
          (maxOverTuplesM L m (fun g ↦ f (Fin.cons x g))).time + (maxOverTuplesM.go L m f xs).time
            ≤ L.length ^ m * T + xs.length * (L.length ^ m * T) := Nat.add_le_add h1 ih
          _ = (xs.length + 1) * (L.length ^ m * T) := by ring
    calc
      (maxOverTuplesM L (m + 1) f).time = (maxOverTuplesM.go L m f L).time := by
        rw [maxOverTuplesM]
      _ ≤ L.length * (L.length ^ m * T) := hgo L
      _ = L.length ^ (m + 1) * T := by rw [pow_succ', mul_assoc]

private theorem maxOverTuplesM_le_ret {α : Type*} (L : List α) :
    ∀ (m : ℕ) (f : (Fin m → α) → TimeM ℕ ℕ) (g : Fin m → α),
      (∀ i, g i ∈ L) → (f g).ret ≤ (maxOverTuplesM L m f).ret
  | 0, f, g, _ => by
    have : g = Fin.elim0 := funext fun i ↦ i.elim0
    rw [this]; simp [maxOverTuplesM]
  | m + 1, f, g, hg => by
    have hgo : ∀ xs : List α, g 0 ∈ xs →
        (f g).ret ≤ (maxOverTuplesM.go L m f xs).ret := by
      intro xs
      induction xs with
      | nil => intro h; cases h
      | cons x xs ih =>
        intro hmem
        simp only [maxOverTuplesM.go, TimeM.ret_bind, TimeM.ret_pure]
        rcases List.mem_cons.mp hmem with rfl | htail
        · refine le_trans ?_ (le_max_left _ _)
          have hcons : Fin.cons (g 0) (fun i ↦ g i.succ) = g := by
            funext i; refine Fin.cases rfl (fun _ ↦ rfl) i
          have hrec := maxOverTuplesM_le_ret L m (fun h ↦ f (Fin.cons (g 0) h))
            (fun i ↦ g i.succ) (fun i ↦ hg i.succ)
          simpa [hcons] using hrec
        · exact le_trans (ih htail) (le_max_right _ _)
    simpa [maxOverTuplesM] using hgo L (hg 0)

private theorem maxOverTuplesM_ret_eq_zero_or_exists {α : Type*} (L : List α) :
    ∀ (m : ℕ) (f : (Fin m → α) → TimeM ℕ ℕ),
      (maxOverTuplesM L m f).ret = 0 ∨
        ∃ g : Fin m → α, (∀ i, g i ∈ L) ∧ (f g).ret = (maxOverTuplesM L m f).ret
  | 0, f => Or.inr ⟨Fin.elim0, fun i ↦ i.elim0, by simp [maxOverTuplesM]⟩
  | m + 1, f => by
    have hgo : ∀ xs : List α, (∀ x ∈ xs, x ∈ L) →
        (maxOverTuplesM.go L m f xs).ret = 0 ∨
          ∃ g : Fin (m + 1) → α, (∀ i, g i ∈ L) ∧ (f g).ret = (maxOverTuplesM.go L m f xs).ret := by
      intro xs hxs
      induction xs with
      | nil => left; simp [maxOverTuplesM.go]
      | cons x xs ih =>
        simp only [maxOverTuplesM.go, TimeM.ret_bind, TimeM.ret_pure]
        rcases le_total (maxOverTuplesM L m (fun g ↦ f (Fin.cons x g))).ret
            (maxOverTuplesM.go L m f xs).ret with hle | hge
        · rw [max_eq_right hle]
          exact ih (fun y hy ↦ hxs y (List.mem_cons_of_mem x hy))
        · rw [max_eq_left hge]
          rcases maxOverTuplesM_ret_eq_zero_or_exists L m (fun g ↦ f (Fin.cons x g)) with h0 | ⟨g,
            hg, hfg⟩
          · left; exact h0
          · right
            refine ⟨Fin.cons x g, fun i ↦ Fin.cases (hxs x List.mem_cons_self) hg i, hfg⟩
    simpa [maxOverTuplesM] using hgo L (fun _ h ↦ h)

/-- **Higher-Dimensional Algorithm (`main.tex:266-275`)**: Generates `ℋ = candidateHalfspaces d S q`
(at most `2 * C(n, d - 1)` halfspaces), enumerates all `(d + 1)`-tuples in `ℋ`, checks
`⋂ i, H_i = {q}` and counts `min_i |S ∩ ⋂_{j ≠ i} H_j|`, and returns the maximum encountered. -/
noncomputable def higherDimEnclosingDepthAlg (d : ℕ)
    (S : Finset (EuclideanSpace ℝ (Fin d))) (q : EuclideanSpace ℝ (Fin d)) : TimeM ℕ ℕ := do
  let Hlist := candidateHalfspaces d S q
  TimeM.tick Hlist.length
  maxOverTuplesM Hlist (d + 1) (evalHalfspaceTupleM S q)

/-- **Theorem 2 — Correctness (`main.tex:269-275`)**: For any finite point set `S ⊂ ℝ^d` and
any query point `q ∉ S` with `S ∪ {q}` in general position, `higherDimEnclosingDepthAlg d S q`
computes `enclosingDepth S q`. -/
theorem higherDimEnclosingDepthAlg_correct {d : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin d))} {q : EuclideanSpace ℝ (Fin d)}
    (hgp : InGeneralPositionSet (insert q (S : Set (EuclideanSpace ℝ (Fin d)))))
    (hq : q ∉ S) :
    (higherDimEnclosingDepthAlg d S q).ret = enclosingDepth S q := by
  classical
  let Hlist := candidateHalfspaces d S q
  have hret : (higherDimEnclosingDepthAlg d S q).ret =
      (maxOverTuplesM Hlist (d + 1) (evalHalfspaceTupleM S q)).ret := by
    simp [higherDimEnclosingDepthAlg, Hlist]
  rw [hret]
  apply le_antisymm
  · -- Upper bound: result `≤ enclosingDepth S q`.
    rcases maxOverTuplesM_ret_eq_zero_or_exists Hlist (d + 1) (evalHalfspaceTupleM S q) with
      h0 | ⟨H, _, hHeq⟩
    · rw [h0]; exact Nat.zero_le _
    · rw [← hHeq]
      dsimp only [evalHalfspaceTupleM]
      simp only [TimeM.ret_bind]
      split_ifs with hinter
      · simp only [TimeM.ret_bind, TimeM.ret_pure]
        let k := (Finset.univ : Finset (Fin (d + 1))).inf' Finset.univ_nonempty
          (fun i ↦ (S.filter (fun x ↦ ∀ j ≠ i, x ∈ (H j).carrier)).card)
        have henc := encloses_of_iInter_halfspaces_eq_singleton hq hinter
        have hex : ∀ i, ∃ Q ⊆ S.filter (fun x ↦ ∀ j ≠ i, x ∈ (H j).carrier), Q.card = k :=
          fun i ↦ Finset.exists_subset_card_eq (Finset.inf'_le _ (Finset.mem_univ i))
        choose P hPsub hPcard using hex
        rw [le_enclosingDepth_iff]
        exact ⟨P, fun i ↦ (hPsub i).trans (Finset.filter_subset _ S),
          kEncloses_iff.mpr ⟨henc.mono hPsub, hPcard⟩⟩
      · simp
  · -- Lower bound: `enclosingDepth S q ≤` result.
    rcases Nat.eq_zero_or_pos (enclosingDepth S q) with h0 | hpos
    · rw [h0]; exact Nat.zero_le _
    · obtain ⟨P, hPsub, hP⟩ := le_enclosingDepth_iff.mp (le_refl (enclosingDepth S q))
      rcases kEncloses_iff.mp hP with ⟨hP_e, hP_c⟩
      have hne : ∀ i, (P i).Nonempty := fun i ↦ Finset.card_pos.mp (by rw [hP_c i]; exact hpos)
      obtain ⟨H, hbdy, hinc, hinter⟩ :=
        (encloses_iff_exists_boundary_halfspaces hgp hq hPsub hne).mp hP_e
      have hcand : ∀ i, ∃ H' ∈ Hlist, H'.carrier = (H i).carrier := fun i ↦
        exists_mem_candidateHalfspaces_carrier_eq hgp hq (hbdy i)
      choose H' hH'mem hH'eq using hcand
      have hinter' : (⋂ i, (H' i).carrier) = {q} := by
        simpa [hH'eq] using hinter
      have hle_eval : enclosingDepth S q ≤ (evalHalfspaceTupleM S q H').ret := by
        dsimp only [evalHalfspaceTupleM]
        simp only [TimeM.ret_bind, hinter', ↓reduceIte, TimeM.ret_pure]
        refine Finset.le_inf' _ _ fun i _ ↦ ?_
        rw [← hP_c i]
        refine Finset.card_le_card fun x hx ↦ Finset.mem_filter.mpr ⟨hPsub i hx, fun j hji ↦ ?_⟩
        rw [hH'eq j]
        exact Set.mem_iInter.mp (Set.mem_iInter.mp (hinc i (Finset.mem_coe.mpr hx)) j) hji
      exact le_trans hle_eval (maxOverTuplesM_le_ret Hlist (d + 1) _ H' hH'mem)

/-- **Theorem 2 — Runtime (`main.tex:269-275`)**: Unconditionally for every dimension `d`, finite
point set `S ⊂ ℝ^d` of size `n`, and query point `q`, `higherDimEnclosingDepthAlg d S q` runs in
time `≤ 2 * n^(d - 1) + 2^(d + 1) * n^((d - 1) * (d + 1)) * (n + 1)`. -/
theorem higherDimEnclosingDepthAlg_time {d : ℕ}
    (S : Finset (EuclideanSpace ℝ (Fin d))) (q : EuclideanSpace ℝ (Fin d)) :
    (higherDimEnclosingDepthAlg d S q).time ≤
      2 * S.card ^ (d - 1) +
        2 ^ (d + 1) * S.card ^ ((d - 1) * (d + 1)) * (S.card + 1) := by
  dsimp only [higherDimEnclosingDepthAlg]
  simp only [TimeM.time_bind, TimeM.time_tick]
  let Hlist := candidateHalfspaces d S q
  have hlen : Hlist.length ≤ 2 * S.card ^ (d - 1) :=
    le_trans (candidateHalfspaces_length_le d S q)
      (Nat.mul_le_mul_left 2 (Nat.choose_le_pow S.card (d - 1)))
  have hpow : Hlist.length ^ (d + 1) ≤ 2 ^ (d + 1) * S.card ^ ((d - 1) * (d + 1)) := by
    calc
      Hlist.length ^ (d + 1) ≤ (2 * S.card ^ (d - 1)) ^ (d + 1) := Nat.pow_le_pow_left hlen (d + 1)
      _ = 2 ^ (d + 1) * (S.card ^ (d - 1)) ^ (d + 1) := mul_pow _ _ _
      _ = 2 ^ (d + 1) * S.card ^ ((d - 1) * (d + 1)) := by rw [← pow_mul]
  have hmax := maxOverTuplesM_time_le Hlist (d + 1) (evalHalfspaceTupleM S q) (S.card + 1)
    (evalHalfspaceTupleM_time S q)
  have h2 : Hlist.length ^ (d + 1) * (S.card + 1) ≤
      2 ^ (d + 1) * S.card ^ ((d - 1) * (d + 1)) * (S.card + 1) :=
    Nat.mul_le_mul_right (S.card + 1) hpow
  change Hlist.length + (maxOverTuplesM Hlist (d + 1) (evalHalfspaceTupleM S q)).time ≤ _
  omega

/-- Concrete `O(n^{d^2})` corollary for constant `d` and `1 ≤ S.card`:
`(higherDimEnclosingDepthAlg d S q).time ≤ (2 + 2 ^ (d + 2)) * S.card ^ (d ^ 2)`. -/
theorem higherDimEnclosingDepthAlg_time_le_pow_sq {d : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin d))} (hS : 1 ≤ S.card)
    (q : EuclideanSpace ℝ (Fin d)) :
    (higherDimEnclosingDepthAlg d S q).time ≤ (2 + 2 ^ (d + 2)) * S.card ^ (d ^ 2) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hle1 : S.card ≤ 1 := Finset.card_le_one.mpr fun _ _ _ _ ↦ Subsingleton.elim _ _
    have hcard1 : S.card = 1 := le_antisymm hle1 hS
    have hbase := higherDimEnclosingDepthAlg_time S q
    rw [hcard1] at hbase ⊢
    norm_num at hbase ⊢
    exact hbase
  have hexp : (d - 1) * (d + 1) + 1 = d ^ 2 := by
    zify [hd]; ring
  have hle_exp : d - 1 ≤ d ^ 2 := by
    have : d - 1 ≤ (d - 1) * (d + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos d)
    omega
  have hpow1 : S.card ^ (d - 1) ≤ S.card ^ (d ^ 2) := Nat.pow_le_pow_right hS hle_exp
  have hpow2 : S.card ^ ((d - 1) * (d + 1)) * (S.card + 1) ≤ 2 * S.card ^ (d ^ 2) := by
    have hS1 : S.card + 1 ≤ 2 * S.card := by omega
    calc
      S.card ^ ((d - 1) * (d + 1)) * (S.card + 1)
        ≤ S.card ^ ((d - 1) * (d + 1)) * (2 * S.card) := Nat.mul_le_mul_left _ hS1
      _ = 2 * (S.card ^ ((d - 1) * (d + 1)) * S.card) := by ring
      _ = 2 * S.card ^ ((d - 1) * (d + 1) + 1) := by rw [pow_succ]
      _ = 2 * S.card ^ (d ^ 2) := by rw [hexp]
  have hbase := higherDimEnclosingDepthAlg_time S q
  have h1 : 2 * S.card ^ (d - 1) ≤ 2 * S.card ^ (d ^ 2) := Nat.mul_le_mul_left 2 hpow1
  have h2 : 2 ^ (d + 1) * S.card ^ ((d - 1) * (d + 1)) * (S.card + 1) ≤
      2 ^ (d + 2) * S.card ^ (d ^ 2) := by
    calc
      2 ^ (d + 1) * S.card ^ ((d - 1) * (d + 1)) * (S.card + 1)
        = 2 ^ (d + 1) * (S.card ^ ((d - 1) * (d + 1)) * (S.card + 1)) := by ring
      _ ≤ 2 ^ (d + 1) * (2 * S.card ^ (d ^ 2)) := Nat.mul_le_mul_left _ hpow2
      _ = 2 ^ (d + 2) * S.card ^ (d ^ 2) := by rw [pow_succ]; ring
  calc
    (higherDimEnclosingDepthAlg d S q).time
      ≤ 2 * S.card ^ (d - 1) + 2 ^ (d + 1) * S.card ^ ((d - 1) * (d + 1)) * (S.card + 1) := hbase
    _ ≤ 2 * S.card ^ (d ^ 2) + 2 ^ (d + 2) * S.card ^ (d ^ 2) := Nat.add_le_add h1 h2
    _ = (2 + 2 ^ (d + 2)) * S.card ^ (d ^ 2) := by ring

end HigherDimAlgorithm

end Papers.arxiv_2402_12371
