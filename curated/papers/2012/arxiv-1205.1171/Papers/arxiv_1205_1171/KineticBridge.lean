module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey M. White, Kevin A. Wortman,
   "Divide-and-Conquer 3D Convex Hulls on the GPU", arXiv:1205.1171,
   https://arxiv.org/abs/1205.1171. Original paper copyright (c) 2012 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1205_1171.BottomUpGPU
public import Papers.arxiv_1205_1171.KineticHull

import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Piecewise-Constant Kinetic Movies, Chan's 6-Candidate Bridge Invariance, and Bottom-Up Equivalence

Formalizes the kinetic movie transition structure, Chan's 6-candidate local bridge invariance,
and exact top-down versus bottom-up divide-and-conquer equivalence (Section 2 `main.tex:64–66`
and Figure `time_calculations` `main.tex:170–184`) of Jeffrey M. White and Kevin A. Wortman,
*"Divide-and-Conquer 3D Convex Hulls on the GPU"* (`arXiv:1205.1171`).

## Main definitions

- `IsStrictLowerBridgeAt`: exact local tangent characterization of Chan's bridge `(u, v)` between
  two `x`-separated lower hulls via the 4 local neighbor conditions `t[2]..t[5]`.
- `topDownHullAt`, `lowerHullMovieMerge`, `bottomUpHullAt`: top-down recursive divide-and-conquer
  (`main.tex:64`) versus bottom-up movie-array divide-and-conquer (`main.tex:66`).

## Main results

- `lowerHullAt_constant_on_interval`: piecewise constancy of the kinetic movie between critical
  collinearity times `eventTime a b c`.
- `chan_bridge_no_internal_endpoint_deletion`: while `(u, v)` satisfies the local bridge
  conditions, neither `u` nor `v` can be deleted by an internal sub-hull event.
- `merge_of_strictLowerBridge`: exact formula `lowerHullAt (L ++ R) t = prefL ++ [u, v] ++ suffR`
  for a strict lower bridge.
- `chan_six_candidate_bridge_invariant`: Chan's 6-candidate kinetic next-event bridge invariance
  theorem showing the merged hull stays constant whenever none of the 2 internal or 4 local
  bridge candidate event times lies in `[t₀, t₁]`.
- `topDownHullAt_eq_lowerHullAt`, `bottomUpHullAt_eq_lowerHullAt`, and
  `bottomUpHullAt_eq_topDownHullAt`: exact 3-way equivalence between bottom-up GPU movie-array
  divide-and-conquer, top-down divide-and-conquer, and `lowerHullAt` (`main.tex:64–66`).
-/

public section

namespace Papers.arxiv_1205_1171

private lemma orient2D_sign_const_on_interval {a b c : Point3D} {t₁ t₂ t : ℝ}
    (ht₁ : t₁ ≤ t) (ht₂ : t ≤ t₂)
    (hno : orientXZ a b c ≠ 0 → eventTime a b c ∉ Set.Icc t₁ t₂) :
    (0 < orient2D (kineticProj t a) (kineticProj t b) (kineticProj t c) ↔
      0 < orient2D (kineticProj t₁ a) (kineticProj t₁ b) (kineticProj t₁ c)) ∧
    (0 ≤ orient2D (kineticProj t a) (kineticProj t b) (kineticProj t c) ↔
      0 ≤ orient2D (kineticProj t₁ a) (kineticProj t₁ b) (kineticProj t₁ c)) := by
  by_cases hxz : orientXZ a b c = 0
  · simp only [orient2D_kineticProj, hxz, mul_zero, add_zero, iff_self, and_self]
  · have hnot := hno hxz
    simp only [Set.mem_Icc, not_and_or, not_le] at hnot
    rcases lt_or_gt_of_ne hxz with hneg | hpos
    · have h1 := orient2D_kineticProj_pos_iff_of_orientXZ_neg hneg t
      have h2 := orient2D_kineticProj_pos_iff_of_orientXZ_neg hneg t₁
      have hne_t : orient2D (kineticProj t a) (kineticProj t b) (kineticProj t c) ≠ 0 := by
        intro hz
        have heq := (orient2D_kineticProj_eq_zero_iff hxz t).mp hz
        rcases hnot with h | h <;> linarith
      have hne_t1 : orient2D (kineticProj t₁ a) (kineticProj t₁ b) (kineticProj t₁ c) ≠ 0 := by
        intro hz
        have heq := (orient2D_kineticProj_eq_zero_iff hxz t₁).mp hz
        rcases hnot with h | h <;> linarith
      have hiff : 0 < orient2D (kineticProj t a) (kineticProj t b) (kineticProj t c) ↔
          0 < orient2D (kineticProj t₁ a) (kineticProj t₁ b) (kineticProj t₁ c) := by
        rw [h1, h2]
        rcases hnot with h | h <;> constructor <;> intro _ <;> linarith
      refine ⟨hiff, ?_⟩
      constructor
      · intro h; exact (hiff.mp (lt_of_le_of_ne h hne_t.symm)).le
      · intro h; exact (hiff.mpr (lt_of_le_of_ne h hne_t1.symm)).le
    · have h1 := orient2D_kineticProj_pos_iff_of_orientXZ_pos hpos t
      have h2 := orient2D_kineticProj_pos_iff_of_orientXZ_pos hpos t₁
      have hne_t : orient2D (kineticProj t a) (kineticProj t b) (kineticProj t c) ≠ 0 := by
        intro hz
        have heq := (orient2D_kineticProj_eq_zero_iff hxz t).mp hz
        rcases hnot with h | h <;> linarith
      have hne_t1 : orient2D (kineticProj t₁ a) (kineticProj t₁ b) (kineticProj t₁ c) ≠ 0 := by
        intro hz
        have heq := (orient2D_kineticProj_eq_zero_iff hxz t₁).mp hz
        rcases hnot with h | h <;> linarith
      have hiff : 0 < orient2D (kineticProj t a) (kineticProj t b) (kineticProj t c) ↔
          0 < orient2D (kineticProj t₁ a) (kineticProj t₁ b) (kineticProj t₁ c) := by
        rw [h1, h2]
        rcases hnot with h | h <;> constructor <;> intro _ <;> linarith
      refine ⟨hiff, ?_⟩
      constructor
      · intro h; exact (hiff.mp (lt_of_le_of_ne h hne_t.symm)).le
      · intro h; exact (hiff.mpr (lt_of_le_of_ne h hne_t1.symm)).le

private lemma chain3_imp_of_mem {α : Type*} {R₁ R₂ : α → α → α → Prop} {P : α → Prop}
    (himp : ∀ a b c, P a → P b → P c → R₁ a b c → R₂ a b c) :
    ∀ l : List α, (∀ x ∈ l, P x) → Chain3 R₁ l → Chain3 R₂ l
  | [], _, _ => chain3_nil R₂
  | [_], _, _ => chain3_singleton R₂ _
  | [_, _], _, _ => chain3_pair R₂ _ _
  | a :: b :: c :: rest, hmem, hc => by
      rw [chain3_cons_cons_cons] at hc ⊢
      exact ⟨himp a b c (hmem a (by simp)) (hmem b (by simp)) (hmem c (by simp)) hc.1,
        chain3_imp_of_mem himp (b :: c :: rest) (fun x hx ↦ hmem x (by simp [hx])) hc.2⟩

/-- Piecewise-constancy of the kinetic 2D lower hull movie (`main.tex:64`): on any closed time
interval `[t₁, t₂]` containing no critical collinearity time `eventTime a b c` of any triple in
`pts`, the kinetic lower hull `lowerHullAt pts t` is identically constant. -/
public theorem lowerHullAt_constant_on_interval {pts : List Point3D} (hne : pts ≠ [])
    (hx : pts.Pairwise (fun u v ↦ u 0 < v 0)) {t₁ t₂ t : ℝ}
    (ht₁ : t₁ ≤ t) (ht₂ : t ≤ t₂)
    (hno : ∀ a ∈ pts, ∀ b ∈ pts, ∀ c ∈ pts,
      orientXZ a b c ≠ 0 → eventTime a b c ∉ Set.Icc t₁ t₂) :
    lowerHullAt pts t = lowerHullAt pts t₁ := by
  have hch1 := lowerHullAt_isLowerHullChainAt hne hx t₁
  have hcht := lowerHullAt_isLowerHullChainAt hne hx t
  apply isLowerHullChainAt_unique hx hcht
  rw [isLowerHullChainAt_iff] at hch1 ⊢
  rcases hch1 with ⟨h1ne, h1sub, h1pw, h1mm, h1c3, h1ch⟩
  refine ⟨h1ne, h1sub, h1pw, h1mm, ?_, ?_⟩
  · exact chain3_imp_of_mem (P := fun x ↦ x ∈ pts)
      (fun a b c ha hb hc habc ↦
        (orient2D_sign_const_on_interval ht₁ ht₂ (hno a ha b hb c hc)).1.mpr habc)
      _ h1sub h1c3
  · have htr2 : ∀ l : List Point3D, (∀ x ∈ l, x ∈ pts) →
        l.IsChain (fun a b ↦ ∀ q ∈ pts,
          0 ≤ orient2D (kineticProj t₁ a) (kineticProj t₁ b) (kineticProj t₁ q)) →
        l.IsChain (fun a b ↦ ∀ q ∈ pts,
          0 ≤ orient2D (kineticProj t a) (kineticProj t b) (kineticProj t q)) := by
      intro l
      induction l with
      | nil => intro _ _; exact List.IsChain.nil
      | cons a tl ih =>
          cases tl with
          | nil => intro _ _; exact List.IsChain.singleton a
          | cons b tl' =>
              intro hmem hc
              rw [List.isChain_cons_cons] at hc ⊢
              refine ⟨fun q hq ↦ (orient2D_sign_const_on_interval ht₁ ht₂
                (hno a (hmem a (by simp)) b (hmem b (by simp)) q hq)).2.mpr (hc.1 q hq),
                ih (fun x hx ↦ hmem x (by simp [hx])) hc.2⟩
    exact htr2 _ h1sub h1ch

/-- Chan's strict local lower-bridge predicate (`main.tex:64`, `main.tex:170–184`): `(u, v)` is
the strict lower tangent between `hL = prefL ++ [u] ++ suffL` and `hR = prefR ++ [v] ++ suffR` at
time `t`, captured by the 4 local neighbor turn conditions corresponding to Chan's candidate event
times `t[2], t[3], t[4], t[5]`. -/
public def IsStrictLowerBridgeAt (t : ℝ) (prefL : List Point3D) (u : Point3D)
    (suffL prefR : List Point3D) (v : Point3D) (suffR : List Point3D) : Prop :=
  (∀ h : prefL ≠ [],
    0 < orient2D (kineticProj t (prefL.getLast h)) (kineticProj t u) (kineticProj t v)) ∧
  (∀ h : suffL ≠ [],
    0 < orient2D (kineticProj t u) (kineticProj t v) (kineticProj t (suffL.head h))) ∧
  (∀ h : prefR ≠ [],
    0 < orient2D (kineticProj t u) (kineticProj t v) (kineticProj t (prefR.getLast h))) ∧
  (∀ h : suffR ≠ [],
    0 < orient2D (kineticProj t u) (kineticProj t v) (kineticProj t (suffR.head h)))

/-- Characterization of `IsStrictLowerBridgeAt`. -/
public theorem isStrictLowerBridgeAt_iff {t : ℝ} {prefL suffL prefR suffR : List Point3D}
    {u v : Point3D} :
    IsStrictLowerBridgeAt t prefL u suffL prefR v suffR ↔
      (∀ h : prefL ≠ [],
        0 < orient2D (kineticProj t (prefL.getLast h)) (kineticProj t u) (kineticProj t v)) ∧
      (∀ h : suffL ≠ [],
        0 < orient2D (kineticProj t u) (kineticProj t v) (kineticProj t (suffL.head h))) ∧
      (∀ h : prefR ≠ [],
        0 < orient2D (kineticProj t u) (kineticProj t v) (kineticProj t (prefR.getLast h))) ∧
      (∀ h : suffR ≠ [],
        0 < orient2D (kineticProj t u) (kineticProj t v) (kineticProj t (suffR.head h))) := by rfl

/-- Key Chan merge invariant: while `(u, v)` satisfies the left bridge conditions `t[2]` and
`t[3]`, `u` cannot become collinear with its neighbors `(uPrev, u, uNext)` on the left hull
(so `u` cannot be deleted by an internal `t[0]` event before a bridge event occurs). -/
public theorem chan_bridge_no_internal_endpoint_deletion {t : ℝ} {uPrev u uNext v : Point3D}
    (h1 : uPrev 0 < u 0) (h2 : u 0 < uNext 0) (h3 : uNext 0 < v 0)
    (ht2 : 0 < orient2D (kineticProj t uPrev) (kineticProj t u) (kineticProj t v))
    (ht3 : 0 < orient2D (kineticProj t u) (kineticProj t v) (kineticProj t uNext)) :
    0 < orient2D (kineticProj t uPrev) (kineticProj t u) (kineticProj t uNext) := by
  have huv : (kineticProj t u) 0 < (kineticProj t v) 0 := by
    simp only [kineticProj_zero]; linarith
  have hpu : (kineticProj t uPrev) 0 < (kineticProj t u) 0 := by simpa using h1
  have hun : (kineticProj t u) 0 < (kineticProj t uNext) 0 := by simpa using h2
  have hs1 : slope2D (kineticProj t uPrev) (kineticProj t u) <
      slope2D (kineticProj t u) (kineticProj t v) :=
    (orient2D_pos_iff_slope_lt hpu huv).mp ht2
  have hs2 : slope2D (kineticProj t u) (kineticProj t v) <
      slope2D (kineticProj t u) (kineticProj t uNext) := by
    rw [orient2D_pos_iff_above_line huv, slope2D_eq] at ht3
    rw [slope2D_eq, slope2D_eq, lt_div_iff₀ (by linarith)]
    linarith
  exact (orient2D_pos_iff_slope_lt hpu hun).mpr (lt_trans hs1 hs2)

/-- Strictly increasing consecutive edge slopes along a strictly left-turning `x`-sorted chain. -/
private lemma slope_lt_along_chain3 {t : ℝ} :
    ∀ (l : List Point3D) (x₁ y₁ x₂ y₂ : Point3D),
      l.Pairwise (fun p₁ p₂ ↦ p₁ 0 < p₂ 0) →
      Chain3 (fun p₁ p₂ p₃ ↦
        0 < orient2D (kineticProj t p₁) (kineticProj t p₂) (kineticProj t p₃)) l →
      (∃ m : List Point3D, l = x₁ :: y₁ :: m ++ [x₂, y₂]) →
      slope2D (kineticProj t x₁) (kineticProj t y₁) <
        slope2D (kineticProj t x₂) (kineticProj t y₂)
  | [], _, _, _, _, _, _, ⟨_, h⟩ => by simp at h
  | c₁ :: tl, x₁, y₁, x₂, y₂, hpwL, hcL, ⟨m, hm⟩ => by
      cases m with
      | nil =>
          simp only [List.nil_append, List.cons_append] at hm
          rcases List.cons.inj hm with ⟨rfl, rfl⟩
          rw [chain3_cons_cons_cons, chain3_cons_cons_cons] at hcL
          have hx1y1 : (kineticProj t c₁) 0 < (kineticProj t y₁) 0 := by
            simpa using (List.pairwise_cons.mp hpwL).1 y₁ (by simp)
          have hy1x2 : (kineticProj t y₁) 0 < (kineticProj t x₂) 0 := by
            simpa using (List.pairwise_cons.mp (List.pairwise_cons.mp hpwL).2).1 x₂ (by simp)
          have hx2y2 : (kineticProj t x₂) 0 < (kineticProj t y₂) 0 := by
            simpa using (List.pairwise_cons.mp
              (List.pairwise_cons.mp (List.pairwise_cons.mp hpwL).2).2).1 y₂ (by simp)
          exact lt_trans ((orient2D_pos_iff_slope_lt hx1y1 hy1x2).mp hcL.1)
            ((orient2D_pos_iff_slope_lt hy1x2 hx2y2).mp hcL.2.1)
      | cons z₀ m' =>
          simp only [List.cons_append] at hm
          rcases List.cons.inj hm with ⟨rfl, htleq⟩
          subst htleq
          rw [chain3_cons_cons_cons] at hcL
          have hx1y1 : (kineticProj t c₁) 0 < (kineticProj t y₁) 0 := by
            simpa using (List.pairwise_cons.mp hpwL).1 y₁ (by simp)
          have hy1z0 : (kineticProj t y₁) 0 < (kineticProj t z₀) 0 := by
            simpa using (List.pairwise_cons.mp (List.pairwise_cons.mp hpwL).2).1 z₀ (by simp)
          have hstep := (orient2D_pos_iff_slope_lt hx1y1 hy1z0).mp hcL.1
          have hrec := slope_lt_along_chain3 (y₁ :: z₀ :: (m' ++ [x₂, y₂])) y₁ z₀ x₂ y₂
            (List.pairwise_cons.mp hpwL).2 hcL.2 ⟨m', by simp⟩
          exact lt_trans hstep hrec

/-- Exact bridge-merge formula: if `(u, v)` satisfies `IsStrictLowerBridgeAt` between
`hL = prefL ++ [u] ++ suffL` and `hR = prefR ++ [v] ++ suffR`, then `lowerHullAt (L ++ R) t`
equals `prefL ++ [u, v] ++ suffR`. -/
public theorem merge_of_strictLowerBridge {L R prefL suffL prefR suffR : List Point3D}
    {u v : Point3D} {t : ℝ}
    (hLne : L ≠ []) (hRne : R ≠ [])
    (hxL : L.Pairwise (fun a b ↦ a 0 < b 0)) (hxR : R.Pairwise (fun a b ↦ a 0 < b 0))
    (hsep : ∀ a ∈ L, ∀ b ∈ R, a 0 < b 0)
    (hL_eq : lowerHullAt L t = prefL ++ [u] ++ suffL)
    (hR_eq : lowerHullAt R t = prefR ++ [v] ++ suffR)
    (hbr : IsStrictLowerBridgeAt t prefL u suffL prefR v suffR) :
    lowerHullAt (L ++ R) t = prefL ++ [u, v] ++ suffR := by
  have hxLR : (L ++ R).Pairwise (fun a b ↦ a 0 < b 0) :=
    List.pairwise_append.mpr ⟨hxL, hxR, hsep⟩
  have hchL := lowerHullAt_isLowerHullChainAt hLne hxL t
  have hchR := lowerHullAt_isLowerHullChainAt hRne hxR t
  have hchLR := lowerHullAt_isLowerHullChainAt (by simp [hLne]) hxLR t
  rw [hL_eq] at hchL
  rw [hR_eq] at hchR
  rw [isLowerHullChainAt_iff] at hchL hchR
  rcases hchL with ⟨_, hLsub, hLpw, hLmm, hLc3, hLch⟩
  rcases hchR with ⟨_, hRsub, hRpw, hRmm, hRc3, hRch⟩
  rw [isStrictLowerBridgeAt_iff] at hbr
  rcases hbr with ⟨ht2, ht3, ht4, ht5⟩
  apply isLowerHullChainAt_unique hxLR hchLR
  rw [isLowerHullChainAt_iff]
  have hsub' : ∀ p ∈ prefL ++ [u, v] ++ suffR, p ∈ L ++ R := by
    intro p hp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
    rcases hp with (hpl | rfl | rfl) | hsr
    · exact Or.inl (hLsub p (by simp [hpl]))
    · exact Or.inl (hLsub p (by simp))
    · exact Or.inr (hRsub p (by simp))
    · exact Or.inr (hRsub p (by simp [hsr]))
  have hpLu_pw : (prefL ++ [u]).Pairwise (fun a b ↦ a 0 < b 0) :=
    hLpw.sublist (List.sublist_append_left _ _)
  have hvRs_pw : (v :: suffR).Pairwise (fun a b ↦ a 0 < b 0) :=
    hRpw.sublist (by
      have : prefR ++ [v] ++ suffR = prefR ++ (v :: suffR) := by simp
      rw [this]
      exact List.sublist_append_right _ _)
  have hpw' : (prefL ++ [u, v] ++ suffR).Pairwise (fun a b ↦ a 0 < b 0) := by
    have hre : prefL ++ [u, v] ++ suffR = (prefL ++ [u]) ++ (v :: suffR) := by simp
    rw [hre, List.pairwise_append]
    refine ⟨hpLu_pw, hvRs_pw, ?_⟩
    intro a ha b hb
    exact hsep a (hLsub a (List.mem_append_left suffL ha))
      b (hRsub b (by simp [List.mem_cons.mp hb]))
  have hne' : prefL ++ [u, v] ++ suffR ≠ [] := by simp
  have hhead_eq : (prefL ++ [u, v] ++ suffR).head hne' =
      (prefL ++ [u] ++ suffL).head (by simp) := by
    cases prefL <;> simp
  have hlast_eq : (prefL ++ [u, v] ++ suffR).getLast hne' =
      (prefR ++ [v] ++ suffR).getLast (by simp) := by
    cases suffR with
    | nil => simp [List.getLast_append_of_ne_nil]
    | cons r rs =>
        simp [List.getLast_append_of_ne_nil]
  have hmm' : ∀ h : prefL ++ [u, v] ++ suffR ≠ [], ∀ q ∈ L ++ R,
      ((prefL ++ [u, v] ++ suffR).head h) 0 ≤ q 0 ∧
      q 0 ≤ ((prefL ++ [u, v] ++ suffR).getLast h) 0 := by
    intro _ q hq
    rw [hhead_eq, hlast_eq]
    have hLmin_mem : (prefL ++ [u] ++ suffL).head (by simp) ∈ L := hLsub _ (List.head_mem _)
    have hRmax_mem : (prefR ++ [v] ++ suffR).getLast (by simp) ∈ R := hRsub _ (List.getLast_mem _)
    simp only [List.mem_append] at hq
    rcases hq with hqL | hqR
    · exact ⟨(hLmm (by simp) q hqL).1, (hsep q hqL _ hRmax_mem).le⟩
    · exact ⟨(hsep _ hLmin_mem q hqR).le, (hRmm (by simp) q hqR).2⟩
  have hc3' : Chain3 (fun a b c ↦
      0 < orient2D (kineticProj t a) (kineticProj t b) (kineticProj t c))
      (prefL ++ [u, v] ++ suffR) := by
    have hc3_L := chain3_of_append_left hLc3
    have hc3_R : Chain3 (fun a b c ↦
        0 < orient2D (kineticProj t a) (kineticProj t b) (kineticProj t c)) (v :: suffR) := by
      have : prefR ++ [v] ++ suffR = prefR ++ (v :: suffR) := by simp
      rw [this] at hRc3
      exact chain3_of_append_right hRc3
    have hjoin : ∀ (l₁ l₂ : List Point3D),
        Chain3 (fun a b c ↦
          0 < orient2D (kineticProj t a) (kineticProj t b) (kineticProj t c)) (l₁ ++ [u]) →
        Chain3 (fun a b c ↦
          0 < orient2D (kineticProj t a) (kineticProj t b) (kineticProj t c)) (v :: l₂) →
        (∀ h : l₁ ≠ [], 0 < orient2D (kineticProj t (l₁.getLast h)) (kineticProj t u)
          (kineticProj t v)) →
        (∀ h : l₂ ≠ [], 0 < orient2D (kineticProj t u) (kineticProj t v)
          (kineticProj t (l₂.head h))) →
        Chain3 (fun a b c ↦
          0 < orient2D (kineticProj t a) (kineticProj t b) (kineticProj t c))
          (l₁ ++ [u, v] ++ l₂) := by
      intro l₁ l₂
      induction l₁ with
      | nil =>
          intro _ hcR _ h5
          cases l₂ with
          | nil => simp
          | cons r rs =>
              simp only [List.nil_append, List.cons_append, chain3_cons_cons_cons]
              exact ⟨h5 (by simp), hcR⟩
      | cons a tl ih =>
          intro hcL hcR h2 h5
          cases tl with
          | nil =>
              simp only [List.cons_append, List.nil_append, chain3_cons_cons_cons]
              refine ⟨by simpa using h2 (by simp), ?_⟩
              cases l₂ with
              | nil => simp
              | cons r rs =>
                  simp only [chain3_cons_cons_cons]
                  exact ⟨h5 (by simp), hcR⟩
          | cons b tl' =>
              cases tl' with
              | nil =>
                  simp only [List.cons_append, List.nil_append, chain3_cons_cons_cons] at hcL ⊢
                  refine ⟨hcL.1, by simpa using h2 (by simp), ?_⟩
                  cases l₂ with
                  | nil => exact chain3_pair _ _ _
                  | cons r rs =>
                      rw [chain3_cons_cons_cons]
                      exact ⟨h5 (by simp), hcR⟩
              | cons c tl'' =>
                  simp only [List.cons_append, chain3_cons_cons_cons] at hcL ⊢
                  refine ⟨hcL.1, ih hcL.2 hcR ?_ h5⟩
                  intro _
                  simpa using h2 (by simp)
    exact hjoin prefL suffR hc3_L hc3_R ht2 ht5
  have huv_x : (kineticProj t u) 0 < (kineticProj t v) 0 := by
    simp only [kineticProj_zero]
    exact hsep u (hLsub u (by simp)) v (hRsub v (by simp))
  have huv_support : ∀ q ∈ L ++ R,
      0 ≤ orient2D (kineticProj t u) (kineticProj t v) (kineticProj t q) := by
    intro q hq
    simp only [List.mem_append] at hq
    rcases hq with hqL | hqR
    · by_cases hqu : q 0 ≤ u 0
      · cases hpr : prefL.reverse with
        | nil =>
            have hpn : prefL = [] := by simpa using congrArg List.reverse hpr
            have hmin := (hLmm (by simp) q hqL).1
            simp only [hpn, List.nil_append, List.cons_append, List.head_cons] at hmin
            have hqe := injOn_x_of_pairwise hxL q hqL u (hLsub u (by simp)) (le_antisymm hqu hmin)
            subst hqe; simp [orient2D_eq]
        | cons uPrev revTail =>
            have hpeq : prefL = revTail.reverse ++ [uPrev] := by
              have := congrArg List.reverse hpr; simpa using this
            have hpne : prefL ≠ [] := by simp [hpeq]
            have hgl : prefL.getLast hpne = uPrev := by simp [hpeq]
            have h2 := ht2 hpne
            rw [hgl] at h2
            have hpu_x : (kineticProj t uPrev) 0 < (kineticProj t u) 0 := by
              simp only [kineticProj_zero]
              have hsub2 : ([uPrev, u] : List Point3D).Pairwise (fun a b ↦ a 0 < b 0) :=
                hpLu_pw.sublist (by
                  rw [hpeq, List.append_assoc]
                  exact List.sublist_append_right revTail.reverse [uPrev, u])
              exact (List.pairwise_cons.mp hsub2).1 u (by simp)
            have hslop := (orient2D_pos_iff_slope_lt hpu_x huv_x).mp h2
            have hq_edge : 0 ≤ orient2D (kineticProj t uPrev) (kineticProj t u) (kineticProj t q) :=
              isChain_of_mem_adj hLch (pref := revTail.reverse) (suff := suffL)
                (by rw [hpeq]; simp [List.append_assoc]) q hqL
            rw [orient2D_nonneg_iff_above_line_right hpu_x] at hq_edge
            rw [orient2D_nonneg_iff_above_line huv_x]
            have hmul := mul_le_mul_of_nonpos_right hslop.le
              (by simp only [kineticProj_zero]; linarith :
                (kineticProj t q) 0 - (kineticProj t u) 0 ≤ 0)
            linarith
      · push Not at hqu
        cases hs : suffL with
        | nil =>
            have hmax := (hLmm (by simp) q hqL).2
            have hgl : (prefL ++ [u] ++ []).getLast (by simp) = u := by simp
            rw [hs, hgl] at hmax
            linarith
        | cons uNext suffL' =>
            have h3 := ht3 (by simp [hs])
            simp only [hs, List.head_cons] at h3
            have hun_x : (kineticProj t u) 0 < (kineticProj t uNext) 0 := by
              simp only [kineticProj_zero]
              have hsub2 : ([u, uNext] : List Point3D).Pairwise (fun a b ↦ a 0 < b 0) :=
                hLpw.sublist (by
                  rw [hs]
                  have : prefL ++ [u] ++ uNext :: suffL' =
                      prefL ++ ([u, uNext] ++ suffL') := by simp
                  rw [this]
                  exact (List.sublist_append_left [u, uNext] suffL').trans
                    (List.sublist_append_right prefL _))
              exact (List.pairwise_cons.mp hsub2).1 uNext (by simp)
            have hslop : slope2D (kineticProj t u) (kineticProj t v) <
                slope2D (kineticProj t u) (kineticProj t uNext) := by
              rw [orient2D_pos_iff_above_line huv_x, slope2D_eq] at h3
              rw [slope2D_eq, slope2D_eq, lt_div_iff₀ (by linarith)]
              linarith
            have hq_edge : 0 ≤ orient2D (kineticProj t u) (kineticProj t uNext) (kineticProj t q) :=
              isChain_of_mem_adj hLch (pref := prefL) (suff := suffL') (by rw [hs]; simp) q hqL
            rw [orient2D_nonneg_iff_above_line hun_x] at hq_edge
            rw [orient2D_nonneg_iff_above_line huv_x]
            have hmul := mul_lt_mul_of_pos_right hslop
              (by simp only [kineticProj_zero]; linarith :
                0 < (kineticProj t q) 0 - (kineticProj t u) 0)
            linarith
    · by_cases hqv : v 0 ≤ q 0
      · cases hs : suffR with
        | nil =>
            have hmax := (hRmm (by simp) q hqR).2
            have hgl : (prefR ++ [v] ++ []).getLast (by simp) = v := by simp
            rw [hs, hgl] at hmax
            have hqe := injOn_x_of_pairwise hxR q hqR v (hRsub v (by simp)) (le_antisymm hmax hqv)
            subst hqe; simp [orient2D_eq, mul_comm]
        | cons vNext suffR' =>
            have h5 := ht5 (by simp [hs])
            simp only [hs, List.head_cons] at h5
            have hvn_x : (kineticProj t v) 0 < (kineticProj t vNext) 0 := by
              simp only [kineticProj_zero]
              have hsub2 : ([v, vNext] : List Point3D).Pairwise (fun a b ↦ a 0 < b 0) :=
                hRpw.sublist (by
                  rw [hs]
                  have : prefR ++ [v] ++ vNext :: suffR' =
                      prefR ++ ([v, vNext] ++ suffR') := by simp
                  rw [this]
                  exact (List.sublist_append_left [v, vNext] suffR').trans
                    (List.sublist_append_right prefR _))
              exact (List.pairwise_cons.mp hsub2).1 vNext (by simp)
            have hslop := (orient2D_pos_iff_slope_lt huv_x hvn_x).mp h5
            have hq_edge : 0 ≤ orient2D (kineticProj t v) (kineticProj t vNext) (kineticProj t q) :=
              isChain_of_mem_adj hRch (pref := prefR) (suff := suffR') (by rw [hs]; simp) q hqR
            rw [orient2D_nonneg_iff_above_line hvn_x] at hq_edge
            rw [orient2D_nonneg_iff_above_line_right huv_x]
            have hmul := mul_le_mul_of_nonneg_right hslop.le
              (by simp only [kineticProj_zero]; linarith :
                0 ≤ (kineticProj t q) 0 - (kineticProj t v) 0)
            linarith
      · push Not at hqv
        cases hpr : prefR.reverse with
        | nil =>
            have hpn : prefR = [] := by simpa using congrArg List.reverse hpr
            have hmin := (hRmm (by simp) q hqR).1
            simp only [hpn, List.nil_append, List.cons_append, List.head_cons] at hmin
            linarith
        | cons vPrev revTail =>
            have hpeq : prefR = revTail.reverse ++ [vPrev] := by
              have := congrArg List.reverse hpr; simpa using this
            have hpne : prefR ≠ [] := by simp [hpeq]
            have hgl : prefR.getLast hpne = vPrev := by simp [hpeq]
            have h4 := ht4 hpne
            rw [hgl] at h4
            have hvp_x : (kineticProj t vPrev) 0 < (kineticProj t v) 0 := by
              simp only [kineticProj_zero]
              have hsub2 : ([vPrev, v] : List Point3D).Pairwise (fun a b ↦ a 0 < b 0) :=
                hRpw.sublist (by
                  rw [hpeq]
                  have : revTail.reverse ++ [vPrev] ++ [v] ++ suffR =
                      revTail.reverse ++ ([vPrev, v] ++ suffR) := by simp
                  rw [this]
                  exact (List.sublist_append_left [vPrev, v] suffR).trans
                    (List.sublist_append_right revTail.reverse _))
              exact (List.pairwise_cons.mp hsub2).1 v (by simp)
            have hslop : slope2D (kineticProj t vPrev) (kineticProj t v) <
                slope2D (kineticProj t u) (kineticProj t v) := by
              rw [orient2D_pos_iff_above_line_right huv_x, slope2D_eq] at h4
              rw [slope2D_eq, slope2D_eq, div_lt_iff₀ (by linarith)]
              have hid : slope2D (kineticProj t u) (kineticProj t v) *
                  ((kineticProj t vPrev) 0 - (kineticProj t v) 0) =
                  -(slope2D (kineticProj t u) (kineticProj t v) *
                    ((kineticProj t v) 0 - (kineticProj t vPrev) 0)) := by ring
              rw [slope2D_eq] at hid
              linarith
            have hq_edge : 0 ≤ orient2D (kineticProj t vPrev) (kineticProj t v) (kineticProj t q) :=
              isChain_of_mem_adj hRch (pref := revTail.reverse) (suff := suffR)
                (by rw [hpeq]; simp [List.append_assoc]) q hqR
            rw [orient2D_nonneg_iff_above_line_right hvp_x] at hq_edge
            rw [orient2D_nonneg_iff_above_line_right huv_x]
            have hmul := mul_lt_mul_of_neg_right hslop
              (by simp only [kineticProj_zero]; linarith :
                (kineticProj t q) 0 - (kineticProj t v) 0 < 0)
            linarith
  have hchain_left : (prefL ++ [u]).IsChain (fun a b ↦ ∀ q ∈ L ++ R,
      0 ≤ orient2D (kineticProj t a) (kineticProj t b) (kineticProj t q)) := by
    have hLold := isChain_of_append_left hLch
    have hLsub_u : ∀ a b, (∃ p1 s1, prefL ++ [u] = p1 ++ [a, b] ++ s1) →
        ∀ q ∈ R, 0 ≤ orient2D (kineticProj t a) (kineticProj t b) (kineticProj t q) := by
      intro a b ⟨p1, s1, hEq1⟩ q hqR
      have hab_x : (kineticProj t a) 0 < (kineticProj t b) 0 := by
        simp only [kineticProj_zero]
        have hsub2 : ([a, b] : List Point3D).Pairwise (fun x y ↦ x 0 < y 0) :=
          hpLu_pw.sublist (by
            rw [hEq1, List.append_assoc]
            exact (List.sublist_append_left [a, b] s1).trans (List.sublist_append_right p1 _))
        exact (List.pairwise_cons.mp hsub2).1 b (by simp)
      have hu_above : 0 ≤ orient2D (kineticProj t a) (kineticProj t b) (kineticProj t u) :=
        isChain_of_mem_adj hLold hEq1 u (hLsub u (by simp))
      have hslop_lt : slope2D (kineticProj t a) (kineticProj t b) <
          slope2D (kineticProj t u) (kineticProj t v) := by
        cases hs1 : s1 with
        | nil =>
            rw [hs1, List.append_nil] at hEq1
            have hbu : b = u := by
              have := congrArg List.getLast? hEq1
              simp at this
              exact this.symm
            subst hbu
            have hpne : prefL ≠ [] := by
              intro h; rw [h] at hEq1; have := congrArg List.length hEq1; simp at this
            have hgl : prefL.getLast hpne = a := by
              have hEq2 : prefL = p1 ++ [a] := by
                have h := congrArg List.dropLast hEq1
                simpa [List.dropLast_append_of_ne_nil] using h
              simp [hEq2]
            have h2 := ht2 hpne
            rw [hgl] at h2
            exact (orient2D_pos_iff_slope_lt hab_x huv_x).mp h2
        | cons z zs =>
            have hs1_ne : s1 ≠ [] := by simp [hs1]
            have hgl_s1 : s1.getLast hs1_ne = u := by
              have := congrArg List.getLast? hEq1
              simp only [List.getLast?_append_of_ne_nil _ hs1_ne,
                List.getLast?_append_of_ne_nil _ (List.cons_ne_nil u []),
                List.getLast?_singleton, List.getLast?_eq_some_getLast hs1_ne,
                Option.some.injEq] at this
              exact this.symm
            set ms := s1.dropLast
            have hms : s1 = ms ++ [u] := by
              rw [← hgl_s1]; exact (List.dropLast_append_getLast hs1_ne).symm
            have hre3 : prefL ++ [u, v] ++ suffR =
                p1 ++ (a :: b :: ms ++ [u, v]) ++ suffR := by
              have : prefL ++ [u, v] ++ suffR = (prefL ++ [u]) ++ (v :: suffR) := by simp
              rw [this, hEq1, hms]; simp [List.append_assoc]
            have hpwM : (a :: b :: ms ++ [u, v]).Pairwise (fun p₁ p₂ ↦ p₁ 0 < p₂ 0) :=
              hpw'.sublist (by
                rw [hre3, List.append_assoc]
                exact (List.sublist_append_left _ suffR).trans (List.sublist_append_right p1 _))
            have hcM : Chain3 (fun p₁ p₂ p₃ ↦
                0 < orient2D (kineticProj t p₁) (kineticProj t p₂) (kineticProj t p₃))
                (a :: b :: ms ++ [u, v]) :=
              chain3_of_append_left (l₂ := suffR)
                (chain3_of_append_right (l₁ := p1)
                  (by rw [← List.append_assoc, ← hre3]; exact hc3'))
            exact slope_lt_along_chain3 _ a b u v hpwM hcM ⟨ms, rfl⟩
      have hq_uv := huv_support q (List.mem_append_right L hqR)
      rw [orient2D_nonneg_iff_above_line hab_x] at hu_above ⊢
      rw [orient2D_nonneg_iff_above_line huv_x] at hq_uv
      have huq_pos : 0 < (kineticProj t q) 0 - (kineticProj t u) 0 := by
        simp only [kineticProj_zero]; exact sub_pos.mpr (hsep u (hLsub u (by simp)) q hqR)
      have hmul := mul_lt_mul_of_pos_right hslop_lt huq_pos
      have hid : (kineticProj t a) 1 + slope2D (kineticProj t a) (kineticProj t b) *
          ((kineticProj t q) 0 - (kineticProj t a) 0) =
          ((kineticProj t a) 1 + slope2D (kineticProj t a) (kineticProj t b) *
            ((kineticProj t u) 0 - (kineticProj t a) 0)) +
          slope2D (kineticProj t a) (kineticProj t b) *
            ((kineticProj t q) 0 - (kineticProj t u) 0) := by ring
      linarith
    have hbuild : ∀ (l₁ l₂ : List Point3D), prefL ++ [u] = l₁ ++ l₂ →
        l₂.IsChain (fun a b ↦ ∀ q ∈ L,
          0 ≤ orient2D (kineticProj t a) (kineticProj t b) (kineticProj t q)) →
        l₂.IsChain (fun a b ↦ ∀ q ∈ L ++ R,
          0 ≤ orient2D (kineticProj t a) (kineticProj t b) (kineticProj t q)) := by
      intro l₁ l₂
      induction l₂ generalizing l₁ with
      | nil => intro _ _; exact List.IsChain.nil
      | cons a tl ih =>
          cases tl with
          | nil => intro _ _; exact List.IsChain.singleton a
          | cons b tl' =>
              intro hEq hl2
              rw [List.isChain_cons_cons] at hl2 ⊢
              refine ⟨?_, ih (l₁ ++ [a]) (by rw [hEq]; simp) hl2.2⟩
              intro q hq
              simp only [List.mem_append] at hq
              rcases hq with hqL | hqR
              · exact hl2.1 q hqL
              · exact hLsub_u a b ⟨l₁, tl', by simpa using hEq⟩ q hqR
    exact hbuild [] (prefL ++ [u]) rfl hLold
  have hchain_right : (v :: suffR).IsChain (fun a b ↦ ∀ q ∈ L ++ R,
      0 ≤ orient2D (kineticProj t a) (kineticProj t b) (kineticProj t q)) := by
    have hRold : (v :: suffR).IsChain (fun a b ↦ ∀ q ∈ R,
        0 ≤ orient2D (kineticProj t a) (kineticProj t b) (kineticProj t q)) := by
      have : prefR ++ [v] ++ suffR = prefR ++ (v :: suffR) := by simp
      rw [this] at hRch
      exact isChain_of_append_right hRch
    have hRsub_v : ∀ a b, (∃ p1 s1, v :: suffR = p1 ++ [a, b] ++ s1) →
        ∀ q ∈ L, 0 ≤ orient2D (kineticProj t a) (kineticProj t b) (kineticProj t q) := by
      intro a b ⟨p1, s1, hEq1⟩ q hqL
      have hab_x : (kineticProj t a) 0 < (kineticProj t b) 0 := by
        simp only [kineticProj_zero]
        have hsub2 : ([a, b] : List Point3D).Pairwise (fun x y ↦ x 0 < y 0) :=
          hvRs_pw.sublist (by
            rw [hEq1, List.append_assoc]
            exact (List.sublist_append_left [a, b] s1).trans (List.sublist_append_right p1 _))
        exact (List.pairwise_cons.mp hsub2).1 b (by simp)
      have hv_above : 0 ≤ orient2D (kineticProj t a) (kineticProj t b) (kineticProj t v) :=
        isChain_of_mem_adj hRold hEq1 v (hRsub v (by simp))
      have hslop_lt : slope2D (kineticProj t u) (kineticProj t v) <
          slope2D (kineticProj t a) (kineticProj t b) := by
        cases hp1 : p1 with
        | nil =>
            rw [hp1, List.nil_append, List.cons_append] at hEq1
            rcases List.cons.inj hEq1 with ⟨hva, hsb⟩
            subst hva
            have h5 := ht5 (by simp [hsb])
            simp only [hsb] at h5
            exact (orient2D_pos_iff_slope_lt huv_x hab_x).mp h5
        | cons v' p1' =>
            rw [hp1, List.cons_append, List.cons_append] at hEq1
            rcases List.cons.inj hEq1 with ⟨hvv', hsf⟩
            subst hvv'
            have hre3 : prefL ++ [u, v] ++ suffR =
                prefL ++ (u :: v :: p1' ++ [a, b]) ++ s1 := by
              rw [hsf]; simp [List.append_assoc]
            have hpwM : (u :: v :: p1' ++ [a, b]).Pairwise (fun p₁ p₂ ↦ p₁ 0 < p₂ 0) :=
              hpw'.sublist (by
                rw [hre3, List.append_assoc]
                exact (List.sublist_append_left _ s1).trans (List.sublist_append_right prefL _))
            have hcM : Chain3 (fun p₁ p₂ p₃ ↦
                0 < orient2D (kineticProj t p₁) (kineticProj t p₂) (kineticProj t p₃))
                (u :: v :: p1' ++ [a, b]) :=
              chain3_of_append_left (l₂ := s1)
                (chain3_of_append_right (l₁ := prefL)
                  (by rw [← List.append_assoc, ← hre3]; exact hc3'))
            exact slope_lt_along_chain3 _ u v a b hpwM hcM ⟨p1', rfl⟩
      have hq_uv := huv_support q (List.mem_append_left R hqL)
      rw [orient2D_nonneg_iff_above_line hab_x] at hv_above ⊢
      rw [orient2D_nonneg_iff_above_line_right huv_x] at hq_uv
      have hqv_neg : (kineticProj t q) 0 - (kineticProj t v) 0 < 0 := by
        simp only [kineticProj_zero]; linarith [hsep q hqL v (hRsub v (by simp))]
      have hmul := mul_lt_mul_of_neg_right hslop_lt hqv_neg
      have hid : (kineticProj t a) 1 + slope2D (kineticProj t a) (kineticProj t b) *
          ((kineticProj t q) 0 - (kineticProj t a) 0) =
          ((kineticProj t a) 1 + slope2D (kineticProj t a) (kineticProj t b) *
            ((kineticProj t v) 0 - (kineticProj t a) 0)) +
          slope2D (kineticProj t a) (kineticProj t b) *
            ((kineticProj t q) 0 - (kineticProj t v) 0) := by ring
      linarith
    have hbuild : ∀ (l₁ l₂ : List Point3D), v :: suffR = l₁ ++ l₂ →
        l₂.IsChain (fun a b ↦ ∀ q ∈ R,
          0 ≤ orient2D (kineticProj t a) (kineticProj t b) (kineticProj t q)) →
        l₂.IsChain (fun a b ↦ ∀ q ∈ L ++ R,
          0 ≤ orient2D (kineticProj t a) (kineticProj t b) (kineticProj t q)) := by
      intro l₁ l₂
      induction l₂ generalizing l₁ with
      | nil => intro _ _; exact List.IsChain.nil
      | cons a tl ih =>
          cases tl with
          | nil => intro _ _; exact List.IsChain.singleton a
          | cons b tl' =>
              intro hEq hl2
              rw [List.isChain_cons_cons] at hl2 ⊢
              refine ⟨?_, ih (l₁ ++ [a]) (by rw [hEq]; simp) hl2.2⟩
              intro q hq
              simp only [List.mem_append] at hq
              rcases hq with hqL | hqR
              · exact hRsub_v a b ⟨l₁, tl', by simpa using hEq⟩ q hqL
              · exact hl2.1 q hqR
    exact hbuild [] (v :: suffR) rfl hRold
  have hchain' : (prefL ++ [u, v] ++ suffR).IsChain (fun a b ↦ ∀ q ∈ L ++ R,
      0 ≤ orient2D (kineticProj t a) (kineticProj t b) (kineticProj t q)) := by
    have hre : prefL ++ [u, v] ++ suffR = (prefL ++ [u]) ++ (v :: suffR) := by simp
    rw [hre]
    have hjoin : ∀ (l₁ l₂ : List Point3D) (Rrel : Point3D → Point3D → Prop),
        (l₁ ++ [u]).IsChain Rrel → (v :: l₂).IsChain Rrel → Rrel u v →
        ((l₁ ++ [u]) ++ (v :: l₂)).IsChain Rrel := by
      intro l₁ l₂ Rrel hl₁ hl₂ huvR
      induction l₁ with
      | nil => exact List.isChain_cons_cons.mpr ⟨huvR, hl₂⟩
      | cons a tl ih =>
          cases tl with
          | nil =>
              simp only [List.cons_append, List.nil_append, List.isChain_cons_cons] at hl₁ ⊢
              exact ⟨hl₁.1, huvR, hl₂⟩
          | cons b tl' =>
              simp only [List.cons_append, List.isChain_cons_cons] at hl₁ ⊢
              exact ⟨hl₁.1, ih hl₁.2⟩
    exact hjoin prefL suffR _ hchain_left hchain_right huv_support
  exact ⟨hne', hsub', hpw', hmm', hc3', hchain'⟩

/-- Chan's 6-candidate kinetic next-event bridge invariance theorem (`main.tex:64`, Figure
`time_calculations` `main.tex:170–184`): if on `[t₀, t₁]` the left and right lower hulls stay
constant (`t[0]`, `t[1]` do not fire) and none of the 4 bridge collinearity times
`eventTime (prev u) u v`, `eventTime u v (next u)`, `eventTime u v (prev v)`,
`eventTime u v (next v)` lies in `[t₀, t₁]`, then `(u, v)` remains the strict lower bridge on
the entire interval `[t₀, t₁]` and the merged hull `lowerHullAt (L ++ R) t` stays constant. -/
public theorem chan_six_candidate_bridge_invariant
    {L R prefL suffL prefR suffR : List Point3D} {u v : Point3D} {t₀ t₁ t : ℝ}
    (hLne : L ≠ []) (hRne : R ≠ [])
    (hxL : L.Pairwise (fun a b ↦ a 0 < b 0)) (hxR : R.Pairwise (fun a b ↦ a 0 < b 0))
    (hsep : ∀ a ∈ L, ∀ b ∈ R, a 0 < b 0)
    (ht₀ : t₀ ≤ t) (ht₁ : t ≤ t₁)
    (hL_const : lowerHullAt L t = prefL ++ [u] ++ suffL)
    (hR_const : lowerHullAt R t = prefR ++ [v] ++ suffR)
    (hbr₀ : IsStrictLowerBridgeAt t₀ prefL u suffL prefR v suffR)
    (hno2 : ∀ h : prefL ≠ [], orientXZ (prefL.getLast h) u v ≠ 0 →
      eventTime (prefL.getLast h) u v ∉ Set.Icc t₀ t₁)
    (hno3 : ∀ h : suffL ≠ [], orientXZ u v (suffL.head h) ≠ 0 →
      eventTime u v (suffL.head h) ∉ Set.Icc t₀ t₁)
    (hno4 : ∀ h : prefR ≠ [], orientXZ u v (prefR.getLast h) ≠ 0 →
      eventTime u v (prefR.getLast h) ∉ Set.Icc t₀ t₁)
    (hno5 : ∀ h : suffR ≠ [], orientXZ u v (suffR.head h) ≠ 0 →
      eventTime u v (suffR.head h) ∉ Set.Icc t₀ t₁) :
    IsStrictLowerBridgeAt t prefL u suffL prefR v suffR ∧
      lowerHullAt (L ++ R) t = prefL ++ [u, v] ++ suffR := by
  rw [isStrictLowerBridgeAt_iff] at hbr₀
  have hbr_t : IsStrictLowerBridgeAt t prefL u suffL prefR v suffR := by
    rw [isStrictLowerBridgeAt_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h
      exact (orient2D_sign_const_on_interval ht₀ ht₁ (hno2 h)).1.mpr (hbr₀.1 h)
    · intro h
      exact (orient2D_sign_const_on_interval ht₀ ht₁ (hno3 h)).1.mpr (hbr₀.2.1 h)
    · intro h
      exact (orient2D_sign_const_on_interval ht₀ ht₁ (hno4 h)).1.mpr (hbr₀.2.2.1 h)
    · intro h
      exact (orient2D_sign_const_on_interval ht₀ ht₁ (hno5 h)).1.mpr (hbr₀.2.2.2 h)
  exact ⟨hbr_t, merge_of_strictLowerBridge hLne hRne hxL hxR hsep hL_const hR_const hbr_t⟩

/-! ### Bottom-Up vs. Top-Down Divide-and-Conquer Equivalence (`main.tex:64–66`) -/

/-- Top-down recursive divide-and-conquer 2D kinetic lower hull (`main.tex:64`): splits `pts` into
two halves of sizes `⌊n/2⌋` and `⌈n/2⌉`, recurses, and merges via `mergeLowerHullAt`. -/
public noncomputable def topDownHullAt (t : ℝ) (pts : List Point3D) : List Point3D :=
  if pts.length ≤ 1 then
    pts
  else
    let mid := pts.length / 2
    mergeLowerHullAt t (topDownHullAt t (pts.take mid)) (topDownHullAt t (pts.drop mid))
termination_by pts.length
decreasing_by
  · simp only [List.length_take]; omega
  · simp only [List.length_drop]; omega

/-- Bottom-up movie-array merge function computing the kinetic 2D lower hull slice at time `t`
(`main.tex:66`). -/
public noncomputable def lowerHullMovieMerge (t : ℝ) (e₁ e₂ : MovieEntry Point3D) :
    MovieEntry Point3D where
  points := e₁.points ++ e₂.points
  events := mergeLowerHullAt t e₁.events e₂.events

/-- Bottom-up GPU movie-array divide-and-conquer 2D kinetic lower hull (`main.tex:66`): initializes
one singleton entry per input point and iterates `movieArrayMergeStep` for `⌈log₂ n⌉` rounds. -/
public noncomputable def bottomUpHullAt (t : ℝ) (pts : List Point3D) : List Point3D :=
  let init : MovieArray Point3D := pts.map (fun p ↦ { points := [p], events := [p] })
  let final := (movieArrayMergeStep (lowerHullMovieMerge t))^[Nat.clog 2 pts.length] init
  match final with
  | [e] => e.events
  | _ => []

/-- Top-down divide-and-conquer computes the exact `lowerHullAt pts t` (`main.tex:64`). -/
public theorem topDownHullAt_eq_lowerHullAt (t : ℝ) :
    ∀ pts : List Point3D, pts ≠ [] → pts.Pairwise (fun u v ↦ u 0 < v 0) →
      topDownHullAt t pts = lowerHullAt pts t := by
  intro pts
  induction hn : pts.length using Nat.strong_induction_on generalizing pts with
  | ind n ih =>
    intro hne hx
    conv_lhs => unfold topDownHullAt
    by_cases h1 : pts.length ≤ 1
    · simp only [h1, ↓reduceIte]
      have hlen1 : pts.length = 1 := by
        have := List.length_pos_of_ne_nil hne; omega
      obtain ⟨p, rfl⟩ := List.length_eq_one_iff.mp hlen1
      simp [lowerHullAt_eq]
    · simp only [h1, ↓reduceIte]
      set mid := pts.length / 2
      have hsplit : pts.take mid ++ pts.drop mid = pts := List.take_append_drop mid pts
      have hLne : pts.take mid ≠ [] := by
        intro h
        rcases List.take_eq_nil_iff.mp h with h0 | rfl
        · simp only [mid] at h0; omega
        · exact hne rfl
      have hRne : pts.drop mid ≠ [] := by
        intro h
        have hle := List.drop_eq_nil_iff.mp h
        simp only [mid] at hle
        omega
      have hx' : (pts.take mid ++ pts.drop mid).Pairwise (fun u v ↦ u 0 < v 0) := by
        rwa [hsplit]
      have hpw := List.pairwise_append.mp hx'
      have ihL := ih (pts.take mid).length (by simp [mid, ← hn]; omega)
        (pts.take mid) rfl hLne hpw.1
      have ihR := ih (pts.drop mid).length (by simp [mid, ← hn]; omega)
        (pts.drop mid) rfl hRne hpw.2.1
      rw [ihL, ihR, mergeLowerHullAt_eq_lowerHullAt_append hLne hRne hpw.1 hpw.2.1 hpw.2.2 t,
        hsplit]

private lemma movieArrayMergeStep_preserves_lowerHull (t : ℝ) :
    ∀ M : MovieArray Point3D,
      (M.flatMap MovieEntry.points).Pairwise (fun u v ↦ u 0 < v 0) →
      (∀ e ∈ M, e.points ≠ [] ∧ e.events = lowerHullAt e.points t) →
      ∀ e' ∈ movieArrayMergeStep (lowerHullMovieMerge t) M,
        e'.points ≠ [] ∧ e'.events = lowerHullAt e'.points t
  | [], _, _, e', he' => by simp at he'
  | [e], _, hM, e', he' => by
      simp only [movieArrayMergeStep_singleton, List.mem_singleton] at he'
      subst he'
      exact hM e' (by simp)
  | e₁ :: e₂ :: rest, hpw, hM, e', he' => by
      simp only [List.flatMap_cons] at hpw
      have h12 := List.pairwise_append.mp hpw
      have h2r := List.pairwise_append.mp h12.2.1
      have hsep12 : ∀ a ∈ e₁.points, ∀ b ∈ e₂.points, a 0 < b 0 :=
        fun a ha b hb ↦ h12.2.2 a ha b (List.mem_append_left _ hb)
      simp only [movieArrayMergeStep_cons_cons, List.mem_cons] at he'
      rcases he' with rfl | hrest
      · obtain ⟨hne1, hev1⟩ := hM e₁ (by simp)
        obtain ⟨hne2, hev2⟩ := hM e₂ (by simp)
        refine ⟨by simp [lowerHullMovieMerge, hne1], ?_⟩
        simp only [lowerHullMovieMerge, hev1, hev2]
        exact mergeLowerHullAt_eq_lowerHullAt_append hne1 hne2 h12.1 h2r.1 hsep12 t
      · exact movieArrayMergeStep_preserves_lowerHull t rest h2r.2.1
          (fun e he ↦ hM e (by simp [he])) e' hrest

/-- Exact correctness of bottom-up GPU movie-array divide-and-conquer (`main.tex:66`): after
`⌈log₂ n⌉` bottom-up merge rounds, `bottomUpHullAt t pts` equals `lowerHullAt pts t`. -/
public theorem bottomUpHullAt_eq_lowerHullAt (t : ℝ) {pts : List Point3D} (hne : pts ≠ [])
    (hx : pts.Pairwise (fun u v ↦ u 0 < v 0)) :
    bottomUpHullAt t pts = lowerHullAt pts t := by
  let init : MovieArray Point3D := pts.map (fun p ↦ { points := [p], events := [p] })
  have hinit_ne : init ≠ [] := by simp [init, hne]
  have hinit_len : init.length = pts.length := by simp [init]
  have hinit_flat : init.flatMap MovieEntry.points = pts := by
    simp only [init, List.flatMap_map]
    induction pts with
    | nil => rfl
    | cons p tl _ => simp
  have hinit_inv : ∀ e ∈ init, e.points ≠ [] ∧ e.events = lowerHullAt e.points t := by
    intro e he
    rcases List.mem_map.mp he with ⟨p, _, rfl⟩
    exact ⟨by simp, by simp [lowerHullAt_eq]⟩
  have hiter_inv : ∀ r : ℕ,
      (((movieArrayMergeStep (lowerHullMovieMerge t))^[r] init).flatMap MovieEntry.points = pts) ∧
      (∀ e ∈ (movieArrayMergeStep (lowerHullMovieMerge t))^[r] init,
        e.points ≠ [] ∧ e.events = lowerHullAt e.points t) := by
    intro r
    induction r with
    | zero => exact ⟨hinit_flat, hinit_inv⟩
    | succ k ih =>
        rw [Function.iterate_succ_apply']
        have hflat : (movieArrayMergeStep (lowerHullMovieMerge t)
            ((movieArrayMergeStep (lowerHullMovieMerge t))^[k] init)).flatMap MovieEntry.points =
            pts := by
          rw [movieArrayMergeStep_points_flatten _ (fun _ _ ↦ rfl), ih.1]
        refine ⟨hflat, ?_⟩
        exact movieArrayMergeStep_preserves_lowerHull t _ (by rw [ih.1]; exact hx) ih.2
  have hfinal_len :
      ((movieArrayMergeStep (lowerHullMovieMerge t))^[Nat.clog 2 pts.length] init).length = 1 := by
    rw [← hinit_len]
    exact iterate_movieArrayMergeStep_length _ hinit_ne
  obtain ⟨e, heq⟩ := List.length_eq_one_iff.mp hfinal_len
  obtain ⟨hflat, hinv⟩ := hiter_inv (Nat.clog 2 pts.length)
  rw [heq] at hflat hinv
  have hpts_eq : e.points = pts := by simpa using hflat
  have hev_eq : e.events = lowerHullAt pts t := by
    rw [← hpts_eq]
    exact (hinv e (by simp)).2
  simp only [bottomUpHullAt]
  rw [heq]
  exact hev_eq

/-- 3-way equivalence (`main.tex:64–66`): bottom-up GPU movie-array divide-and-conquer, top-down
recursive divide-and-conquer, and direct monotone-chain scan compute the identical 2D kinetic
lower hull at every time `t : ℝ`. -/
public theorem bottomUpHullAt_eq_topDownHullAt (t : ℝ) {pts : List Point3D} (hne : pts ≠ [])
    (hx : pts.Pairwise (fun u v ↦ u 0 < v 0)) :
    bottomUpHullAt t pts = topDownHullAt t pts := by
  rw [bottomUpHullAt_eq_lowerHullAt t hne hx, topDownHullAt_eq_lowerHullAt t pts hne hx]

end Papers.arxiv_1205_1171

end
