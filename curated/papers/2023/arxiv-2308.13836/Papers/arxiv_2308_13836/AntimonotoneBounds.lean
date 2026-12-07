module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aljoscha Meyer, "SoK: Authenticated Prefix
   Relations -- A Unified Perspective On Relative Time-Stamping and Append-Only Logs",
   arXiv:2308.13836, https://arxiv.org/abs/2308.13836. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_13836.LaminarSchemes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unified `d`-ary Antimonotone Certificate Size Bounds (`arXiv:2308.13836`, Section 6.3)

This module proves the exact positional certificate size bounds and tightness theorems for the
unified `d`-ary antimonotone binary linking scheme family (`d = 2` gives `G_ls2`, `d = 3` gives
`G_ls3`; `main.tex:721–735, 758–761`):

- `antimono_certPool_card_le`: for every `d ≥ 2` and every `n > V_d(1) = d + 1` (generation
  `t = genOf d hd n ≥ 2`), `|N⁺(antimonoCertPool d hd n)| ≤ (2 * d + 1) * t - (d + 1)`.
- `antimono_certPool_card_sharp`: for every `d ≥ 2` and every `t ≥ 2`, the first vertex
  `n = vertebra d (t - 1) + 1` of generation `t` achieves exact equality
  `|N⁺(antimonoCertPool d hd n)| = (2 * d + 1) * t - (d + 1)`.
-/

public section

namespace Papers.arxiv_2308_13836

/-! ## Algebraic `predCost` Calculus -/

private theorem predCost_union_at_cut {lo M : ℕ} {A B : Finset ℕ}
    (hloM : lo < M) (hMA : M ∈ A) (hMB : M ∈ B)
    (hA : ∀ u ∈ A, lo ≤ u ∧ u ≤ M) (hB : ∀ u ∈ B, M ≤ u) :
    predCost lo (A ∪ B) + 1 = predCost lo A + predCost M B := by
  have hinter : A ∩ B = {M} := by
    ext u
    simp only [Finset.mem_inter, Finset.mem_singleton]
    constructor
    · rintro ⟨huA, huB⟩
      have := (hA u huA).2
      have := hB u huB
      omega
    · rintro rfl
      exact ⟨hMA, hMB⟩
  have hcard : (A ∪ B).card + 1 = A.card + B.card := by
    have := Finset.card_union_add_card_inter A B
    rw [hinter, Finset.card_singleton] at this
    exact this
  set FA := A.filter fun u => lo < u ∧ u - 1 ∉ A
  set FB := B.filter fun u => M < u ∧ u - 1 ∉ B
  set FAB := (A ∪ B).filter fun u => lo < u ∧ u - 1 ∉ A ∪ B
  have hF_eq : FAB = FA ∪ FB := by
    ext u
    simp only [FAB, FA, FB, Finset.mem_filter, Finset.mem_union, not_or]
    constructor
    · rintro ⟨huA | huB, hlo_u, hnotA, hnotB⟩
      · exact Or.inl ⟨huA, hlo_u, hnotA⟩
      · by_cases huM : u = M
        · subst huM
          exact Or.inl ⟨hMA, hlo_u, hnotA⟩
        · have hMu : M < u := lt_of_le_of_ne (hB u huB) (Ne.symm huM)
          exact Or.inr ⟨huB, hMu, hnotB⟩
    · rintro (⟨huA, hlo_u, hnotA⟩ | ⟨huB, hMu, hnotB⟩)
      · refine ⟨Or.inl huA, hlo_u, hnotA, ?_⟩
        intro hmemB
        have := (hA u huA).2
        have := hB (u - 1) hmemB
        omega
      · refine ⟨Or.inr huB, lt_trans hloM hMu, ?_, hnotB⟩
        intro hmemA
        have := (hA (u - 1) hmemA).2
        have hEq : u - 1 = M := by omega
        rw [hEq] at hnotB
        exact hnotB hMB
  have hF_disj : Disjoint FA FB := by
    rw [Finset.disjoint_left]
    intro u huA huB
    have := (hA u (Finset.mem_filter.mp huA).1).2
    have := (Finset.mem_filter.mp huB).2.1
    omega
  simp only [predCost_eq_card_add_card_filter]
  change (A ∪ B).card + FAB.card + 1 = A.card + FA.card + (B.card + FB.card)
  rw [hF_eq, Finset.card_union_of_disjoint hF_disj]
  omega

private theorem predCost_image_add {lo c : ℕ} {S : Finset ℕ} :
    predCost (lo + c) (S.image (· + c)) = predCost lo S := by
  have hinj : Function.Injective (· + c) := fun _ _ h => Nat.add_right_cancel h
  have hfilt : ((S.image (· + c)).filter fun u => lo + c < u ∧ u - 1 ∉ S.image (· + c)) =
      (S.filter fun u => lo < u ∧ u - 1 ∉ S).image (· + c) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨u, hu, rfl⟩, hgt, hnot⟩
      refine ⟨u, ⟨hu, by omega, ?_⟩, rfl⟩
      intro hmem
      exact hnot ⟨u - 1, hmem, by omega⟩
    · rintro ⟨u, ⟨hu, hgt, hnot⟩, rfl⟩
      refine ⟨⟨u, hu, rfl⟩, by omega, ?_⟩
      rintro ⟨w, hw, heq⟩
      have : w = u - 1 := by omega
      subst this
      exact hnot hw
  simp only [predCost_eq_card_add_card_filter]
  rw [Finset.card_image_of_injective _ hinj, hfilt, Finset.card_image_of_injective _ hinj]

private theorem predCost_block_tops {base V q r : ℕ} (hV : 2 ≤ V) (hqr : q ≤ r) :
    predCost (base + q * V) ((Finset.Icc q r).image fun m => base + m * V) =
      2 * (r - q) + 1 := by
  have hinj : Function.Injective (fun m => base + m * V) := by
    intro a b h
    exact Nat.eq_of_mul_eq_mul_right (by omega) (Nat.add_left_cancel h)
  set B := (Finset.Icc q r).image fun m => base + m * V
  have hB_card : B.card = r - q + 1 := by
    rw [Finset.card_image_of_injective _ hinj, Nat.card_Icc]; omega
  have hF_eq : (B.filter fun u => base + q * V < u ∧ u - 1 ∉ B) =
      (Finset.Icc (q + 1) r).image fun m => base + m * V := by
    ext u
    simp only [B, Finset.mem_filter, Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨m, ⟨hm1, hm2⟩, rfl⟩, hgt, _⟩
      have hqm : q < m := by
        by_contra hle
        have : m * V ≤ q * V := Nat.mul_le_mul_right V (by omega)
        omega
      exact ⟨m, ⟨by omega, hm2⟩, rfl⟩
    · rintro ⟨m, ⟨hm1, hm2⟩, rfl⟩
      have hgt : base + q * V < base + m * V := by
        have : (q + 1) * V ≤ m * V := Nat.mul_le_mul_right V hm1
        rw [add_mul, one_mul] at this
        omega
      refine ⟨⟨m, ⟨by omega, hm2⟩, rfl⟩, hgt, ?_⟩
      rintro ⟨k, _, hkeq⟩
      rcases lt_or_ge k m with hkm | hmk
      · have h1 : (k + 1) * V ≤ m * V := Nat.mul_le_mul_right V hkm
        rw [add_mul, one_mul] at h1
        omega
      · have h1 : m * V ≤ k * V := Nat.mul_le_mul_right V hmk
        have hm1' : 1 ≤ m * V := by nlinarith
        omega
  rw [predCost_eq_card_add_card_filter]
  change B.card + (B.filter fun u => base + q * V < u ∧ u - 1 ∉ B).card = 2 * (r - q) + 1
  rw [hB_card, hF_eq, Finset.card_image_of_injective _ hinj, Nat.card_Icc]
  omega

private theorem predCost_pair_succ (M : ℕ) :
    predCost M ({M, M + 1} : Finset ℕ) = 2 := by
  have hcard : ({M, M + 1} : Finset ℕ).card = 2 := Finset.card_pair (by omega)
  have hfilt : (({M, M + 1} : Finset ℕ).filter
      fun u => M < u ∧ u - 1 ∉ ({M, M + 1} : Finset ℕ)) = ∅ := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
      iff_false, not_and]
    rintro (rfl | rfl) hgt hnot
    · omega
    · exact hnot (Or.inl (by omega))
  rw [predCost_eq_card_add_card_filter, hcard, hfilt, Finset.card_empty]

/-- Unified 4-piece block decomposition formula for `predCost`:
if `M j = base + j * V` (`V ≥ 2`), `q0 ≤ q < d`, `I_mid ⊆ [M q, M (q + 1)]` contains both
endpoints `M q` and `M (q + 1)`, then the 4-piece union `A_low ∪ I_mid ∪ A_high ∪ {M d, M d + 1}`
has `predCost (M q0) = 2 * (d - q0) - 1 + predCost (M q) I_mid`. -/
private theorem predCost_four_piece_blocks {base V q0 q d : ℕ} {I_mid : Finset ℕ}
    (hV : 2 ≤ V) (hq0 : q0 ≤ q) (hqd : q < d)
    (hMq : base + q * V ∈ I_mid) (hMq1 : base + (q + 1) * V ∈ I_mid)
    (hImid : ∀ u ∈ I_mid, base + q * V ≤ u ∧ u ≤ base + (q + 1) * V) :
    let M : ℕ → ℕ := fun j => base + j * V
    predCost (M q0)
        ((((Finset.Icc q0 q).image M ∪ I_mid) ∪ (Finset.Icc (q + 1) d).image M) ∪
          {M d, M d + 1}) =
      2 * (d - q0) - 1 + predCost (M q) I_mid := by
  dsimp only
  let M : ℕ → ℕ := fun j => base + j * V
  let A_low := (Finset.Icc q0 q).image M
  let A_high := (Finset.Icc (q + 1) d).image M
  let A_top : Finset ℕ := {M d, M d + 1}
  have hM_mono : ∀ a b, a ≤ b → M a ≤ M b := fun a b hab =>
    Nat.add_le_add_left (Nat.mul_le_mul_right V hab) base
  have hM_lt : ∀ a b, a < b → M a < M b := fun a b hab => by
    have : (a + 1) * V ≤ b * V := Nat.mul_le_mul_right V hab
    rw [add_mul, one_mul] at this
    simp only [M]; omega
  have hcost_low : predCost (M q0) A_low = 2 * (q - q0) + 1 :=
    predCost_block_tops hV hq0
  have hcost_high : predCost (M (q + 1)) A_high = 2 * (d - (q + 1)) + 1 :=
    predCost_block_tops hV (by omega)
  have hcost_top : predCost (M d) A_top = 2 := predCost_pair_succ (M d)
  have hcost_1 : predCost (M q0) (A_low ∪ I_mid) = 2 * (q - q0) + predCost (M q) I_mid := by
    by_cases hEq : q0 = q
    · subst hEq
      have hsub : A_low ∪ I_mid = I_mid := by
        ext u
        simp only [Finset.mem_union, A_low, Finset.Icc_self, Finset.image_singleton,
          Finset.mem_singleton]
        exact ⟨fun h => h.elim (fun he => he ▸ hMq) id, Or.inr⟩
      rw [hsub]; omega
    · have hcut1 := predCost_union_at_cut (A := A_low) (B := I_mid) (hM_lt q0 q (by omega))
        (Finset.mem_image.mpr ⟨q, Finset.mem_Icc.mpr ⟨hq0, le_rfl⟩, rfl⟩)
        hMq
        (fun u hu => by
          obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hu
          obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
          exact ⟨hM_mono q0 m hm1, hM_mono m q hm2⟩)
        (fun u hu => (hImid u hu).1)
      rw [hcost_low] at hcut1
      omega
  have hcut2 := predCost_union_at_cut (A := A_low ∪ I_mid) (B := A_high)
    (hM_lt q0 (q + 1) (by omega))
    (Finset.mem_union_right _ hMq1)
    (Finset.mem_image.mpr ⟨q + 1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, rfl⟩)
    (fun u hu => by
      rcases Finset.mem_union.mp hu with hL | hR
      · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hL
        obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
        exact ⟨hM_mono q0 m hm1, hM_mono m (q + 1) (by omega)⟩
      · have h := hImid u hR
        exact ⟨le_trans (hM_mono q0 q hq0) h.1, h.2⟩)
    (fun u hu => by
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hu
      exact hM_mono (q + 1) m (Finset.mem_Icc.mp hm).1)
  have hcut3 := predCost_union_at_cut (A := (A_low ∪ I_mid) ∪ A_high) (B := A_top)
    (hM_lt q0 d (by omega))
    (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨d, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, rfl⟩))
    (Finset.mem_insert_self _ _)
    (fun u hu => by
      rcases Finset.mem_union.mp hu with hLR | hH
      · rcases Finset.mem_union.mp hLR with hL | hR
        · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hL
          obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
          exact ⟨hM_mono q0 m hm1, hM_mono m d (by omega)⟩
        · have h := hImid u hR
          exact ⟨le_trans (hM_mono q0 q hq0) h.1, le_trans h.2 (hM_mono (q + 1) d (by omega))⟩
      · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hH
        obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
        exact ⟨hM_mono q0 m (by omega), hM_mono m d hm2⟩)
    (fun u hu => by
      simp only [A_top, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> omega)
  rw [hcost_top] at hcut3
  rw [hcost_1, hcost_high] at hcut2
  change predCost (M q0) (A_low ∪ I_mid ∪ A_high ∪ A_top) = 2 * (d - q0) - 1 + predCost (M q) I_mid
  omega

/-! ## Spine Decomposition and Unified Shifted-Block Lemmas -/

private theorem laminarPath_spine {d : ℕ} (hd : 2 ≤ d) (t : ℕ) :
    (laminarPath (antimonoJump d hd) (antimonoJump_isLaminar hd).1 1 (vertebra d t)).toFinset =
      (Finset.range (t + 1)).image (vertebra d) := by
  induction t with
  | zero =>
    simp [vertebra_zero, laminarPath_eq_singleton]
  | succ k ih =>
    have hgt1 : 1 < vertebra d (k + 1) := by
      have := vertebra_strictMono hd (Nat.zero_lt_succ k)
      simpa [vertebra_zero] using this
    have hstep : laminarStep (antimonoJump d hd) 1 (vertebra d (k + 1)) = vertebra d k := by
      rw [laminarStep_of_le _ (by rw [antimonoJump_vertebra hd k]; exact vertebra_pos d k),
        antimonoJump_vertebra hd k]
    rw [laminarPath_eq_cons _ _ le_rfl hgt1, hstep, List.toFinset_cons, ih]
    ext x
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact ⟨k + 1, by omega, rfl⟩
      · exact ⟨j, by omega, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      by_cases hjk : j = k + 1
      · exact Or.inl (by rw [hjk])
      · exact Or.inr ⟨j, by omega, rfl⟩

private theorem predCost_antimonoPoolIdx {d : ℕ} (hd : 2 ≤ d) {n : ℕ} (hn : 1 ≤ n)
    (ht : 1 ≤ genOf d hd n) :
    predCost 1 (antimonoPoolIdx d hd n) =
      predCost (vertebra d (genOf d hd n - 1))
        ((laminarPath (antimonoJump d hd) (antimonoJump_isLaminar hd).1 n
            (vertebra d (genOf d hd n))).toFinset ∪
          (laminarPath (antimonoJump d hd) (antimonoJump_isLaminar hd).1
            (vertebra d (genOf d hd n - 1)) n).toFinset) +
        2 * (genOf d hd n - 1) := by
  let t := genOf d hd n
  let S := (laminarPath (antimonoJump d hd) (antimonoJump_isLaminar hd).1 n
      (vertebra d t)).toFinset ∪
    (laminarPath (antimonoJump d hd) (antimonoJump_isLaminar hd).1 (vertebra d (t - 1)) n).toFinset
  let Sp := (Finset.range (t - 1)).image (vertebra d)
  have ht0 : t ≠ 0 := by omega
  have ⟨hhi, hlo⟩ := genOf_spec hd hn
  have hVlt : vertebra d (t - 1) < n := by
    rcases hlo with h0 | hlo
    · exact (ht0 h0).elim
    · exact hlo
  have hV_mem_S : vertebra d (t - 1) ∈ S := by
    apply Finset.mem_union_right
    rw [List.mem_toFinset]
    exact List.mem_of_getLast? (laminarPath_props _ _ (vertebra_pos d _) (le_of_lt hVlt)).2.1
  have hS_ge : ∀ u ∈ S, vertebra d (t - 1) ≤ u := by
    intro u hu
    simp only [S, Finset.mem_union, List.mem_toFinset] at hu
    rcases hu with h1 | h2
    · have := (laminarPath_props _ _ hn hhi).2.2.1 u h1; omega
    · exact (laminarPath_props _ _ (vertebra_pos d _) (le_of_lt hVlt)).2.2.1 u h2 |>.1
  have hSp_lt : ∀ u ∈ Sp, u < vertebra d (t - 1) := by
    intro u hu
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
    exact vertebra_strictMono hd (Finset.mem_range.mp hj)
  have hpool_eq : antimonoPoolIdx d hd n = S ∪ Sp := by
    have hgn0 : genOf d hd n ≠ 0 := ht0
    rw [antimonoPoolIdx_of_pos hd hgn0, laminarPath_spine hd (genOf d hd n - 1)]
    ext u
    simp only [S, Sp, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ((h1 | h2) | ⟨j, hj, rfl⟩)
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr h2)
      · by_cases hjt : j = t - 1
        · subst hjt; exact Or.inl (by simpa [S] using hV_mem_S)
        · exact Or.inr ⟨j, by omega, rfl⟩
    · rintro ((h1 | h2) | ⟨j, hj, rfl⟩)
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr h2)
      · exact Or.inr ⟨j, by omega, rfl⟩
  have hdisj : Disjoint S Sp := by
    rw [Finset.disjoint_left]
    intro u huS huSp
    have := hS_ge u huS
    have := hSp_lt u huSp
    omega
  have hSp_card : Sp.card = t - 1 := by
    rw [Finset.card_image_of_injective _ (vertebra_strictMono hd).injective, Finset.card_range]
  set F_all := (S ∪ Sp).filter fun u => 1 < u ∧ u - 1 ∉ S ∪ Sp
  set F_hi := S.filter fun u => vertebra d (t - 1) < u ∧ u - 1 ∉ S
  set F_sp := (Finset.Icc 1 (t - 1)).image (vertebra d)
  have hF_eq : F_all = F_hi ∪ F_sp := by
    ext u
    simp only [F_all, F_hi, F_sp, Finset.mem_filter, Finset.mem_union, Finset.mem_image,
      Finset.mem_Icc]
    constructor
    · rintro ⟨huS | huSp, hu1, hpred_not⟩
      · by_cases huV : u = vertebra d (t - 1)
        · subst huV
          right
          refine ⟨t - 1, ⟨?_, le_rfl⟩, rfl⟩
          by_contra ht1
          have : t - 1 = 0 := by omega
          rw [this, vertebra_zero] at hu1; omega
        · left
          have hgt : vertebra d (t - 1) < u := lt_of_le_of_ne (hS_ge u huS) (Ne.symm huV)
          exact ⟨huS, hgt, fun hm => hpred_not (Or.inl hm)⟩
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp huSp
        have hjlt : j < t - 1 := Finset.mem_range.mp hj
        have hj1 : 1 ≤ j := by
          by_contra hj0
          have : j = 0 := by omega
          subst this; simp [vertebra_zero] at hu1
        exact Or.inr ⟨j, ⟨hj1, le_of_lt hjlt⟩, rfl⟩
    · rintro (⟨huS, hgt, hpred_not⟩ | ⟨j, ⟨hj1, hj2⟩, rfl⟩)
      · refine ⟨Or.inl huS, lt_of_le_of_lt (vertebra_pos d _) hgt, ?_⟩
        rintro (hmS | hmSp)
        · exact hpred_not hmS
        · have := hSp_lt (u - 1) hmSp; omega
      · have hVgt1 : 1 < vertebra d j := by
          have := vertebra_strictMono hd (by omega : 0 < j)
          simpa [vertebra_zero] using this
        refine ⟨?_, hVgt1, ?_⟩
        · by_cases hjt : j = t - 1
          · exact Or.inl (hjt ▸ hV_mem_S)
          · exact Or.inr (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩)
        · rintro (hmS | hmSp)
          · have := hS_ge (vertebra d j - 1) hmS
            have := (vertebra_strictMono hd).monotone hj2
            omega
          · obtain ⟨r, hr, hreq⟩ := Finset.mem_image.mp hmSp
            have hrlt : r < j := by
              by_contra hge
              have := (vertebra_strictMono hd).monotone (by omega : j ≤ r)
              omega
            have hstep : 2 * vertebra d r + 1 ≤ vertebra d j := by
              have hmono := (vertebra_strictMono hd).monotone (by omega : r ≤ j - 1)
              have hj_eq : j = (j - 1) + 1 := by omega
              rw [hj_eq, vertebra_succ]
              nlinarith
            have hrpos := vertebra_pos d r
            omega
  have hF_disj : Disjoint F_hi F_sp := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    have hgt := (Finset.mem_filter.mp hu1).2.1
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu2
    have := (vertebra_strictMono hd).monotone (Finset.mem_Icc.mp hj).2
    omega
  have hF_sp_card : F_sp.card = t - 1 := by
    rw [Finset.card_image_of_injective _ (vertebra_strictMono hd).injective, Nat.card_Icc]
    omega
  simp only [predCost_eq_card_add_card_filter]
  rw [hpool_eq, Finset.card_union_of_disjoint hdisj, hSp_card]
  change (S.card + (t - 1)) + F_all.card = S.card + F_hi.card + 2 * (t - 1)
  rw [hF_eq, Finset.card_union_of_disjoint hF_disj, hF_sp_card]
  omega

private theorem antimonoJump_subblock {d : ℕ} (hd : 2 ≤ d) (t r u : ℕ)
    (hr : r < d) (hu1 : 1 ≤ u) (hu2 : u ≤ vertebra d t) :
    ((∃ j, u = vertebra d j) →
      antimonoJump d hd (vertebra d (t + 1) + r * vertebra d t + u) =
        vertebra d (t + 1) + r * vertebra d t) ∧
    ((¬ ∃ j, u = vertebra d j) →
      antimonoJump d hd (vertebra d (t + 1) + r * vertebra d t + u) =
        vertebra d (t + 1) + r * vertebra d t + antimonoJump d hd u) := by
  have hVpos : 1 ≤ vertebra d t := vertebra_pos d t
  have hVW : vertebra d t < vertebra d (t + 1) := vertebra_strictMono hd (Nat.lt_succ_self t)
  by_cases hr0 : r = 0
  · subst hr0
    simp only [zero_mul, add_zero]
    have h1 : vertebra d (t + 1) + u = 1 * vertebra d (t + 1) + u := by omega
    constructor
    · intro hsp
      rw [h1, antimonoJump_shift_spine hd (t + 1) 1 u le_rfl (by omega) hu1
        (le_trans hu2 (le_of_lt hVW)) hsp, one_mul]
    · intro hnon
      rw [h1, antimonoJump_shift_nonspine hd (t + 1) 1 u le_rfl (by omega) hu1
        (le_trans hu2 (le_of_lt hVW)) hnon, one_mul]
  · have hr1 : 1 ≤ r := by omega
    have hru_lo : vertebra d t < r * vertebra d t + u := by nlinarith
    have hru_hi : r * vertebra d t + u < vertebra d (t + 1) := by
      have h1 : r * vertebra d t + u ≤ (d - 1) * vertebra d t + vertebra d t := by
        have : r ≤ d - 1 := by omega
        nlinarith
      have h2 : (d - 1) * vertebra d t + vertebra d t = d * vertebra d t := by
        have : d = (d - 1) + 1 := by omega
        nlinarith
      rw [vertebra_succ]; omega
    have hru_non : ¬ ∃ j, r * vertebra d t + u = vertebra d j := by
      rintro ⟨j, hj⟩
      rcases le_or_gt j t with hjt | htj
      · have := (vertebra_strictMono hd).monotone hjt; omega
      · have := (vertebra_strictMono hd).monotone (by omega : t + 1 ≤ j); omega
    have h1 : vertebra d (t + 1) + r * vertebra d t + u =
        1 * vertebra d (t + 1) + (r * vertebra d t + u) := by omega
    have houter : antimonoJump d hd (vertebra d (t + 1) + r * vertebra d t + u) =
        vertebra d (t + 1) + antimonoJump d hd (r * vertebra d t + u) := by
      rw [h1, antimonoJump_shift_nonspine hd (t + 1) 1 (r * vertebra d t + u) le_rfl (by omega)
        (by omega) (le_of_lt hru_hi) hru_non, one_mul]
    constructor
    · intro hsp
      rw [houter, antimonoJump_shift_spine hd t r u hr1 hr hu1 hu2 hsp]
    · intro hnon
      rw [houter, antimonoJump_shift_nonspine hd t r u hr1 hr hu1 hu2 hnon]
      omega

private theorem laminarPath_shifted_copy {d : ℕ} (hd : 2 ≤ d) (t B : ℕ)
    (hBV : vertebra d t ≤ B)
    (hsp_rule : ∀ u, 1 ≤ u → u ≤ vertebra d t → (∃ j, u = vertebra d j) →
      antimonoJump d hd (B + u) = B)
    (hnon_rule : ∀ u, 1 ≤ u → u ≤ vertebra d t → (¬ ∃ j, u = vertebra d j) →
      antimonoJump d hd (B + u) = B + antimonoJump d hd u) :
    (∀ a b, 1 ≤ a → a ≤ b → b ≤ vertebra d t →
      laminarPath (antimonoJump d hd) (antimonoJump_isLaminar hd).1 (B + a) (B + b) =
        (laminarPath (antimonoJump d hd) (antimonoJump_isLaminar hd).1
          (vertebra d t + a) (vertebra d t + b)).map (· + (B - vertebra d t))) ∧
    (∀ x, 1 ≤ x → x ≤ vertebra d t →
      laminarPath (antimonoJump d hd) (antimonoJump_isLaminar hd).1 B (B + x) =
        (laminarPath (antimonoJump d hd) (antimonoJump_isLaminar hd).1
          (vertebra d t) (vertebra d t + x)).map (· + (B - vertebra d t))) := by
  have hVpos : 1 ≤ vertebra d t := vertebra_pos d t
  have hV_sp : ∀ u, 1 ≤ u → u ≤ vertebra d t → (∃ j, u = vertebra d j) →
      antimonoJump d hd (vertebra d t + u) = vertebra d t := by
    intro u hu1 hu2 hsp
    simpa [one_mul] using antimonoJump_shift_spine hd t 1 u le_rfl (by omega) hu1 hu2 hsp
  have hV_non : ∀ u, 1 ≤ u → u ≤ vertebra d t → (¬ ∃ j, u = vertebra d j) →
      antimonoJump d hd (vertebra d t + u) = vertebra d t + antimonoJump d hd u := by
    intro u hu1 hu2 hnon
    simpa [one_mul] using antimonoJump_shift_nonspine hd t 1 u le_rfl (by omega) hu1 hu2 hnon
  constructor
  · intro a b ha hab hb
    induction b using Nat.strongRecOn with
    | ind b ih =>
      by_cases hEq : a = b
      · subst hEq
        rw [laminarPath_eq_singleton, laminarPath_eq_singleton]
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
        omega
      · have hlt : a < b := Nat.lt_of_le_of_ne hab hEq
        by_cases hsp : ∃ j, b = vertebra d j
        · have hstB : laminarStep (antimonoJump d hd) (B + a) (B + b) = B + (b - 1) := by
            rw [laminarStep_of_lt _ (by rw [hsp_rule b (by omega) hb hsp]; omega)]; omega
          have hstV : laminarStep (antimonoJump d hd) (vertebra d t + a) (vertebra d t + b) =
              vertebra d t + (b - 1) := by
            rw [laminarStep_of_lt _ (by rw [hV_sp b (by omega) hb hsp]; omega)]; omega
          rw [laminarPath_eq_cons _ _ (by omega) (by omega), hstB]
          conv_rhs => rw [laminarPath_eq_cons _ _ (by omega) (by omega), hstV]
          rw [List.map_cons, ih (b - 1) (by omega) (by omega) (by omega)]
          congr 1; omega
        · have hfB : antimonoJump d hd (B + b) = B + antimonoJump d hd b :=
            hnon_rule b (by omega) hb hsp
          have hfV : antimonoJump d hd (vertebra d t + b) = vertebra d t + antimonoJump d hd b :=
            hV_non b (by omega) hb hsp
          by_cases haf : a ≤ antimonoJump d hd b
          · have hstB : laminarStep (antimonoJump d hd) (B + a) (B + b) =
                B + antimonoJump d hd b := by
              rw [laminarStep_of_le _ (by rw [hfB]; omega), hfB]
            have hstV : laminarStep (antimonoJump d hd) (vertebra d t + a) (vertebra d t + b) =
                vertebra d t + antimonoJump d hd b := by
              rw [laminarStep_of_le _ (by rw [hfV]; omega), hfV]
            have hfb_lt : antimonoJump d hd b < b := ((antimonoJump_isLaminar hd).1 b (by omega)).2
            rw [laminarPath_eq_cons _ _ (by omega) (by omega), hstB]
            conv_rhs => rw [laminarPath_eq_cons _ _ (by omega) (by omega), hstV]
            rw [List.map_cons, ih (antimonoJump d hd b) hfb_lt haf (le_trans (le_of_lt hfb_lt) hb)]
            congr 1; omega
          · have hstB : laminarStep (antimonoJump d hd) (B + a) (B + b) = B + (b - 1) := by
              rw [laminarStep_of_lt _ (by rw [hfB]; omega)]; omega
            have hstV : laminarStep (antimonoJump d hd) (vertebra d t + a) (vertebra d t + b) =
                vertebra d t + (b - 1) := by
              rw [laminarStep_of_lt _ (by rw [hfV]; omega)]; omega
            rw [laminarPath_eq_cons _ _ (by omega) (by omega), hstB]
            conv_rhs => rw [laminarPath_eq_cons _ _ (by omega) (by omega), hstV]
            rw [List.map_cons, ih (b - 1) (by omega) (by omega) (by omega)]
            congr 1; omega
  · intro x hx1 hx2
    induction x using Nat.strongRecOn with
    | ind x ih =>
      by_cases hsp : ∃ j, x = vertebra d j
      · have hstB : laminarStep (antimonoJump d hd) B (B + x) = B := by
          rw [laminarStep_of_le _ (by rw [hsp_rule x hx1 hx2 hsp]), hsp_rule x hx1 hx2 hsp]
        have hstV : laminarStep (antimonoJump d hd) (vertebra d t) (vertebra d t + x) =
            vertebra d t := by
          rw [laminarStep_of_le _ (by rw [hV_sp x hx1 hx2 hsp]), hV_sp x hx1 hx2 hsp]
        rw [laminarPath_eq_cons _ _ (by omega) (by omega), hstB]
        conv_rhs => rw [laminarPath_eq_cons _ _ hVpos (by omega), hstV]
        rw [List.map_cons, laminarPath_eq_singleton, laminarPath_eq_singleton]
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
        omega
      · have hstB : laminarStep (antimonoJump d hd) B (B + x) = B + antimonoJump d hd x := by
          rw [laminarStep_of_le _ (by rw [hnon_rule x hx1 hx2 hsp]; omega),
            hnon_rule x hx1 hx2 hsp]
        have hstV : laminarStep (antimonoJump d hd) (vertebra d t) (vertebra d t + x) =
            vertebra d t + antimonoJump d hd x := by
          rw [laminarStep_of_le _ (by rw [hV_non x hx1 hx2 hsp]; omega), hV_non x hx1 hx2 hsp]
        have hx2' : 2 ≤ x := by
          by_contra hlt2; exact hsp ⟨0, by simp [vertebra_zero]; omega⟩
        have ⟨hfx1, hfxlt⟩ := (antimonoJump_isLaminar hd).1 x hx2'
        rw [laminarPath_eq_cons _ _ (by omega) (by omega), hstB]
        conv_rhs => rw [laminarPath_eq_cons _ _ hVpos (by omega), hstV]
        rw [List.map_cons, ih (antimonoJump d hd x) hfxlt hfx1 (le_trans (le_of_lt hfxlt) hx2)]
        congr 1; omega

private theorem laminarPath_block_tops_prefix {d : ℕ} (hd : 2 ≤ d)
    {base V q r s : ℕ} (hV : 1 ≤ V) (hqr : q ≤ r) (hs1 : 1 ≤ s) (hs : s ≤ base + q * V)
    (hstep_top : ∀ m, q < m → m ≤ r →
      antimonoJump d hd (base + m * V) = base + (m - 1) * V) :
    (laminarPath (antimonoJump d hd) (antimonoJump_isLaminar hd).1 s (base + r * V)).toFinset =
      ((Finset.Icc q r).image fun m => base + m * V) ∪
        (laminarPath (antimonoJump d hd) (antimonoJump_isLaminar hd).1 s
          (base + q * V)).toFinset := by
  induction r with
  | zero =>
    have hq0 : q = 0 := by omega
    subst hq0
    have hmem : base + 0 * V ∈
        laminarPath (antimonoJump d hd) (antimonoJump_isLaminar hd).1 s (base + 0 * V) :=
      List.mem_of_head? (laminarPath_props _ _ hs1 hs).1
    ext u
    simp only [Finset.Icc_self, Finset.image_singleton, Finset.mem_union, Finset.mem_singleton,
      List.mem_toFinset]
    exact ⟨Or.inr, fun h => h.elim (fun he => he ▸ hmem) id⟩
  | succ k ih =>
    by_cases hEq : q = k + 1
    · subst hEq
      have hmem : base + (k + 1) * V ∈
          laminarPath (antimonoJump d hd) (antimonoJump_isLaminar hd).1 s (base + (k + 1) * V) :=
        List.mem_of_head? (laminarPath_props _ _ hs1 hs).1
      ext u
      simp only [Finset.Icc_self, Finset.image_singleton, Finset.mem_union, Finset.mem_singleton,
        List.mem_toFinset]
      exact ⟨Or.inr, fun h => h.elim (fun he => he ▸ hmem) id⟩
    · have hqk : q ≤ k := by omega
      have hlt : s < base + (k + 1) * V := by
        have : (q + 1) * V ≤ (k + 1) * V := Nat.mul_le_mul_right V (by omega)
        rw [add_mul, one_mul] at this
        omega
      have hf_eq : antimonoJump d hd (base + (k + 1) * V) = base + k * V := by
        simpa using hstep_top (k + 1) (by omega) le_rfl
      have hs_le_k : s ≤ base + k * V :=
        le_trans hs (Nat.add_le_add_left (Nat.mul_le_mul_right V hqk) base)
      have hst : laminarStep (antimonoJump d hd) s (base + (k + 1) * V) = base + k * V := by
        rw [laminarStep_of_le _ (by rw [hf_eq]; exact hs_le_k), hf_eq]
      rw [laminarPath_eq_cons _ _ hs1 hlt, hst, List.toFinset_cons,
        ih hqk (fun m hm1 hm2 => hstep_top m hm1 (by omega))]
      ext u
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
      constructor
      · rintro (rfl | ⟨m, ⟨hm1, hm2⟩, rfl⟩ | h)
        · exact Or.inl ⟨k + 1, ⟨by omega, le_rfl⟩, rfl⟩
        · exact Or.inl ⟨m, ⟨hm1, by omega⟩, rfl⟩
        · exact Or.inr h
      · rintro (⟨m, ⟨hm1, hm2⟩, rfl⟩ | h)
        · by_cases hmk : m = k + 1
          · exact Or.inl (by rw [hmk])
          · exact Or.inr (Or.inl ⟨m, ⟨hm1, by omega⟩, rfl⟩)
        · exact Or.inr (Or.inr h)

/-! ## Unified Exact Recursion & Tightness for `d`-ary Antimonotone Pools -/

private def innerBlockSet {d : ℕ} (hd : 2 ≤ d) (t x : ℕ) : Finset ℕ :=
  (laminarPath (antimonoJump d hd) (antimonoJump_isLaminar hd).1
      (vertebra d t + x) (2 * vertebra d t)).toFinset ∪
    (laminarPath (antimonoJump d hd) (antimonoJump_isLaminar hd).1
      (vertebra d t) (vertebra d t + x)).toFinset

private theorem antimono_inner_cost_step {d : ℕ} (hd : 2 ≤ d) (t r z : ℕ)
    (ht : 1 ≤ t) (hr : r < d) (hz1 : 1 ≤ z) (hz2 : z ≤ vertebra d t) :
    predCost (vertebra d (t + 1)) (innerBlockSet hd (t + 1) (r * vertebra d t + z)) =
      (2 * d - 1) + predCost (vertebra d t) (innerBlockSet hd t z) := by
  have hVpos : 1 ≤ vertebra d t := vertebra_pos d t
  have hV2 : 2 ≤ vertebra d t := by
    have : vertebra d 1 ≤ vertebra d t := (vertebra_strictMono hd).monotone ht
    simp only [vertebra_succ, vertebra_zero] at this; omega
  let M : ℕ → ℕ := fun j => vertebra d (t + 1) + j * vertebra d t
  have hMd : M d = 2 * vertebra d (t + 1) - 1 := by simp only [M, vertebra_succ]; omega
  have h2W : 2 * vertebra d (t + 1) = M d + 1 := by simp only [M, vertebra_succ]; omega
  have htop_jump : ∀ m, 0 < m → m ≤ d → antimonoJump d hd (M m) = M (m - 1) := by
    intro m hm1 hm2
    have hMm : M m = vertebra d (t + 1) + (m - 1) * vertebra d t + vertebra d t := by
      simp only [M]
      have : m * vertebra d t = (m - 1) * vertebra d t + vertebra d t := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, add_mul, one_mul]
      omega
    rw [hMm]
    exact (antimonoJump_subblock hd t (m - 1) (vertebra d t) (by omega) hVpos le_rfl).1 ⟨t, rfl⟩
  have hf_2W : antimonoJump d hd (2 * vertebra d (t + 1)) = vertebra d (t + 1) := by
    have h2 : 2 * vertebra d (t + 1) = 1 * vertebra d (t + 1) + vertebra d (t + 1) := by omega
    rw [h2, antimonoJump_shift_spine hd (t + 1) 1 (vertebra d (t + 1)) le_rfl (by omega)
      (vertebra_pos d (t + 1)) le_rfl ⟨t + 1, rfl⟩, one_mul]
  have hWx_lt : vertebra d (t + 1) + (r * vertebra d t + z) < 2 * vertebra d (t + 1) := by
    have hle : r * vertebra d t + z ≤ (d - 1) * vertebra d t + vertebra d t := by
      have : r ≤ d - 1 := by omega
      nlinarith
    have hsum : (d - 1) * vertebra d t + vertebra d t = d * vertebra d t := by
      have : d = (d - 1) + 1 := by omega
      nlinarith
    rw [vertebra_succ]; omega
  have hstep_2W : laminarStep (antimonoJump d hd) (vertebra d (t + 1) + (r * vertebra d t + z))
      (2 * vertebra d (t + 1)) = M d := by
    rw [laminarStep_of_lt _ (by rw [hf_2W]; omega), hMd]
  have hWx_le_Mr1 : vertebra d (t + 1) + (r * vertebra d t + z) ≤ M (r + 1) := by
    simp only [M, add_mul, one_mul]; omega
  have hupper : (laminarPath (antimonoJump d hd) (antimonoJump_isLaminar hd).1
      (vertebra d (t + 1) + (r * vertebra d t + z)) (2 * vertebra d (t + 1))).toFinset =
      ({M d, M d + 1} : Finset ℕ) ∪ ((Finset.Icc (r + 1) d).image M) ∪
      (laminarPath (antimonoJump d hd) (antimonoJump_isLaminar hd).1
        (M r + z) (M r + vertebra d t)).toFinset := by
    rw [laminarPath_eq_cons _ _ (by omega) hWx_lt, hstep_2W, List.toFinset_cons]
    rw [laminarPath_block_tops_prefix hd hVpos (by omega : r + 1 ≤ d) (by omega) hWx_le_Mr1
      (fun m hm1 hm2 => htop_jump m (by omega) hm2)]
    have hMr1 : vertebra d (t + 1) + (r + 1) * vertebra d t = M r + vertebra d t := by
      simp only [M, add_mul, one_mul]; omega
    have hWx_eq : vertebra d (t + 1) + (r * vertebra d t + z) = M r + z := by
      simp only [M]; omega
    have hMd_mem : M d ∈ (Finset.Icc (r + 1) d).image M :=
      Finset.mem_image.mpr ⟨d, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, rfl⟩
    rw [hMr1, hWx_eq, h2W]
    ext u
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
    change u = M d + 1 ∨ u ∈ (Finset.Icc (r + 1) d).image M ∨ _ ↔ _
    constructor
    · rintro (rfl | h | h)
      · exact Or.inl (Or.inl (Or.inr rfl))
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    · rintro (((rfl | rfl) | h) | h)
      · exact Or.inr (Or.inl hMd_mem)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  have hbar_Mr : ∀ a, M r < a → a ≤ M r + z → M r ≤ antimonoJump d hd a := by
    intro a ha1 ha2
    have ha_eq : a = vertebra d (t + 1) + r * vertebra d t + (a - M r) := by
      simp only [M] at ha1 ⊢; omega
    have hu1 : 1 ≤ a - M r := by omega
    have hu2 : a - M r ≤ vertebra d t := by omega
    rw [ha_eq]
    by_cases hsp : ∃ k, a - M r = vertebra d k
    · rw [(antimonoJump_subblock hd t r (a - M r) hr hu1 hu2).1 hsp]
    · rw [(antimonoJump_subblock hd t r (a - M r) hr hu1 hu2).2 hsp]; exact Nat.le_add_right _ _
  have hlower : (laminarPath (antimonoJump d hd) (antimonoJump_isLaminar hd).1
      (vertebra d (t + 1)) (vertebra d (t + 1) + (r * vertebra d t + z))).toFinset =
      (laminarPath (antimonoJump d hd) (antimonoJump_isLaminar hd).1 (M r) (M r + z)).toFinset ∪
      ((Finset.Icc 0 r).image M) := by
    have hWx_eq : vertebra d (t + 1) + (r * vertebra d t + z) = M r + z := by simp only [M]; omega
    rw [hWx_eq, laminarPath_split_of_barrier_toFinset _ _ (vertebra_pos d (t + 1))
      (by simp only [M]; omega) (by omega) hbar_Mr]
    have hM0 : vertebra d (t + 1) = vertebra d (t + 1) + 0 * vertebra d t := by simp
    conv_lhs =>
      arg 2
      rw [hM0]
    rw [laminarPath_block_tops_prefix hd hVpos (Nat.zero_le r) (by omega) le_rfl
      (fun m hm1 hm2 => htop_jump m hm1 (by omega)), laminarPath_eq_singleton]
    have h0_mem : M 0 ∈ (Finset.Icc 0 r).image M :=
      Finset.mem_image.mpr ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le r⟩, rfl⟩
    ext u
    simp only [Finset.mem_union, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
      Finset.mem_singleton]
    change _ ∨ u ∈ (Finset.Icc 0 r).image M ∨ u = M 0 ↔ _
    constructor
    · rintro (h | h | rfl)
      · exact Or.inl h
      · exact Or.inr h
      · exact Or.inr h0_mem
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  let I_mid := (laminarPath (antimonoJump d hd) (antimonoJump_isLaminar hd).1
      (M r + z) (M r + vertebra d t)).toFinset ∪
    (laminarPath (antimonoJump d hd) (antimonoJump_isLaminar hd).1 (M r) (M r + z)).toFinset
  have hUnion : innerBlockSet hd (t + 1) (r * vertebra d t + z) =
      ((((Finset.Icc 0 r).image M ∪ I_mid) ∪ (Finset.Icc (r + 1) d).image M) ∪ {M d, M d + 1}) := by
    unfold innerBlockSet
    rw [hupper, hlower]
    ext u; simp only [Finset.mem_union, I_mid]; tauto
  have hVW_le : vertebra d t ≤ M r := by
    have hlt : vertebra d t < vertebra d (t + 1) := vertebra_strictMono hd (Nat.lt_succ_self t)
    simp only [M]; omega
  have hshift := laminarPath_shifted_copy hd t (M r) hVW_le
    (fun u hu1 hu2 hsp => (antimonoJump_subblock hd t r u hr hu1 hu2).1 hsp)
    (fun u hu1 hu2 hnon => (antimonoJump_subblock hd t r u hr hu1 hu2).2 hnon)
  have hImid_eq : I_mid = (innerBlockSet hd t z).image (· + (M r - vertebra d t)) := by
    dsimp only [I_mid]
    unfold innerBlockSet
    rw [hshift.1 z (vertebra d t) hz1 hz2 le_rfl, hshift.2 z hz1 hz2]
    have h2V : vertebra d t + vertebra d t = 2 * vertebra d t := by omega
    rw [h2V]
    ext u
    simp only [Finset.mem_union, List.mem_toFinset, List.mem_map, Finset.mem_image]
    constructor
    · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
      · exact ⟨a, Or.inl ha, rfl⟩
      · exact ⟨a, Or.inr ha, rfl⟩
    · rintro ⟨a, ha | ha, rfl⟩
      · exact Or.inl ⟨a, ha, rfl⟩
      · exact Or.inr ⟨a, ha, rfl⟩
  have hcost_mid : predCost (M r) I_mid = predCost (vertebra d t) (innerBlockSet hd t z) := by
    rw [hImid_eq]
    have hMr_eq : M r = vertebra d t + (M r - vertebra d t) := by omega
    conv_lhs => arg 1; rw [hMr_eq]
    exact predCost_image_add
  have hMr_in : M r ∈ I_mid :=
    Finset.mem_union_right _ (List.mem_toFinset.mpr
      (List.mem_of_getLast? (laminarPath_props _ _ (by simp only [M]; omega) (by omega)).2.1))
  have hMr1_in : M (r + 1) ∈ I_mid := by
    have hEq : M (r + 1) = M r + vertebra d t := by simp only [M, add_mul, one_mul]; omega
    rw [hEq]
    exact Finset.mem_union_left _ (List.mem_toFinset.mpr
      (List.mem_of_head? (laminarPath_props _ _ (by simp only [M]; omega) (by omega)).1))
  have hImid_rng : ∀ u ∈ I_mid, M r ≤ u ∧ u ≤ M (r + 1) := by
    intro u hu
    have hEq : M (r + 1) = M r + vertebra d t := by simp only [M, add_mul, one_mul]; omega
    rw [hEq]
    simp only [I_mid, Finset.mem_union, List.mem_toFinset] at hu
    rcases hu with h1 | h2
    · have := (laminarPath_props _ _ (by simp only [M]; omega) (by omega)).2.2.1 u h1; omega
    · have := (laminarPath_props _ _ (by simp only [M]; omega) (by omega)).2.2.1 u h2; omega
  have h4 := predCost_four_piece_blocks (base := vertebra d (t + 1)) (V := vertebra d t)
    hV2 (Nat.zero_le r) hr hMr_in hMr1_in hImid_rng
  rw [hUnion]
  have hM0 : vertebra d (t + 1) = M 0 := by simp [M]
  rw [hM0, h4, hcost_mid]
  simp

private theorem antimono_inner_cost_base {d : ℕ} (hd : 2 ≤ d) {x : ℕ}
    (hx1 : 1 ≤ x) (hx2 : x ≤ vertebra d 1) :
    predCost (vertebra d 1) (innerBlockSet hd 1 x) ≤ d + 2 ∧
    (x < vertebra d 1 → predCost (vertebra d 1) (innerBlockSet hd 1 x) = d + 2) := by
  have hV : vertebra d 1 = d + 1 := by simp [vertebra_succ, vertebra_zero]
  have h2V : antimonoJump d hd (2 * vertebra d 1) = vertebra d 1 := by
    have h2 : 2 * vertebra d 1 = 1 * vertebra d 1 + vertebra d 1 := by omega
    rw [h2, antimonoJump_shift_spine hd 1 1 (vertebra d 1) le_rfl (by omega) (vertebra_pos d 1)
      le_rfl ⟨1, rfl⟩, one_mul]
  have hf_eq : ∀ u, 1 ≤ u → u < vertebra d 1 →
      antimonoJump d hd (vertebra d 1 + u) = vertebra d 1 + u - 1 := by
    intro u hu1 hu2
    by_cases hsp : ∃ j, u = vertebra d j
    · obtain ⟨j, hj⟩ := hsp
      cases j with
      | zero =>
        simp only [vertebra_zero] at hj; subst hj
        have h := antimonoJump_shift_spine hd 1 1 1 le_rfl (by omega) le_rfl (vertebra_pos d 1)
          ⟨0, rfl⟩
        simp only [one_mul] at h
        rw [h]; omega
      | succ m =>
        have : vertebra d 1 ≤ vertebra d (m + 1) := (vertebra_strictMono hd).monotone (by omega)
        omega
    · have hu_gt1 : 2 ≤ u := by
        by_contra hlt2; exact hsp ⟨0, by simp [vertebra_zero]; omega⟩
      have hfu : antimonoJump d hd u = u - 1 := by
        have hu_eq : u = (u - 1) * vertebra d 0 + 1 := by simp [vertebra_zero]; omega
        have h := antimonoJump_shift_spine hd 0 (u - 1) 1 (by omega) (by omega) le_rfl
          (by simp [vertebra_zero]) ⟨0, rfl⟩
        rw [← hu_eq] at h
        simpa [vertebra_zero] using h
      have h := antimonoJump_shift_nonspine hd 1 1 u le_rfl (by omega) hu1 (le_of_lt hu2) hsp
      simp only [one_mul] at h
      rw [h, hfu]; omega
  by_cases hxV : x = vertebra d 1
  · subst hxV
    have hstep : laminarStep (antimonoJump d hd) (vertebra d 1) (2 * vertebra d 1) =
        vertebra d 1 := by
      rw [laminarStep_of_le _ (by rw [h2V]), h2V]
    have hI : innerBlockSet hd 1 (vertebra d 1) = {2 * vertebra d 1, vertebra d 1} := by
      unfold innerBlockSet
      have h2 : vertebra d 1 + vertebra d 1 = 2 * vertebra d 1 := by omega
      rw [h2, laminarPath_eq_singleton,
        laminarPath_eq_cons _ _ (vertebra_pos d 1) (by omega), hstep, laminarPath_eq_singleton]
      ext u; simp
    refine ⟨?_, fun hlt => (lt_irrefl _ hlt).elim⟩
    rw [hI, predCost_eq_card_add_card_filter]
    have hc1 : ({2 * vertebra d 1, vertebra d 1} : Finset ℕ).card ≤ 2 := Finset.card_le_two
    have hc2 : (({2 * vertebra d 1, vertebra d 1} : Finset ℕ).filter
        fun u => vertebra d 1 < u ∧ u - 1 ∉ ({2 * vertebra d 1, vertebra d 1} : Finset ℕ)).card ≤
        1 := by
      have hsub : (({2 * vertebra d 1, vertebra d 1} : Finset ℕ).filter
          fun u => vertebra d 1 < u ∧ u - 1 ∉ ({2 * vertebra d 1, vertebra d 1} : Finset ℕ)) ⊆
          {2 * vertebra d 1} := by
        intro u hu
        have ⟨hu1, hu2, _⟩ := Finset.mem_filter.mp hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu1 ⊢
        omega
      exact le_trans (Finset.card_le_card hsub) (by simp)
    omega
  · have hI : innerBlockSet hd 1 x = Finset.Icc (vertebra d 1) (2 * vertebra d 1) := by
      apply Finset.Subset.antisymm
      · intro u hu
        simp only [innerBlockSet, Finset.mem_union, List.mem_toFinset] at hu
        rcases hu with h1 | h2
        · have := (laminarPath_props _ _ (by omega) (by omega)).2.2.1 u h1
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · have := (laminarPath_props _ _ (vertebra_pos d 1) (by omega)).2.2.1 u h2
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro u hu
        obtain ⟨hu1, hu2⟩ := Finset.mem_Icc.mp hu
        simp only [innerBlockSet, Finset.mem_union, List.mem_toFinset]
        by_cases hux : vertebra d 1 + x ≤ u
        · left
          refine mem_laminarPath_of_no_jump_over _ _ (by omega) hux hu2 ?_
          intro a ha1 ha2 hfa
          by_cases ha_top : a = 2 * vertebra d 1
          · subst ha_top; rw [h2V] at hfa; omega
          · have ha_eq : a = vertebra d 1 + (a - vertebra d 1) := by omega
            rw [ha_eq, hf_eq (a - vertebra d 1) (by omega) (by omega)]; omega
        · right
          refine mem_laminarPath_of_no_jump_over _ _ (vertebra_pos d 1) hu1 (by omega) ?_
          intro a ha1 ha2 _
          have ha_eq : a = vertebra d 1 + (a - vertebra d 1) := by omega
          rw [ha_eq, hf_eq (a - vertebra d 1) (by omega) (by omega)]; omega
    have hval : predCost (vertebra d 1) (innerBlockSet hd 1 x) = d + 2 := by
      rw [hI]
      have hfilt : ((Finset.Icc (vertebra d 1) (2 * vertebra d 1)).filter
          fun u => vertebra d 1 < u ∧
            u - 1 ∉ Finset.Icc (vertebra d 1) (2 * vertebra d 1)) = ∅ := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
        rintro ⟨⟨_, hu2⟩, hgt, hnot⟩
        exact hnot ⟨by omega, by omega⟩
      rw [predCost_eq_card_add_card_filter, hfilt, Finset.card_empty, Nat.card_Icc]
      omega
    exact ⟨le_of_eq hval, fun _ => hval⟩

private theorem antimono_inner_cost_bound {d : ℕ} (hd : 2 ≤ d) :
    ∀ t, 1 ≤ t →
      (∀ x, 1 ≤ x → x ≤ vertebra d t →
        predCost (vertebra d t) (innerBlockSet hd t x) ≤ (2 * d - 1) * t + 3 - d) ∧
      predCost (vertebra d t) (innerBlockSet hd t 1) = (2 * d - 1) * t + 3 - d := by
  intro t
  induction t with
  | zero => intro h; omega
  | succ k ih =>
    intro _
    by_cases hk0 : k = 0
    · subst hk0
      have h1lt : 1 < vertebra d 1 := by simp [vertebra_succ, vertebra_zero]; omega
      refine ⟨fun x hx1 hx2 => ?_, ?_⟩
      · have hle := (antimono_inner_cost_base hd hx1 hx2).1
        have hEq : (2 * d - 1) * 1 + 3 - d = d + 2 := by omega
        rw [hEq]; exact hle
      · have heq := (antimono_inner_cost_base hd le_rfl (le_of_lt h1lt)).2 h1lt
        have hEq : (2 * d - 1) * 1 + 3 - d = d + 2 := by omega
        rw [hEq]; exact heq
    · have hk1 : 1 ≤ k := by omega
      obtain ⟨ih_le, ih_one⟩ := ih hk1
      have hVpos : 1 ≤ vertebra d k := vertebra_pos d k
      have hge_d : d ≤ (2 * d - 1) * k + 3 := by
        have h1 : d ≤ 2 * d - 1 := by omega
        have h2 : (2 * d - 1) ≤ (2 * d - 1) * k := Nat.le_mul_of_pos_right _ hk1
        omega
      have hmul : (2 * d - 1) * (k + 1) = (2 * d - 1) * k + (2 * d - 1) := by ring
      refine ⟨fun x hx1 hx2 => ?_, ?_⟩
      · by_cases hxW : x = vertebra d (k + 1)
        · subst hxW
          have h2W : antimonoJump d hd (2 * vertebra d (k + 1)) = vertebra d (k + 1) := by
            have h2 : 2 * vertebra d (k + 1) = 1 * vertebra d (k + 1) + vertebra d (k + 1) := by
              omega
            rw [h2, antimonoJump_shift_spine hd (k + 1) 1 (vertebra d (k + 1)) le_rfl (by omega)
              (vertebra_pos d (k + 1)) le_rfl ⟨k + 1, rfl⟩, one_mul]
          have hI : innerBlockSet hd (k + 1) (vertebra d (k + 1)) =
              {2 * vertebra d (k + 1), vertebra d (k + 1)} := by
            unfold innerBlockSet
            have hst : laminarStep (antimonoJump d hd) (vertebra d (k + 1))
                (2 * vertebra d (k + 1)) = vertebra d (k + 1) := by
              rw [laminarStep_of_le _ (by rw [h2W]), h2W]
            have h2 : vertebra d (k + 1) + vertebra d (k + 1) = 2 * vertebra d (k + 1) := by omega
            rw [h2, laminarPath_eq_singleton,
              laminarPath_eq_cons _ _ (vertebra_pos d (k + 1)) (by omega), hst,
              laminarPath_eq_singleton]
            ext u; simp
          rw [hI, predCost_eq_card_add_card_filter]
          have hc1 : ({2 * vertebra d (k + 1), vertebra d (k + 1)} : Finset ℕ).card ≤ 2 :=
            Finset.card_le_two
          have hc2 : (({2 * vertebra d (k + 1), vertebra d (k + 1)} : Finset ℕ).filter
              fun u => vertebra d (k + 1) < u ∧
                u - 1 ∉ ({2 * vertebra d (k + 1), vertebra d (k + 1)} : Finset ℕ)).card ≤ 1 := by
            have hsub : (({2 * vertebra d (k + 1), vertebra d (k + 1)} : Finset ℕ).filter
                fun u => vertebra d (k + 1) < u ∧
                  u - 1 ∉ ({2 * vertebra d (k + 1), vertebra d (k + 1)} : Finset ℕ)) ⊆
                {2 * vertebra d (k + 1)} := by
              intro u hu
              have ⟨hu1, hu2, _⟩ := Finset.mem_filter.mp hu
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu1 ⊢
              omega
            exact le_trans (Finset.card_le_card hsub) (by simp)
          omega
        · have hW_eq : vertebra d (k + 1) = d * vertebra d k + 1 := rfl
          have hx_le : x ≤ d * vertebra d k := by omega
          set r := (x - 1) / vertebra d k
          set z := (x - 1) % vertebra d k + 1
          have hxz : x = r * vertebra d k + z := by
            have hdiv : vertebra d k * r + (x - 1) % vertebra d k = x - 1 :=
              Nat.div_add_mod (x - 1) (vertebra d k)
            have hcomm : r * vertebra d k = vertebra d k * r := mul_comm r (vertebra d k)
            omega
          have hr : r < d := (Nat.div_lt_iff_lt_mul hVpos).mpr (by omega)
          have hz1 : 1 ≤ z := by omega
          have hz2 : z ≤ vertebra d k := by have := Nat.mod_lt (x - 1) hVpos; omega
          rw [hxz, antimono_inner_cost_step hd k r z hk1 hr hz1 hz2]
          have := ih_le z hz1 hz2
          omega
      · have hstep := antimono_inner_cost_step hd k 0 1 hk1 (by omega) le_rfl hVpos
        simp only [zero_mul, zero_add] at hstep
        rw [hstep, ih_one]
        omega

private theorem antimono_gen_cost_step {d : ℕ} (hd : 2 ≤ d) (k q z : ℕ)
    (hk : 1 ≤ k) (hq1 : 1 ≤ q) (hq2 : q < d) (hz1 : 1 ≤ z) (hz2 : z ≤ vertebra d k) :
    predCost (vertebra d k)
        ((laminarPath (antimonoJump d hd) (antimonoJump_isLaminar hd).1
            (q * vertebra d k + z) (vertebra d (k + 1))).toFinset ∪
          (laminarPath (antimonoJump d hd) (antimonoJump_isLaminar hd).1
            (vertebra d k) (q * vertebra d k + z)).toFinset) =
      (2 * d - 3) + predCost (vertebra d k) (innerBlockSet hd k z) := by
  have hVpos : 1 ≤ vertebra d k := vertebra_pos d k
  have hV2 : 2 ≤ vertebra d k := by
    have : vertebra d 1 ≤ vertebra d k := (vertebra_strictMono hd).monotone hk
    simp only [vertebra_succ, vertebra_zero] at this; omega
  let M : ℕ → ℕ := fun j => 0 + j * vertebra d k
  have htop_jump : ∀ m, 1 < m → m ≤ d → antimonoJump d hd (M m) = M (m - 1) := by
    intro m hm1 hm2
    have hMm : M m = (m - 1) * vertebra d k + vertebra d k := by
      simp only [M, zero_add]
      conv_lhs => rw [show m = (m - 1) + 1 by omega, add_mul, one_mul]
    rw [hMm, antimonoJump_shift_spine hd k (m - 1) (vertebra d k) (by omega) (by omega)
      hVpos le_rfl ⟨k, rfl⟩]
    simp [M]
  have hn_lt_W : q * vertebra d k + z < vertebra d (k + 1) := by
    have hle : q * vertebra d k + z ≤ (d - 1) * vertebra d k + vertebra d k := by
      have : q ≤ d - 1 := by omega
      nlinarith
    have hsum : (d - 1) * vertebra d k + vertebra d k = d * vertebra d k := by
      have : d = (d - 1) + 1 := by omega
      nlinarith
    rw [vertebra_succ]; omega
  have hV_lt_n : vertebra d k < q * vertebra d k + z := by nlinarith
  have hstep_W : laminarStep (antimonoJump d hd) (q * vertebra d k + z) (vertebra d (k + 1)) =
      M d := by
    rw [laminarStep_of_lt _ (by rw [antimonoJump_vertebra hd k]; omega)]
    simp [M, vertebra_succ]
  have hn_le_Mq1 : q * vertebra d k + z ≤ M (q + 1) := by
    simp only [M, zero_add, add_mul, one_mul]; omega
  have hupper : (laminarPath (antimonoJump d hd) (antimonoJump_isLaminar hd).1
      (q * vertebra d k + z) (vertebra d (k + 1))).toFinset =
      ({M d, M d + 1} : Finset ℕ) ∪ ((Finset.Icc (q + 1) d).image M) ∪
      (laminarPath (antimonoJump d hd) (antimonoJump_isLaminar hd).1
        (M q + z) (M q + vertebra d k)).toFinset := by
    rw [laminarPath_eq_cons _ _ (by omega) hn_lt_W, hstep_W, List.toFinset_cons]
    rw [laminarPath_block_tops_prefix hd hVpos (by omega : q + 1 ≤ d) (by omega) hn_le_Mq1
      (fun m hm1 hm2 => htop_jump m (by omega) hm2)]
    have hMq1 : 0 + (q + 1) * vertebra d k = M q + vertebra d k := by
      simp only [M, zero_add, add_mul, one_mul]
    have hn_eq : q * vertebra d k + z = M q + z := by simp [M]
    have hW_Md : vertebra d (k + 1) = M d + 1 := by simp [M, vertebra_succ]
    have hMd_mem : M d ∈ (Finset.Icc (q + 1) d).image M :=
      Finset.mem_image.mpr ⟨d, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, rfl⟩
    rw [hMq1, hn_eq, hW_Md]
    ext u
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
    change u = M d + 1 ∨ u ∈ (Finset.Icc (q + 1) d).image M ∨ _ ↔ _
    constructor
    · rintro (rfl | h | h)
      · exact Or.inl (Or.inl (Or.inr rfl))
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    · rintro (((rfl | rfl) | h) | h)
      · exact Or.inr (Or.inl hMd_mem)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  have hbar_Mq : ∀ a, M q < a → a ≤ M q + z → M q ≤ antimonoJump d hd a := by
    intro a ha1 ha2
    have ha_eq : a = q * vertebra d k + (a - q * vertebra d k) := by
      simp only [M, zero_add] at ha1; omega
    have hu1 : 1 ≤ a - q * vertebra d k := by simp only [M, zero_add] at ha1; omega
    have hu2 : a - q * vertebra d k ≤ vertebra d k := by simp only [M, zero_add] at ha2; omega
    rw [ha_eq]
    simp only [M, zero_add]
    by_cases hsp : ∃ j, a - q * vertebra d k = vertebra d j
    · rw [antimonoJump_shift_spine hd k q (a - q * vertebra d k) hq1 hq2 hu1 hu2 hsp]
    · rw [antimonoJump_shift_nonspine hd k q (a - q * vertebra d k) hq1 hq2 hu1 hu2 hsp]
      exact Nat.le_add_right _ _
  have hlower : (laminarPath (antimonoJump d hd) (antimonoJump_isLaminar hd).1
      (vertebra d k) (q * vertebra d k + z)).toFinset =
      (laminarPath (antimonoJump d hd) (antimonoJump_isLaminar hd).1 (M q) (M q + z)).toFinset ∪
      ((Finset.Icc 1 q).image M) := by
    have hn_eq : q * vertebra d k + z = M q + z := by simp [M]
    have hV_M1 : vertebra d k = 0 + 1 * vertebra d k := by simp
    rw [hn_eq, laminarPath_split_of_barrier_toFinset _ _ hVpos
      (by simp only [M, zero_add]; nlinarith) (by omega) hbar_Mq]
    conv_lhs =>
      arg 2
      rw [hV_M1]
    rw [laminarPath_block_tops_prefix hd hVpos hq1 (by omega) le_rfl
      (fun m hm1 hm2 => htop_jump m hm1 (by omega)), laminarPath_eq_singleton]
    have h1_mem : M 1 ∈ (Finset.Icc 1 q).image M :=
      Finset.mem_image.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hq1⟩, rfl⟩
    ext u
    simp only [Finset.mem_union, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
      Finset.mem_singleton]
    change _ ∨ u ∈ (Finset.Icc 1 q).image M ∨ u = M 1 ↔ _
    constructor
    · rintro (h | h | rfl)
      · exact Or.inl h
      · exact Or.inr h
      · exact Or.inr h1_mem
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  let I_mid := (laminarPath (antimonoJump d hd) (antimonoJump_isLaminar hd).1
      (M q + z) (M q + vertebra d k)).toFinset ∪
    (laminarPath (antimonoJump d hd) (antimonoJump_isLaminar hd).1 (M q) (M q + z)).toFinset
  have hUnion : (laminarPath (antimonoJump d hd) (antimonoJump_isLaminar hd).1
      (q * vertebra d k + z) (vertebra d (k + 1))).toFinset ∪
      (laminarPath (antimonoJump d hd) (antimonoJump_isLaminar hd).1
      (vertebra d k) (q * vertebra d k + z)).toFinset =
      ((((Finset.Icc 1 q).image M ∪ I_mid) ∪ (Finset.Icc (q + 1) d).image M) ∪ {M d, M d + 1}) := by
    rw [hupper, hlower]
    ext u; simp only [Finset.mem_union, I_mid]; tauto
  have hshift := laminarPath_shifted_copy hd k (M q) (by simp only [M, zero_add]; nlinarith)
    (fun u hu1 hu2 hsp => by
      simpa [M] using antimonoJump_shift_spine hd k q u hq1 hq2 hu1 hu2 hsp)
    (fun u hu1 hu2 hnon => by
      simpa [M] using antimonoJump_shift_nonspine hd k q u hq1 hq2 hu1 hu2 hnon)
  have hImid_eq : I_mid = (innerBlockSet hd k z).image (· + (M q - vertebra d k)) := by
    dsimp only [I_mid]
    unfold innerBlockSet
    rw [hshift.1 z (vertebra d k) hz1 hz2 le_rfl, hshift.2 z hz1 hz2]
    have h2V : vertebra d k + vertebra d k = 2 * vertebra d k := by omega
    rw [h2V]
    ext u
    simp only [Finset.mem_union, List.mem_toFinset, List.mem_map, Finset.mem_image]
    constructor
    · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
      · exact ⟨a, Or.inl ha, rfl⟩
      · exact ⟨a, Or.inr ha, rfl⟩
    · rintro ⟨a, ha | ha, rfl⟩
      · exact Or.inl ⟨a, ha, rfl⟩
      · exact Or.inr ⟨a, ha, rfl⟩
  have hcost_mid : predCost (M q) I_mid = predCost (vertebra d k) (innerBlockSet hd k z) := by
    rw [hImid_eq]
    have hMq_ge : vertebra d k ≤ M q := by
      simp only [M, zero_add]; exact Nat.le_mul_of_pos_left _ hq1
    have hMq_eq : M q = vertebra d k + (M q - vertebra d k) := (Nat.add_sub_of_le hMq_ge).symm
    conv_lhs => arg 1; rw [hMq_eq]
    exact predCost_image_add
  have hMq_in : M q ∈ I_mid :=
    Finset.mem_union_right _ (List.mem_toFinset.mpr
      (List.mem_of_getLast? (laminarPath_props _ _ (by simp only [M, zero_add]; nlinarith)
        (by omega)).2.1))
  have hMq1_in : M (q + 1) ∈ I_mid := by
    have hEq : M (q + 1) = M q + vertebra d k := by simp only [M, zero_add, add_mul, one_mul]
    rw [hEq]
    exact Finset.mem_union_left _ (List.mem_toFinset.mpr
      (List.mem_of_head? (laminarPath_props _ _ (by simp only [M, zero_add]; nlinarith)
        (by omega)).1))
  have hImid_rng : ∀ u ∈ I_mid, M q ≤ u ∧ u ≤ M (q + 1) := by
    intro u hu
    have hEq : M (q + 1) = M q + vertebra d k := by simp only [M, zero_add, add_mul, one_mul]
    rw [hEq]
    simp only [I_mid, Finset.mem_union, List.mem_toFinset] at hu
    rcases hu with h1 | h2
    · have := (laminarPath_props _ _ (by simp only [M, zero_add]; nlinarith) (by omega)).2.2.1 u h1
      omega
    · have := (laminarPath_props _ _ (by simp only [M, zero_add]; nlinarith) (by omega)).2.2.1 u h2
      omega
  have h4 := predCost_four_piece_blocks (base := 0) (V := vertebra d k)
    hV2 hq1 hq2 hMq_in hMq1_in hImid_rng
  rw [hUnion]
  dsimp only [M] at h4 hcost_mid ⊢
  simp only [zero_add, one_mul] at h4 hcost_mid ⊢
  rw [h4, hcost_mid]
  omega

/-- **Unified `d`-ary Positional Certificate Upper Bound (`main.tex:734, 760`)**:
For every `d ≥ 2` and every `n > V_d(1) = d + 1` (generation `t = genOf d hd n ≥ 2`), the
positional certificate size `|N⁺(antimonoCertPool d hd n)|` is at most
`(2 * d + 1) * genOf d hd n - (d + 1)`. -/
theorem antimono_certPool_card_le {d : ℕ} (hd : 2 ≤ d) {n : ℕ} (hn : vertebra d 1 < n) :
    ((laminarDAG (antimonoJump d hd) (antimonoJump_isLaminar hd).1).outNbhdFinset
        (antimonoCertPool d hd n)).card ≤
      (2 * d + 1) * genOf d hd n - (d + 1) := by
  have hn1 : 1 ≤ n := by have := vertebra_pos d 1; omega
  have ht2 : 2 ≤ genOf d hd n := by
    have ⟨hhi, _⟩ := genOf_spec hd hn1
    by_contra hlt
    have : vertebra d (genOf d hd n) ≤ vertebra d 1 := (vertebra_strictMono hd).monotone (by omega)
    omega
  rw [antimono_certPool_outNbhd_card hd hn1, predCost_antimonoPoolIdx hd hn1 (by omega)]
  set k := genOf d hd n - 1
  have hk1 : 1 ≤ k := by omega
  have ht_eq : genOf d hd n = k + 1 := by omega
  have hVpos : 1 ≤ vertebra d k := vertebra_pos d k
  have ⟨hhi, hlo⟩ := genOf_spec hd hn1
  have hVlt : vertebra d k < n := by
    rcases hlo with h0 | hlo
    · omega
    · exact hlo
  by_cases hnW : n = vertebra d (genOf d hd n)
  · have hgen_W : genOf d hd (vertebra d (genOf d hd n)) = genOf d hd n := by rw [← hnW]
    have hfW : antimonoJump d hd (vertebra d (genOf d hd n)) = vertebra d k := by
      rw [ht_eq]; exact antimonoJump_vertebra hd k
    have hst : laminarStep (antimonoJump d hd) (vertebra d k) (vertebra d (genOf d hd n)) =
        vertebra d k := by
      rw [laminarStep_of_le _ (by rw [hfW]), hfW]
    have hS : (laminarPath (antimonoJump d hd) (antimonoJump_isLaminar hd).1
        (vertebra d (genOf d hd n)) (vertebra d (genOf d hd n))).toFinset ∪
        (laminarPath (antimonoJump d hd) (antimonoJump_isLaminar hd).1
        (vertebra d k) (vertebra d (genOf d hd n))).toFinset =
        {vertebra d (genOf d hd n), vertebra d k} := by
      rw [laminarPath_eq_singleton,
        laminarPath_eq_cons _ _ hVpos (by rw [← hnW]; exact hVlt), hst,
        laminarPath_eq_singleton]
      ext u; simp
    rw [hnW, hgen_W, hS, predCost_eq_card_add_card_filter]
    have hc1 : ({vertebra d (genOf d hd n), vertebra d k} : Finset ℕ).card ≤ 2 :=
      Finset.card_le_two
    have hc2 : (({vertebra d (genOf d hd n), vertebra d k} : Finset ℕ).filter
        fun u => vertebra d k < u ∧
          u - 1 ∉ ({vertebra d (genOf d hd n), vertebra d k} : Finset ℕ)).card ≤ 1 := by
      have hsub : (({vertebra d (genOf d hd n), vertebra d k} : Finset ℕ).filter
          fun u => vertebra d k < u ∧
            u - 1 ∉ ({vertebra d (genOf d hd n), vertebra d k} : Finset ℕ)) ⊆
          {vertebra d (genOf d hd n)} := by
        intro u hu
        have ⟨hu1, hu2, _⟩ := Finset.mem_filter.mp hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu1 ⊢
        omega
      exact le_trans (Finset.card_le_card hsub) (by simp)
    have hbound : 3 + 2 * k + (d + 1) ≤ (2 * d + 1) * genOf d hd n := by nlinarith
    omega
  · have hW_eq : vertebra d (genOf d hd n) = d * vertebra d k + 1 := by rw [ht_eq]; rfl
    have hn_le : n ≤ d * vertebra d k := by omega
    set q := (n - 1) / vertebra d k
    set z := (n - 1) % vertebra d k + 1
    have hnqz : n = q * vertebra d k + z := by
      have hdiv : vertebra d k * q + (n - 1) % vertebra d k = n - 1 :=
        Nat.div_add_mod (n - 1) (vertebra d k)
      have hcomm : q * vertebra d k = vertebra d k * q := mul_comm q (vertebra d k)
      omega
    have hq1 : 1 ≤ q := (Nat.le_div_iff_mul_le hVpos).mpr (by omega)
    have hq2 : q < d := (Nat.div_lt_iff_lt_mul hVpos).mpr (by omega)
    have hz1 : 1 ≤ z := by omega
    have hz2 : z ≤ vertebra d k := by have := Nat.mod_lt (n - 1) hVpos; omega
    have hgen_cost := antimono_gen_cost_step hd k q z hk1 hq1 hq2 hz1 hz2
    have hinner := (antimono_inner_cost_bound hd k hk1).1 z hz1 hz2
    rw [ht_eq, hnqz, hgen_cost]
    have hmul1 : (2 * d + 1) * (k + 1) = (2 * d + 1) * k + (2 * d + 1) := by ring
    have hmul2 : (2 * d + 1) * k = (2 * d - 1) * k + 2 * k := by
      have : 2 * d + 1 = (2 * d - 1) + 2 := by omega
      rw [this, add_mul]
    have hge : d ≤ (2 * d - 1) * k + 3 := by
      have h1 : d ≤ 2 * d - 1 := by omega
      have h2 : (2 * d - 1) ≤ (2 * d - 1) * k := Nat.le_mul_of_pos_right _ hk1
      omega
    omega

/-- **Unified `d`-ary Tightness Theorem (`main.tex:734, 760`)**:
For every `d ≥ 2` and every `t ≥ 2`, the first vertex of generation `t`, namely
`n = vertebra d (t - 1) + 1`, achieves the exact positional certificate size
`(2 * d + 1) * t - (d + 1)`. -/
theorem antimono_certPool_card_sharp {d : ℕ} (hd : 2 ≤ d) {t : ℕ} (ht : 2 ≤ t) :
    ((laminarDAG (antimonoJump d hd) (antimonoJump_isLaminar hd).1).outNbhdFinset
        (antimonoCertPool d hd (vertebra d (t - 1) + 1))).card =
      (2 * d + 1) * t - (d + 1) := by
  let k := t - 1
  have hk1 : 1 ≤ k := by omega
  have ht_eq : t = k + 1 := by omega
  have hVpos : 1 ≤ vertebra d k := vertebra_pos d k
  have hn_hi : vertebra d k + 1 ≤ vertebra d t := by
    rw [ht_eq, vertebra_succ]; nlinarith
  have hgen : genOf d hd (vertebra d k + 1) = t :=
    genOf_eq_of_bounds hd (Or.inr (Nat.lt_succ_self (vertebra d (t - 1)))) hn_hi (by omega)
  rw [antimono_certPool_outNbhd_card hd (by omega),
    predCost_antimonoPoolIdx hd (by omega) (by rw [hgen]; omega), hgen]
  have hgen_cost := antimono_gen_cost_step hd k 1 1 hk1 le_rfl (by omega) le_rfl hVpos
  simp only [one_mul] at hgen_cost
  have hinner := (antimono_inner_cost_bound hd k hk1).2
  have hk_eq : t - 1 = k := rfl
  rw [hk_eq, ht_eq, hgen_cost, hinner]
  have hmul1 : (2 * d + 1) * (k + 1) = (2 * d + 1) * k + (2 * d + 1) := by ring
  have hmul2 : (2 * d + 1) * k = (2 * d - 1) * k + 2 * k := by
    have : 2 * d + 1 = (2 * d - 1) + 2 := by omega
    rw [this, add_mul]
  have hge : d ≤ (2 * d - 1) * k + 3 := by
    have h1 : d ≤ 2 * d - 1 := by omega
    have h2 : (2 * d - 1) ≤ (2 * d - 1) * k := Nat.le_mul_of_pos_right _ hk1
    omega
  omega

end Papers.arxiv_2308_13836
