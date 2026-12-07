module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shidong Zhang, Zhengchun Zhou, Guolong Cui,
   Xiaohu Tang, Pingzhi Fan, "Enhanced Low-Redundancy Restricted Array for Direction of Arrival
   Estimation", arXiv:2208.05263 (v1), https://arxiv.org/abs/2208.05263. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_05263.ReferenceArrays
import Mathlib.Tactic

/-!
# Restricted (Hole-Free) Co-arrays and General uDOFs of Reference Arrays
Proves that all seven prior-art reference low-redundancy linear array families in
`Papers.arxiv_2208_05263.ReferenceArrays` are restricted (hole-free) arrays whose maximal central
ULA degrees of freedom `generalUDOF` coincide with `uDOF (aperture D)` and match the closed-form
rational expressions in Table I of Shidong Zhang et al.,
"Enhanced Low-Redundancy Restricted Array for Direction of Arrival Estimation"
(`arXiv:2208.05263v1`), under standard Lean axioms.
## Main declarations
- `isHoleFree_sna`, `generalUDOF_sna`, `isHoleFree_misc`, `generalUDOF_misc`: hole-freeness and
  closed-form general uDOF of `snaSpacings N` and `miscSpacings N`.
- `isHoleFree_linebarger4r`, `generalUDOF_linebarger4r`, `isHoleFree_dong4r`, `generalUDOF_dong4r`:
  hole-freeness and closed-form general uDOF of `linebarger4rSpacings r k` and `dong4rSpacings r k`.
- `isHoleFree_linebarger4r1`, `generalUDOF_linebarger4r1`, `isHoleFree_dong4r1Type1`,
  `generalUDOF_dong4r1Type1`, `isHoleFree_dong4r1Type2`, `generalUDOF_dong4r1Type2`: hole-freeness
  and closed-form general uDOF of the `(4r+1)`-type reference arrays.
## Source correspondence
- Table I (`\label{table:redundancy thickapprox2}`, rows 4, 5, 7–9, 12 & 14, lines 327–332,
  351–356 & 370): `isHoleFree_sna`..`generalUDOF_dong4r1Type2`.
## Formalization Notes
None in this module.
-/
public section
namespace Papers.arxiv_2208_05263
/-! ### Shared Prefix-Sum, Reversal, and uDOF Helpers -/
private theorem sub_mem_co {S : Finset ℤ} {u v d : ℤ} (hu : u ∈ S) (hv : v ∈ S) (h : u - v = d) :
    d ∈ diffCoarray S := h ▸ sub_mem_diffCoarray hu hv
private theorem mem_prefix {D : List ℤ} (L R : List ℤ) {x : ℤ} (hx : L.sum = x)
    (hD : D = L ++ R := by simp +zetaDelta [List.append_assoc]) : x ∈ sensorFinset D := by
  subst hD hx; rw [sensorFinset_def, positionsOfSpacings_def, scanl_add_append_toFinset, zero_add]
  exact Finset.mem_union_right _ (List.mem_toFinset.mpr (start_mem_scanl_add _ _))
private theorem mem_block {D : List ℤ} (L : List ℤ) (m : ℕ) (d : ℤ) (R : List ℤ) (i : ℤ) {x : ℤ}
    (hx : L.sum + d * i = x)
    (hD : D = L ++ List.replicate m d ++ R := by simp +zetaDelta [List.append_assoc])
    (hi0 : 0 ≤ i := by omega) (him : i ≤ (m : ℤ) := by omega) : x ∈ sensorFinset D := by
  subst hD hx; rw [sensorFinset_def, positionsOfSpacings_def, List.append_assoc,
    scanl_add_append_toFinset, zero_add, scanl_add_append_toFinset, scanl_add_replicate_toFinset]
  exact Finset.mem_union_right _
    (Finset.mem_union_left _ (mem_arithProg_int_iff.mpr ⟨i, hi0, him, rfl⟩))
private theorem isHoleFree_of_pos_spacings {D : List ℤ} (hpos : ∀ x ∈ D, 1 ≤ x)
    (hcov : ∀ x : ℤ, 1 ≤ x → x ≤ aperture D → x ∈ diffCoarray (sensorFinset D)) :
    IsHoleFree (sensorFinset D) (aperture D) := by
  refine isHoleFree_of_pos_diffs (zero_mem_sensorFinset D) (fun s hs ↦ ?_) hcov
  rw [aperture_def]; exact bounds_of_mem_sensorFinset (fun x hx ↦ by have := hpos x hx; omega) hs
private theorem generalUDOF_of_isHoleFree {D : List ℤ} {Q : ℚ}
    (hHF : IsHoleFree (sensorFinset D) (aperture D)) (hpos : ∀ x ∈ D, 1 ≤ x)
    (huDOF : (uDOF (aperture D) : ℚ) = Q) :
    generalUDOF (sensorFinset D) = uDOF (aperture D) ∧ (generalUDOF (sensorFinset D) : ℚ) = Q := by
  have hL : 0 ≤ aperture D := by
    rw [aperture_def]; exact List.sum_nonneg fun x hx ↦ by have := hpos x hx; omega
  have heq := generalUDOF_eq_uDOF ⟨0, zero_mem_sensorFinset D⟩ hHF hL
  exact ⟨heq, (congrArg Int.cast heq).trans huDOF⟩
private theorem sensorFinset_reverse (D : List ℤ) :
    sensorFinset D.reverse = (sensorFinset D).image (D.sum - ·) := by
  induction D with
  | nil => simp [sensorFinset_def]
  | cons d rest ih =>
    have hrev : rest.sum ∈ sensorFinset rest.reverse := by
      simpa [List.sum_reverse] using sum_mem_sensorFinset rest.reverse
    have hsh := scanl_add_shift_toFinset d 0 rest; rw [add_zero] at hsh
    have hcons : sensorFinset (d :: rest) = insert 0 ((sensorFinset rest).image (d + ·)) := by
      rw [sensorFinset_def, positionsOfSpacings_def, scanl_add_cons_toFinset, zero_add, hsh,
        ← positionsOfSpacings_def, ← sensorFinset_def]
    rw [List.reverse_cons, sensorFinset_def, positionsOfSpacings_def, scanl_add_append_toFinset,
      zero_add, scanl_add_singleton_toFinset, List.sum_reverse, ← positionsOfSpacings_def,
      ← sensorFinset_def, hcons, Finset.image_insert, Finset.image_image, List.sum_cons, ih]
    ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Function.comp_apply]; constructor
    · rintro (⟨y, hy, rfl⟩ | rfl | rfl)
      · exact .inr ⟨y, hy, by ring⟩
      · rw [ih, Finset.mem_image] at hrev; obtain ⟨y, hy, _⟩ := hrev; exact .inr ⟨y, hy, by omega⟩
      · exact .inl (by ring)
    · rintro (rfl | ⟨y, hy, rfl⟩); exacts [.inr (.inr (by ring)), .inl ⟨y, hy, by ring⟩]
private theorem diffCoarray_image_sub (c : ℤ) (S : Finset ℤ) :
    diffCoarray (S.image (c - ·)) = diffCoarray S := by
  ext x; simp only [mem_diffCoarray_iff, Finset.mem_image]; constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨v, hv, u, hu, by ring⟩
  · rintro ⟨u, hu, v, hv, rfl⟩; exact ⟨c - v, ⟨v, hv, rfl⟩, c - u, ⟨u, hu, rfl⟩, by ring⟩
private theorem isHoleFree_reverse_iff (D : List ℤ) :
    IsHoleFree (sensorFinset D.reverse) (aperture D.reverse) ↔
      IsHoleFree (sensorFinset D) (aperture D) := by
  rw [isHoleFree_iff, isHoleFree_iff, sensorFinset_reverse, diffCoarray_image_sub, aperture_def,
    aperture_def, List.sum_reverse]
/-! ### 1. Second-Order Super Nested Array (`snaSpacings`) -/
private theorem sna_aperture_mul {N : ℕ} (hodd : (N / 2) % 2 = 1) (hN : 6 ≤ N) :
    aperture (snaSpacings N) = (((N / 2 : ℕ) : ℤ) + 1) *
      (((if N % 2 = 0 then N / 2 - 3 else N / 2 - 2 : ℕ) : ℤ) + 3) - 1 := by
  have hu : 2 * (((N / 2 - 1) / 2 : ℕ) : ℤ) = ((N / 2 : ℕ) : ℤ) - 1 := by omega
  rw [snaSpacings_def]; simp only [aperture_append, aperture_replicate, aperture_cons, aperture_nil]
  linear_combination 2 * hu
private theorem sna_mem_blocks {N : ℕ} (hodd : (N / 2) % 2 = 1) (hN : 6 ≤ N) :
    let m := N / 2; let u := (m - 1) / 2; let b := if N % 2 = 0 then m - 3 else m - 2
    let S := sensorFinset (snaSpacings N)
    (∀ i : ℤ, 0 ≤ i → i ≤ (u : ℤ) → 2 * i ∈ S) ∧
    (∀ j : ℤ, 0 ≤ j → j ≤ (u : ℤ) → (m : ℤ) + 2 + 2 * j ∈ S) ∧
    (∀ t : ℤ, 2 ≤ t → t ≤ (b : ℤ) + 3 → ((m : ℤ) + 1) * t - 1 ∈ S) ∧
    ((m : ℤ) + 1) * ((b : ℤ) + 3) - 2 ∈ S := by
  have hsum := sum_mem_sensorFinset (snaSpacings N)
  rw [← aperture_def, sna_aperture_mul hodd hN, snaSpacings_def] at hsum
  rw [snaSpacings_def]; intro m u b S; have hu : 2 * (u : ℤ) = (m : ℤ) - 1 := by omega
  let A := List.replicate u (2 : ℤ); let C := List.replicate b ((m : ℤ) + 1)
  refine ⟨fun i _ _ ↦ mem_block [] u 2 ([3] ++ A ++ C ++ [(m : ℤ), 1]) i (by simp),
    fun j _ _ ↦ mem_block (A ++ [3]) u 2 (C ++ [(m : ℤ), 1]) j
      (by simp only [A, List.sum_append, List.sum_replicate, List.sum_cons, List.sum_nil,
        nsmul_eq_mul]; linear_combination hu), fun t ht0 ht1 ↦ ?_,
    mem_prefix (A ++ [3] ++ A ++ C ++ [(m : ℤ)]) [1]
      (by simp only [A, C, List.sum_append, List.sum_replicate, List.sum_cons, List.sum_nil,
        nsmul_eq_mul]; linear_combination 2 * hu)⟩
  exact if htb : t ≤ (b : ℤ) + 2 then mem_block (A ++ [3] ++ A) b ((m : ℤ) + 1) [(m : ℤ), 1] (t - 2)
      (by simp only [A, List.sum_append, List.sum_replicate, List.sum_cons, List.sum_nil,
        nsmul_eq_mul]; linear_combination 2 * hu)
    else by rw [show t = (b : ℤ) + 3 by omega]; exact hsum
/-- For odd `N / 2` and `6 ≤ N`, `snaSpacings N` is hole-free over its full aperture. -/
theorem isHoleFree_sna {N : ℕ} (hodd : (N / 2) % 2 = 1) (hN : 6 ≤ N) :
    IsHoleFree (sensorFinset (snaSpacings N)) (aperture (snaSpacings N)) := by
  refine isHoleFree_of_pos_spacings (fun _ ↦ one_le_of_mem_snaSpacings (by omega))
    fun x hx1 hx2 ↦ ?_
  obtain ⟨hA, hB, hC, hL1⟩ := sna_mem_blocks hodd hN; rw [sna_aperture_mul hodd hN] at hx2
  set m : ℕ := N / 2; set u : ℕ := (m - 1) / 2; set b : ℕ := if N % 2 = 0 then m - 3 else m - 2
  have hm : (m : ℤ) = 2 * (u : ℤ) + 1 ∧ 1 ≤ (u : ℤ) := ⟨by omega, by omega⟩
  set c : ℤ := (m : ℤ) + 1; set q : ℤ := x / c; set w : ℤ := x % c
  have hdiv : c * q + w = x := Int.mul_ediv_add_emod x c
  have hw : 0 ≤ w ∧ w ≤ (m : ℤ) :=
    ⟨Int.emod_nonneg x (by omega), by have := Int.emod_lt_of_pos x (b := c) (by omega); omega⟩
  have hq : 0 ≤ q ∧ q ≤ (b : ℤ) + 2 := ⟨Int.ediv_nonneg (by omega) (by omega), by nlinarith⟩
  if hw_odd : w % 2 = 1 then
    if hq1 : 1 ≤ q then
      have hk : 2 * (((m : ℤ) - w) / 2) = (m : ℤ) - w := by omega
      exact sub_mem_co (hC (q + 1) (by omega) (by omega))
        (hA (((m : ℤ) - w) / 2) (by omega) (by omega))
        (by rw [← hdiv]; simp only [c]; linear_combination -hk)
    else
      have hwx : w = x := by rw [← hdiv, show q = 0 by omega]; ring
      exact if hw1 : w = 1 then
          sub_mem_co (hC ((b : ℤ) + 3) (by omega) le_rfl) hL1 (by rw [← hwx, hw1]; ring)
        else by
          have hk : 2 * (((m : ℤ) + 2 - w) / 2) = (m : ℤ) + 2 - w := by omega
          exact sub_mem_co (hB 0 le_rfl (by omega))
            (hA (((m : ℤ) + 2 - w) / 2) (by omega) (by omega)) (by linear_combination hwx - hk)
  else
    set i : ℤ := (u : ℤ) - w / 2; have hiw : 2 * i = (m : ℤ) - 1 - w := by omega
    exact if hq1 : q ≤ (b : ℤ) + 1 then
        sub_mem_co (hC (q + 2) (by omega) (by omega)) (hB i (by omega) (by omega))
          (by rw [← hdiv]; simp only [c]; linear_combination -hiw)
      else sub_mem_co hL1 (hA i (by omega) (by omega))
        (by rw [← hdiv, show q = (b : ℤ) + 2 by omega]; simp only [c]; linear_combination -hiw)
/-- For odd `N / 2` and `6 ≤ N`, `generalUDOF` of `snaSpacings N` equals `snaNominalUDOF N`. -/
theorem generalUDOF_sna {N : ℕ} (hodd : (N / 2) % 2 = 1) (hN : 6 ≤ N) :
    generalUDOF (sensorFinset (snaSpacings N)) = uDOF (aperture (snaSpacings N)) ∧
      (generalUDOF (sensorFinset (snaSpacings N)) : ℚ) = snaNominalUDOF N :=
  generalUDOF_of_isHoleFree (isHoleFree_sna hodd hN)
    (fun _ ↦ one_le_of_mem_snaSpacings (by omega)) (uDOF_sna hodd hN)
/-! ### 2. Maximum Inter-Element Spacing Constraint Array (`miscSpacings`) -/
private theorem misc_aperture_mul {N : ℕ} (hN : 12 ≤ N) :
    aperture (miscSpacings N) =
      ((2 * (N / 4) + 2 : ℕ) : ℤ) * (((N - (2 * (N / 4) + 2) : ℕ) : ℤ) + 3) - 7 := by
  have hu : 2 * (((2 * (N / 4) + 2 - 4) / 2 : ℕ) : ℤ) =
    ((2 * (N / 4) + 2 : ℕ) : ℤ) - 4 := by omega
  rw [miscSpacings_def, aperture_append, aperture_append, aperture_append, aperture_append]
  simp only [aperture_replicate, aperture_cons, aperture_nil]; linear_combination 2 * hu
private theorem misc_mem_blocks {N : ℕ} (hN : 12 ≤ N) :
    let P := 2 * (N / 4) + 2; let u := (P - 4) / 2; let M := N - P
    let S := sensorFinset (miscSpacings N)
    (0 : ℤ) ∈ S ∧ (1 : ℤ) ∈ S ∧
    (∀ k : ℤ, 0 ≤ k → k ≤ (M : ℤ) → (P : ℤ) * (k + 1) - 2 ∈ S) ∧
    (∀ i : ℤ, 0 ≤ i → i ≤ (u : ℤ) → (P : ℤ) * ((M : ℤ) + 1) - 2 + 2 * i ∈ S) ∧
    (∀ j : ℤ, 0 ≤ j → j ≤ (u : ℤ) → (P : ℤ) * ((M : ℤ) + 2) - 3 + 2 * j ∈ S) := by
  rw [miscSpacings_def]; intro P u M S; have hu : 2 * (u : ℤ) = (P : ℤ) - 4 := by omega
  let C := List.replicate M (P : ℤ); let A := List.replicate u (2 : ℤ)
  exact ⟨zero_mem_sensorFinset _, mem_prefix [1] ([(P : ℤ) - 3] ++ C ++ A ++ [3] ++ A) (by simp),
    fun k _ _ ↦ mem_block [1, (P : ℤ) - 3] M (P : ℤ) (A ++ [3] ++ A) k
      (by simp only [List.sum_cons, List.sum_nil]; ring),
    fun i _ _ ↦ mem_block ([1, (P : ℤ) - 3] ++ C) u 2 ([3] ++ A) i
      (by simp only [C, List.sum_append, List.sum_replicate, List.sum_cons, List.sum_nil,
        nsmul_eq_mul]; ring),
    fun j _ _ ↦ mem_block ([1, (P : ℤ) - 3] ++ C ++ A ++ [3]) u 2 [] j
      (by simp only [C, A, List.sum_append, List.sum_replicate, List.sum_cons, List.sum_nil,
        nsmul_eq_mul]; linear_combination hu)⟩
/-- For `12 ≤ N`, the MISC array `miscSpacings N` is hole-free over its full aperture. -/
theorem isHoleFree_misc {N : ℕ} (hN : 12 ≤ N) :
    IsHoleFree (sensorFinset (miscSpacings N)) (aperture (miscSpacings N)) := by
  refine isHoleFree_of_pos_spacings (fun _ ↦ one_le_of_mem_miscSpacings hN) fun x hx1 hx2 ↦ ?_
  obtain ⟨h0, h1, hC, hA, hB⟩ := misc_mem_blocks hN; rw [misc_aperture_mul hN] at hx2
  set P : ℕ := 2 * (N / 4) + 2; set u : ℕ := (P - 4) / 2; set M : ℕ := N - P
  have hP : (P : ℤ) = 2 * (u : ℤ) + 4 ∧ 2 ≤ (u : ℤ) ∧ 4 ≤ (M : ℤ) := ⟨by omega, by omega, by omega⟩
  set Pz : ℤ := (P : ℤ); set q : ℤ := x / Pz; set w : ℤ := x % Pz
  have hdiv : Pz * q + w = x := Int.mul_ediv_add_emod x Pz
  have hw : 0 ≤ w ∧ w < Pz := ⟨Int.emod_nonneg x (by omega), Int.emod_lt_of_pos x (by omega)⟩
  have hq : 0 ≤ q ∧ q ≤ (M : ℤ) + 2 := ⟨Int.ediv_nonneg (by omega) (by omega), by nlinarith⟩
  have htop : q = (M : ℤ) + 2 → w ≤ Pz - 7 := fun hqEq ↦ by rw [← hdiv, hqEq] at hx2; linarith
  if hw_even : w % 2 = 0 then
    if hwP2 : w = Pz - 2 then
      exact if hqM : q ≤ (M : ℤ) then sub_mem_co (hC q hq.1 hqM) h0 (by rw [← hdiv, hwP2]; ring)
        else sub_mem_co (hB 1 (by omega) (by omega)) h1
          (by rw [← hdiv, show q = (M : ℤ) + 1 by have := htop; omega, hwP2]; ring)
    else
      set i : ℤ := w / 2
      have hi : 0 ≤ i ∧ i ≤ (u : ℤ) ∧ w = 2 * i := ⟨by omega, by omega, by omega⟩
      exact if hqM : q ≤ (M : ℤ) then
          sub_mem_co (hA i hi.1 hi.2.1) (hC ((M : ℤ) - q) (by omega) (by omega))
            (by rw [← hdiv, hi.2.2]; ring)
        else if hqM1 : q = (M : ℤ) + 1 then
          if hi1 : i ≤ (u : ℤ) - 1 then
            sub_mem_co (hA (i + 1) (by omega) (by omega)) h0 (by rw [← hdiv, hqM1, hi.2.2]; ring)
          else sub_mem_co (hB 0 le_rfl (by omega)) h1
            (by rw [← hdiv, hqM1, hi.2.2, show i = (u : ℤ) by omega]; simp only [Pz]
                linear_combination hP.1)
        else by
          have hqM2 : q = (M : ℤ) + 2 := by omega
          have := htop hqM2
          exact sub_mem_co (hB (i + 2) (by omega) (by omega)) h1
            (by rw [← hdiv, hqM2, hi.2.2]; ring)
  else if hwP1 : w = Pz - 1 then
    exact if hqM : q ≤ (M : ℤ) then
        sub_mem_co (hB 0 le_rfl (by omega)) (hC ((M : ℤ) - q) (by omega) (by omega))
          (by rw [← hdiv, hwP1]; ring)
      else sub_mem_co (hB 1 (by omega) (by omega)) h0
        (by rw [← hdiv, show q = (M : ℤ) + 1 by have := htop; omega, hwP1]; ring)
  else if hwP3 : w = Pz - 3 then
    exact if hqM : q ≤ (M : ℤ) then sub_mem_co (hC q hq.1 hqM) h1 (by rw [← hdiv, hwP3]; ring)
      else sub_mem_co (hB 0 le_rfl (by omega)) h0
        (by rw [← hdiv, show q = (M : ℤ) + 1 by have := htop; omega, hwP3]; ring)
  else
    set j : ℤ := (w + 1) / 2
    have hj : 1 ≤ j ∧ j ≤ (u : ℤ) ∧ w = 2 * j - 1 := ⟨by omega, by omega, by omega⟩
    exact if hq0 : q = 0 then
        if hj1 : j = 1 then sub_mem_co h1 h0 (by rw [← hdiv, hq0, hj.2.2, hj1]; ring)
        else sub_mem_co (hB 0 le_rfl (by omega)) (hA ((u : ℤ) + 2 - j) (by omega) (by omega))
          (by rw [← hdiv, hq0, hj.2.2]; simp only [Pz]; linear_combination hP.1)
      else if hqM1 : q ≤ (M : ℤ) + 1 then
        sub_mem_co (hB j (by omega) hj.2.1) (hC ((M : ℤ) + 1 - q) (by omega) (by omega))
          (by rw [← hdiv, hj.2.2]; ring)
      else by
        have hqM2 : q = (M : ℤ) + 2 := by omega
        have := htop hqM2
        exact sub_mem_co (hB (j + 1) (by omega) (by omega)) h0 (by rw [← hdiv, hqM2, hj.2.2]; ring)
/-- For `12 ≤ N`, `generalUDOF` of `miscSpacings N` equals `miscNominalUDOF N`. -/
theorem generalUDOF_misc {N : ℕ} (hN : 12 ≤ N) :
    generalUDOF (sensorFinset (miscSpacings N)) = uDOF (aperture (miscSpacings N)) ∧
      (generalUDOF (sensorFinset (miscSpacings N)) : ℚ) = miscNominalUDOF N :=
  generalUDOF_of_isHoleFree (isHoleFree_misc hN) (fun _ ↦ one_le_of_mem_miscSpacings hN)
    (uDOF_misc hN)
/-! ### 3. `(4r)`-Type-93 and `(4r)`-Type-10 Reference Arrays -/
private theorem mem_2R {D : Finset ℤ} {R s w x : ℤ} (s' w' : ℤ) (hx : x ∈ D)
    (h : 2 * R * s' + w' = x := by ring) (hs : s = s' := by omega) (hw : w = w' := by omega) :
    2 * R * s + w ∈ D := by rwa [hs, hw, h]
private theorem sub_mem_2R {S : Finset ℤ} {R s w u v : ℤ} (s' w' : ℤ) (hu : u ∈ S) (hv : v ∈ S)
    (h : u - v = 2 * R * s' + w' := by ring) (hs : s = s' := by omega) (hw : w = w' := by omega) :
    2 * R * s + w ∈ diffCoarray S := mem_2R s' w' (sub_mem_diffCoarray hu hv) h.symm hs hw
private def sharedGrid4r (S : Finset ℤ) (R M : ℤ) : Prop :=
  let H₀ := 2 * R ^ 2 - R; let H₁ := H₀ + 4 * R * M; let L := H₁ + 2 * R ^ 2 + R - 1
  (∀ t : ℤ, 0 ≤ t → t ≤ R - 1 → 2 * t ∈ S) ∧
  (∀ i : ℤ, 0 ≤ i → i ≤ R → H₀ - (2 * R - 1) * i ∈ S) ∧
  (∀ q : ℤ, 0 ≤ q → q ≤ M → H₀ + 4 * R * q ∈ S) ∧
  (∀ j : ℤ, 0 ≤ j → j ≤ R - 2 → H₁ + (2 * R + 1) * j ∈ S) ∧
  (∀ g : ℤ, 0 ≤ g → g ≤ R - 1 → L - 2 * g ∈ S)
private def auxDiffs4r (D : Finset ℤ) (R M : ℤ) : Prop :=
  (∀ q : ℤ, 0 ≤ q → q ≤ M → 4 * R * q + 2 * R ^ 2 - R - 1 ∈ D) ∧
  (∀ q : ℤ, 0 ≤ q → q ≤ M - 1 → 4 * R * q + 2 * R ^ 2 + R ∈ D) ∧
  (∀ i : ℤ, 1 ≤ i → i ≤ R - 1 → 4 * R * M + 2 * R ^ 2 - R - 1 + (2 * R - 1) * i ∈ D) ∧
  (∀ t : ℤ, 1 ≤ t → t ≤ R - 1 → 4 * R * M + 4 * R ^ 2 - 2 * R + 2 * t ∈ D)
private theorem mem_diffCoarray_of_sharedGrid4r {S : Finset ℤ} {R M x : ℤ} (hR : 2 ≤ R)
    (hM : 1 ≤ M) (hRM : R - 3 ≤ M) (hx1 : 1 ≤ x) (hx2 : x ≤ 4 * R * M + 4 * R ^ 2 - 1)
    (hgrid : sharedGrid4r S R M) (haux : auxDiffs4r (diffCoarray S) R M) :
    x ∈ diffCoarray S := by
  obtain ⟨hLA, hLB, hMC, hRE, hRF⟩ := hgrid; obtain ⟨hd1, hd2, hd3, hd4⟩ := haux
  have hdiv := Int.mul_ediv_add_emod x (2 * R)
  have hs0 : 0 ≤ x / (2 * R) := Int.ediv_nonneg (by omega) (by omega)
  have hw0 := Int.emod_nonneg x (b := 2 * R) (by omega)
  have hw2R := Int.emod_lt_of_pos x (b := 2 * R) (by omega)
  generalize x / (2 * R) = s at hdiv hs0; generalize x % (2 * R) = w at hdiv hw0 hw2R
  have htop : s ≤ 2 * M + 2 * R - 1 ∧ 1 ≤ s + w := ⟨by nlinarith, by nlinarith⟩
  rw [← hdiv]; clear hx1 hx2 hdiv x; by_cases hpar : (s - w) % 2 = 0
  · clear hd4
    if hA : w ≤ R - 2 ∧ w ≤ s ∧ s ≤ 2 * M + w then
      exact sub_mem_2R (w + 2 * ((s - w) / 2)) w (hRE w hw0 hA.1)
        (hMC (M - (s - w) / 2) (by omega) (by omega))
    else if hB : w = R - 1 ∧ R - 1 ≤ s ∧ s ≤ 2 * M + R - 1 then
      exact mem_2R (R - 1 + 2 * ((s - (R - 1)) / 2)) (R - 1)
        (hd1 ((s - (R - 1)) / 2) (by omega) (by omega))
    else if hC : w = R ∧ R ≤ s ∧ s ≤ 2 * M + R - 2 then
      exact mem_2R (R + 2 * ((s - R) / 2)) R (hd2 ((s - R) / 2) (by omega) (by omega))
    else if hD0 : s = 0 then
      exact sub_mem_2R 0 (2 * (w / 2)) (hLA (w / 2) (by omega) (by omega)) (hLA 0 le_rfl (by omega))
    else if hD : s ≤ R - 1 ∧ s < w then
      exact sub_mem_2R s (2 * R + s - 2 * ((2 * R + s - w) / 2))
        (hRF ((2 * R + s - w) / 2) (by omega) (by omega)) (hRE (R - 1 - s) (by omega) (by omega))
    else if hE : R + 1 ≤ w ∧ (w - R) % 2 = 0 ∧ R - 2 ≤ s ∧ s ≤ 2 * M + R - 2 then
      exact sub_mem_2R (R - 2 + 2 * ((s - (R - 2)) / 2)) (3 * R - 2 * ((3 * R - w) / 2))
        (hMC ((s - (R - 2)) / 2) (by omega) (by omega))
        (hLA ((3 * R - w) / 2) (by omega) (by omega))
    else if hF : R + 1 ≤ w ∧ (w - R) % 2 ≠ 0 ∧ R - 1 ≤ s ∧ s ≤ 2 * M + R - 1 then
      exact sub_mem_2R (R - 1 + 2 * ((s - (R - 1)) / 2)) (3 * R - 1 - 2 * ((3 * R - 1 - w) / 2))
        (hRF ((3 * R - 1 - w) / 2) (by omega) (by omega))
        (hMC (M - (s - (R - 1)) / 2) (by omega) (by omega))
    else
      obtain ⟨b, rfl⟩ : ∃ b : ℤ, s = 2 * M + b := ⟨s - 2 * M, by ring⟩; clear hLA hMC hd1 hd2
      have hb_lo : 0 ≤ b ∧ (w ≤ R - 2 → w < b) ∧ (R - 1 ≤ w → R ≤ b) := by
        clear hLB hRE hRF hd3; omega
      clear hA hB hC hD0 hD hE hF
      if hG : w ≤ R - 2 ∧ b + w ≤ 2 * R - 4 then
        clear hRF hd3; refine sub_mem_2R (2 * M + (b + w) / 2 + (b - w) / 2)
          ((b + w) / 2 - (b - w) / 2) (hRE ((b + w) / 2) ?_ ?_) (hLB ((b - w) / 2) ?_ ?_)
          (hs := ?_) (hw := ?_)
        all_goals clear hLB hRE; omega
      else if hH : b + w = 2 * R - 2 then
        clear hLB hRE hRF; refine mem_2R (2 * M + b) (2 * R - 2 - b) (hd3 (b - (R - 1)) ?_ ?_)
          (hs := rfl) (hw := ?_)
        all_goals clear hd3; omega
      else
        clear hRE hd3; refine sub_mem_2R (2 * M + b) (4 * R - 2 - b - 2 * ((4 * R - 2 - b - w) / 2))
          (hRF ((4 * R - 2 - b - w) / 2) ?_ ?_) (hLB (b - (R - 1)) ?_ ?_) (hs := rfl) (hw := ?_)
        all_goals clear hLB hRF; omega
  · clear hd1 hd2 hd3
    if hA : R ≤ w ∧ 2 * R - 1 - w ≤ s ∧ s ≤ 2 * M + 2 * R - 1 - w then
      exact sub_mem_2R (2 * R - 1 - w + 2 * ((s - (2 * R - 1 - w)) / 2)) w
        (hMC ((s - (2 * R - 1 - w)) / 2) (by omega) (by omega))
        (hLB (2 * R - w) (by omega) (by omega))
    else if hB : s ≤ R - 1 ∧ w ≤ 2 * R - 1 - s then
      exact sub_mem_2R s (2 * R - 1 - s - 2 * ((2 * R - 1 - s - w) / 2))
        (hLB (R - 1 - s) (by omega) (by omega))
        (hLA ((2 * R - 1 - s - w) / 2) (by omega) (by omega))
    else if hC : w < R ∧ (R - 1 - w) % 2 = 0 ∧ R ≤ s ∧ s ≤ 2 * M + R then
      exact sub_mem_2R (R + 2 * ((s - R) / 2)) (R - 1 - 2 * ((R - 1 - w) / 2))
        (hRF ((R - 1 - w) / 2) (by omega) (by omega)) (hMC (M - (s - R) / 2) (by omega) (by omega))
    else if hD : w < R ∧ (R - w) % 2 = 0 ∧ R - 1 ≤ s ∧ s ≤ 2 * M + R - 1 then
      exact sub_mem_2R (R - 1 + 2 * ((s - (R - 1)) / 2)) (R - 2 * ((R - w) / 2))
        (hMC ((s - (R - 1)) / 2) (by omega) (by omega)) (hLA ((R - w) / 2) (by omega) (by omega))
    else
      obtain ⟨b, rfl⟩ : ∃ b : ℤ, s = 2 * M + b := ⟨s - 2 * M, by ring⟩; clear hMC
      have hb_lo : 0 ≤ b ∧ (w < R → R ≤ b) ∧ (R ≤ w → 2 * R - w ≤ b) := by
        clear hLA hLB hRE hRF hd4; omega
      clear hA hB hC hD
      if hE : R ≤ w ∧ 2 * R - w ≤ b + 1 ∧ b + w ≤ 4 * R - 5 ∧ b + 1 ≤ w then
        clear hLA hRF hd4; refine sub_mem_2R
          (2 * M + (b + 1 - (2 * R - w)) / 2 + (b + 1 + 2 * R - w) / 2 - 1)
          (2 * R + (b + 1 - (2 * R - w)) / 2 - (b + 1 + 2 * R - w) / 2)
          (hRE ((b + 1 - (2 * R - w)) / 2) ?_ ?_) (hLB ((b + 1 + 2 * R - w) / 2) ?_ ?_)
          (hs := ?_) (hw := ?_)
        all_goals clear hLB hRE; omega
      else if hF : R - 1 ≤ b ∧ b ≤ 2 * R - 3 ∧ w ≤ b + 1 then
        clear hLB hRF hd4; refine sub_mem_2R (2 * M + b) (b + 1 - 2 * ((b + 1 - w) / 2))
          (hRE (b - (R - 1)) ?_ ?_) (hLA ((b + 1 - w) / 2) ?_ ?_) (hs := rfl) (hw := ?_)
        all_goals clear hLA hRE; omega
      else if hG : R ≤ b ∧ b ≤ 2 * R - 1 ∧ w ≤ 2 * R - 1 - b then
        clear hLA hRE hd4; refine sub_mem_2R (2 * M + b)
          (2 * R - 1 - b - 2 * ((2 * R - 1 - b - w) / 2))
          (hRF ((2 * R - 1 - b - w) / 2) ?_ ?_) (hLB (b - R) ?_ ?_) (hs := rfl) (hw := ?_)
        all_goals clear hLB hRF; omega
      else
        clear hRE hLB; have hb2 : 2 * R - 2 ≤ b := by clear hLA hRF hd4; omega
        clear hE hF
        if hH : b = 2 * R - 2 then
          clear hd4; refine sub_mem_2R (2 * M + (2 * R - 2)) (2 * R + 1 - 2 * ((2 * R + 1 - w) / 2))
            (hRF (R - 1) ?_ ?_) (hLA ((2 * R + 1 - w) / 2) ?_ ?_) (hs := ?_) (hw := ?_)
          all_goals clear hLA hRF; omega
        else
          clear hLA hRF; refine mem_2R (2 * M + (2 * R - 1)) (2 * (w / 2)) (hd4 (w / 2) ?_ ?_)
            (hs := ?_) (hw := ?_)
          all_goals clear hd4; omega
private theorem linebarger4r_rev_mem_blocks {r : ℕ} {k : ℤ} (hr : 2 ≤ r) (hk : -3 ≤ k) :
    let R : ℤ := (r : ℤ); let M : ℤ := 2 * R + k; let H₀ : ℤ := 2 * R ^ 2 - R
    let H₁ : ℤ := H₀ + 4 * R * M; let S := sensorFinset (linebarger4rSpacings r k).reverse
    sharedGrid4r S R M ∧ H₁ + (2 * R + 1) * (R - 1) ∈ S ∧ H₁ + (2 * R + 1) * R ∈ S := by
  intro R M H₀ H₁ S
  have hsum : (linebarger4rSpacings r k).reverse.sum = H₁ + (2 * R + 1) * R := by
    rw [List.sum_reverse, ← aperture_def, aperture_linebarger4r hr hk]; ring
  have hm : ((2 * R + k).toNat : ℤ) = M := Int.toNat_of_nonneg (by omega)
  have hr1 : ((r - 1 : ℕ) : ℤ) = R - 1 := by omega
  let A := List.replicate (r - 1) (2 : ℤ); let B := List.replicate (r - 1) (2 * R - 1)
  let C := List.replicate (2 * R + k).toNat (4 * R); let E := List.replicate (r - 1) (2 * R + 1)
  let F := List.replicate r (2 : ℤ)
  have hrev : (linebarger4rSpacings r k).reverse = A ++ [1] ++ B ++ C ++ E ++ F ++ [1] := by
    simp [linebarger4rSpacings_def, A, B, C, E, F, R, List.append_assoc]
  have hRE : ∀ j : ℤ, 0 ≤ j → j ≤ R - 1 → H₁ + (2 * R + 1) * j ∈ S := fun j _ _ ↦
    mem_block (A ++ [1] ++ B ++ C) (r - 1) (2 * R + 1) (F ++ [1]) j
      (by simp only [A, B, C, List.sum_append, List.sum_replicate, List.sum_cons, List.sum_nil,
        nsmul_eq_mul, hr1, hm]; ring) (by simp [hrev, E, List.append_assoc])
  exact ⟨⟨fun t _ _ ↦ mem_block [] (r - 1) 2 ([1] ++ B ++ C ++ E ++ F ++ [1]) t (by simp)
      (by simp [hrev, A, List.append_assoc]),
    fun i _ _ ↦ if hiR : i = R then by
        rw [hiR, show H₀ - (2 * R - 1) * R = 0 by ring]; exact zero_mem_sensorFinset _
      else mem_block (A ++ [1]) (r - 1) (2 * R - 1) (C ++ E ++ F ++ [1]) (R - 1 - i)
        (by simp only [A, List.sum_append, List.sum_replicate, List.sum_cons, List.sum_nil,
          nsmul_eq_mul, hr1]; ring) (by simp [hrev, B, List.append_assoc]),
    fun q _ _ ↦ mem_block (A ++ [1] ++ B) (2 * R + k).toNat (4 * R) (E ++ F ++ [1]) q
      (by simp only [A, B, List.sum_append, List.sum_replicate, List.sum_cons, List.sum_nil,
        nsmul_eq_mul, hr1]; ring) (by simp [hrev, C, List.append_assoc]),
    fun j hj0 _ ↦ hRE j hj0 (by omega),
    fun g _ _ ↦ mem_block (A ++ [1] ++ B ++ C ++ E) r 2 [1] (R - g)
      (by simp only [A, B, C, E, List.sum_append, List.sum_replicate, List.sum_cons, List.sum_nil,
        nsmul_eq_mul, hr1, hm]; ring) (by simp [hrev, F, List.append_assoc])⟩,
    hRE (R - 1) (by omega) le_rfl, hsum ▸ sum_mem_sensorFinset _⟩
/-- For `2 ≤ r` and `-3 ≤ k`, `linebarger4rSpacings r k` is hole-free over `12r^2 + 4rk`. -/
theorem isHoleFree_linebarger4r {r : ℕ} {k : ℤ} (hr : 2 ≤ r) (hk : -3 ≤ k) :
    IsHoleFree (sensorFinset (linebarger4rSpacings r k)) (aperture (linebarger4rSpacings r k)) := by
  rw [← isHoleFree_reverse_iff]; refine isHoleFree_of_pos_spacings
    (fun x hx ↦ one_le_of_mem_linebarger4rSpacings hr (List.mem_reverse.mp hx)) fun x hx1 hx2 ↦ ?_
  rw [aperture_def, List.sum_reverse, ← aperture_def, aperture_linebarger4r hr hk] at hx2
  obtain ⟨hgrid, hRE1, hRE2⟩ := linebarger4r_rev_mem_blocks hr hk
  have ⟨hLA, hLB, hMC, _, _⟩ := hgrid; set R : ℤ := (r : ℤ); set M : ℤ := 2 * R + k
  exact if hxL : x = 12 * R ^ 2 + 4 * R * k then
      sub_mem_co hRE2 (zero_mem_sensorFinset _) (by rw [hxL]; simp only [M]; ring)
    else mem_diffCoarray_of_sharedGrid4r (R := R) (M := M) (by omega) (by omega) (by omega) hx1
      (by simp only [M]; nlinarith [Ne.lt_of_le hxL hx2]) hgrid
      ⟨fun q _ _ ↦ sub_mem_co hRE1 (hMC (M - q) (by omega) (by omega)) (by ring),
       fun q _ _ ↦ sub_mem_co hRE2 (hMC (M - q) (by omega) (by omega)) (by ring),
       fun i _ _ ↦ sub_mem_co hRE1 (hLB i (by omega) (by omega)) (by ring),
       fun t _ _ ↦ sub_mem_co hRE2 (hLA (R - t) (by omega) (by omega)) (by ring)⟩
/-- Closed-form `generalUDOF` `(2N^2 - 2k^2 + 3) / 3` of `linebarger4rSpacings r k`. -/
theorem generalUDOF_linebarger4r {r N : ℕ} {k : ℤ} (hr : 2 ≤ r) (hk : -3 ≤ k)
    (hN : (N : ℤ) = 6 * (r : ℤ) + k) :
    generalUDOF (sensorFinset (linebarger4rSpacings r k)) =
        uDOF (aperture (linebarger4rSpacings r k)) ∧
      (generalUDOF (sensorFinset (linebarger4rSpacings r k)) : ℚ) =
        (2 * (N : ℚ) ^ 2 - 2 * (k : ℚ) ^ 2 + 3) / 3 :=
  generalUDOF_of_isHoleFree (isHoleFree_linebarger4r hr hk)
    (fun _ ↦ one_le_of_mem_linebarger4rSpacings hr) (uDOF_linebarger4r hr hk hN)
private theorem dong4r_mem_blocks {r : ℕ} {k : ℤ} (hr : 3 ≤ r) (hk : -3 ≤ k) :
    let R : ℤ := (r : ℤ); let M : ℤ := 2 * R + k; let H₀ : ℤ := 2 * R ^ 2 - R
    let H₁ : ℤ := H₀ + 4 * R * M; let S := sensorFinset (dong4rSpacings r k)
    sharedGrid4r S R M ∧ (1 : ℤ) ∈ S ∧ H₁ + 2 * R ^ 2 - 3 * R ∈ S := by
  rw [dong4rSpacings_def]; intro R M H₀ H₁ S
  have hm : ((2 * R + k).toNat : ℤ) = M := Int.toNat_of_nonneg (by omega)
  have hr1 : ((r - 1 : ℕ) : ℤ) = R - 1 := by omega
  have hr2 : ((r - 2 : ℕ) : ℤ) = R - 2 := by omega
  let A := List.replicate (r - 2) (2 : ℤ); let B := List.replicate (r - 1) (2 * R - 1)
  let C := List.replicate (2 * R + k).toNat (4 * R); let E := List.replicate (r - 2) (2 * R + 1)
  let F := List.replicate (r - 1) (2 : ℤ)
  exact ⟨⟨fun t _ _ ↦ if htZ : t = 0 then by simpa [htZ] using zero_mem_sensorFinset _
      else mem_block [1, 1] (r - 2) 2 ([1] ++ B ++ C ++ E ++ [2, 2 * R + 1] ++ F) (t - 1)
        (by simp only [List.sum_cons, List.sum_nil]; ring),
    fun i _ _ ↦ if hiR : i = R then by
        rw [hiR, show H₀ - (2 * R - 1) * R = 0 by ring]; exact zero_mem_sensorFinset _
      else mem_block ([1, 1] ++ A ++ [1]) (r - 1) (2 * R - 1) (C ++ E ++ [2, 2 * R + 1] ++ F)
        (R - 1 - i) (by simp only [A, List.sum_append, List.sum_replicate, List.sum_cons,
          List.sum_nil, nsmul_eq_mul, hr2]; ring),
    fun q _ _ ↦ mem_block ([1, 1] ++ A ++ [1] ++ B) (2 * R + k).toNat (4 * R)
      (E ++ [2, 2 * R + 1] ++ F) q (by simp only [A, B, List.sum_append, List.sum_replicate,
        List.sum_cons, List.sum_nil, nsmul_eq_mul, hr1, hr2]; ring),
    fun j _ _ ↦ mem_block ([1, 1] ++ A ++ [1] ++ B ++ C) (r - 2) (2 * R + 1)
      ([2, 2 * R + 1] ++ F) j (by simp only [A, B, C, List.sum_append, List.sum_replicate,
        List.sum_cons, List.sum_nil, nsmul_eq_mul, hr1, hr2, hm]; ring),
    fun g _ _ ↦ mem_block ([1, 1] ++ A ++ [1] ++ B ++ C ++ E ++ [2, 2 * R + 1]) (r - 1) 2 []
      (R - 1 - g) (by simp only [A, B, C, E, List.sum_append, List.sum_replicate, List.sum_cons,
        List.sum_nil, nsmul_eq_mul, hr1, hr2, hm]; ring)⟩,
    mem_prefix [1] ([1] ++ A ++ [1] ++ B ++ C ++ E ++ [2, 2 * R + 1] ++ F) (by simp),
    mem_prefix ([1, 1] ++ A ++ [1] ++ B ++ C ++ E ++ [2]) ([2 * R + 1] ++ F)
      (by simp only [A, B, C, E, List.sum_append, List.sum_replicate, List.sum_cons, List.sum_nil,
        nsmul_eq_mul, hr1, hr2, hm]; ring)⟩
/-- For `3 ≤ r` and `-3 ≤ k`, `dong4rSpacings r k` is hole-free over `12r^2 + 4rk - 1`. -/
theorem isHoleFree_dong4r {r : ℕ} {k : ℤ} (hr : 3 ≤ r) (hk : -3 ≤ k) :
    IsHoleFree (sensorFinset (dong4rSpacings r k)) (aperture (dong4rSpacings r k)) := by
  refine isHoleFree_of_pos_spacings (fun _ ↦ one_le_of_mem_dong4rSpacings hr) fun x hx1 hx2 ↦ ?_
  rw [aperture_dong4r hr hk] at hx2; obtain ⟨hgrid, h1, hp⟩ := dong4r_mem_blocks hr hk
  have ⟨_, hLB, hMC, _, hRF⟩ := hgrid; set R : ℤ := (r : ℤ); set M : ℤ := 2 * R + k
  exact mem_diffCoarray_of_sharedGrid4r (R := R) (M := M) (by omega) (by omega) (by omega) hx1
    (by simp only [M]; linarith) hgrid
    ⟨fun q hq0 hq1 ↦ sub_mem_co (hMC q hq0 hq1) h1 (by ring),
     fun q _ _ ↦ sub_mem_co hp (hMC (M - 1 - q) (by omega) (by omega)) (by ring),
     fun i _ _ ↦ sub_mem_co hp (hLB (i + 1) (by omega) (by omega)) (by ring),
     fun t _ _ ↦ sub_mem_co (hRF (R - 1 - t) (by omega) (by omega)) h1 (by ring)⟩
/-- Closed-form `generalUDOF` `(2N^2 - 2k^2 - 3) / 3` of `dong4rSpacings r k`. -/
theorem generalUDOF_dong4r {r N : ℕ} {k : ℤ} (hr : 3 ≤ r) (hk : -3 ≤ k)
    (hN : (N : ℤ) = 6 * (r : ℤ) + k) :
    generalUDOF (sensorFinset (dong4rSpacings r k)) = uDOF (aperture (dong4rSpacings r k)) ∧
      (generalUDOF (sensorFinset (dong4rSpacings r k)) : ℚ) =
        (2 * (N : ℚ) ^ 2 - 2 * (k : ℚ) ^ 2 - 3) / 3 :=
  generalUDOF_of_isHoleFree (isHoleFree_dong4r hr hk)
    (fun _ ↦ one_le_of_mem_dong4rSpacings hr) (uDOF_dong4r hr hk hN)
/-! ### 4. `(4r+1)`-Type-93, `(4r+1)`-Type1-10, and `(4r+1)`-Type2-10 Reference Arrays -/
private theorem cov_small_4r1 {S : Finset ℤ} {R T L x : ℤ} (hR : 2 ≤ R) (hT : R - 1 ≤ T)
    (hTR : T ≤ R) (hx1 : 1 ≤ x) (hx2 : x ≤ 2 * R * T + R)
    (hA : ∀ a, 0 ≤ a → a ≤ R → a ∈ S) (hB : ∀ b, 0 ≤ b → b ≤ T → R + (2 * R + 1) * b ∈ S)
    (hD : ∀ d, 1 ≤ d → d ≤ R → L - 2 * R * d ∈ S) (hE : ∀ e, 0 ≤ e → e ≤ R - 1 → L - e ∈ S)
    (hCB : ∀ b0 q, 0 ≤ b0 → b0 ≤ R - 1 → 0 ≤ q → q ≤ R - b0 →
      (4 * R + 1) * q + (2 * R + 1) * b0 ∈ diffCoarray S)
    (hDC : ∀ d0 q, 0 ≤ d0 → d0 ≤ R - 1 → 0 ≤ q → q ≤ R - d0 →
      (4 * R + 1) * q + 2 * R * d0 ∈ diffCoarray S) : x ∈ diffCoarray S := by
  set t := x / (2 * R); set s := x % (2 * R)
  have hdiv : 2 * R * t + s = x := Int.mul_ediv_add_emod x (2 * R)
  have hs : 0 ≤ s ∧ s < 2 * R := ⟨Int.emod_nonneg x (by omega), Int.emod_lt_of_pos x (by omega)⟩
  have ht : 0 ≤ t ∧ t ≤ T := ⟨Int.ediv_nonneg (by omega) (by omega), by nlinarith⟩
  rw [← hdiv]
  exact if ht0 : t = 0 then
      if hsR : s ≤ R then sub_mem_co (hA s hs.1 hsR) (hA 0 le_rfl (by omega)) (by rw [ht0]; ring)
      else sub_mem_co (hE (2 * R - s) (by omega) (by omega)) (hD 1 le_rfl (by omega))
        (by rw [ht0]; ring)
    else if hs0 : s = 0 then
      sub_mem_co (hE 0 le_rfl (by omega)) (hD t (by omega) (by omega)) (by rw [hs0]; ring)
    else if hsR : R + 1 ≤ s then
      sub_mem_co (hE (2 * R - s) (by omega) (by omega)) (hD (t + 1) (by omega) (by nlinarith))
        (by ring)
    else if hts : t ≤ s then
      sub_mem_co (hB t (by omega) ht.2) (hA (R + t - s) (by omega) (by omega)) (by ring)
    else if h2s : 2 * s ≤ t then by
      convert hDC (t - 2 * s) s (by omega) (by omega) hs.1 (by omega) using 1; ring
    else by
      convert hCB (2 * s - t) (t - s) (by omega) (by omega) (by omega) (by omega) using 1; ring
private theorem cov_large_4r1 {S : Finset ℤ} {R L x : ℤ} (hR : 2 ≤ R)
    (hx1 : L - (2 * R ^ 2 + 2 * R - 1) ≤ x) (hx2 : x ≤ L)
    (hA : ∀ a, 0 ≤ a → a ≤ R → a ∈ S) (hB : ∀ b, 0 ≤ b → b ≤ R - 1 → R + (2 * R + 1) * b ∈ S)
    (hD : ∀ d, 1 ≤ d → d ≤ R → L - 2 * R * d ∈ S) (hE : ∀ e, 0 ≤ e → e ≤ R - 1 → L - e ∈ S) :
    x ∈ diffCoarray S := by
  set y := L - x; set t := y / (2 * R); set s := y % (2 * R)
  have hdiv : 2 * R * t + s = y := Int.mul_ediv_add_emod y (2 * R)
  have hx_eq : x = L - (2 * R * t + s) := by omega
  have hs : 0 ≤ s ∧ s < 2 * R := ⟨Int.emod_nonneg y (by omega), Int.emod_lt_of_pos y (by omega)⟩
  have ht : 0 ≤ t ∧ t ≤ R := ⟨Int.ediv_nonneg (by omega) (by omega), by nlinarith⟩
  exact if ht0 : t = 0 then by
      have hsy : s = y := by rw [← hdiv, ht0]; ring
      exact if hyR : y ≤ R then sub_mem_co (hE 0 le_rfl (by omega)) (hA y (by omega) hyR) (by omega)
        else sub_mem_co (hE (y - R) (by omega) (by omega)) (hA R (by omega) le_rfl) (by omega)
    else if hsR : s ≤ R then sub_mem_co (hD t (by omega) ht.2) (hA s hs.1 hsR) (by rw [hx_eq]; ring)
    else if htw : t ≤ s - R then
      sub_mem_co (hE (s - R - t) (by omega) (by omega)) (hB t (by omega) (by omega))
        (by rw [hx_eq]; ring)
    else sub_mem_co (hD (t - (s - R)) (by omega) (by omega)) (hB (s - R) (by omega) (by omega))
      (by rw [hx_eq]; ring)
private def ap4r1 (r : ℕ) (k δ : ℤ) : ℤ := 12 * (r : ℤ) ^ 2 + 4 * (r : ℤ) * k + k - 1 - δ
private def grid4r1 (S : Finset ℤ) (r : ℕ) (k δ : ℤ) : Prop :=
  let R : ℤ := (r : ℤ); let M : ℤ := 2 * R + k - 1; let L := ap4r1 r k δ
  (∀ a : ℤ, 0 ≤ a → a ≤ R → a ∈ S) ∧ (∀ b : ℤ, 0 ≤ b → b ≤ R - δ → R + (2 * R + 1) * b ∈ S) ∧
  (∀ q : ℤ, 0 ≤ q → q ≤ M → R + (2 * R + 1) * (R - δ) + (4 * R + 1) * q ∈ S) ∧
  (∀ d : ℤ, 1 ≤ d → d ≤ R + δ → L - 2 * R * d ∈ S) ∧ (∀ e : ℤ, 0 ≤ e → e ≤ R - 1 + δ → L - e ∈ S)
private theorem ext_CB_4r1 {S : Finset ℤ} {r : ℕ} {k δ z : ℤ} (hδ : δ = 0 ∨ δ = 1)
    (hgrid : grid4r1 S r k δ) (b0 q : ℤ) (hz : (4 * (r : ℤ) + 1) * q + (2 * (r : ℤ) + 1) * b0 = z)
    (hb : 0 ≤ b0 ∧ b0 ≤ (r : ℤ) - 1 := by omega)
    (hq : 0 ≤ q ∧ q ≤ 2 * (r : ℤ) + k - 1 + (r : ℤ) - 1 - b0 := by omega) : z ∈ diffCoarray S := by
  obtain ⟨_, hB, hC, hD, _⟩ := hgrid; set R : ℤ := (r : ℤ); set M : ℤ := 2 * R + k - 1
  exact if hqM : q ≤ M then
      sub_mem_co (hC q hq.1 hqM) (hB (R - δ - b0) (by omega) (by omega)) (by rw [← hz]; ring)
    else sub_mem_co (hD (M + R + δ - q) (by omega) (by omega))
      (hB (M + R - δ - q - b0) (by omega) (by omega)) (by rw [← hz]; simp only [ap4r1, M, R]; ring)
private theorem ext_DC_4r1 {S : Finset ℤ} {r : ℕ} {k δ z : ℤ} (hδ : δ = 0 ∨ δ = 1)
    (hgrid : grid4r1 S r k δ) (d0 q : ℤ) (hz : (4 * (r : ℤ) + 1) * q + 2 * (r : ℤ) * d0 = z)
    (hd : 0 ≤ d0 ∧ d0 ≤ (r : ℤ) - 1 + δ := by omega)
    (hq : 0 ≤ q ∧ q ≤ 2 * (r : ℤ) + k - 1 + (r : ℤ) - 1 + δ - d0 ∧
      (d0 = 0 → q ≤ 2 * (r : ℤ) + k - 1 + (r : ℤ) - 1) := by omega) : z ∈ diffCoarray S := by
  obtain ⟨_, hB, hC, hD, _⟩ := hgrid; set R : ℤ := (r : ℤ); set M : ℤ := 2 * R + k - 1
  exact if hqM : q ≤ M then
      sub_mem_co (hD (R + δ - d0) (by omega) (by omega)) (hC (M - q) (by omega) (by omega))
        (by rw [← hz]; simp only [ap4r1, M, R]; ring)
    else sub_mem_co (hD (M + R + δ - q - d0) (by omega) (by omega))
      (hB (M + R - δ - q) (by omega) (by omega)) (by rw [← hz]; simp only [ap4r1, M, R]; ring)
private theorem mem_diffCoarray_of_grid4r1 {S : Finset ℤ} {r : ℕ} {k δ x : ℤ} (hr : 2 ≤ r)
    (hk : -1 ≤ k) (hδ : δ = 0 ∨ δ = 1) (hx1 : 1 ≤ x) (hx2 : x ≤ ap4r1 r k δ)
    (hgrid : grid4r1 S r k δ) (hmiss : δ = 0 → ∀ q : ℤ, 0 ≤ q → q ≤ 2 * (r : ℤ) + k - 2 →
      2 * (r : ℤ) ^ 2 + 3 * (r : ℤ) + 1 + (4 * (r : ℤ) + 1) * q ∈ diffCoarray S) :
    x ∈ diffCoarray S := by
  have ⟨hA, hB, hC, hD, hE⟩ := hgrid; set R : ℤ := (r : ℤ); set M : ℤ := 2 * R + k - 1
  if hsmall : x ≤ 2 * R * (R - δ) + R then
    exact cov_small_4r1 (T := R - δ) (L := ap4r1 r k δ) (by omega) (by omega) (by omega) hx1 hsmall
      hA hB (fun d hd0 _ ↦ hD d hd0 (by omega)) (fun e he0 _ ↦ hE e he0 (by omega))
      (fun b0 q _ _ _ _ ↦ ext_CB_4r1 hδ hgrid b0 q rfl)
      (fun d0 q _ _ _ _ ↦ ext_DC_4r1 hδ hgrid d0 q rfl)
  else if hlarge : ap4r1 r k δ - (2 * R ^ 2 + 2 * R - 1) ≤ x then
    exact cov_large_4r1 (by omega) hlarge hx2 hA (fun b hb0 _ ↦ hB b hb0 (by omega))
      (fun d hd0 _ ↦ hD d hd0 (by omega)) (fun e he0 _ ↦ hE e he0 (by omega))
  else if hlarge2 : ap4r1 r k δ - (2 * R ^ 2 + 3 * R - 1 + δ) ≤ x then
    rcases hδ with rfl | rfl
    · exact sub_mem_co (hE (ap4r1 r k 0 - x - (2 * R ^ 2 + 2 * R)) (by omega) (by omega))
        (hB R (by omega) (by omega)) (by ring)
    · exact sub_mem_co (hD (R + 1) (by omega) (by omega))
        (hA (ap4r1 r k 1 - x - (2 * R ^ 2 + 2 * R)) (by omega) (by omega)) (by ring)
  else
    set c : ℤ := 4 * R + 1; set Q := x / c; set s := x % c
    have hdiv : c * Q + s = x := Int.mul_ediv_add_emod x c
    have hs : 0 ≤ s ∧ s < c := ⟨Int.emod_nonneg x (by omega), Int.emod_lt_of_pos x (by omega)⟩
    have hL : ap4r1 r k δ = c * (M + R) + R - δ := by simp only [ap4r1, c, M, R]; ring
    rcases Nat.even_or_odd' r with ⟨u, hru | hru⟩
    · set H : ℤ := ↑u; have hR : R = 2 * H := by omega
      have hcx : x = (8 * H + 1) * Q + s := by rw [← hdiv]; simp only [c, hR]; ring
      have hQ : H - δ ≤ Q ∧ Q ≤ M + H - 1 ∧ (s ≤ 5 * H + 1 → H ≤ Q) :=
        ⟨by rcases hδ with rfl | rfl <;> nlinarith, by rcases hδ with rfl | rfl <;> nlinarith,
         fun _ ↦ by rcases hδ with rfl | rfl <;> nlinarith⟩
      rw [hcx]
      if h1 : s ≤ H - 1 then
        exact ext_CB_4r1 hδ hgrid (2 * s) (Q - s) (by simp only [R, hR]; ring)
      else if h3 : 3 * H < s ∧ s ≤ 4 * H then
        exact ext_DC_4r1 hδ hgrid (8 * H - 2 * s + 1) (Q - 4 * H + s) (by simp only [R, hR]; ring)
      else if h4 : 4 * H < s ∧ s ≤ 5 * H - 1 then
        exact ext_CB_4r1 hδ hgrid (2 * s - 8 * H - 1) (Q - s + 4 * H + 1)
          (by simp only [R, hR]; ring)
      else if h7 : 7 * H + 1 - δ < s then
        exact ext_DC_4r1 hδ hgrid (2 * (8 * H + 1 - s)) (Q - (8 * H + 1 - s) + 1)
          (by simp only [R, hR]; ring)
      else
        rcases hδ with rfl | rfl
        · exact if h2 : s ≤ 3 * H then sub_mem_co (hC (Q - H) (by omega) (by omega))
              (hA (3 * H - s) (by omega) (by omega)) (by simp only [c, R, hR]; ring)
            else if h4b : s = 5 * H then
              ext_CB_4r1 (.inl rfl) hgrid (2 * s - 8 * H - 1) (Q - s + 4 * H + 1)
                (by simp only [R, hR]; ring)
            else if h5 : s = 5 * H + 1 then by
              convert hmiss rfl (Q - H) (by omega) (by omega) using 1
              simp only [c, R, hR, h5]; ring
            else sub_mem_co (hE (7 * H + 1 - s) (by omega) (by omega))
              (hC (M - (Q - H + 1)) (by omega) (by omega)) (by simp only [ap4r1, c, M, R, hR]; ring)
        · exact if h2 : s ≤ 3 * H then sub_mem_co (hE (3 * H - s) (by omega) (by omega))
              (hC (M - (Q - H)) (by omega) (by omega)) (by simp only [ap4r1, c, M, R, hR]; ring)
            else sub_mem_co (hC (Q - H + 1) (by omega) (by omega))
              (hA (7 * H - s) (by omega) (by omega)) (by simp only [c, R, hR]; ring)
    · set H : ℤ := ↑u; have hR : R = 2 * H + 1 := by omega
      have hcx : x = (8 * H + 5) * Q + s := by rw [← hdiv]; simp only [c, hR]; ring
      have hQ : H ≤ Q ∧ Q ≤ M + H ∧ (H + 1 < s → Q ≤ M + H - 1) :=
        ⟨by rcases hδ with rfl | rfl <;> nlinarith, by rcases hδ with rfl | rfl <;> nlinarith,
         fun _ ↦ by rcases hδ with rfl | rfl <;> nlinarith⟩
      rw [hcx]
      if h1 : s ≤ H then
        exact ext_CB_4r1 hδ hgrid (2 * s) (Q - s) (by simp only [R, hR]; ring)
      else if h3 : 3 * H + 2 - δ < s ∧ s ≤ 4 * H + 2 then
        exact ext_DC_4r1 hδ hgrid (2 * (4 * H + 2 - s) + 1) (Q - (4 * H + 2 - s))
          (by simp only [R, hR]; ring)
      else if h4 : 4 * H + 2 < s ∧ s ≤ 5 * H + 2 then
        exact ext_CB_4r1 hδ hgrid (2 * (s - 4 * H - 3) + 1) (Q - (s - 4 * H - 3))
          (by simp only [R, hR]; ring)
      else if h6 : 7 * H + 4 < s then
        exact ext_DC_4r1 hδ hgrid (2 * (8 * H + 5 - s)) (Q - (8 * H + 5 - s) + 1)
          (by simp only [R, hR]; ring)
      else
        rcases hδ with rfl | rfl
        · have hQ1 : s ≤ 3 * H + 2 → H + 1 ≤ Q := fun _ ↦ by nlinarith
          exact if h1m : s = H + 1 then by
              convert hmiss rfl (Q - H - 1) (by omega) (by omega) using 1
              simp only [c, R, hR, h1m]; ring
            else if h2 : s ≤ 3 * H + 2 then sub_mem_co (hE (3 * H + 2 - s) (by omega) (by omega))
              (hC (M - (Q - H)) (by omega) (by omega)) (by simp only [ap4r1, c, M, R, hR]; ring)
            else sub_mem_co (hC (Q - H) (by omega) (by omega))
              (hA (7 * H + 4 - s) (by omega) (by omega)) (by simp only [c, R, hR]; ring)
        · exact if h2 : s ≤ 3 * H + 1 then sub_mem_co (hC (Q - H) (by omega) (by omega))
              (hA (3 * H + 1 - s) (by omega) (by omega)) (by simp only [c, R, hR]; ring)
            else sub_mem_co (hE (7 * H + 4 - s) (by omega) (by omega))
              (hC (M - (Q - H)) (by omega) (by omega)) (by simp only [ap4r1, c, M, R, hR]; ring)
private theorem linebarger4r1_mem_blocks {r : ℕ} {k : ℤ} (hr : 2 ≤ r) (hk : -1 ≤ k) :
    let R : ℤ := (r : ℤ); let S := sensorFinset (linebarger4r1Spacings r k)
    grid4r1 S r k 0 ∧ ap4r1 r k 0 - R ∈ S := by
  rw [linebarger4r1Spacings_def]; intro R S
  have hm : ((2 * R + k - 1).toNat : ℤ) = 2 * R + k - 1 := Int.toNat_of_nonneg (by omega)
  have hr1 : ((r - 1 : ℕ) : ℤ) = R - 1 := by omega
  let A := List.replicate r (1 : ℤ); let B := List.replicate r (2 * R + 1)
  let C := List.replicate (2 * R + k - 1).toNat (4 * R + 1); let D := List.replicate (r - 1) (2 * R)
  exact ⟨⟨fun a _ _ ↦ mem_block [] r 1 (B ++ C ++ D ++ [R] ++ A) a (by simp),
    fun b _ _ ↦ mem_block A r (2 * R + 1) (C ++ D ++ [R] ++ A) b (by simp [A, R]),
    fun q _ _ ↦ mem_block (A ++ B) (2 * R + k - 1).toNat (4 * R + 1) (D ++ [R] ++ A) q
      (by simp only [A, B, List.sum_append, List.sum_replicate, nsmul_eq_mul, R]; ring),
    fun d _ _ ↦ mem_block (A ++ B ++ C) (r - 1) (2 * R) ([R] ++ A) (R - d)
      (by simp only [A, B, C, List.sum_append, List.sum_replicate, nsmul_eq_mul, hm, ap4r1, R]
          ring),
    fun e _ _ ↦ mem_block (A ++ B ++ C ++ D ++ [R]) r 1 [] (R - e)
      (by simp only [A, B, C, D, List.sum_append, List.sum_replicate, List.sum_cons, List.sum_nil,
        nsmul_eq_mul, hm, hr1, ap4r1, R]; ring)⟩,
    mem_prefix (A ++ B ++ C ++ D ++ [R]) A
      (by simp only [A, B, C, D, List.sum_append, List.sum_replicate, List.sum_cons, List.sum_nil,
        nsmul_eq_mul, hm, hr1, ap4r1, R]; ring)⟩
/-- For `2 ≤ r` and `-1 ≤ k`, `linebarger4r1Spacings r k` is hole-free over its aperture. -/
theorem isHoleFree_linebarger4r1 {r : ℕ} {k : ℤ} (hr : 2 ≤ r) (hk : -1 ≤ k) :
    IsHoleFree (sensorFinset (linebarger4r1Spacings r k))
      (aperture (linebarger4r1Spacings r k)) := by
  refine isHoleFree_of_pos_spacings (fun _ ↦ one_le_of_mem_linebarger4r1Spacings hr)
    fun x hx1 hx2 ↦ ?_
  rw [aperture_linebarger4r1 hr hk] at hx2; obtain ⟨hgrid, hp⟩ := linebarger4r1_mem_blocks hr hk
  exact mem_diffCoarray_of_grid4r1 hr hk (.inl rfl) hx1 (by simp only [ap4r1]; linarith) hgrid
    fun _ q _ _ ↦ sub_mem_co hp (hgrid.2.2.1 (2 * (r : ℤ) + k - 2 - q) (by omega) (by omega))
      (by simp only [ap4r1]; ring)
/-- Closed-form `generalUDOF` `(2N^2 - 2k^2 + 6k - 3) / 3` of `linebarger4r1Spacings r k`. -/
theorem generalUDOF_linebarger4r1 {r N : ℕ} {k : ℤ} (hr : 2 ≤ r) (hk : -1 ≤ k)
    (hN : (N : ℤ) = 6 * (r : ℤ) + k) :
    generalUDOF (sensorFinset (linebarger4r1Spacings r k)) =
        uDOF (aperture (linebarger4r1Spacings r k)) ∧
      (generalUDOF (sensorFinset (linebarger4r1Spacings r k)) : ℚ) =
        (2 * (N : ℚ) ^ 2 - 2 * (k : ℚ) ^ 2 + 6 * (k : ℚ) - 3) / 3 :=
  generalUDOF_of_isHoleFree (isHoleFree_linebarger4r1 hr hk)
    (fun _ ↦ one_le_of_mem_linebarger4r1Spacings hr) (uDOF_linebarger4r1 hr hk hN)
private theorem dong4r1Type1_mem_blocks {r : ℕ} {k : ℤ} (hr : 2 ≤ r) (hk : -1 ≤ k) :
    let R : ℤ := (r : ℤ); let S := sensorFinset (dong4r1Type1Spacings r k)
    grid4r1 S r k 0 ∧ 3 * R ∈ S := by
  rw [dong4r1Type1Spacings_def]; intro R S
  have hm : ((2 * R + k - 1).toNat : ℤ) = 2 * R + k - 1 := Int.toNat_of_nonneg (by omega)
  have hr1 : ((r - 1 : ℕ) : ℤ) = R - 1 := by omega
  let A := List.replicate r (1 : ℤ); let B := List.replicate (r - 1) (2 * R + 1)
  let C := List.replicate (2 * R + k - 1).toNat (4 * R + 1); let D := List.replicate (r - 1) (2 * R)
  let E := List.replicate (r - 1) (1 : ℤ)
  have hA : ∀ a : ℤ, 0 ≤ a → a ≤ R → a ∈ S := fun a _ _ ↦
    mem_block [] r 1 ([2 * R, 1] ++ B ++ C ++ D ++ [R + 1] ++ E) a (by simp)
  exact ⟨⟨hA, fun b _ _ ↦ if hbZ : b = 0 then by simpa [hbZ] using hA R (by omega) le_rfl
      else mem_block (A ++ [2 * R, 1]) (r - 1) (2 * R + 1) (C ++ D ++ [R + 1] ++ E) (b - 1)
        (by simp only [A, List.sum_append, List.sum_replicate, List.sum_cons, List.sum_nil,
          nsmul_eq_mul, R]; ring),
    fun q _ _ ↦ mem_block (A ++ [2 * R, 1] ++ B) (2 * R + k - 1).toNat (4 * R + 1)
      (D ++ [R + 1] ++ E) q (by simp only [A, B, List.sum_append, List.sum_replicate,
        List.sum_cons, List.sum_nil, nsmul_eq_mul, hr1, R]; ring),
    fun d _ _ ↦ mem_block (A ++ [2 * R, 1] ++ B ++ C) (r - 1) (2 * R) ([R + 1] ++ E) (R - d)
      (by simp only [A, B, C, List.sum_append, List.sum_replicate, List.sum_cons, List.sum_nil,
        nsmul_eq_mul, hm, hr1, ap4r1, R]; ring),
    fun e _ _ ↦ mem_block (A ++ [2 * R, 1] ++ B ++ C ++ D ++ [R + 1]) (r - 1) 1 [] (R - 1 - e)
      (by simp only [A, B, C, D, List.sum_append, List.sum_replicate, List.sum_cons, List.sum_nil,
        nsmul_eq_mul, hm, hr1, ap4r1, R]; ring)⟩,
    mem_prefix (A ++ [2 * R]) ([1] ++ B ++ C ++ D ++ [R + 1] ++ E)
      (by simp only [A, List.sum_append, List.sum_replicate, List.sum_cons, List.sum_nil,
        nsmul_eq_mul, R]; ring)⟩
/-- For `2 ≤ r` and `-1 ≤ k`, `dong4r1Type1Spacings r k` is hole-free over its aperture. -/
theorem isHoleFree_dong4r1Type1 {r : ℕ} {k : ℤ} (hr : 2 ≤ r) (hk : -1 ≤ k) :
    IsHoleFree (sensorFinset (dong4r1Type1Spacings r k))
      (aperture (dong4r1Type1Spacings r k)) := by
  refine isHoleFree_of_pos_spacings (fun _ ↦ one_le_of_mem_dong4r1Type1Spacings hr)
    fun x hx1 hx2 ↦ ?_
  rw [aperture_dong4r1Type1 hr hk] at hx2; obtain ⟨hgrid, hp⟩ := dong4r1Type1_mem_blocks hr hk
  exact mem_diffCoarray_of_grid4r1 hr hk (.inl rfl) hx1 (by simp only [ap4r1]; linarith) hgrid
    fun _ q _ _ ↦ sub_mem_co (hgrid.2.2.1 (q + 1) (by omega) (by omega)) hp (by ring)
/-- Closed-form `generalUDOF` `(2N^2 - 2k^2 + 6k - 3) / 3` of `dong4r1Type1Spacings r k`. -/
theorem generalUDOF_dong4r1Type1 {r N : ℕ} {k : ℤ} (hr : 2 ≤ r) (hk : -1 ≤ k)
    (hN : (N : ℤ) = 6 * (r : ℤ) + k) :
    generalUDOF (sensorFinset (dong4r1Type1Spacings r k)) =
        uDOF (aperture (dong4r1Type1Spacings r k)) ∧
      (generalUDOF (sensorFinset (dong4r1Type1Spacings r k)) : ℚ) =
        (2 * (N : ℚ) ^ 2 - 2 * (k : ℚ) ^ 2 + 6 * (k : ℚ) - 3) / 3 :=
  generalUDOF_of_isHoleFree (isHoleFree_dong4r1Type1 hr hk)
    (fun _ ↦ one_le_of_mem_dong4r1Type1Spacings hr) (uDOF_dong4r1Type1 hr hk hN)
private theorem dong4r1Type2_mem_blocks {r : ℕ} {k : ℤ} (hr : 2 ≤ r) (hk : -1 ≤ k) :
    grid4r1 (sensorFinset (dong4r1Type2Spacings r k)) r k 1 := by
  rw [dong4r1Type2Spacings_def]; set R : ℤ := (r : ℤ); set M : ℤ := 2 * R + k - 1
  have hm : ((2 * R + k - 1).toNat : ℤ) = M := Int.toNat_of_nonneg (by omega)
  have hr1 : ((r - 1 : ℕ) : ℤ) = R - 1 := by omega
  let A := List.replicate r (1 : ℤ); let B := List.replicate (r - 1) (2 * R + 1)
  let C := List.replicate (2 * R + k - 1).toNat (4 * R + 1); let D := List.replicate r (2 * R)
  exact ⟨fun a _ _ ↦ mem_block [] r 1 (B ++ C ++ D ++ [R] ++ A) a (by simp),
    fun b _ _ ↦ mem_block A (r - 1) (2 * R + 1) (C ++ D ++ [R] ++ A) b (by simp [A, R]),
    fun q _ _ ↦ mem_block (A ++ B) (2 * R + k - 1).toNat (4 * R + 1) (D ++ [R] ++ A) q
      (by simp only [A, B, List.sum_append, List.sum_replicate, nsmul_eq_mul, hr1, R]; ring),
    fun d _ _ ↦ mem_block (A ++ B ++ C) r (2 * R) ([R] ++ A) (R + 1 - d)
      (by simp only [A, B, C, List.sum_append, List.sum_replicate, nsmul_eq_mul, hm, hr1, ap4r1, M,
        R]; ring),
    fun e _ _ ↦ mem_block (A ++ B ++ C ++ D ++ [R]) r 1 [] (R - e)
      (by simp only [A, B, C, D, List.sum_append, List.sum_replicate, List.sum_cons, List.sum_nil,
        nsmul_eq_mul, hm, hr1, ap4r1, M, R]; ring)⟩
/-- For `2 ≤ r` and `-1 ≤ k`, `dong4r1Type2Spacings r k` is hole-free over its aperture. -/
theorem isHoleFree_dong4r1Type2 {r : ℕ} {k : ℤ} (hr : 2 ≤ r) (hk : -1 ≤ k) :
    IsHoleFree (sensorFinset (dong4r1Type2Spacings r k))
      (aperture (dong4r1Type2Spacings r k)) := by
  refine isHoleFree_of_pos_spacings (fun _ ↦ one_le_of_mem_dong4r1Type2Spacings hr)
    fun x hx1 hx2 ↦ ?_
  rw [aperture_dong4r1Type2 hr hk] at hx2
  exact mem_diffCoarray_of_grid4r1 hr hk (.inr rfl) hx1 (by simp only [ap4r1]; linarith)
    (dong4r1Type2_mem_blocks hr hk) (by simp)
/-- Closed-form `generalUDOF` `(2N^2 - 2k^2 + 6k - 9) / 3` of `dong4r1Type2Spacings r k`. -/
theorem generalUDOF_dong4r1Type2 {r N : ℕ} {k : ℤ} (hr : 2 ≤ r) (hk : -1 ≤ k)
    (hN : (N : ℤ) = 6 * (r : ℤ) + k) :
    generalUDOF (sensorFinset (dong4r1Type2Spacings r k)) =
        uDOF (aperture (dong4r1Type2Spacings r k)) ∧
      (generalUDOF (sensorFinset (dong4r1Type2Spacings r k)) : ℚ) =
        (2 * (N : ℚ) ^ 2 - 2 * (k : ℚ) ^ 2 + 6 * (k : ℚ) - 9) / 3 :=
  generalUDOF_of_isHoleFree (isHoleFree_dong4r1Type2 hr hk)
    (fun _ ↦ one_le_of_mem_dong4r1Type2Spacings hr) (uDOF_dong4r1Type2 hr hk hN)
end Papers.arxiv_2208_05263
