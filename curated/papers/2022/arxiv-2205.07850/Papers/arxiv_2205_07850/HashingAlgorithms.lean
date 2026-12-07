module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mike Heddes, Igor Nunes, Tony Givargis,
   Alexandru Nicolau, Alex Veidenbaum, "Hyperdimensional Hashing: A Robust and Efficient Dynamic
   Hash Table", arXiv:2205.07850, https://arxiv.org/abs/2205.07850. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_07850.CircularHypervectors
public import Papers.arxiv_2205_07850.Defs
public import Papers.arxiv_2205_07850.HypervectorGeometry

import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dynamic Hashing Algorithms: Modular, Consistent, Rendezvous, and HD Hashing (`arXiv:2205.07850`)

Formalizes Sections 1, 2.1, 2.2, and 3 (Equations (1)–(2) and Figure 1) of
`main.tex` (`arXiv:2205.07850`) under standard Lean axioms:

* **Modular hashing** (`main.tex:307, 331`): resizing from `n` to `n + 1` buckets remaps
  exactly `n ^ 2` out of `n * (n + 1)` residue classes (a fraction `n / (n + 1)`).
* **Consistent hashing** (`main.tex:327-332, 364, 478-480`): existence, minimal key remapping
  under server join/leave, sensitivity to circle orientation (contrasted with HD hashing),
  and 1-bit MSB flip fragility causing 100% mismatch on a 2-server ring.
* **Rendezvous (HRW) hashing** (`main.tex:333-340, 486`): existence, minimal key remapping
  under server join/leave, adversary `Ω(|S|)` query-complexity lower bound, and exact
  `1 / |S|` uniformity under permutation-symmetric scores.
* **Hyperdimensional (HD) hashing** (`main.tex:356-382`): exact equivalence across bipolar
  cosine similarity and inverse
  Hamming similarities, reduction to rendezvous structure yielding join/leave minimal remapping,
  exact equivalence to nearest-node-on-the-circle hashing for both even and odd disjoint-block
  circular-hypervectors, and rotation-direction invariance.
-/

public section

namespace Papers.arxiv_2205_07850

/-! ### 1. Modular Hashing Resizing Disruption -/

/-- Within one joint period `[0, n * (n + 1))`, modular hashing into `n` and `n + 1` buckets
agrees if and only if `x < n` (`main.tex:307, 331`). -/
theorem modularHash_same_iff_lt {n x : ℕ} (hn : 0 < n) (hx : x < n * (n + 1)) :
    x % n = x % (n + 1) ↔ x < n := by
  constructor
  · intro hmod
    have hdiv : x / (n + 1) < n := by
      have hpos : 0 < n + 1 := Nat.succ_pos n
      rw [Nat.div_lt_iff_lt_mul hpos]
      simpa [Nat.mul_comm] using hx
    have hdecomp : (n + 1) * (x / (n + 1)) + x % (n + 1) = x := Nat.div_add_mod x (n + 1)
    set q := x / (n + 1)
    set r := x % (n + 1)
    have hr : r < n := by
      rw [← hmod]
      exact Nat.mod_lt x hn
    have hmod_n : x % n = (q + r) % n := by
      have hx_eq : x = q + r + n * q := by
        have : (n + 1) * q + r = x := hdecomp
        linarith
      rw [hx_eq, Nat.add_mul_mod_self_left]
    rw [hmod] at hmod_n
    by_cases hq0 : q = 0
    · rw [hq0, mul_zero, zero_add] at hdecomp
      omega
    · exfalso
      by_cases hsum : q + r < n
      · rw [Nat.mod_eq_of_lt hsum] at hmod_n
        omega
      · have hge : n ≤ q + r := le_of_not_gt hsum
        have hlt2 : q + r - n < n := by omega
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2] at hmod_n
        omega
  · intro hlt
    rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)]

/-- Exactly `n` out of `n * (n + 1)` hash residues keep their bucket when modular hashing
resizes from `n` to `n + 1` (`main.tex:307`). -/
theorem modularHash_preserved_count_period {n : ℕ} (hn : 0 < n) :
    ((Finset.univ : Finset (Fin (n * (n + 1)))).filter
      (fun x ↦ x.val % n = x.val % (n + 1))).card = n := by
  have hfilt :
      (Finset.univ : Finset (Fin (n * (n + 1)))).filter
        (fun x ↦ x.val % n = x.val % (n + 1)) =
        Finset.univ.filter (fun x : Fin (n * (n + 1)) ↦ x.val < n) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact modularHash_same_iff_lt hn x.isLt
  rw [hfilt]
  have hcard :
      (Finset.univ.filter (fun x : Fin (n * (n + 1)) ↦ x.val < n)).card =
        (Finset.range n).card := by
    refine Finset.card_bij (fun x _ ↦ x.val) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact Finset.mem_range.mpr hx
    · intro x₁ _ x₂ _ hval; exact Fin.ext hval
    · intro m hm
      have hmlt : m < n := Finset.mem_range.mp hm
      have hle : n ≤ n * (n + 1) := Nat.le_mul_of_pos_right n (Nat.succ_pos n)
      exact ⟨⟨m, lt_of_lt_of_le hmlt hle⟩, by simp [hmlt], rfl⟩
  rw [hcard, Finset.card_range]

/-- Exactly `n * n` out of `n * (n + 1)` hash residues are remapped when modular hashing
resizes from `n` to `n + 1` (`main.tex:307`). -/
theorem modularHash_remapped_count_period {n : ℕ} (hn : 0 < n) :
    ((Finset.univ : Finset (Fin (n * (n + 1)))).filter
      (fun x ↦ x.val % n ≠ x.val % (n + 1))).card = n * n := by
  have hadd := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (n * (n + 1)))))
    (p := fun x : Fin (n * (n + 1)) ↦ x.val % n = x.val % (n + 1))
  rw [modularHash_preserved_count_period hn, Finset.card_univ, Fintype.card_fin] at hadd
  have hmul : n * (n + 1) = n + n * n := by ring
  simpa only [ne_eq] using (by omega :
    ((Finset.univ : Finset (Fin (n * (n + 1)))).filter
      (fun x ↦ ¬ x.val % n = x.val % (n + 1))).card = n * n)

/-- Fraction of remapped residues on resizing modular hashing from `n` to `n + 1` is exactly
`n / (n + 1)` (`main.tex:307`). -/
theorem modularHash_remapped_fraction {n : ℕ} (hn : 0 < n) :
    (((Finset.univ : Finset (Fin (n * (n + 1)))).filter
      (fun x ↦ x.val % n ≠ x.val % (n + 1))).card : ℝ) / ((n * (n + 1) : ℕ) : ℝ) =
      (n : ℝ) / ((n + 1 : ℕ) : ℝ) := by
  rw [modularHash_remapped_count_period hn]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hn1_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  push_cast
  field_simp [hn_ne, hn1_ne]

/-! ### 2. Consistent Hashing: Minimal Remapping, Orientation Sensitivity, and 1-Bit Fragility -/

/-- Every nonempty finite server set admits a consistent hashing assignment (`main.tex:331`). -/
theorem consistent_exists_assignment {S R : Type*} {servers : Finset S} (hne : servers.Nonempty)
    (hS : S → ℝ) (hR : R → ℝ) (r : R) :
    ∃ s : S, IsConsistentAssignment servers hS hR r s := by
  obtain ⟨s, hs, hmin⟩ := Finset.exists_min_image servers (fun s' ↦ cwDist (hR r) (hS s')) hne
  exact ⟨s, isConsistentAssignment_iff.mpr ⟨hs, hmin⟩⟩

/-- Minimal key remapping on server join for consistent hashing (`main.tex:307, 331`):
adding `sNew` only remaps requests to `sNew`; no request moves between two existing servers. -/
theorem consistent_join_minimal_remapping {S R : Type*} [DecidableEq S] {servers : Finset S}
    {hS : S → ℝ} {hR : R → ℝ} {r : R} {s s' sNew : S}
    (hclean : IsStrictConsistentAssignment servers hS hR r s)
    (hnew : IsConsistentAssignment (insert sNew servers) hS hR r s') :
    s' = s ∨ s' = sNew := by
  rw [isStrictConsistentAssignment_iff] at hclean
  rw [isConsistentAssignment_iff] at hnew
  rcases Finset.mem_insert.mp hnew.1 with rfl | hs'_mem
  · exact Or.inr rfl
  · left
    by_contra hne
    have hlt := hclean.2 s' hs'_mem hne
    have hle := hnew.2 s (Finset.mem_insert_of_mem hclean.1)
    linarith

/-- Minimal key remapping on server leave for consistent hashing (`main.tex:307, 331`):
removing `sRem` never remaps a request previously assigned to `s ≠ sRem`. -/
theorem consistent_leave_minimal_remapping {S R : Type*} [DecidableEq S] {servers : Finset S}
    {hS : S → ℝ} {hR : R → ℝ} {r : R} {s sRem : S}
    (hclean : IsConsistentAssignment servers hS hR r s) (hne : s ≠ sRem) :
    IsConsistentAssignment (servers.erase sRem) hS hR r s := by
  rw [isConsistentAssignment_iff] at hclean ⊢
  exact ⟨Finset.mem_erase.mpr ⟨hne, hclean.1⟩,
    fun s' hs' ↦ hclean.2 s' (Finset.mem_of_mem_erase hs')⟩

/-- Strict version of server-leave minimal remapping for consistent hashing. -/
theorem consistent_leave_strict_minimal_remapping {S R : Type*} [DecidableEq S]
    {servers : Finset S} {hS : S → ℝ} {hR : R → ℝ} {r : R} {s sRem : S}
    (hclean : IsStrictConsistentAssignment servers hS hR r s) (hne : s ≠ sRem) :
    IsStrictConsistentAssignment (servers.erase sRem) hS hR r s := by
  rw [isStrictConsistentAssignment_iff] at hclean ⊢
  exact ⟨Finset.mem_erase.mpr ⟨hne, hclean.1⟩,
    fun s' hs' hne' ↦ hclean.2 s' (Finset.mem_of_mem_erase hs') hne'⟩

/-- Unit-circle orientation reversal `x ↦ (if x = 0 then 0 else 1 - x)` on `[0, 1)`. -/
noncomputable def unitCircleRev (x : ℝ) : ℝ :=
  if x = 0 then 0 else 1 - x

/-- Unlike HD hashing (`main.tex:364`), consistent hashing is sensitive to the direction of
rotation on `[0, 1)`: with servers at `0, 1/4, 3/4` and request at `1/8`, clockwise order
selects server `1` (`1/4`), whereas reversing the circle selects server `0` (`0`). -/
theorem consistent_direction_sensitive :
    let servers : Finset (Fin 3) := Finset.univ
    let hS : Fin 3 → ℝ := fun i ↦
      if i = 0 then 0 else if i = 1 then (1 : ℝ) / 4 else (3 : ℝ) / 4
    let hR : Unit → ℝ := fun _ ↦ (1 : ℝ) / 8
    IsStrictConsistentAssignment servers hS hR () 1 ∧
      IsStrictConsistentAssignment servers (unitCircleRev ∘ hS) (unitCircleRev ∘ hR) () 0 := by
  intro servers hS hR
  constructor
  · rw [isStrictConsistentAssignment_iff]
    refine ⟨Finset.mem_univ 1, fun s' _ hne ↦ ?_⟩
    fin_cases s'
    · dsimp only [hS, hR]
      rw [cwDist_of_le (by norm_num), cwDist_of_gt (by norm_num)]
      norm_num
    · exact absurd rfl hne
    · dsimp only [hS, hR]
      rw [cwDist_of_le (by norm_num), cwDist_of_le (by norm_num)]
      norm_num
  · rw [isStrictConsistentAssignment_iff]
    refine ⟨Finset.mem_univ 0, fun s' _ hne ↦ ?_⟩
    fin_cases s'
    · exact absurd rfl hne
    · dsimp only [Function.comp_apply, unitCircleRev, hS, hR]
      norm_num
      rw [cwDist_of_gt (by norm_num), cwDist_of_gt (by norm_num)]
      norm_num
    · dsimp only [Function.comp_apply, unitCircleRev, hS, hR]
      norm_num
      rw [cwDist_of_gt (by norm_num), cwDist_of_gt (by norm_num)]
      norm_num

/-- `m`-bit fixed-point ring position `∑_{i=0}^{m-1} b_i 2^i / 2^m ∈ [0, 1)` used to model
binary memory storage of consistent-hashing ring coordinates (`main.tex:315, 478-480`). -/
noncomputable def ringPos {m : ℕ} (b : Hypervector m) : ℝ :=
  ((∑ i : Fin m, (b i).val * 2 ^ i.val : ℕ) : ℝ) / (2 ^ m : ℝ)

/-- Flipping the single most significant bit `⟨m - 1, _⟩` of an `m`-bit word. -/
def flipMSB {m : ℕ} (b : Hypervector m) : Hypervector m :=
  fun i ↦ if i.val = m - 1 then b i + 1 else b i

/-- Flipping the MSB is a 1-bit Hamming perturbation (`hammingDist = 1`, for `1 ≤ m`). -/
theorem hammingDist_flipMSB {m : ℕ} (hm : 1 ≤ m) (b : Hypervector m) :
    hammingDist b (flipMSB b) = 1 := by
  change (Finset.univ.filter (fun i : Fin m ↦ b i ≠ flipMSB b i)).card = 1
  have hfilt :
      Finset.univ.filter (fun i : Fin m ↦ b i ≠ flipMSB b i) = {⟨m - 1, by omega⟩} := by
    ext i
    rw [Finset.mem_filter, Finset.mem_singleton, Fin.ext_iff]
    simp only [Finset.mem_univ, true_and]
    dsimp only [flipMSB]
    by_cases hi : i.val = m - 1
    · simp only [hi, ↓reduceIte, iff_true]
      intro heq
      have h0 : (0 : ZMod 2) = 1 := by
        calc
          (0 : ZMod 2) = b i + b i := by
            have h := congr_fun (hypervector_add_self b) i
            simpa using h.symm
          _ = b i + (b i + 1) := by rw [← heq]
          _ = (b i + b i) + 1 := by abel
          _ = 1 := by
            have h := congr_fun (hypervector_add_self b) i
            simpa using h
      exact zero_ne_one h0
    · simp [hi]
  rw [hfilt, Finset.card_singleton]

private theorem sum_bits_lt_two_pow {m : ℕ} (b : Hypervector m) :
    ∑ i : Fin m, (b i).val * 2 ^ i.val < 2 ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have hlt := ih (fun i : Fin k ↦ b i.castSucc)
    have hlast : (b (Fin.last k)).val ≤ 1 := by
      have h2 := ZMod.val_lt (b (Fin.last k))
      omega
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    simp only [Fin.val_castSucc, Fin.val_last]
    have hmul : (b (Fin.last k)).val * 2 ^ k ≤ 2 ^ k := by
      calc
        (b (Fin.last k)).val * 2 ^ k ≤ 1 * 2 ^ k := Nat.mul_le_mul_right _ hlast
        _ = 2 ^ k := one_mul _
    omega

/-- Every `m`-bit ring position lies in `[0, 1)`. -/
theorem ringPos_mem_Ico {m : ℕ} (b : Hypervector m) :
    ringPos b ∈ Set.Ico (0 : ℝ) 1 := by
  rw [ringPos]
  have hpos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
  constructor
  · positivity
  · rw [div_lt_one hpos]
    exact_mod_cast sum_bits_lt_two_pow b

/-- Flipping the single MSB shifts `ringPos b` by exactly `+1/2` (if MSB was `0`) or `-1/2`
(if MSB was `1`). -/
theorem ringPos_flipMSB {m : ℕ} (hm : 1 ≤ m) (b : Hypervector m) :
    (b ⟨m - 1, by omega⟩ = 0 ∧ ringPos b < 1 / 2 ∧
      ringPos (flipMSB b) = ringPos b + 1 / 2) ∨
    (b ⟨m - 1, by omega⟩ = 1 ∧ 1 / 2 ≤ ringPos b ∧
      ringPos (flipMSB b) = ringPos b - 1 / 2) := by
  set msb : Fin m := ⟨m - 1, by omega⟩
  have hsplit : ∀ v : Hypervector m,
      ∑ i : Fin m, (v i).val * 2 ^ i.val =
        (∑ i ∈ Finset.univ.erase msb, (v i).val * 2 ^ i.val) + (v msb).val * 2 ^ (m - 1) := by
    intro v
    have h := Finset.add_sum_erase Finset.univ (fun i : Fin m ↦ (v i).val * 2 ^ i.val)
      (Finset.mem_univ msb)
    rw [add_comm] at h
    simpa [msb] using h.symm
  have herase_eq :
      ∑ i ∈ Finset.univ.erase msb, (flipMSB b i).val * 2 ^ i.val =
        ∑ i ∈ Finset.univ.erase msb, (b i).val * 2 ^ i.val := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne : i.val ≠ m - 1 := by
      intro hval
      exact (Finset.mem_erase.mp hi).1 (Fin.ext hval)
    simp [flipMSB, hne]
  have herase_lt : ∑ i ∈ Finset.univ.erase msb, (b i).val * 2 ^ i.val < 2 ^ (m - 1) := by
    have hbij :
        ∑ i ∈ Finset.univ.erase msb, (b i).val * 2 ^ i.val =
          ∑ j : Fin (m - 1), (b ⟨j.val, by omega⟩).val * 2 ^ j.val := by
      refine Finset.sum_bij (fun i hi ↦ ⟨i.val, by
        have hne : i ≠ msb := (Finset.mem_erase.mp hi).1
        have hlt := i.isLt
        have hneq : i.val ≠ m - 1 := fun h ↦ hne (Fin.ext h)
        omega⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i₁ _ i₂ _ heq
        exact Fin.ext (by simpa using congr_arg Fin.val heq)
      · intro j _
        exact ⟨⟨j.val, by omega⟩, Finset.mem_erase.mpr ⟨by
          intro h; have := congr_arg Fin.val h; dsimp [msb] at this; omega,
          Finset.mem_univ _⟩, by ext; rfl⟩
      · intro _ _; rfl
    rw [hbij]
    exact sum_bits_lt_two_pow (fun j : Fin (m - 1) ↦ b ⟨j.val, by omega⟩)
  have hpow : (2 ^ m : ℝ) = 2 * (2 ^ (m - 1) : ℝ) := by
    have hnat : 2 ^ m = 2 * 2 ^ (m - 1) := by
      have hm_eq : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hm_eq, pow_succ, mul_comm]
    exact_mod_cast hnat
  have hpos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
  have hpos1 : (0 : ℝ) < (2 ^ (m - 1) : ℝ) := by positivity
  have hbit : b msb = 0 ∨ b msb = 1 := by
    generalize hx : b msb = x
    fin_cases x
    · left; rfl
    · right; rfl
  rcases hbit with h0 | h1
  · left
    have hflip : flipMSB b msb = 1 := by simp [flipMSB, msb, h0]
    refine ⟨h0, ?_, ?_⟩
    · rw [ringPos, hsplit b, h0]
      simp only [ZMod.val_zero, zero_mul, add_zero]
      rw [div_lt_iff₀ hpos, hpow]
      have herase_r : ((∑ i ∈ Finset.univ.erase msb, (b i).val * 2 ^ i.val : ℕ) : ℝ) <
          (2 ^ (m - 1) : ℝ) := by exact_mod_cast herase_lt
      linarith
    · rw [ringPos, ringPos, hsplit (flipMSB b), hsplit b, herase_eq, hflip, h0]
      simp only [ZMod.val_one, one_mul, ZMod.val_zero, zero_mul, add_zero]
      push_cast
      rw [hpow]
      field_simp [hpos1.ne']
  · right
    have hflip : flipMSB b msb = 0 := by
      simp only [flipMSB, msb, ↓reduceIte, h1]
      decide
    refine ⟨h1, ?_, ?_⟩
    · rw [ringPos, hsplit b, h1]
      simp only [ZMod.val_one, one_mul]
      rw [le_div_iff₀ hpos, hpow]
      push_cast
      have hnonneg :
          (0 : ℝ) ≤ ∑ x ∈ Finset.univ.erase msb, ((b x).val : ℝ) * (2 : ℝ) ^ x.val := by
        positivity
      linarith
    · rw [ringPos, ringPos, hsplit (flipMSB b), hsplit b, herase_eq, hflip, h1]
      simp only [ZMod.val_one, one_mul, ZMod.val_zero, zero_mul, add_zero]
      push_cast
      rw [hpow]
      field_simp [hpos1.ne']
      ring

/-- 1-bit MSB flip fragility of consistent hashing (`main.tex:315, 478-480`):
on a 2-server ring `{0, 1/2}`, a single 1-bit MSB error (`hammingDist b (flipMSB b) = 1`)
mismatches **every** `m`-bit request position `b` (`100%` mismatch rate), contrasting sharply
with the zero-mismatch margin of HD hashing. -/
theorem consistent_one_bit_msb_all_mismatch {m : ℕ} (hm : 1 ≤ m) (b : Hypervector m) :
    let servers : Finset (Fin 2) := Finset.univ
    let hS : Fin 2 → ℝ := fun s ↦ if s = 0 then 0 else (1 : ℝ) / 2
    ∃ sClean sNoisy : Fin 2,
      IsStrictConsistentAssignment servers hS ringPos b sClean ∧
        IsStrictConsistentAssignment servers hS ringPos (flipMSB b) sNoisy ∧
        sClean ≠ sNoisy := by
  intro servers hS
  have hmem := ringPos_mem_Ico b
  have hmem' := ringPos_mem_Ico (flipMSB b)
  have hS0 : hS 0 = 0 := by simp [hS]
  have hS1 : hS 1 = (1 : ℝ) / 2 := by simp [hS]
  rcases ringPos_flipMSB hm b with ⟨_, hlt, hshift⟩ | ⟨_, hge, hshift⟩
  · by_cases h0 : ringPos b = 0
    · refine ⟨0, 1, ?_, ?_, by decide⟩
      · rw [isStrictConsistentAssignment_iff]
        refine ⟨Finset.mem_univ 0, fun s' _ hne ↦ ?_⟩
        fin_cases s'
        · exact absurd rfl hne
        · change cwDist (ringPos b) (hS 0) < cwDist (ringPos b) (hS 1)
          rw [hS0, hS1, h0, cwDist_self, cwDist_of_le (by norm_num)]; norm_num
      · rw [isStrictConsistentAssignment_iff]
        refine ⟨Finset.mem_univ 1, fun s' _ hne ↦ ?_⟩
        fin_cases s'
        · change cwDist (ringPos (flipMSB b)) (hS 1) < cwDist (ringPos (flipMSB b)) (hS 0)
          rw [hS0, hS1, hshift, h0, zero_add, cwDist_self, cwDist_of_gt (by norm_num)]
          norm_num
        · exact absurd rfl hne
    · have hpos : 0 < ringPos b := lt_of_le_of_ne hmem.1 (Ne.symm h0)
      refine ⟨1, 0, ?_, ?_, by decide⟩
      · rw [isStrictConsistentAssignment_iff]
        refine ⟨Finset.mem_univ 1, fun s' _ hne ↦ ?_⟩
        fin_cases s'
        · change cwDist (ringPos b) (hS 1) < cwDist (ringPos b) (hS 0)
          rw [hS0, hS1, cwDist_of_le (le_of_lt hlt), cwDist_of_gt hpos]
          linarith
        · exact absurd rfl hne
      · rw [isStrictConsistentAssignment_iff]
        refine ⟨Finset.mem_univ 0, fun s' _ hne ↦ ?_⟩
        fin_cases s'
        · exact absurd rfl hne
        · change cwDist (ringPos (flipMSB b)) (hS 0) < cwDist (ringPos (flipMSB b)) (hS 1)
          rw [hS0, hS1, cwDist_of_gt (by linarith : (0 : ℝ) < ringPos (flipMSB b)),
            cwDist_of_gt (by linarith : (1 : ℝ) / 2 < ringPos (flipMSB b))]
          linarith
  · by_cases hhalf : ringPos b = 1 / 2
    · refine ⟨1, 0, ?_, ?_, by decide⟩
      · rw [isStrictConsistentAssignment_iff]
        refine ⟨Finset.mem_univ 1, fun s' _ hne ↦ ?_⟩
        fin_cases s'
        · change cwDist (ringPos b) (hS 1) < cwDist (ringPos b) (hS 0)
          rw [hS0, hS1, hhalf, cwDist_self, cwDist_of_gt (by norm_num)]; norm_num
        · exact absurd rfl hne
      · rw [isStrictConsistentAssignment_iff]
        refine ⟨Finset.mem_univ 0, fun s' _ hne ↦ ?_⟩
        fin_cases s'
        · exact absurd rfl hne
        · change cwDist (ringPos (flipMSB b)) (hS 0) < cwDist (ringPos (flipMSB b)) (hS 1)
          rw [hS0, hS1, hshift, hhalf, sub_self, cwDist_self, cwDist_of_le (by norm_num)]
          norm_num
    · have hgt : 1 / 2 < ringPos b := lt_of_le_of_ne hge (Ne.symm hhalf)
      refine ⟨0, 1, ?_, ?_, by decide⟩
      · rw [isStrictConsistentAssignment_iff]
        refine ⟨Finset.mem_univ 0, fun s' _ hne ↦ ?_⟩
        fin_cases s'
        · exact absurd rfl hne
        · change cwDist (ringPos b) (hS 0) < cwDist (ringPos b) (hS 1)
          rw [hS0, hS1, cwDist_of_gt (by linarith : (0 : ℝ) < ringPos b), cwDist_of_gt hgt]
          linarith
      · rw [isStrictConsistentAssignment_iff]
        refine ⟨Finset.mem_univ 1, fun s' _ hne ↦ ?_⟩
        fin_cases s'
        · change cwDist (ringPos (flipMSB b)) (hS 1) < cwDist (ringPos (flipMSB b)) (hS 0)
          rw [hS0, hS1, cwDist_of_le (by linarith [hmem.2] : ringPos (flipMSB b) ≤ (1 : ℝ) / 2),
            cwDist_of_gt (by linarith : (0 : ℝ) < ringPos (flipMSB b))]
          linarith
        · exact absurd rfl hne

/-! ### 3. Rendezvous (HRW) Hashing: Consistency, Linear Lower Bound, and Uniformity -/

/-- Every nonempty finite server set admits a rendezvous hashing assignment (`main.tex:335-338`). -/
theorem rendezvous_exists_assignment {S R α : Type*} [LinearOrder α] {servers : Finset S}
    (hne : servers.Nonempty) (h : S → R → α) (r : R) :
    ∃ s : S, IsRendezvousAssignment servers h r s := by
  obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image servers (fun s' ↦ h s' r) hne
  exact ⟨s, isRendezvousAssignment_iff.mpr ⟨hs, hmax⟩⟩

/-- Minimal key remapping on server join for rendezvous hashing (`main.tex:307, 335-339`). -/
theorem rendezvous_join_minimal_remapping {S R α : Type*} [DecidableEq S] [LinearOrder α]
    {servers : Finset S} {h : S → R → α} {r : R} {s s' sNew : S}
    (hclean : IsStrictRendezvousAssignment servers h r s)
    (hnew : IsRendezvousAssignment (insert sNew servers) h r s') :
    s' = s ∨ s' = sNew := by
  rw [isStrictRendezvousAssignment_iff] at hclean
  rw [isRendezvousAssignment_iff] at hnew
  rcases Finset.mem_insert.mp hnew.1 with rfl | hs'_mem
  · exact Or.inr rfl
  · left
    by_contra hne
    have hlt := hclean.2 s' hs'_mem hne
    have hle := hnew.2 s (Finset.mem_insert_of_mem hclean.1)
    exact not_lt_of_ge hle hlt

/-- Minimal key remapping on server leave for rendezvous hashing (`main.tex:307, 335-339`). -/
theorem rendezvous_leave_minimal_remapping {S R α : Type*} [DecidableEq S] [LE α]
    {servers : Finset S} {h : S → R → α} {r : R} {s sRem : S}
    (hclean : IsRendezvousAssignment servers h r s) (hne : s ≠ sRem) :
    IsRendezvousAssignment (servers.erase sRem) h r s := by
  rw [isRendezvousAssignment_iff] at hclean ⊢
  exact ⟨Finset.mem_erase.mpr ⟨hne, hclean.1⟩,
    fun s' hs' ↦ hclean.2 s' (Finset.mem_of_mem_erase hs')⟩

/-- Strict version of server-leave minimal remapping for rendezvous hashing. -/
theorem rendezvous_leave_strict_minimal_remapping {S R α : Type*} [DecidableEq S] [LT α]
    {servers : Finset S} {h : S → R → α} {r : R} {s sRem : S}
    (hclean : IsStrictRendezvousAssignment servers h r s) (hne : s ≠ sRem) :
    IsStrictRendezvousAssignment (servers.erase sRem) h r s := by
  rw [isStrictRendezvousAssignment_iff] at hclean ⊢
  exact ⟨Finset.mem_erase.mpr ⟨hne, hclean.1⟩,
    fun s' hs' hne' ↦ hclean.2 s' (Finset.mem_of_mem_erase hs') hne'⟩

/-- Linear evaluation lower bound `Ω(|S|)` for rendezvous hashing (`main.tex:339`):
for any pool of at least two servers (`2 ≤ servers.card`), any decision procedure
`f : (S → ℕ) → S` that depends only on a proper subset `Q ⊂ servers` fails to identify a
rendezvous maximizer on some score function `score : S → ℕ`. -/
theorem rendezvous_linear_query_lower_bound {S : Type*}
    {servers Q : Finset S} (hcard : 2 ≤ servers.card) (hsub : Q ⊂ servers)
    (f : (S → ℕ) → S) (hdep : ∀ h₁ h₂ : S → ℕ, (∀ s ∈ Q, h₁ s = h₂ s) → f h₁ = f h₂) :
    ∃ score : S → ℕ,
      ¬ IsRendezvousAssignment servers (fun s (_ : Unit) ↦ score s) () (f score) := by
  classical
  obtain ⟨u, hu_mem, hu_not⟩ := Finset.exists_of_ssubset hsub
  obtain ⟨a, ha_mem, b, hb_mem, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < servers.card)
  have ⟨v, hv_mem, hvu⟩ : ∃ v ∈ servers, v ≠ u := by
    by_cases hau : a = u
    · exact ⟨b, hb_mem, fun hbu ↦ hab (hau.trans hbu.symm)⟩
    · exact ⟨a, ha_mem, hau⟩
  let hConst : S → ℕ := fun _ ↦ 1
  let hDrop : S → ℕ := fun s ↦ if s = u then 0 else 1
  let hBoost : S → ℕ := fun s ↦ if s = u then 2 else 1
  have hagree_drop : ∀ s ∈ Q, hConst s = hDrop s := by
    intro s hs
    have hsu : s ≠ u := fun heq ↦ hu_not (heq ▸ hs)
    simp [hConst, hDrop, hsu]
  have hagree_boost : ∀ s ∈ Q, hConst s = hBoost s := by
    intro s hs
    have hsu : s ≠ u := fun heq ↦ hu_not (heq ▸ hs)
    simp [hConst, hBoost, hsu]
  by_cases hf : f hConst = u
  · refine ⟨hDrop, ?_⟩
    rw [← hdep hConst hDrop hagree_drop, hf, isRendezvousAssignment_iff]
    intro hassign
    have hle := hassign.2 v hv_mem
    simp [hDrop, hvu] at hle
  · refine ⟨hBoost, ?_⟩
    rw [← hdep hConst hBoost hagree_boost, isRendezvousAssignment_iff]
    intro hassign
    have hle := hassign.2 u hu_mem
    simp [hBoost, hf] at hle

/-- Exact uniformity of rendezvous hashing under permutation-symmetric distinct scores
(`main.tex:486`): for any score profile `v : S → ℕ` with a unique maximizer `s₀`, every server
`s : S` wins the same number of permutations, i.e., a fraction `1 / |S|`. -/
theorem rendezvous_permutation_uniformity {S : Type*} [Fintype S] [DecidableEq S]
    (v : S → ℕ) {s₀ : S} (hmax : ∀ s : S, s ≠ s₀ → v s < v s₀) (s : S) :
    (((Finset.univ : Finset (Equiv.Perm S)).filter
      (fun σ : Equiv.Perm S ↦
        IsRendezvousAssignment Finset.univ (fun s' (_ : Unit) ↦ v (σ s')) () s)).card :
        ℝ) / (Fintype.card (Equiv.Perm S) : ℝ) =
      1 / (Fintype.card S : ℝ) := by
  have hchar : ∀ (σ : Equiv.Perm S) (x : S),
      IsRendezvousAssignment Finset.univ (fun s' (_ : Unit) ↦ v (σ s')) () x ↔ σ x = s₀ := by
    intro σ x
    rw [isRendezvousAssignment_iff]
    constructor
    · intro h
      by_contra hne
      have hlt := hmax (σ x) hne
      have hle := h.2 (σ.symm s₀) (Finset.mem_univ _)
      simp at hle
      omega
    · intro h
      refine ⟨Finset.mem_univ x, fun s' _ ↦ ?_⟩
      by_cases heq : σ s' = s₀
      · rw [heq, h]
      · exact le_of_lt (by rw [h]; exact hmax (σ s') heq)
  have hcount_eq : ∀ s₁ s₂ : S,
      ((Finset.univ : Finset (Equiv.Perm S)).filter (fun σ ↦ σ s₁ = s₀)).card =
        ((Finset.univ : Finset (Equiv.Perm S)).filter (fun σ ↦ σ s₂ = s₀)).card := by
    intro s₁ s₂
    refine Finset.card_bij (fun σ _ ↦ σ * Equiv.swap s₁ s₂) ?_ ?_ ?_
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      simp [Equiv.Perm.mul_apply, hσ]
    · intro σ₁ _ σ₂ _ heq
      exact mul_right_cancel heq
    · intro τ hτ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
      refine ⟨τ * Equiv.swap s₁ s₂, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        simp [Equiv.Perm.mul_apply, hτ]
      · simp [mul_assoc]
  have hfilt_eq :
      (Finset.univ : Finset (Equiv.Perm S)).filter
        (fun σ : Equiv.Perm S ↦
          IsRendezvousAssignment Finset.univ (fun s' (_ : Unit) ↦ v (σ s')) () s) =
        Finset.univ.filter (fun σ : Equiv.Perm S ↦ σ s = s₀) := by
    ext σ
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, hchar]
  rw [hfilt_eq]
  have hsum :
      ∑ x : S, ((Finset.univ : Finset (Equiv.Perm S)).filter (fun σ ↦ σ x = s₀)).card =
        Fintype.card (Equiv.Perm S) := by
    have hdisj : ((Finset.univ : Finset S) : Set S).PairwiseDisjoint
        (fun x ↦ (Finset.univ : Finset (Equiv.Perm S)).filter (fun σ ↦ σ x = s₀)) := by
      intro x₁ _ x₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_filter]
      intro σ _ h1 h2
      exact hne (σ.injective (h1.trans h2.symm))
    rw [← Finset.card_biUnion hdisj]
    have hunion :
        Finset.univ.biUnion (fun x : S ↦
          (Finset.univ : Finset (Equiv.Perm S)).filter (fun σ ↦ σ x = s₀)) = Finset.univ := by
      ext σ
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, iff_true]
      exact ⟨σ.symm s₀, by simp⟩
    rw [hunion, Finset.card_univ]
  have hconst_sum :
      ∑ x : S, ((Finset.univ : Finset (Equiv.Perm S)).filter (fun σ ↦ σ x = s₀)).card =
        Fintype.card S * ((Finset.univ : Finset (Equiv.Perm S)).filter (fun σ ↦ σ s =
          s₀)).card := by
    have hcongr : ∀ x ∈ (Finset.univ : Finset S),
        ((Finset.univ : Finset (Equiv.Perm S)).filter (fun σ ↦ σ x = s₀)).card =
          ((Finset.univ : Finset (Equiv.Perm S)).filter (fun σ ↦ σ s = s₀)).card :=
      fun x _ ↦ hcount_eq x s
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [hconst_sum] at hsum
  have hS_pos : 0 < Fintype.card S := Fintype.card_pos_iff.mpr ⟨s⟩
  have hP_pos : 0 < Fintype.card (Equiv.Perm S) := Fintype.card_pos_iff.mpr ⟨1⟩
  have hS_ne : (Fintype.card S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS_pos.ne'
  have hP_ne : (Fintype.card (Equiv.Perm S) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hP_pos.ne'
  have hsum_r :
      (Fintype.card S : ℝ) *
          (((Finset.univ : Finset (Equiv.Perm S)).filter (fun σ ↦ σ s = s₀)).card : ℝ) =
        (Fintype.card (Equiv.Perm S) : ℝ) := by
    exact_mod_cast hsum
  field_simp [hS_ne, hP_ne]
  linarith

/-! ### 4. Hyperdimensional (HD) Hashing (Section 3, Equations (1)–(2), Figure 1) -/

/-- HD hashing inference (`\label{eq:inference}`, `main.tex:374-376`) is an exact instance of
rendezvous hashing with similarity kernel `(s, r) ↦ sim (Enc s) (Enc r)`. -/
theorem isHDAssignment_iff_rendezvous {S R : Type*} {n d : ℕ} {hn : 0 < n}
    {servers : Finset S} {C : Fin n → Hypervector d} {hS : S → ℕ} {hR : R → ℕ}
    {sim : Hypervector d → Hypervector d → ℝ} {r : R} {s : S} :
    IsHDAssignment hn servers C hS hR sim r s ↔
      IsRendezvousAssignment servers (fun s' r' ↦ sim (hdEncode hn C hS s') (hdEncode hn C hR r'))
        r s := by
  rw [isHDAssignment_iff, isRendezvousAssignment_iff]

/-- Strict HD hashing inference is an exact instance of strict rendezvous hashing. -/
theorem isStrictHDAssignment_iff_strictRendezvous {S R : Type*} {n d : ℕ} {hn : 0 < n}
    {servers : Finset S} {C : Fin n → Hypervector d} {hS : S → ℕ} {hR : R → ℕ}
    {sim : Hypervector d → Hypervector d → ℝ} {r : R} {s : S} :
    IsStrictHDAssignment hn servers C hS hR sim r s ↔
      IsStrictRendezvousAssignment servers
        (fun s' r' ↦ sim (hdEncode hn C hS s') (hdEncode hn C hR r')) r s := by
  rw [isStrictHDAssignment_iff, isStrictRendezvousAssignment_iff]

/-- Every nonempty finite server set admits an HD hashing assignment (`main.tex:374-376`). -/
theorem hdHash_exists_assignment {S R : Type*} {n d : ℕ} (hn : 0 < n) {servers : Finset S}
    (hne : servers.Nonempty) (C : Fin n → Hypervector d) (hS : S → ℕ) (hR : R → ℕ)
    (sim : Hypervector d → Hypervector d → ℝ) (r : R) :
    ∃ s : S, IsHDAssignment hn servers C hS hR sim r s := by
  obtain ⟨s, hs⟩ := rendezvous_exists_assignment hne
    (fun s' r' ↦ sim (hdEncode hn C hS s') (hdEncode hn C hR r')) r
  exact ⟨s, isHDAssignment_iff_rendezvous.mpr hs⟩

/-- Minimal key remapping on server join for HD hashing (`main.tex:215, 315, 528`):
adding server `sNew` only remaps requests to `sNew`; no request moves between two existing
servers. -/
theorem hdHash_join_minimal_remapping {S R : Type*} [DecidableEq S] {n d : ℕ} {hn : 0 < n}
    {servers : Finset S} {C : Fin n → Hypervector d} {hS : S → ℕ} {hR : R → ℕ}
    {sim : Hypervector d → Hypervector d → ℝ} {r : R} {s s' sNew : S}
    (hclean : IsStrictHDAssignment hn servers C hS hR sim r s)
    (hnew : IsHDAssignment hn (insert sNew servers) C hS hR sim r s') :
    s' = s ∨ s' = sNew :=
  rendezvous_join_minimal_remapping
    (isStrictHDAssignment_iff_strictRendezvous.mp hclean)
    (isHDAssignment_iff_rendezvous.mp hnew)

/-- Minimal key remapping on server leave for HD hashing (`main.tex:215, 315, 528`):
removing `sRem` never remaps any request previously assigned to `s ≠ sRem`. -/
theorem hdHash_leave_minimal_remapping {S R : Type*} [DecidableEq S] {n d : ℕ} {hn : 0 < n}
    {servers : Finset S} {C : Fin n → Hypervector d} {hS : S → ℕ} {hR : R → ℕ}
    {sim : Hypervector d → Hypervector d → ℝ} {r : R} {s sRem : S}
    (hclean : IsHDAssignment hn servers C hS hR sim r s) (hne : s ≠ sRem) :
    IsHDAssignment hn (servers.erase sRem) C hS hR sim r s :=
  isHDAssignment_iff_rendezvous.mpr
    (rendezvous_leave_minimal_remapping (isHDAssignment_iff_rendezvous.mp hclean) hne)

/-- Strict version of server-leave minimal remapping for HD hashing. -/
theorem hdHash_leave_strict_minimal_remapping {S R : Type*} [DecidableEq S] {n d : ℕ} {hn : 0 < n}
    {servers : Finset S} {C : Fin n → Hypervector d} {hS : S → ℕ} {hR : R → ℕ}
    {sim : Hypervector d → Hypervector d → ℝ} {r : R} {s sRem : S}
    (hclean : IsStrictHDAssignment hn servers C hS hR sim r s) (hne : s ≠ sRem) :
    IsStrictHDAssignment hn (servers.erase sRem) C hS hR sim r s :=
  isStrictHDAssignment_iff_strictRendezvous.mpr
    (rendezvous_leave_strict_minimal_remapping
      (isStrictHDAssignment_iff_strictRendezvous.mp hclean) hne)

/-- HD hashing with bipolar cosine similarity (`0 < d`) is equivalent to minimizing Hamming
distance (`main.tex:374-377`). -/
theorem isHDAssignment_bipolarCosSim_iff_hammingDist {S R : Type*} {n d : ℕ} (hd : 0 < d)
    {hn : 0 < n} {servers : Finset S} {C : Fin n → Hypervector d} {hS : S → ℕ} {hR : R → ℕ}
    {r : R} {s : S} :
    IsHDAssignment hn servers C hS hR bipolarCosSim r s ↔
      s ∈ servers ∧
        ∀ s' ∈ servers,
          hammingDist (hdEncode hn C hS s) (hdEncode hn C hR r) ≤
            hammingDist (hdEncode hn C hS s') (hdEncode hn C hR r) := by
  rw [isHDAssignment_iff]
  constructor <;> rintro ⟨hs, h⟩ <;> refine ⟨hs, fun s' hs' ↦ ?_⟩
  · exact (bipolarCosSim_le_iff_hammingDist_ge hd _ _ _ _).mp (h s' hs')
  · exact (bipolarCosSim_le_iff_hammingDist_ge hd _ _ _ _).mpr (h s' hs')

/-- HD hashing with linear inverse Hamming similarity is equivalent to minimizing Hamming
distance (`main.tex:374-377`). -/
theorem isHDAssignment_invHammingSim_iff_hammingDist {S R : Type*} {n d : ℕ}
    {hn : 0 < n} {servers : Finset S} {C : Fin n → Hypervector d} {hS : S → ℕ} {hR : R → ℕ}
    {r : R} {s : S} :
    IsHDAssignment hn servers C hS hR invHammingSim r s ↔
      s ∈ servers ∧
        ∀ s' ∈ servers,
          hammingDist (hdEncode hn C hS s) (hdEncode hn C hR r) ≤
            hammingDist (hdEncode hn C hS s') (hdEncode hn C hR r) := by
  rw [isHDAssignment_iff]
  constructor <;> rintro ⟨hs, h⟩ <;> refine ⟨hs, fun s' hs' ↦ ?_⟩
  · exact (invHammingSim_le_iff_hammingDist_ge _ _ _ _).mp (h s' hs')
  · exact (invHammingSim_le_iff_hammingDist_ge _ _ _ _).mpr (h s' hs')

/-- HD hashing with reciprocal inverse Hamming similarity is equivalent to minimizing Hamming
distance (`main.tex:374-377`). -/
theorem isHDAssignment_recipHammingSim_iff_hammingDist {S R : Type*} {n d : ℕ}
    {hn : 0 < n} {servers : Finset S} {C : Fin n → Hypervector d} {hS : S → ℕ} {hR : R → ℕ}
    {r : R} {s : S} :
    IsHDAssignment hn servers C hS hR recipHammingSim r s ↔
      s ∈ servers ∧
        ∀ s' ∈ servers,
          hammingDist (hdEncode hn C hS s) (hdEncode hn C hR r) ≤
            hammingDist (hdEncode hn C hS s') (hdEncode hn C hR r) := by
  rw [isHDAssignment_iff]
  constructor <;> rintro ⟨hs, h⟩ <;> refine ⟨hs, fun s' hs' ↦ ?_⟩
  · exact (recipHammingSim_le_iff_hammingDist_ge _ _ _ _).mp (h s' hs')
  · exact (recipHammingSim_le_iff_hammingDist_ge _ _ _ _).mpr (h s' hs')

/-- Bipolar cosine similarity and inverse Hamming similarity produce identical HD hashing
assignments (`0 < d`, `main.tex:377`). -/
theorem isHDAssignment_bipolarCosSim_iff_invHammingSim {S R : Type*} {n d : ℕ} (hd : 0 < d)
    {hn : 0 < n} {servers : Finset S} {C : Fin n → Hypervector d} {hS : S → ℕ} {hR : R → ℕ}
    {r : R} {s : S} :
    IsHDAssignment hn servers C hS hR bipolarCosSim r s ↔
      IsHDAssignment hn servers C hS hR invHammingSim r s :=
  (isHDAssignment_bipolarCosSim_iff_hammingDist hd).trans
    isHDAssignment_invHammingSim_iff_hammingDist.symm

/-- Nearest-node-on-the-circle equivalence for even-cardinality circular-hypervector HD hashing
(`main.tex:381`): under `HasDisjointEqualSupports w t` (`0 < w`, `0 < d`, `0 < h`), Eq. (1)–(2)
maps request `r` to server `s` if and only if `s` minimizes cyclic distance on `Fin (2 * h)`. -/
theorem isHDAssignment_circular_iff_nearest_node {S R : Type*} {h d w : ℕ}
    (hh : 0 < h) (hd : 0 < d) (hw : 0 < w) {servers : Finset S} (c₀ : Hypervector d)
    {t : Fin h → Hypervector d} (ht : HasDisjointEqualSupports w t)
    (hS : S → ℕ) (hR : R → ℕ) (r : R) (s : S) :
    IsHDAssignment (by omega : 0 < 2 * h) servers (circularHypervectors c₀ t) hS hR
        bipolarCosSim r s ↔
      s ∈ servers ∧
        ∀ s' ∈ servers,
          cycDist (⟨hS s % (2 * h), Nat.mod_lt _ (by omega)⟩ : Fin (2 * h))
              ⟨hR r % (2 * h), Nat.mod_lt _ (by omega)⟩ ≤
            cycDist (⟨hS s' % (2 * h), Nat.mod_lt _ (by omega)⟩ : Fin (2 * h))
              ⟨hR r % (2 * h), Nat.mod_lt _ (by omega)⟩ := by
  rw [isHDAssignment_bipolarCosSim_iff_hammingDist hd]
  simp_rw [hdEncode_eq, circularHypervectors_hammingDist_eq c₀ ht]
  constructor <;> rintro ⟨hs, hmin⟩ <;> refine ⟨hs, fun s' hs' ↦ ?_⟩
  · exact Nat.le_of_mul_le_mul_left (hmin s' hs') hw
  · exact Nat.mul_le_mul_left w (hmin s' hs')

/-- Nearest-node-on-the-circle equivalence for repaired Footnote 1 odd/arbitrary-cardinality
circular-hypervector HD hashing (`main.tex:381, 439`). -/
theorem isHDAssignment_oddCircular_iff_nearest_node {S R : Type*} {n d w : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hw : 0 < w) {servers : Finset S} (c₀ : Hypervector d)
    {t : Fin n → Hypervector d} (ht : HasDisjointEqualSupports w t)
    (hS : S → ℕ) (hR : R → ℕ) (r : R) (s : S) :
    IsHDAssignment hn servers (oddCircularHypervectors c₀ t) hS hR bipolarCosSim r s ↔
      s ∈ servers ∧
        ∀ s' ∈ servers,
          cycDist (⟨hS s % n, Nat.mod_lt _ hn⟩ : Fin n) ⟨hR r % n, Nat.mod_lt _ hn⟩ ≤
            cycDist (⟨hS s' % n, Nat.mod_lt _ hn⟩ : Fin n) ⟨hR r % n, Nat.mod_lt _ hn⟩ := by
  rw [isHDAssignment_bipolarCosSim_iff_hammingDist hd]
  simp_rw [hdEncode_eq, oddCircularHypervectors_hammingDist_eq c₀ ht]
  have h2w : 0 < 2 * w := by omega
  constructor <;> rintro ⟨hs, hmin⟩ <;> refine ⟨hs, fun s' hs' ↦ ?_⟩
  · exact Nat.le_of_mul_le_mul_left (hmin s' hs') h2w
  · exact Nat.mul_le_mul_left (2 * w) (hmin s' hs')

/-- Rotation-direction invariance of circular-hypervector HD hashing (Figure 1 caption,
`main.tex:364`): reversing the circle orientation leaves all HD hashing assignments completely
unchanged (in contrast to `consistent_direction_sensitive`). -/
theorem isHDAssignment_circular_rotation_direction_invariant {S R : Type*} {h d w : ℕ}
    (hh : 0 < h) (hd : 0 < d) (hw : 0 < w) {servers : Finset S} (c₀ : Hypervector d)
    {t : Fin h → Hypervector d} (ht : HasDisjointEqualSupports w t)
    (hS : S → ℕ) (hR : R → ℕ) (r : R) (s : S) :
    IsHDAssignment (by omega : 0 < 2 * h) servers (circularHypervectors c₀ t)
        (fun x ↦ (circleRev (by omega : 0 < 2 * h) ⟨hS x % (2 * h), Nat.mod_lt _ (by omega)⟩).val)
        (fun x ↦ (circleRev (by omega : 0 < 2 * h) ⟨hR x % (2 * h), Nat.mod_lt _ (by omega)⟩).val)
        bipolarCosSim r s ↔
      IsHDAssignment (by omega : 0 < 2 * h) servers (circularHypervectors c₀ t)
        hS hR bipolarCosSim r s := by
  rw [isHDAssignment_circular_iff_nearest_node hh hd hw c₀ ht,
    isHDAssignment_circular_iff_nearest_node hh hd hw c₀ ht]
  have hmod_rev : ∀ k : ℕ,
      (⟨(circleRev (by omega : 0 < 2 * h) ⟨k % (2 * h), Nat.mod_lt _ (by omega)⟩).val % (2 * h),
        Nat.mod_lt _ (by omega)⟩ : Fin (2 * h)) =
        circleRev (by omega : 0 < 2 * h) ⟨k % (2 * h), Nat.mod_lt _ (by omega)⟩ := by
    intro k
    ext
    exact Nat.mod_eq_of_lt (circleRev (by omega : 0 < 2 * h) _).isLt
  simp_rw [hmod_rev, cycDist_circleRev]

end Papers.arxiv_2205_07850
