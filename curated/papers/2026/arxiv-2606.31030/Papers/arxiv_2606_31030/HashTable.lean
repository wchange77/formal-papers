module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gonzalo Navarro, Francisco Olivares,
   "Optimal-Time Contextual Pattern Matching in Compressed Space", arXiv:2606.31030,
   https://arxiv.org/abs/2606.31030. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.WordRAM.Structured
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear-Space Static FKS Perfect Hashing on Full `w`-Bit Words

This module builds the mathematical core of a linear-space two-level Fredman–Komlós–Szemerédi
(FKS) static dictionary storing pairs `(key, (val1, val2))` of `w`-bit unsigned words, backed by
Dietzfelbinger–Hagerup–Katajainen–Penttonen full-word multiply-shift hashing
`((2 * seed + 1) * k % 2 ^ w) >>> (w - M)` evaluated via overflow-free half-word modular
multiplication (`oddMulModWord`).

This construction works for every word size `w ≥ 4` and every duplicate-free table with
`6 * entries.length ≤ 2 ^ w`, i.e. the standard word-RAM regime `w = Ω(log n)`.

## Main definitions

* `Papers.arxiv_2606_31030.FKS.halfMulMod`, `oddMulModWord`: overflow-free full-word modular
  multiplication `(2 * α + 1) * x % 2 ^ w`.
* `Papers.arxiv_2606_31030.FKS.hashEval`: full-word multiply-shift hash.
* `Papers.arxiv_2606_31030.FKS.Entry`: a key-payload record `(key, val1, val2)`.
* `Papers.arxiv_2606_31030.FKS.listLookup`: specification of lookup on a list of entries.
* `Papers.arxiv_2606_31030.FKS.Bucket` and `Table`: two-level FKS hash table descriptor and span.

## Main results

* `Papers.arxiv_2606_31030.FKS.oddMulModWord_parts_lt`: every intermediate word-RAM value in
  `oddMulModWord w α x` is strictly `< 2 ^ w`.
* `Papers.arxiv_2606_31030.FKS.card_collisions_le`: at most `2 ^ (w - M)` of the `2 ^ (w - 1)`
  odd multipliers cause any two distinct `w`-bit keys to collide.
* `Papers.arxiv_2606_31030.FKS.exists_table`: every duplicate-free list of `n` `w`-bit entries
  with `4 ≤ w` and `6 * n ≤ 2 ^ w` admits a valid two-level FKS `Table` of total span at most
  `54 * n + 10` words.

## References

* [M. L. Fredman, J. Komlós, E. Szemerédi, *Storing a Sparse Table with O(1) Worst Case Access
  Time*, J. ACM 31(3), 1984]
* [M. Dietzfelbinger, T. Hagerup, J. Katajainen, M. Penttonen, *A Reliable Randomized Algorithm
  for the Closest-Pair Problem*, J. Algorithms 25(1), 1997]
-/

public section

namespace Papers.arxiv_2606_31030.FKS

open Cslib.WordRAM Finset

/-! ## Overflow-free full-word modular multiplication -/

/-- Computes `(α * (x' % 2 ^ m)) % 2 ^ m` by splitting `m` at `h = m / 2`, keeping every
intermediate value strictly `< 2 ^ (m + 1)` when `α < 2 ^ m` and `x' < 2 ^ m`. -/
@[expose] def halfMulMod (m α x' : ℕ) : ℕ :=
  let h := m / 2
  let α₀ := α &&& (2 ^ h - 1)
  let α₁ := α >>> h
  let x₀ := x' &&& (2 ^ h - 1)
  let x₁ := x' >>> h
  let p₀ := (α₀ * x₀) &&& (2 ^ m - 1)
  let p₁ := ((α₀ * x₁) &&& (2 ^ (m - h) - 1)) <<< h
  let p₂ := ((α₁ * x₀) &&& (2 ^ (m - h) - 1)) <<< h
  let p₃ := ((α₁ &&& (2 ^ (m - 2 * h) - 1)) * (x₁ &&& (2 ^ (m - 2 * h) - 1))) <<< (2 * h)
  (((((p₀ + p₁) &&& (2 ^ m - 1)) + p₂) &&& (2 ^ m - 1)) + p₃) &&& (2 ^ m - 1)

/-- Overflow-free evaluation of `(2 * α + 1) * x % 2 ^ w` for `0 < w`, `α < 2 ^ (w - 1)`,
and `x < 2 ^ w`. -/
@[expose] def oddMulModWord (w α x : ℕ) : ℕ :=
  let m := w - 1
  let x' := x &&& (2 ^ m - 1)
  let p := halfMulMod m α x'
  (x &&& 1) + ((((x >>> 1) + p) &&& (2 ^ m - 1)) <<< 1)

private theorem mul_and_lt_of_le_one {a b d : ℕ} (hd : d ≤ 1) :
    (a &&& (2 ^ d - 1)) * (b &&& (2 ^ d - 1)) < 2 ^ d := by
  rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl
  · simp
  · simp only [pow_one]
    rcases Nat.mod_two_eq_zero_or_one a with h | h <;> simp [h, Nat.mod_lt b two_pos]

theorem halfMulMod_lt (m α x' : ℕ) : halfMulMod m α x' < 2 ^ m :=
  Nat.and_lt_two_pow _ (Nat.sub_lt (Nat.two_pow_pos m) one_pos)

theorem oddMulModWord_lt {w : ℕ} (hw : 0 < w) (α x : ℕ) :
    oddMulModWord w α x < 2 ^ w := by
  have hhigh := Nat.and_lt_two_pow
    ((x >>> 1) + halfMulMod (w - 1) α (x &&& (2 ^ (w - 1) - 1)))
    (Nat.sub_lt (Nat.two_pow_pos (w - 1)) one_pos)
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by rw [← pow_succ', Nat.sub_add_cancel hw]
  dsimp only [oddMulModWord]
  rw [Nat.and_one_is_mod, Nat.shiftLeft_eq, pow_one]
  omega

/-- Every intermediate product, shift, and sum in `oddMulModWord w α u` fits strictly `< 2 ^ w`. -/
theorem oddMulModWord_parts_lt {w α u : ℕ} (hw : 0 < w)
    (hα : α < 2 ^ (w - 1)) (hu : u < 2 ^ w) :
    let m := w - 1
    let h := m / 2
    let x' := u &&& (2 ^ m - 1)
    let α₀ := α &&& (2 ^ h - 1)
    let α₁ := α >>> h
    let x₀ := x' &&& (2 ^ h - 1)
    let x₁ := x' >>> h
    let p₀ := (α₀ * x₀) &&& (2 ^ m - 1)
    let p₁ := ((α₀ * x₁) &&& (2 ^ (m - h) - 1)) <<< h
    let p₂ := ((α₁ * x₀) &&& (2 ^ (m - h) - 1)) <<< h
    let p₃ := ((α₁ &&& (2 ^ (m - 2 * h) - 1)) * (x₁ &&& (2 ^ (m - 2 * h) - 1))) <<< (2 * h)
    let s₁ := (p₀ + p₁) &&& (2 ^ m - 1)
    let s₂ := (s₁ + p₂) &&& (2 ^ m - 1)
    let hm := (s₂ + p₃) &&& (2 ^ m - 1)
    α₀ * x₀ < 2 ^ w ∧
    α₀ * x₁ < 2 ^ w ∧
    p₁ < 2 ^ w ∧
    α₁ * x₀ < 2 ^ w ∧
    p₂ < 2 ^ w ∧
    (α₁ &&& (2 ^ (m - 2 * h) - 1)) * (x₁ &&& (2 ^ (m - 2 * h) - 1)) < 2 ^ w ∧
    p₃ < 2 ^ w ∧
    p₀ + p₁ < 2 ^ w ∧
    s₁ + p₂ < 2 ^ w ∧
    s₂ + p₃ < 2 ^ w ∧
    (u >>> 1) + hm < 2 ^ w ∧
    ((((u >>> 1) + hm) &&& (2 ^ m - 1)) <<< 1) < 2 ^ w ∧
    (u &&& 1) + ((((u >>> 1) + hm) &&& (2 ^ m - 1)) <<< 1) < 2 ^ w := by
  intro m h x' α₀ α₁ x₀ x₁ p₀ p₁ p₂ p₃ s₁ s₂ hm
  have mask_lt (a n : ℕ) : a &&& (2 ^ n - 1) < 2 ^ n :=
    Nat.and_lt_two_pow a (Nat.sub_lt (Nat.two_pow_pos n) one_pos)
  have shr_lt {a n k : ℕ} (hk : k ≤ n) (ha : a < 2 ^ n) : a >>> k < 2 ^ (n - k) := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_lt_of_lt_mul (by rwa [← pow_add, Nat.add_sub_of_le hk])
  have shl_lt {a k : ℕ} (hk : k ≤ m) (ha : a < 2 ^ (m - k)) : a <<< k < 2 ^ m :=
    (Nat.shiftLeft_lt ha).trans_eq (congrArg (2 ^ ·) (Nat.sub_add_cancel hk))
  have h2m : 2 * 2 ^ m = 2 ^ w := by rw [← pow_succ', Nat.sub_add_cancel hw]
  have hm_lt : 2 ^ m < 2 ^ w := by have := Nat.two_pow_pos m; omega
  have h_le : h ≤ m := Nat.div_le_self m 2
  have h2_le : 2 * h ≤ m := Nat.mul_div_le m 2
  have hp₀_raw : α₀ * x₀ < 2 ^ m := (Nat.mul_lt_mul'' (mask_lt _ h) (mask_lt _ h)).trans_le
    (by rw [← pow_add, ← two_mul]; exact Nat.pow_le_pow_right two_pos h2_le)
  have hp₁_raw : α₀ * x₁ < 2 ^ m := (Nat.mul_lt_mul'' (mask_lt _ h)
    (shr_lt h_le (mask_lt _ m))).trans_eq (by rw [← pow_add, Nat.add_sub_of_le h_le])
  have hp₂_raw : α₁ * x₀ < 2 ^ m := (Nat.mul_lt_mul'' (shr_lt h_le hα)
    (mask_lt _ h)).trans_eq (by rw [← pow_add, Nat.sub_add_cancel h_le])
  have hp₃_mul := mul_and_lt_of_le_one (a := α₁) (b := x₁) (d := m - 2 * h) (by omega)
  have hp₁_lt : p₁ < 2 ^ m := shl_lt h_le (mask_lt _ _)
  have hp₂_lt : p₂ < 2 ^ m := shl_lt h_le (mask_lt _ _)
  have hp₃_lt : p₃ < 2 ^ m := shl_lt h2_le hp₃_mul
  have hp₀_lt : p₀ < 2 ^ m := mask_lt _ m
  have hs₁_lt : s₁ < 2 ^ m := mask_lt _ m
  have hs₂_lt : s₂ < 2 ^ m := mask_lt _ m
  have hhm_lt : hm < 2 ^ m := mask_lt _ m
  have hu_shr : u >>> 1 < 2 ^ m := shr_lt hw hu
  have hodd : (u &&& 1) + ((((u >>> 1) + hm) &&& (2 ^ m - 1)) <<< 1) < 2 ^ w :=
    oddMulModWord_lt hw α u
  exact ⟨hp₀_raw.trans hm_lt, hp₁_raw.trans hm_lt, hp₁_lt.trans hm_lt,
    hp₂_raw.trans hm_lt, hp₂_lt.trans hm_lt,
    hp₃_mul.trans_le (Nat.pow_le_pow_right two_pos (by omega)), hp₃_lt.trans hm_lt,
    by omega, by omega, by omega, by omega, by omega, hodd⟩

theorem halfMulMod_eq (m α x' : ℕ) : halfMulMod m α x' = (α * x') % 2 ^ m := by
  dsimp only [halfMulMod]
  set h := m / 2
  have h_le : h ≤ m := Nat.div_le_self m 2
  have h2_le : 2 * h ≤ m := Nat.mul_div_le m 2
  have hp₃_lt := mul_and_lt_of_le_one (a := α >>> h) (b := x' >>> h) (d := m - 2 * h) (by omega)
  simp only [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    at hp₃_lt ⊢
  have hsh (y k : ℕ) (hk : k ≤ m) : (y % 2 ^ (m - k)) * 2 ^ k = (y * 2 ^ k) % 2 ^ m := by
    rw [← Nat.mul_mod_mul_right, ← pow_add, Nat.sub_add_cancel hk]
  have hp₃_mod : (α / 2 ^ h % 2 ^ (m - 2 * h)) * (x' / 2 ^ h % 2 ^ (m - 2 * h)) =
      (α / 2 ^ h * (x' / 2 ^ h)) % 2 ^ (m - 2 * h) := by
    rw [← Nat.mod_eq_of_lt hp₃_lt, ← Nat.mul_mod]
  rw [hsh _ h h_le, hsh _ h h_le, hp₃_mod, hsh _ (2 * h) h2_le]
  simp only [Nat.add_mod_mod, Nat.mod_add_mod]
  congr 1
  conv_rhs => rw [← Nat.div_add_mod α (2 ^ h), ← Nat.div_add_mod x' (2 ^ h)]
  rw [two_mul, pow_add]
  ring

theorem oddMulModWord_eq {w : ℕ} (hw : 0 < w) (α x : ℕ) :
    oddMulModWord w α x = (2 * α + 1) * x % 2 ^ w := by
  dsimp only [oddMulModWord]
  rw [halfMulMod_eq, Nat.and_one_is_mod]
  simp only [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
    pow_one, Nat.mul_mod_mod, Nat.add_mod_mod]
  set m := w - 1
  have hpow : 2 ^ w = 2 * 2 ^ m := by rw [← pow_succ', Nat.sub_add_cancel hw]
  have h1 := Nat.div_add_mod x 2
  have h2 := Nat.div_add_mod (x / 2 + α * x) (2 ^ m)
  have hlt : x % 2 + (x / 2 + α * x) % 2 ^ m * 2 < 2 * 2 ^ m := by
    have := Nat.mod_lt x two_pos
    have := Nat.mod_lt (x / 2 + α * x) (Nat.two_pow_pos m)
    omega
  rw [hpow, show (2 * α + 1) * x =
      (x % 2 + (x / 2 + α * x) % 2 ^ m * 2) + (2 * 2 ^ m) * ((x / 2 + α * x) / 2 ^ m) by linarith,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-! ## Full-word multiply-shift hashing and collision bound -/

/-- Full-word multiply-shift hash: top `M` bits of the low `w` bits of `(2 * seed + 1) * k`. -/
@[expose] def hashEval (w M seed k : ℕ) : ℕ :=
  oddMulModWord w seed k >>> (w - M)

theorem hashEval_eq_formula {w M : ℕ} (hw : 0 < w) (seed k : ℕ) :
    hashEval w M seed k = (2 * seed + 1) * k % 2 ^ w / 2 ^ (w - M) := by
  simp only [hashEval, oddMulModWord_eq hw, Nat.shiftRight_eq_div_pow]

/-- Output range bound: `hashEval w M seed k < 2 ^ M` whenever `0 < w` and `M ≤ w`. -/
theorem hashEval_lt {w M : ℕ} (hw : 0 < w) (hM : M ≤ w) (seed k : ℕ) :
    hashEval w M seed k < 2 ^ M := by
  unfold hashEval
  rw [Nat.shiftRight_eq_div_pow]
  have hlt : oddMulModWord w seed k < 2 ^ w := oddMulModWord_lt hw seed k
  have hpow : 2 ^ M * 2 ^ (w - M) = 2 ^ w := by rw [← pow_add, Nat.add_sub_of_le hM]
  exact Nat.div_lt_of_lt_mul (by rwa [mul_comm, hpow])

private theorem lt_or_lt_of_div_eq {u t N P : ℕ} (hP : 0 < P) (hu : u < N) (ht : t < N)
    (h : u / P = (u + t) % N / P) : t < P ∨ N - P < t := by
  have h1 := Nat.div_add_mod u P
  have h2 := Nat.div_add_mod ((u + t) % N) P
  have h3 := Nat.mod_lt u hP
  have h4 := Nat.mod_lt ((u + t) % N) hP
  rw [← h] at h2
  generalize P * (u / P) = A at h1 h2
  rcases lt_or_ge (u + t) N with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at h2 h4; omega
  · rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (show u + t - N < N by omega)] at h2 h4
    omega

private theorem two_mul_add_one_mod (Q K : ℕ) (hK : 0 < K) :
    (2 * Q + 1) % (2 * K) = 2 * (Q % K) + 1 := by
  conv_lhs => rw [← Nat.div_add_mod Q K]
  rw [show 2 * (K * (Q / K) + Q % K) + 1 = (2 * K) * (Q / K) + (2 * (Q % K) + 1) by ring,
    Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := Nat.mod_lt Q hK; omega)]

private theorem card_filter_mod_eq_le {n s j z' c q : ℕ} (hn : n ≤ 2 ^ s * 2 ^ j) (hz' : Odd z') :
    #{b : Fin n | ((b : ℕ) * z' + c) % 2 ^ j = q} ≤ 2 ^ s := by
  have hcop : Nat.gcd (2 ^ j) z' = 1 :=
    Nat.Coprime.pow_left j (Nat.coprime_comm.mp hz'.coprime_two_right)
  calc #{b : Fin n | ((b : ℕ) * z' + c) % 2 ^ j = q} ≤ #(range (2 ^ s)) := by
        refine card_le_card_of_injOn (fun b => (b : ℕ) / 2 ^ j) (fun b _ => ?_) ?_
        · exact mem_coe.2 (mem_range.2 (Nat.div_lt_of_lt_mul (b.2.trans_le (hn.trans_eq
            (mul_comm _ _)))))
        · intro b₁ hb₁ b₂ hb₂ h
          simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hb₁ hb₂
          have hmod : (b₁ : ℕ) ≡ b₂ [MOD 2 ^ j] :=
            Nat.ModEq.cancel_right_of_coprime hcop
              (Nat.ModEq.add_right_cancel' c (hb₁.trans hb₂.symm))
          apply Fin.ext
          rw [← Nat.div_add_mod (b₁ : ℕ) (2 ^ j), ← Nat.div_add_mod (b₂ : ℕ) (2 ^ j)]
          exact congrArg₂ (· + ·) (congrArg (2 ^ j * ·) h) hmod
    _ = 2 ^ s := card_range _

private theorem mul_card_filter_bad_le {s j w M : ℕ} (hw : w = s + 1 + j) (hM : M ≤ w) :
    2 ^ s * #((range (2 ^ j)).filter fun r => 2 ^ s * (2 * r + 1) < 2 ^ (w - M) ∨
      2 ^ s * (2 * 2 ^ j) - 2 ^ (w - M) < 2 ^ s * (2 * r + 1)) ≤ 2 ^ (w - M) := by
  set S := 2 ^ s with hS
  set J := 2 ^ j with hJ
  have hSpos : 0 < S := by positivity
  rcases le_or_gt (w - M) s with h | h
  · have hP : 2 ^ (w - M) ≤ S := Nat.pow_le_pow_right (by omega) h
    rw [filter_eq_empty_iff.mpr fun r hr => ?_, card_empty, mul_zero]
    · exact Nat.zero_le _
    rw [mem_range] at hr
    have h1 : S ≤ S * (2 * r + 1) := Nat.le_mul_of_pos_right _ (by omega)
    have h2 : S * (2 * r + 1) + S ≤ S * (2 * J) :=
      (Nat.mul_add_one _ _).symm.trans_le (Nat.mul_le_mul_left S (by omega))
    omega
  · set E := 2 ^ (w - M - s - 1) with hE
    have hPE : 2 ^ (w - M) = S * (2 * E) := by
      rw [hS, hE, ← pow_succ', ← pow_add]; congr 1; omega
    have hEJ : E ≤ J := Nat.pow_le_pow_right (by omega) (by omega)
    rw [hPE]
    refine Nat.mul_le_mul_left S ?_
    calc #((range J).filter fun r => S * (2 * r + 1) < S * (2 * E) ∨
          S * (2 * J) - S * (2 * E) < S * (2 * r + 1))
        ≤ #(range E ∪ Ico (J - E) J) := by
          refine card_le_card fun r hr => ?_
          rw [mem_filter, mem_range] at hr
          rw [mem_union, mem_range, mem_Ico]
          rcases hr.2 with hA | hB
          · exact Or.inl (by have := Nat.lt_of_mul_lt_mul_left hA; omega)
          · rw [← mul_tsub] at hB
            exact Or.inr ⟨by have := Nat.lt_of_mul_lt_mul_left hB; omega, hr.1⟩
      _ ≤ #(range E) + #(Ico (J - E) J) := card_union_le _ _
      _ ≤ 2 * E := by rw [card_range, Nat.card_Ico]; omega

private theorem card_collisions_lt {w M : ℕ} (hw : 0 < w) (hM : M ≤ w) {x y : ℕ}
    (hx : Fits w x) (hxy : y < x) :
    #{b : Fin (2 ^ (w - 1)) | hashEval w M b.val x = hashEval w M b.val y} ≤ 2 ^ (w - M) := by
  have hN : 0 < 2 ^ w := by positivity
  obtain ⟨s, z', hz', hz⟩ := Nat.exists_eq_two_pow_mul_odd (n := x - y) (by omega)
  have hs : s < w := by
    have h1 : 2 ^ s ≤ x - y := hz ▸ Nat.le_mul_of_pos_right _ hz'.pos
    have h2 : x - y < 2 ^ w := by unfold Fits at hx; omega
    exact (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp (h1.trans_lt h2)
  obtain ⟨c, hc⟩ := hz'
  set j := w - s - 1 with hj
  have hwj : w = s + 1 + j := by omega
  have hNsj : 2 ^ w = 2 ^ s * (2 * 2 ^ j) := by rw [hwj, pow_add, pow_add, pow_one]; ring
  have hw1 : 2 ^ (w - 1) = 2 ^ s * 2 ^ j := by rw [← pow_add]; congr 1; omega
  have hkey (b : Fin (2 ^ (w - 1))) : (2 * (b : ℕ) + 1) * (x - y) % 2 ^ w =
      2 ^ s * (2 * (((b : ℕ) * z' + c) % 2 ^ j) + 1) := by
    rw [hz, hNsj, show (2 * (b : ℕ) + 1) * (2 ^ s * z') =
      2 ^ s * (2 * ((b : ℕ) * z' + c) + 1) by rw [hc]; ring, Nat.mul_mod_mul_left,
      two_mul_add_one_mod _ _ (by positivity)]
  have hcoll (b : Fin (2 ^ (w - 1))) (h : hashEval w M b.val x = hashEval w M b.val y) :
      ((b : ℕ) * z' + c) % 2 ^ j ∈ (range (2 ^ j)).filter fun r =>
        2 ^ s * (2 * r + 1) < 2 ^ (w - M) ∨
          2 ^ s * (2 * 2 ^ j) - 2 ^ (w - M) < 2 ^ s * (2 * r + 1) := by
    rw [hashEval_eq_formula hw, hashEval_eq_formula hw] at h
    rw [mem_filter, mem_range, ← hkey, ← hNsj]
    refine ⟨Nat.mod_lt _ (by positivity), ?_⟩
    have hsum : ((2 * (b : ℕ) + 1) * y % 2 ^ w + (2 * (b : ℕ) + 1) * (x - y) % 2 ^ w) %
        2 ^ w = (2 * (b : ℕ) + 1) * x % 2 ^ w := by
      rw [← Nat.add_mod, ← mul_add, Nat.add_sub_cancel' hxy.le]
    exact lt_or_lt_of_div_eq (u := (2 * (b : ℕ) + 1) * y % 2 ^ w) (by positivity)
      (Nat.mod_lt _ hN) (Nat.mod_lt _ hN) (by rw [hsum]; exact h.symm)
  calc #{b : Fin (2 ^ (w - 1)) | hashEval w M b.val x = hashEval w M b.val y}
      ≤ 2 ^ s * #((range (2 ^ j)).filter fun r => 2 ^ s * (2 * r + 1) < 2 ^ (w - M) ∨
          2 ^ s * (2 * 2 ^ j) - 2 ^ (w - M) < 2 ^ s * (2 * r + 1)) := by
        refine card_le_mul_card_image_of_maps_to
          (f := fun b : Fin (2 ^ (w - 1)) => ((b : ℕ) * z' + c) % 2 ^ j)
          (fun b hb => hcoll b (mem_filter.mp hb).2) _ fun r _ => ?_
        refine (card_le_card fun b hb => ?_).trans
          (card_filter_mod_eq_le (c := c) (q := r) hw1.le ⟨c, hc⟩)
        exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hb).2⟩
    _ ≤ 2 ^ (w - M) := mul_card_filter_bad_le hwj hM

/-- Universal collision bound for full-word multiply-shift hashing: at most `2 ^ (w - M)` of the
`2 ^ (w - 1)` odd multipliers make any two distinct `w`-bit keys collide. -/
theorem card_collisions_le {w M : ℕ} (hw : 0 < w) (hM : M ≤ w) {x y : ℕ}
    (hx : Fits w x) (hy : Fits w y) (hxy : x ≠ y) :
    #{b : Fin (2 ^ (w - 1)) | hashEval w M b.val x = hashEval w M b.val y} ≤ 2 ^ (w - M) := by
  rcases lt_or_gt_of_ne hxy with h | h
  · exact (congrArg card (filter_congr fun _ _ => eq_comm)).trans_le
      (card_collisions_lt hw hM hy h)
  · exact card_collisions_lt hw hM hx h

/-! ## Entries and list lookup specification -/

/-- A dictionary entry carrying a key and two word payloads. -/
@[ext] structure Entry where
  /-- Lookup key. -/
  key : ℕ
  /-- First payload word. -/
  val1 : ℕ
  /-- Second payload word. -/
  val2 : ℕ
  deriving DecidableEq

/-- Lookup specification on a list of entries: returns the payload pair of the first entry with
matching key, or `none` if absent. -/
def listLookup (entries : List Entry) (k : ℕ) : Option (ℕ × ℕ) :=
  (entries.find? fun e => e.key == k).map fun e => (e.val1, e.val2)

theorem listLookup_eq_some_iff {entries : List Entry}
    (hnodup : (entries.map Entry.key).Nodup) {k v1 v2 : ℕ} :
    listLookup entries k = some (v1, v2) ↔ ⟨k, v1, v2⟩ ∈ entries := by
  unfold listLookup
  constructor
  · intro h
    cases hfind : entries.find? (fun e => e.key == k) with
    | none => simp [hfind] at h
    | some e =>
      simp only [hfind, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      have hmem := List.mem_of_find?_eq_some hfind
      have hkey : e.key = k := by simpa using List.find?_some hfind
      cases e
      simp only at hkey h
      subst hkey; rcases h with ⟨rfl, rfl⟩; exact hmem
  · intro hmem
    cases hfind : entries.find? (fun e => e.key == k) with
    | none =>
      have := List.find?_eq_none.mp hfind ⟨k, v1, v2⟩ hmem
      simp at this
    | some e =>
      have he_mem := List.mem_of_find?_eq_some hfind
      have he_key : e.key = k := by simpa using List.find?_some hfind
      have hsame : e = ⟨k, v1, v2⟩ := by
        have hidx := List.mem_iff_getElem.mp he_mem
        have hidx' := List.mem_iff_getElem.mp hmem
        obtain ⟨i, hi, heq1⟩ := hidx
        obtain ⟨j, hj, heq2⟩ := hidx'
        have hij : i = j := by
          have hn := List.nodup_iff_injective_getElem.mp hnodup
          have hki : (fun k : Fin (entries.map Entry.key).length => (entries.map Entry.key)[k])
              ⟨i, by simp [hi]⟩ =
              (fun k : Fin (entries.map Entry.key).length => (entries.map Entry.key)[k])
              ⟨j, by simp [hj]⟩ := by
            simp only [Fin.getElem_fin, List.getElem_map, heq1, heq2, he_key]
          exact congrArg Fin.val (hn hki)
        subst hij
        exact heq1.symm.trans heq2
      subst hsame
      simp

theorem listLookup_eq_none_iff {entries : List Entry} {k : ℕ} :
    listLookup entries k = none ↔ ∀ e ∈ entries, e.key ≠ k := by
  unfold listLookup
  simp only [Option.map_eq_none_iff, List.find?_eq_none, beq_iff_eq]

/-! ## Bucket-sum and pigeonhole existence proofs -/

private theorem sum_bucket_mul_sub_one {α : Type*} (S : Finset α)
    (R : ℕ) (h : α → ℕ) (hR : ∀ x ∈ S, h x < R) :
    ∑ j ∈ Finset.range R,
        #(S.filter fun x => h x = j) * (#(S.filter fun x => h x = j) - 1) =
      #(S.offDiag.filter fun p => h p.1 = h p.2) := by
  classical
  have hdisj : Set.PairwiseDisjoint (Finset.range R : Set ℕ)
      (fun j => (S.filter fun x => h x = j).offDiag) := by
    intro j₁ _ j₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_offDiag, Finset.mem_filter] at hp1 hp2
    exact hne (hp1.1.2.symm.trans hp2.1.2)
  have hunion : (Finset.range R).biUnion (fun j => (S.filter fun x => h x = j).offDiag) =
      S.offDiag.filter (fun p => h p.1 = h p.2) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_offDiag, Finset.mem_filter]
    constructor
    · rintro ⟨j, _, ⟨hx, hxj⟩, ⟨hy, hyj⟩, hne⟩
      exact ⟨⟨hx, hy, hne⟩, hxj.trans hyj.symm⟩
    · rintro ⟨⟨hx, hy, hne⟩, hxy⟩
      exact ⟨h x, hR x hx, ⟨hx, rfl⟩, ⟨hy, hxy.symm⟩, hne⟩
  rw [← hunion, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.offDiag_card, Nat.mul_sub_one]

private theorem exists_top_seed {w M : ℕ} (hw : 0 < w) (hM : M ≤ w)
    (S : Finset ℕ) (hSfit : ∀ x ∈ S, Fits w x) (hSle : S.card ≤ 2 ^ M) :
    ∃ b : Fin (2 ^ (w - 1)),
      ∑ j ∈ Finset.range (2 ^ M),
        #(S.filter fun x => hashEval w M b.val x = j) ^ 2 ≤ 3 * S.card := by
  have hpair_sum :
      ∑ b : Fin (2 ^ (w - 1)),
        ∑ j ∈ Finset.range (2 ^ M),
          #(S.filter fun x => hashEval w M b.val x = j) *
          (#(S.filter fun x => hashEval w M b.val x = j) - 1) ≤
      S.card * (S.card - 1) * 2 ^ (w - M) := by
    have hrew : ∀ b : Fin (2 ^ (w - 1)),
        ∑ j ∈ Finset.range (2 ^ M),
          #(S.filter fun x => hashEval w M b.val x = j) *
          (#(S.filter fun x => hashEval w M b.val x = j) - 1) =
        #(S.offDiag.filter fun p => hashEval w M b.val p.1 = hashEval w M b.val p.2) :=
      fun b => sum_bucket_mul_sub_one S (2 ^ M) (hashEval w M b.val)
        (fun x _ => hashEval_lt hw hM b.val x)
    calc
      ∑ b : Fin (2 ^ (w - 1)),
          ∑ j ∈ Finset.range (2 ^ M),
            #(S.filter fun x => hashEval w M b.val x = j) *
            (#(S.filter fun x => hashEval w M b.val x = j) - 1)
        = ∑ b : Fin (2 ^ (w - 1)),
            ∑ p ∈ S.offDiag,
              (if hashEval w M b.val p.1 = hashEval w M b.val p.2 then 1 else 0) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [hrew b, Finset.card_eq_sum_ones, Finset.sum_filter]
      _ = ∑ p ∈ S.offDiag, ∑ b : Fin (2 ^ (w - 1)),
            (if hashEval w M b.val p.1 = hashEval w M b.val p.2 then 1 else 0) :=
          Finset.sum_comm
      _ = ∑ p ∈ S.offDiag,
            #{b : Fin (2 ^ (w - 1)) | hashEval w M b.val p.1 = hashEval w M b.val p.2} := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      _ ≤ ∑ _p ∈ S.offDiag, 2 ^ (w - M) := by
          refine Finset.sum_le_sum fun p hp => ?_
          rw [Finset.mem_offDiag] at hp
          exact card_collisions_le hw hM (hSfit p.1 hp.1) (hSfit p.2 hp.2.1) hp.2.2
      _ = S.offDiag.card * 2 ^ (w - M) := by simp
      _ = S.card * (S.card - 1) * 2 ^ (w - M) := by
          rw [Finset.offDiag_card, Nat.mul_sub_one]
  have h2pow : 2 ^ M * 2 ^ (w - M) = 2 * 2 ^ (w - 1) := by
    rw [← pow_add, Nat.add_sub_of_le hM, ← pow_succ', Nat.sub_add_cancel hw]
  have hbound : S.card * (S.card - 1) * 2 ^ (w - M) ≤ 2 * S.card * 2 ^ (w - 1) := by
    calc S.card * (S.card - 1) * 2 ^ (w - M)
        ≤ S.card * S.card * 2 ^ (w - M) := by
          gcongr; exact Nat.sub_le _ _
      _ ≤ S.card * 2 ^ M * 2 ^ (w - M) := by gcongr
      _ = S.card * (2 ^ M * 2 ^ (w - M)) := by ring
      _ = S.card * (2 * 2 ^ (w - 1)) := by rw [h2pow]
      _ = 2 * S.card * 2 ^ (w - 1) := by ring
  have htot : ∑ b : Fin (2 ^ (w - 1)),
      ∑ j ∈ Finset.range (2 ^ M),
        #(S.filter fun x => hashEval w M b.val x = j) *
        (#(S.filter fun x => hashEval w M b.val x = j) - 1) ≤
      2 * S.card * 2 ^ (w - 1) := hpair_sum.trans hbound
  have hex : ∃ b : Fin (2 ^ (w - 1)),
      ∑ j ∈ Finset.range (2 ^ M),
        #(S.filter fun x => hashEval w M b.val x = j) *
        (#(S.filter fun x => hashEval w M b.val x = j) - 1) ≤ 2 * S.card := by
    by_contra hnone
    push Not at hnone
    have hgt : ∑ _b : Fin (2 ^ (w - 1)), (2 * S.card + 1) ≤
        ∑ b : Fin (2 ^ (w - 1)),
          ∑ j ∈ Finset.range (2 ^ M),
            #(S.filter fun x => hashEval w M b.val x = j) *
            (#(S.filter fun x => hashEval w M b.val x = j) - 1) :=
      Finset.sum_le_sum fun b _ => hnone b
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hgt
    have hpos : 0 < 2 ^ (w - 1) := Nat.two_pow_pos _
    nlinarith
  obtain ⟨b, hb⟩ := hex
  refine ⟨b, ?_⟩
  have hsum_lin : ∑ j ∈ Finset.range (2 ^ M),
      #(S.filter fun x => hashEval w M b.val x = j) = S.card := by
    have hdisj : Set.PairwiseDisjoint (Finset.range (2 ^ M) : Set ℕ)
        (fun j => S.filter fun x => hashEval w M b.val x = j) := by
      intro j₁ _ j₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter] at hx1 hx2
      exact hne (hx1.2.symm.trans hx2.2)
    have hunion : (Finset.range (2 ^ M)).biUnion
        (fun j => S.filter fun x => hashEval w M b.val x = j) = S := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      constructor
      · rintro ⟨_, _, hx, _⟩; exact hx
      · intro hx; exact ⟨hashEval w M b.val x, hashEval_lt hw hM b.val x, hx, rfl⟩
    rw [← Finset.card_biUnion hdisj, hunion]
  have hsq_eq : ∀ j ∈ Finset.range (2 ^ M),
      #(S.filter fun x => hashEval w M b.val x = j) ^ 2 =
      #(S.filter fun x => hashEval w M b.val x = j) *
      (#(S.filter fun x => hashEval w M b.val x = j) - 1) +
      #(S.filter fun x => hashEval w M b.val x = j) := by
    intro j _
    set c := #(S.filter fun x => hashEval w M b.val x = j)
    rcases Nat.eq_zero_or_pos c with hc | hc
    · simp [hc]
    · zify [hc]; ring
  rw [Finset.sum_congr rfl hsq_eq, Finset.sum_add_distrib, hsum_lin]
  omega

private theorem exists_perfect_seed {w M : ℕ} (hw : 0 < w) (hM : M ≤ w)
    (Bset : Finset ℕ) (hBfit : ∀ x ∈ Bset, Fits w x) (hsize : 2 * Bset.card ^ 2 ≤ 2 ^ M) :
    ∃ b : Fin (2 ^ (w - 1)), Set.InjOn (hashEval w M b.val) (Bset : Set ℕ) := by
  have hsum :
      ∑ b : Fin (2 ^ (w - 1)),
        #(Bset.offDiag.filter fun p => hashEval w M b.val p.1 = hashEval w M b.val p.2) ≤
      Bset.card * (Bset.card - 1) * 2 ^ (w - M) := by
    calc
      ∑ b : Fin (2 ^ (w - 1)),
          #(Bset.offDiag.filter fun p => hashEval w M b.val p.1 = hashEval w M b.val p.2)
        = ∑ b : Fin (2 ^ (w - 1)),
            ∑ p ∈ Bset.offDiag,
              (if hashEval w M b.val p.1 = hashEval w M b.val p.2 then 1 else 0) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      _ = ∑ p ∈ Bset.offDiag, ∑ b : Fin (2 ^ (w - 1)),
            (if hashEval w M b.val p.1 = hashEval w M b.val p.2 then 1 else 0) :=
          Finset.sum_comm
      _ = ∑ p ∈ Bset.offDiag,
            #{b : Fin (2 ^ (w - 1)) | hashEval w M b.val p.1 = hashEval w M b.val p.2} := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      _ ≤ ∑ _p ∈ Bset.offDiag, 2 ^ (w - M) := by
          refine Finset.sum_le_sum fun p hp => ?_
          rw [Finset.mem_offDiag] at hp
          exact card_collisions_le hw hM (hBfit p.1 hp.1) (hBfit p.2 hp.2.1) hp.2.2
      _ = Bset.offDiag.card * 2 ^ (w - M) := by simp
      _ = Bset.card * (Bset.card - 1) * 2 ^ (w - M) := by
          rw [Finset.offDiag_card, Nat.mul_sub_one]
  have h2pow : 2 ^ M * 2 ^ (w - M) = 2 * 2 ^ (w - 1) := by
    rw [← pow_add, Nat.add_sub_of_le hM, ← pow_succ', Nat.sub_add_cancel hw]
  have hlt : Bset.card * (Bset.card - 1) * 2 ^ (w - M) < 2 * 2 ^ (w - 1) := by
    have hc : Bset.card * (Bset.card - 1) < 2 ^ M := by
      rcases Nat.eq_zero_or_pos Bset.card with h0 | hpos
      · simp [h0]
      · have h1 : Bset.card * (Bset.card - 1) < Bset.card ^ 2 := by
          rw [sq]; exact Nat.mul_lt_mul_of_pos_left (Nat.sub_lt hpos one_pos) hpos
        omega
    calc Bset.card * (Bset.card - 1) * 2 ^ (w - M)
        < 2 ^ M * 2 ^ (w - M) := Nat.mul_lt_mul_of_pos_right hc (Nat.two_pow_pos _)
      _ = 2 * 2 ^ (w - 1) := h2pow
  have hex : ∃ b : Fin (2 ^ (w - 1)),
      #(Bset.offDiag.filter fun p => hashEval w M b.val p.1 = hashEval w M b.val p.2) = 0 := by
    by_contra hnone
    push Not at hnone
    have hge2 : ∀ b : Fin (2 ^ (w - 1)),
        2 ≤ #(Bset.offDiag.filter fun p => hashEval w M b.val p.1 = hashEval w M b.val p.2) := by
      intro b
      obtain ⟨⟨x, y⟩, hmem⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero (hnone b))
      simp only [Finset.mem_filter, Finset.mem_offDiag] at hmem
      have hsym : (y, x) ∈ Bset.offDiag.filter
          (fun p => hashEval w M b.val p.1 = hashEval w M b.val p.2) := by
        simp only [Finset.mem_filter, Finset.mem_offDiag]
        exact ⟨⟨hmem.1.2.1, hmem.1.1, hmem.1.2.2.symm⟩, hmem.2.symm⟩
      have hne : (x, y) ≠ (y, x) := fun h => hmem.1.2.2 (congrArg Prod.fst h)
      have hsub : ({(x, y), (y, x)} : Finset (ℕ × ℕ)) ⊆
          Bset.offDiag.filter (fun p => hashEval w M b.val p.1 = hashEval w M b.val p.2) := by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl
        · simp only [Finset.mem_filter, Finset.mem_offDiag]; exact hmem
        · exact hsym
      calc 2 = #({(x, y), (y, x)} : Finset (ℕ × ℕ)) := (Finset.card_pair hne).symm
        _ ≤ _ := Finset.card_le_card hsub
    have hge : ∑ _b : Fin (2 ^ (w - 1)), 2 ≤
        ∑ b : Fin (2 ^ (w - 1)),
          #(Bset.offDiag.filter fun p => hashEval w M b.val p.1 = hashEval w M b.val p.2) :=
      Finset.sum_le_sum fun b _ => hge2 b
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hge
    omega
  obtain ⟨b, hb⟩ := hex
  refine ⟨b, fun x hx y hy hxy => ?_⟩
  by_contra hne
  have hmem : (x, y) ∈ Bset.offDiag.filter
      (fun p => hashEval w M b.val p.1 = hashEval w M b.val p.2) := by
    simp only [Finset.mem_filter, Finset.mem_offDiag]
    exact ⟨⟨hx, hy, hne⟩, hxy⟩
  have hpos := Finset.card_pos.mpr ⟨(x, y), hmem⟩
  omega

/-! ## Two-level FKS hash table descriptor -/

/-- Descriptor of one second-level bucket inside an FKS hash table. -/
structure Bucket (w : ℕ) where
  /-- Whether at least one entry hashes into this bucket. -/
  nonempty : Bool
  /-- Log₂ of the secondary table size (used when `nonempty = true`). -/
  secLog : ℕ
  /-- `secLog ≤ w`. -/
  secLog_le : secLog ≤ w
  /-- Secondary multiply-shift seed `< 2 ^ (w - 1)`. -/
  secSeed : Fin (2 ^ (w - 1))

/-- Complete static two-level FKS hash table descriptor for a list of `entries`. -/
structure Table (w : ℕ) (entries : List Entry) where
  /-- Log₂ of the top-level bucket count (`1 ≤ topLog ≤ w` when nonempty). -/
  topLog : ℕ
  /-- `topLog ≤ w`. -/
  topLog_le : topLog ≤ w
  /-- Top-level multiply-shift seed `< 2 ^ (w - 1)`. -/
  topSeed : Fin (2 ^ (w - 1))
  /-- Per-bucket secondary hash descriptors. -/
  buckets : Fin (2 ^ topLog) → Bucket w
  /-- `nonempty = true` iff at least one entry hashes to bucket `j`. -/
  nonempty_iff : ∀ j : Fin (2 ^ topLog),
    (buckets j).nonempty = true ↔
      ∃ e ∈ entries, hashEval w topLog topSeed.val e.key = j.val
  /-- Collision-freedom inside every bucket. -/
  sec_inj : ∀ j : Fin (2 ^ topLog), ∀ e₁ e₂ : Entry,
    e₁ ∈ entries → e₂ ∈ entries →
    hashEval w topLog topSeed.val e₁.key = j.val →
    hashEval w topLog topSeed.val e₂.key = j.val →
    hashEval w (buckets j).secLog (buckets j).secSeed.val e₁.key =
      hashEval w (buckets j).secLog (buckets j).secSeed.val e₂.key →
    e₁.key = e₂.key
  /-- Linear total space bound on top buckets plus secondary slots. -/
  space_bound :
    (if entries.isEmpty then 0 else
      3 * 2 ^ topLog +
      4 * ∑ j : Fin (2 ^ topLog), if (buckets j).nonempty then 2 ^ (buckets j).secLog else 0) ≤
    54 * entries.length

/-- Number of secondary slots allocated to bucket `j` (0 if empty). -/
@[expose] def Table.bucketSlots {w : ℕ} {entries : List Entry} (T : Table w entries)
    (j : Fin (2 ^ T.topLog)) : ℕ :=
  if (T.buckets j).nonempty then 2 ^ (T.buckets j).secLog else 0

/-- Total number of words occupied by the flat RAM representation of `T`. -/
@[expose] def Table.span {w : ℕ} {entries : List Entry} (T : Table w entries) : ℕ :=
  10 + if entries.isEmpty then 0 else
    3 * 2 ^ T.topLog + 4 * ∑ j : Fin (2 ^ T.topLog), T.bucketSlots j

/-- Linear space bound: `T.span ≤ 54 * entries.length + 10`. -/
theorem Table.span_le {w : ℕ} {entries : List Entry} (T : Table w entries) :
    T.span ≤ 54 * entries.length + 10 := by
  unfold Table.span Table.bucketSlots
  have h := T.space_bound
  omega

/-- A nonempty bucket `j` has exactly `2 ^ (T.buckets j).secLog` secondary slots. -/
theorem Table.bucketSlots_of_nonempty {w : ℕ} {entries : List Entry} (T : Table w entries)
    {j : Fin (2 ^ T.topLog)} (h : (T.buckets j).nonempty = true) :
    T.bucketSlots j = 2 ^ (T.buckets j).secLog := by
  unfold Table.bucketSlots; rw [ite_eq_left h]

/-- Every FKS table occupies at least its 10-word header. -/
theorem Table.ten_le_span {w : ℕ} {entries : List Entry} (T : Table w entries) :
    10 ≤ T.span := by
  unfold Table.span; omega

/-- Span formula for a nonempty FKS table. -/
theorem Table.span_of_ne_nil {w : ℕ} {entries : List Entry} (T : Table w entries)
    (h : entries ≠ []) :
    T.span = 10 + (3 * 2 ^ T.topLog + 4 * ∑ j : Fin (2 ^ T.topLog), T.bucketSlots j) := by
  unfold Table.span
  rw [ite_eq_right (by simp [List.isEmpty_eq_false_iff.mpr h])]

/-- Header plus top-level bucket descriptors fit inside `T.span` when `entries ≠ []`. -/
theorem Table.bucket_header_le_span {w : ℕ} {entries : List Entry} (T : Table w entries)
    (h : entries ≠ []) :
    10 + 3 * 2 ^ T.topLog ≤ T.span := by
  rw [T.span_of_ne_nil h]; omega

/-- Every duplicate-free list of `w`-bit entries with `4 ≤ w` and `6 * entries.length ≤ 2 ^ w`
admits a valid two-level FKS `Table` of linear span `≤ 54 * entries.length + 10`. -/
theorem exists_table {w : ℕ} (hw : 4 ≤ w) {entries : List Entry}
    (hnodup : (entries.map Entry.key).Nodup)
    (hfit : ∀ e ∈ entries, Fits w e.key)
    (hsize : 6 * entries.length ≤ 2 ^ w) :
    Nonempty (Table w entries) := by
  have hw_pos : 0 < w := by omega
  by_cases hempty : entries = []
  · subst hempty
    exact ⟨{
      topLog := 0
      topLog_le := by omega
      topSeed := ⟨0, Nat.two_pow_pos _⟩
      buckets := fun _ => ⟨false, 0, by omega, ⟨0, Nat.two_pow_pos _⟩⟩
      nonempty_iff := fun _ => by simp
      sec_inj := fun _ _ _ h => by simp at h
      space_bound := by simp
    }⟩
  · have hn_pos : 0 < entries.length := List.length_pos_of_ne_nil hempty
    let S : Finset ℕ := (entries.map Entry.key).toFinset
    have hScard : S.card = entries.length := by
      simp [S, List.toFinset_card_of_nodup hnodup]
    have hSfit : ∀ x ∈ S, Fits w x := by
      intro x hx
      simp only [S, List.mem_toFinset, List.mem_map] at hx
      obtain ⟨e, he, rfl⟩ := hx
      exact hfit e he
    let topLog := max 1 (Nat.clog 2 entries.length)
    have htop_ge : entries.length ≤ 2 ^ topLog := by
      calc entries.length ≤ 2 ^ Nat.clog 2 entries.length := Nat.le_pow_clog (by omega) _
        _ ≤ 2 ^ topLog := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    have htop_lt : 2 ^ topLog ≤ 2 * entries.length := by
      by_cases h1 : entries.length = 1
      · simp [topLog, h1]
      · have hclog_pos : 1 ≤ Nat.clog 2 entries.length := by
          have : 1 < 2 ^ Nat.clog 2 entries.length := lt_of_lt_of_le (by omega)
            (Nat.le_pow_clog (by omega) _)
          by_contra h0
          push Not at h0
          have h0' : Nat.clog 2 entries.length = 0 := by omega
          simp [h0'] at this
        have htop_eq : topLog = Nat.clog 2 entries.length := max_eq_right hclog_pos
        rw [htop_eq]
        have hprev : 2 ^ (Nat.clog 2 entries.length - 1) < entries.length :=
          Nat.pow_pred_clog_lt_self 2 (show 1 < entries.length by omega)
        have hmul : 2 ^ Nat.clog 2 entries.length = 2 * 2 ^ (Nat.clog 2 entries.length - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hclog_pos]
        omega
    have htop_le : topLog ≤ w := by
      have h2le : 2 ^ topLog ≤ 2 ^ w := by omega
      exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp h2le
    obtain ⟨topSeed, hsum_sq⟩ :=
      exists_top_seed hw_pos htop_le S hSfit (by rw [hScard]; exact htop_ge)
    have hsum_sq_fin :
        ∑ j : Fin (2 ^ topLog),
          #(S.filter fun x => hashEval w topLog topSeed.val x = j.val) ^ 2 ≤
        3 * entries.length := by
      rw [← hScard, Fin.sum_univ_eq_sum_range
        (fun j => #(S.filter fun x => hashEval w topLog topSeed.val x = j) ^ 2)]
      exact hsum_sq
    have hbucket_exists : ∀ j : Fin (2 ^ topLog),
        ∃ B : Bucket w,
          (B.nonempty = true ↔ ∃ e ∈ entries, hashEval w topLog topSeed.val e.key = j.val) ∧
          (∀ e₁ e₂ : Entry, e₁ ∈ entries → e₂ ∈ entries →
            hashEval w topLog topSeed.val e₁.key = j.val →
            hashEval w topLog topSeed.val e₂.key = j.val →
            hashEval w B.secLog B.secSeed.val e₁.key =
              hashEval w B.secLog B.secSeed.val e₂.key →
            e₁.key = e₂.key) ∧
          (if B.nonempty then 2 ^ B.secLog else 0) ≤
            4 * #(S.filter fun x => hashEval w topLog topSeed.val x = j.val) ^ 2 := by
      intro j
      let Bj := S.filter fun x => hashEval w topLog topSeed.val x = j.val
      by_cases hBj : Bj = ∅
      · refine ⟨⟨false, 0, by omega, ⟨0, Nat.two_pow_pos _⟩⟩, ?_, ?_, by simp⟩
        · constructor
          · intro h; simp at h
          · rintro ⟨e, he, hje⟩
            have hmem : e.key ∈ Bj := by
              simp only [Bj, S, Finset.mem_filter, List.mem_toFinset, List.mem_map]
              exact ⟨⟨e, he, rfl⟩, hje⟩
            rw [hBj] at hmem; simp at hmem
        · intro e₁ _ he₁ _ hj₁
          have hmem : e₁.key ∈ Bj := by
            simp only [Bj, S, Finset.mem_filter, List.mem_toFinset, List.mem_map]
            exact ⟨⟨e₁, he₁, rfl⟩, hj₁⟩
          rw [hBj] at hmem; simp at hmem
      · have hBj_pos : 0 < Bj.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hBj)
        have hBj_sq_le : Bj.card ^ 2 ≤ 3 * entries.length := by
          have hmem := Finset.single_le_sum
            (f := fun i : Fin (2 ^ topLog) =>
              #(S.filter fun x => hashEval w topLog topSeed.val x = i.val) ^ 2)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
          exact hmem.trans hsum_sq_fin
        let Mj := Nat.clog 2 (2 * Bj.card ^ 2)
        have hMj_ge : 2 * Bj.card ^ 2 ≤ 2 ^ Mj := Nat.le_pow_clog (by omega) _
        have hMj_pos : 1 ≤ Mj := by
          have : 1 < 2 ^ Mj := by nlinarith
          by_contra h0; push Not at h0
          have hM0 : Mj = 0 := by omega
          simp [hM0] at this
        have hMj_lt : 2 ^ Mj ≤ 4 * Bj.card ^ 2 := by
          have hprev : 2 ^ (Mj - 1) < 2 * Bj.card ^ 2 :=
            Nat.pow_pred_clog_lt_self 2 (by nlinarith)
          have hmul : 2 ^ Mj = 2 * 2 ^ (Mj - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel hMj_pos]
          omega
        have hMj_le : Mj ≤ w := by
          have h2le : 2 * Bj.card ^ 2 ≤ 2 ^ w := by omega
          exact (Nat.clog_le_iff_le_pow (by omega)).mpr h2le
        have hBj_fit : ∀ x ∈ Bj, Fits w x := fun x hx => hSfit x (Finset.mem_filter.mp hx).1
        obtain ⟨secSeed, hinj⟩ := exists_perfect_seed hw_pos hMj_le Bj hBj_fit hMj_ge
        refine ⟨⟨true, Mj, hMj_le, secSeed⟩, ?_, ?_, ?_⟩
        · constructor
          · intro _
            obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hBj
            simp only [Bj, S, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx
            obtain ⟨⟨e, he, rfl⟩, hje⟩ := hx
            exact ⟨e, he, hje⟩
          · intro _; rfl
        · intro e₁ e₂ he₁ he₂ hj₁ hj₂ hsec
          have hx₁ : e₁.key ∈ (Bj : Set ℕ) := by
            simp only [Bj, S, Finset.mem_coe, Finset.mem_filter, List.mem_toFinset, List.mem_map]
            exact ⟨⟨e₁, he₁, rfl⟩, hj₁⟩
          have hx₂ : e₂.key ∈ (Bj : Set ℕ) := by
            simp only [Bj, S, Finset.mem_coe, Finset.mem_filter, List.mem_toFinset, List.mem_map]
            exact ⟨⟨e₂, he₂, rfl⟩, hj₂⟩
          exact hinj hx₁ hx₂ hsec
        · simpa using hMj_lt
    choose buckets hne_iff hsec_inj hslot_le using hbucket_exists
    refine ⟨{
      topLog := topLog
      topLog_le := htop_le
      topSeed := topSeed
      buckets := buckets
      nonempty_iff := hne_iff
      sec_inj := hsec_inj
      space_bound := ?_
    }⟩
    have hnotemp : entries.isEmpty = false := List.isEmpty_eq_false_iff.mpr hempty
    rw [ite_eq_right (by simp [hnotemp])]
    have hsum_slots : ∑ j : Fin (2 ^ topLog),
        (if (buckets j).nonempty then 2 ^ (buckets j).secLog else 0) ≤
        12 * entries.length := by
      calc ∑ j : Fin (2 ^ topLog),
            (if (buckets j).nonempty then 2 ^ (buckets j).secLog else 0)
          ≤ ∑ j : Fin (2 ^ topLog),
              4 * #(S.filter fun x => hashEval w topLog topSeed.val x = j.val) ^ 2 :=
            Finset.sum_le_sum fun j _ => hslot_le j
        _ = 4 * ∑ j : Fin (2 ^ topLog),
              #(S.filter fun x => hashEval w topLog topSeed.val x = j.val) ^ 2 := by
            rw [← Finset.mul_sum]
        _ ≤ 4 * (3 * entries.length) := Nat.mul_le_mul_left 4 hsum_sq_fin
        _ = 12 * entries.length := by ring
    omega

end Papers.arxiv_2606_31030.FKS
