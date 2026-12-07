module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodica Condurache, Catalin Dima, Madalina
   Jitaru, Youssouf Oualhadj, Nicolas Troquard, "Careful Autonomous Agents in Environments With
   Multiple Common Resources", arXiv:2207.09707, https://arxiv.org/abs/2207.09707, DOI:
   https://doi.org/10.4204/EPTCS.362.3. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.Alternation
public import CslibFrontier.Computability.Complexity.Classes.Time
public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Complexity.Classes.Alternation.TimeInSpace
import CslibFrontier.Computability.Complexity.Classes.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Quantitative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCombinators
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import Mathlib.Tactic.Ring

/-!
# Doubly Exponential Time (`2EXPTIME`), Double Padding, and `ASPACE(2 ^ n)` Bridge

Defines the complexity class `TwoExpTime` (`⋃ k, DTIME (2 ^ 2 ^ (n ^ k))`) together with
`TwoExpTimeHard` and `TwoExpTimeComplete` under polynomial-time many-one reductions, proves a
double-unary-padding membership criterion
(`setOf_mem_TwoExpTime_of_computableInPolyTime_doublePad`), and establishes the
`2EXPTIME ≤_p ASPACE(2 ^ n)` simulation bridge
(`exists_polyTime_aspace_two_pow_of_mem_TwoExpTime`) via Chandra–Kozen–Stockmeyer's
`DTIME(2 ^ O(s)) ⊆ ASPACE(s)` theorem.

## Main definitions

* `Papers.arxiv_2207_09707.TwoExpTime`: deterministic doubly exponential time.
* `Papers.arxiv_2207_09707.TwoExpTimeHard` / `TwoExpTimeComplete`: hardness and completeness
  for `TwoExpTime` under polynomial-time many-one reductions.

## Main results

* `Papers.arxiv_2207_09707.setOf_mem_TwoExpTime_of_computableInPolyTime_doublePad`:
  a polynomial-time decider on inputs padded with unary `2 ^ (2 ^ L b)` decides a `TwoExpTime`
  language.
* `Papers.arxiv_2207_09707.exists_polyTime_aspace_two_pow_of_mem_TwoExpTime`:
  every language in `TwoExpTime` reduces in polynomial time to an `O(2 ^ n)`-space halting
  multi-tape alternating Turing machine on binary inputs.

## References

* A. K. Chandra, D. C. Kozen, L. J. Stockmeyer, *Alternation*, JACM 28(1):114–133, 1981.
* S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, Cambridge Univ. Press, 2009.
* R. Condurache, C. Dima, M. Jitaru, Y. Oualhadj, N. Troquard, *Careful Autonomous Agents in
  Environments With Multiple Common Resources*, AREA 2022, EPTCS 362, pp. 17–28,
  `arXiv:2207.09707`, DOI `10.4204/EPTCS.362.3`.
-/

public section

namespace Papers.arxiv_2207_09707

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM

/-! ### Doubly Exponential Time (`2EXPTIME`) -/

/-- Deterministic doubly exponential time: `⋃ k, DTIME enc (fun n => 2 ^ (2 ^ (n ^ k)))`. -/
def TwoExpTime {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  ⋃ k, DTIME enc fun n => 2 ^ (2 ^ (n ^ k))

theorem mem_TwoExpTime_iff {α : Type} {enc : α ↪ List Bool} {A : Set α} :
    A ∈ TwoExpTime enc ↔ ∃ k, A ∈ DTIME enc fun n => 2 ^ (2 ^ (n ^ k)) := by
  exact Set.mem_iUnion

/-- Hardness for `TwoExpTime` under polynomial-time many-one reductions. -/
abbrev TwoExpTimeHard {β : Type} (encB : β ↪ List Bool) (B : Set β) : Prop :=
  PolyTimeHard @TwoExpTime encB B

/-- Completeness for `TwoExpTime` under polynomial-time many-one reductions. -/
abbrev TwoExpTimeComplete {β : Type} (encB : β ↪ List Bool) (B : Set β) : Prop :=
  PolyTimeComplete @TwoExpTime encB B

/-- Deterministic time `2 ^ (2 ^ h n)` for a polynomially bounded `h` lies in `TwoExpTime`. -/
theorem DTIME_two_pow_two_pow_subset_TwoExpTime {α : Type} {enc : α ↪ List Bool}
    {h : ℕ → ℕ} (hh : PolynomiallyBounded h) :
    DTIME enc (fun n => 2 ^ (2 ^ h n)) ⊆ TwoExpTime enc := fun _ hA =>
  let ⟨k, hk⟩ := hh
  mem_TwoExpTime_iff.mpr ⟨k, DTIME_mono_of_eventually_le
    (hk.mono fun _ hn => Nat.pow_le_pow_right (by norm_num)
      (Nat.pow_le_pow_right (by norm_num) hn)) hA⟩

/-! ### Double-Unary-Padding Membership Criterion -/

private theorem add_two_pow_le_two_pow_add (a e : ℕ) : a + 2 ^ e ≤ 2 ^ (a + e) := by
  have h1 : a + 2 ^ e ≤ (a + 1) * 2 ^ e := by
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_right a Nat.one_le_two_pow) (2 ^ e)
  have h2 : (a + 1) * 2 ^ e ≤ 2 ^ a * 2 ^ e :=
    Nat.mul_le_mul_right _ (Nat.succ_le_of_lt a.lt_two_pow_self)
  rw [Nat.pow_add]
  exact h1.trans h2

/-- **Double-padding membership in `2EXPTIME`**: if `Ψ` runs in polynomial time on pairs
`(b, pad)` with `pad` encoded in unary, and `L b` is computable in unary in polynomial time, then
`{b | Ψ (b, 2 ^ (2 ^ L b)) = true} ∈ TwoExpTime encB`. -/
theorem setOf_mem_TwoExpTime_of_computableInPolyTime_doublePad {β : Type} {encB : β ↪ List Bool}
    {Ψ : β × ℕ → Bool} (hΨ : ComputableInPolyTime Ψ (encPair encB encUnary) encBool)
    {L : β → ℕ} (hL : ComputableInPolyTime L encB encUnary) :
    {b | Ψ (b, 2 ^ (2 ^ L b)) = true} ∈ TwoExpTime encB := by
  obtain ⟨TL, SL, hTL, _, hLO⟩ := hL.exists_computableInO
  obtain ⟨TΨ, SΨ, hTΨ, _, hΨO⟩ := hΨ.exists_computableInO
  obtain ⟨cL, dL, hLle⟩ := hL.polyBounded.exists_le
  obtain ⟨c₁, d₁, h₁⟩ := hTL.exists_le
  obtain ⟨c₂, d₂, h₂⟩ := hTΨ.exists_le
  have hE1 := ComputableInO.unary_two_pow.comp hLO
  have hE2 := ComputableInO.unary_two_pow.comp hE1
  have hpad :=
    (ComputableInO.of_eq (f := fun b : β => b) (encMid := encB) fun _ => rfl).prod hE2
  have hcomp := hΨO.comp hpad
  let h : ℕ → ℕ := fun n =>
    c₁ + c₂ + 3 + (d₁ + d₂ + 2) * (2 * n + 2) + (d₁ + d₂ + 2) + cL * (n + 1) ^ dL
  refine DTIME_two_pow_two_pow_subset_TwoExpTime (h := h) (by fun_prop)
    (setOf_mem_DTIME_of_computableInO hcomp fun b => ?_)
  set n := (encB b).length
  set M := cL * (n + 1) ^ dL
  set E := 2 ^ M
  set X := 2 * n + 2 + E
  set Y := c₁ + c₂ + (d₁ + d₂ + 2) * X
  have hE1 : 1 ≤ E := Nat.one_le_two_pow
  have hLb : L b ≤ M := hLle b
  have h2Lb : 2 ^ L b ≤ E := Nat.pow_le_pow_right (by omega) hLb
  have h22Lb : 2 ^ (2 ^ L b) ≤ 2 ^ E := Nat.pow_le_pow_right (by omega) h2Lb
  have hlen_pair : (encPair encB encUnary (b, 2 ^ (2 ^ L b))).length + 1 ≤ 2 ^ X := by
    simp only [length_encPair, encUnary_apply, List.length_replicate]
    calc 2 * n + 1 + 2 ^ (2 ^ L b) + 1
        ≤ (2 * n + 2) + 2 ^ E := by omega
      _ ≤ 2 ^ X := add_two_pow_le_two_pow_add (2 * n + 2) E
  have ht0 : n ≤ 2 ^ Y := by
    have h1 : n ≤ X := by omega
    have h2 : X ≤ Y := by
      have : X ≤ (d₁ + d₂ + 2) * X := Nat.le_mul_of_pos_left X (by omega)
      omega
    exact (h1.trans h2).trans Nat.lt_two_pow_self.le
  have ht1 : TL b ≤ 2 ^ Y := by
    have htl := h₁ b
    have hA : c₁ ≤ 2 ^ c₁ := Nat.lt_two_pow_self.le
    have hB : (n + 1) ^ d₁ ≤ (2 ^ X) ^ d₁ :=
      Nat.pow_le_pow_left ((show n + 1 ≤ X by omega).trans Nat.lt_two_pow_self.le) d₁
    calc TL b ≤ c₁ * (n + 1) ^ d₁ := htl
      _ ≤ 2 ^ c₁ * (2 ^ X) ^ d₁ := Nat.mul_le_mul hA hB
      _ = 2 ^ (c₁ + d₁ * X) := by rw [← Nat.pow_mul, ← Nat.pow_add, Nat.mul_comm X d₁]
      _ ≤ 2 ^ Y := Nat.pow_le_pow_right (by omega) (by
          have : d₁ * X ≤ (d₁ + d₂ + 2) * X := Nat.mul_le_mul_right X (by omega)
          omega)
  have ht2 : (L b + 1) * 2 ^ L b ≤ 2 ^ Y := by
    have hA : L b + 1 ≤ E :=
      (Nat.add_le_add_right hLb 1).trans (Nat.succ_le_of_lt M.lt_two_pow_self)
    have hB : E * E ≤ 2 ^ X * 2 ^ X := Nat.mul_le_mul
      ((show E ≤ X by omega).trans Nat.lt_two_pow_self.le)
      ((show E ≤ X by omega).trans Nat.lt_two_pow_self.le)
    calc (L b + 1) * 2 ^ L b ≤ E * E := Nat.mul_le_mul hA h2Lb
      _ ≤ 2 ^ X * 2 ^ X := hB
      _ = 2 ^ (2 * X) := by rw [← Nat.pow_add, two_mul]
      _ ≤ 2 ^ Y := Nat.pow_le_pow_right (by omega) (by
          have : 2 * X ≤ (d₁ + d₂ + 2) * X := Nat.mul_le_mul_right X (by omega)
          omega)
  have ht3 : (2 ^ L b + 1) * 2 ^ (2 ^ L b) ≤ 2 ^ Y := by
    have hA : 2 ^ L b + 1 ≤ 2 ^ X := by
      calc 2 ^ L b + 1 ≤ 1 + 2 ^ E := by
            have := Nat.lt_two_pow_self (n := E); omega
        _ ≤ 2 ^ (1 + E) := add_two_pow_le_two_pow_add 1 E
        _ ≤ 2 ^ X := Nat.pow_le_pow_right (by omega) (by omega)
    have hB : 2 ^ (2 ^ L b) ≤ 2 ^ X := h22Lb.trans (Nat.pow_le_pow_right (by omega) (by omega))
    calc (2 ^ L b + 1) * 2 ^ (2 ^ L b) ≤ 2 ^ X * 2 ^ X := Nat.mul_le_mul hA hB
      _ = 2 ^ (2 * X) := by rw [← Nat.pow_add, two_mul]
      _ ≤ 2 ^ Y := Nat.pow_le_pow_right (by omega) (by
          have : 2 * X ≤ (d₁ + d₂ + 2) * X := Nat.mul_le_mul_right X (by omega)
          omega)
  have ht4 : TΨ (b, 2 ^ (2 ^ L b)) ≤ 2 ^ Y := by
    have ht := h₂ (b, 2 ^ (2 ^ L b))
    have hA : c₂ ≤ 2 ^ c₂ := Nat.lt_two_pow_self.le
    have hB : ((encPair encB encUnary (b, 2 ^ (2 ^ L b))).length + 1) ^ d₂ ≤ (2 ^ X) ^ d₂ :=
      Nat.pow_le_pow_left hlen_pair d₂
    calc TΨ (b, 2 ^ (2 ^ L b))
        ≤ c₂ * ((encPair encB encUnary (b, 2 ^ (2 ^ L b))).length + 1) ^ d₂ := ht
      _ ≤ 2 ^ c₂ * (2 ^ X) ^ d₂ := Nat.mul_le_mul hA hB
      _ = 2 ^ (c₂ + d₂ * X) := by rw [← Nat.pow_mul, ← Nat.pow_add, Nat.mul_comm X d₂]
      _ ≤ 2 ^ Y := Nat.pow_le_pow_right (by omega) (by
          have : d₂ * X ≤ (d₁ + d₂ + 2) * X := Nat.mul_le_mul_right X (by omega)
          omega)
  have hY3 : Y + 3 ≤ 2 ^ h n := by
    let A := c₁ + c₂ + 3 + (d₁ + d₂ + 2) * (2 * n + 2)
    let B := d₁ + d₂ + 2
    have hsum : Y + 3 = A + B * E := by
      dsimp only [Y, X, A, B]; ring
    rw [hsum]
    calc A + B * E
        ≤ A * E + B * E := Nat.add_le_add_right (Nat.le_mul_of_pos_right A Nat.one_le_two_pow) _
      _ = (A + B) * E := (Nat.add_mul A B E).symm
      _ ≤ 2 ^ (A + B) * 2 ^ M := Nat.mul_le_mul_right E Nat.lt_two_pow_self.le
      _ = 2 ^ (A + B + M) := (Nat.pow_add 2 (A + B) M).symm
      _ = 2 ^ h n := by rfl
  have htotal : n + (TL b + (L b + 1) * 2 ^ L b + (2 ^ L b + 1) * 2 ^ (2 ^ L b)) +
      TΨ (b, 2 ^ (2 ^ L b)) ≤ 2 ^ (Y + 3) := by
    have h8 : 2 ^ (Y + 3) = 8 * 2 ^ Y := by rw [Nat.pow_add]; ring
    omega
  exact htotal.trans (Nat.pow_le_pow_right (by omega) hY3)

/-! ### `2EXPTIME ≤_p ASPACE(2 ^ n)` Simulation Bridge -/

/-- **Hardness bridge (`2EXPTIME ≤_p ASPACE(2 ^ n)`)**: every language `A ∈ TwoExpTime enc`
reduces in polynomial time to acceptance of a halting multi-tape alternating Turing machine
running in `O(2 ^ n)` work-tape space on binary inputs. -/
theorem exists_polyTime_aspace_two_pow_of_mem_TwoExpTime {α : Type} {enc : α ↪ List Bool}
    {A : Set α} (hA : A ∈ TwoExpTime enc) :
    ∃ (k : ℕ) (State : Type) (_ : Finite State) (atm : MultiTapeATM k Bool State)
      (c₁ c₂ : ℕ) (g : α → List Bool),
      ComputableInPolyTime g enc encBits ∧
      (∀ a, atm.toPTM.toNTM.RunsInSpace (g a) (c₁ * 2 ^ (g a).length + c₂)) ∧
      (∀ a, ∃ t, atm.toPTM.toNTM.RunsInTime (g a) t) ∧
      (∀ a, a ∈ A ↔ atm.Accepts (g a)) := by
  classical
  obtain ⟨k₀, hk₀⟩ := mem_TwoExpTime_iff.mp hA
  let k' := max k₀ 1
  let encP := encPair enc encUnary
  let B : Set (α × ℕ) := {p | p.1 ∈ A ∧ ((enc p.1).length + 1) ^ k' ≤ p.2}
  -- Step 1: polynomial-time padding map `f : α → α × ℕ` reducing `A` to `B`
  let lenEnc : α → ℕ := fun a => (enc a).length
  have hlenEnc : ComputableInPolyTime lenEnc enc encUnary :=
    ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.of_eq (encOut := encBits)
      fun _ => rfl)
  let padFn : α → ℕ := fun a => ((enc a).length + 1) ^ k'
  have hpadFn : ComputableInPolyTime padFn enc encUnary :=
    (ComputableInPolyTime.unary_pow k').comp (ComputableInPolyTime.unary_succ.comp hlenEnc)
  let f : α → α × ℕ := fun a => (a, padFn a)
  have hf_poly : ComputableInPolyTime f enc encP :=
    (ComputableInPolyTime.id').prod hpadFn
  have hf_red : ∀ a, a ∈ A ↔ f a ∈ B := fun a => by
    simp only [B, f, padFn, Set.mem_ofPred_eq, le_rfl, and_true]
  -- Step 2: `B ∈ DTIME encP (fun n => 2 ^ (2 * 2 ^ n))`
  let guard : α × ℕ → Bool := fun p => decide (((enc p.1).length + 1) ^ k' ≤ p.2)
  have hguard_poly : ComputableInPolyTime guard encP encBool :=
    ComputableInPolyTime.unary_le.comp
      ((hpadFn.comp (ComputableInPolyTime.fst enc encUnary)).prod
        (ComputableInPolyTime.snd enc encUnary))
  obtain ⟨Tg, Sg, hTg, _, hguardO⟩ := hguard_poly.exists_computableInO
  obtain ⟨cg, dg, hTg_le⟩ := hTg.exists_le
  have hA_ind := (computableInO_indicator_of_mem_DTIME hk₀).comp (ComputableInO.fst enc encUnary)
  have hdec := hguardO.ite hA_ind (ComputableInO.const (encIn := encP) (encMid := encBool) false)
  have hB_set : B = {p | (if guard p then indicator A p.1 else false) = true} := by
    ext p
    by_cases hg : ((enc p.1).length + 1) ^ k' ≤ p.2 <;> simp [B, guard, hg, indicator]
  have hB_dtime : B ∈ DTIME encP (fun n => 2 ^ (2 * 2 ^ n)) := by
    rw [hB_set]
    have hpoly_ev : ∀ᶠ n in Filter.atTop,
        cg * (n + 1) ^ dg + n + 2 ^ (2 ^ n) ≤ 2 ^ (2 * 2 ^ n) := by
      have h1 : ∀ᶠ n in Filter.atTop, cg * (n + 1) ^ dg + n ≤ 2 ^ n :=
        (PolynomiallyBounded.eventually_lt_two_pow
          (f := fun n => cg * (n + 1) ^ dg + n) (by fun_prop)).mono fun _ h => h.le
      filter_upwards [h1, Filter.eventually_ge_atTop 2] with n hn hn2
      have h2n : 2 ^ n ≤ 2 ^ (2 ^ n) := Nat.pow_le_pow_right (by omega) Nat.lt_two_pow_self.le
      have hmul : 2 * 2 ^ (2 ^ n) ≤ 2 ^ (2 * 2 ^ n) := by
        rw [two_mul (2 ^ n), Nat.pow_add]
        have hle : 2 ^ 1 ≤ 2 ^ (2 ^ n) := Nat.pow_le_pow_right (by omega) Nat.one_le_two_pow
        simpa only [pow_one] using Nat.mul_le_mul_right _ hle
      omega
    refine DTIME_mono_of_eventually_le hpoly_ev (setOf_mem_DTIME_of_computableInO hdec fun p => ?_)
    set N := (encP p).length
    have htg : Tg p ≤ cg * (N + 1) ^ dg := hTg_le p
    split_ifs with hg
    · have hg' : ((enc p.1).length + 1) ^ k' ≤ p.2 := of_decide_eq_true hg
      have hp2_le : p.2 ≤ N := by
        dsimp only [N, encP]
        rw [length_encPair, encUnary_apply, List.length_replicate]
        omega
      have hk_le : (enc p.1).length ^ k₀ ≤ N := by
        calc (enc p.1).length ^ k₀
            ≤ ((enc p.1).length + 1) ^ k₀ := Nat.pow_le_pow_left (Nat.le_succ _) k₀
          _ ≤ ((enc p.1).length + 1) ^ k' :=
              Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left k₀ 1)
          _ ≤ p.2 := hg'
          _ ≤ N := hp2_le
      have hpow : 2 ^ (2 ^ (enc p.1).length ^ k₀) ≤ 2 ^ (2 ^ N) :=
        Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) hk_le)
      omega
    · have := Nat.one_le_two_pow (n := 2 ^ N)
      omega
  -- Step 3: apply `DTIME(2 ^ (2 * 2 ^ n)) ⊆ ASPACE(2 ^ n)`
  have hB_aspace : B ∈ ASPACE encP (2 ^ ·) :=
    DTIME_two_pow_mul_subset_ASPACE_of_spaceConstructible spaceConstructible_two_pow
      (fun n => (Nat.log2_le_self n).trans Nat.lt_two_pow_self.le) 2 hB_dtime
  obtain ⟨k, State, hfin, atm, c₁, c₂, hdec_space, hdec_halt⟩ := hB_aspace
  let g : α → List Bool := fun a => encP (f a)
  have hg_poly : ComputableInPolyTime g enc encBits :=
    (ComputableInPolyTime.of_eq (encIn := encP) (encOut := encBits) fun _ => rfl).comp hf_poly
  refine ⟨k, State, hfin, atm, c₁, c₂, g, hg_poly,
    fun a => (hdec_space (f a)).1, fun a => hdec_halt (f a), fun a => ?_⟩
  exact (hf_red a).trans (hdec_space (f a)).2

end Papers.arxiv_2207_09707
