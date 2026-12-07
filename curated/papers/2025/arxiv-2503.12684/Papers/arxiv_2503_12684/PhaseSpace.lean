module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel J. Rosenkrantz, Madhav V. Marathe,
   Zirou Qiu, S. S. Ravi, Richard E. Stearns, "On Some Fundamental Problems for Multi-Agent
   Systems Over Multilayer Networks", arXiv:2503.12684, https://arxiv.org/abs/2503.12684.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_12684.Defs
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Phase Space Properties of Multilayer Synchronous Dynamical Systems

Formalizes Section 3 (`phase.tex`) of Rosenkrantz–Marathe–Qiu–Ravi–Stearns (`arXiv:2503.12684`):

* `Papers.arxiv_2503_12684.exists_twoLayer_unaryCycle`: Theorem 3.1 (`thm:unary-cycles`) — for
  every `n ≥ 1`, a 2-layer threshold/`XOR` MSyDS on `n` nodes whose phase space has a unique
  cycle, of length `n + 1`, with every transient of length 1.
* `Papers.arxiv_2503_12684.primorialUnion_hasCycle`: the disjoint primorial-union construction
  `Σ_q` from the proof of Theorem 3.2 (`phase.tex:58-81`), with `∑_{j < q} (p_j - 1)` nodes and a
  cycle of length `∏_{j < q} p_j`, together with `primorialUnion_subexponential` documenting its
  `2^{o(N_q)}` growth relative to node count `N_q`.
* `Papers.arxiv_2503_12684.exists_twoLayer_exponential_cycle`: Theorem 3.2
  (`thm:two_layers_exponential_cycles`) — for every `n ≥ 12`, a 2-layer threshold/`XOR` MSyDS on
  `n` nodes whose phase space contains a simple cycle of length at least `2 ^ (n / 12)` (hence a
  truly exponential `2^{Ω(n)}` cycle and simple path).
* `Papers.arxiv_2503_12684.exists_singleCycle_twoPow`: Theorem 3.3 (`thm:exponential-cycles`) —
  for every `n ≥ 2`, a `(2n - 1)`-layer MSyDS on `n` nodes with threshold local functions and
  symmetric master functions whose entire phase space is a single simple cycle of length `2 ^ n`.
-/

public section

namespace Papers.arxiv_2503_12684

/-! ### Helper: binary representation and bit-level increment -/

/-- Binary encoding of a natural number `x` as a configuration on `Fin n`, with node `0` as the
least significant bit (`phase.tex:97-98`). -/
def bitsOfNat (n x : ℕ) : Config (Fin n) :=
  fun i ↦ x.testBit i.val

/-- Carry predicate for binary increment: bit `j` flips when adding `1` to `x` iff all lower bits
`0, ..., j - 1` of `x` are `true`. -/
def carryBit (x j : ℕ) : Bool :=
  decide (∀ i < j, x.testBit i = true)

private theorem testBit_succ_eq_xor_carryBit (x j : ℕ) :
    (x + 1).testBit j = xor (x.testBit j) (carryBit x j) := by
  induction j generalizing x with
  | zero =>
    have h0 : carryBit x 0 = true := by simp [carryBit]
    rw [h0, Bool.xor_true, Nat.testBit_zero, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one x with h | h
    · have h1 : (x + 1) % 2 = 1 := by omega
      simp [h, h1]
    · have h1 : (x + 1) % 2 = 0 := by omega
      simp [h, h1]
  | succ j ih =>
    rcases Nat.mod_two_eq_zero_or_one x with h0 | h1
    · have hhalf : (x + 1) / 2 = x / 2 := by omega
      have htb_lhs : (x + 1).testBit (j + 1) = (x / 2).testBit j := by
        rw [Nat.testBit_succ, hhalf]
      have htb_rhs : x.testBit (j + 1) = (x / 2).testBit j := Nat.testBit_succ x j
      have hcarry : carryBit x (j + 1) = false := by
        apply Bool.eq_false_iff.mpr
        intro hc
        rw [carryBit, decide_eq_true_eq] at hc
        have hzero := hc 0 (Nat.zero_lt_succ j)
        simp [Nat.testBit_zero, h0] at hzero
      rw [htb_lhs, htb_rhs, hcarry, Bool.xor_false]
    · have hhalf : (x + 1) / 2 = x / 2 + 1 := by omega
      have htb_lhs : (x + 1).testBit (j + 1) = (x / 2 + 1).testBit j := by
        rw [Nat.testBit_succ, hhalf]
      have htb_rhs : x.testBit (j + 1) = (x / 2).testBit j := Nat.testBit_succ x j
      have hcarry : carryBit x (j + 1) = carryBit (x / 2) j := by
        apply Bool.eq_iff_iff.mpr
        simp only [carryBit, decide_eq_true_eq]
        constructor
        · intro h i hi
          have := h (i + 1) (Nat.succ_lt_succ hi)
          rwa [Nat.testBit_succ] at this
        · intro h i hi
          cases i with
          | zero => simp [Nat.testBit_zero, h1]
          | succ k =>
            rw [Nat.testBit_succ]
            exact h k (Nat.lt_of_succ_lt_succ hi)
      rw [htb_lhs, htb_rhs, hcarry, ih (x / 2)]

private theorem bitsOfNat_mod_two_pow (n x : ℕ) :
    bitsOfNat n (x % 2 ^ n) = bitsOfNat n x := by
  funext i
  simp [bitsOfNat, Nat.testBit_mod_two_pow, i.isLt]

private theorem bitsOfNat_injective_mod (n : ℕ) {x y : ℕ}
    (hx : x < 2 ^ n) (hy : y < 2 ^ n) (h : bitsOfNat n x = bitsOfNat n y) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · exact congrFun h ⟨i, hi⟩
  · have hlt_x : x < 2 ^ i := lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega))
    have hlt_y : y < 2 ^ i := lt_of_lt_of_le hy (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.testBit_lt_two_pow hlt_x, Nat.testBit_lt_two_pow hlt_y]

/-! ### Theorem 3.1: 2-layer unary cycle of length `n + 1` with length-1 transients -/

/-- The 2-layer MSyDS `S_n` on `Fin n` from Theorem 3.1 (`phase.tex:28-32`): complete graphs in
both layers, thresholds `n` in layer 0 and `i` in layer 1, and `XOR` master functions. -/
noncomputable def unaryCycleSystem (n : ℕ) : MSyDS (Fin n) 2 :=
  MSyDS.ofThreshold
    (fun _ ↦ ⊤)
    (fun l i ↦ if l = 0 then n else i.val)
    (fun _ ↦ xorMaster 2)

/-- The `n + 1` cycle configurations `C_j` (`0 ≤ j ≤ n`) of `unaryCycleSystem n`: node `i` is
`true` iff `i < j` (`phase.tex:35-37`). -/
def unaryCycleConfig (n : ℕ) (j : Fin (n + 1)) : Config (Fin n) :=
  fun i ↦ decide (i.val < j.val)

private theorem hammingWeight_unaryCycleConfig (n : ℕ) (j : Fin (n + 1)) :
    hammingWeight (unaryCycleConfig n j) = j.val := by
  rw [hammingWeight_eq_card_filter]
  have hbij : (Finset.univ.filter fun i : Fin n ↦ unaryCycleConfig n j i = true).card =
      (Finset.range j.val).card := by
    refine Finset.card_bij (fun i _ ↦ i.val) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, unaryCycleConfig,
        decide_eq_true_eq] at hi
      exact Finset.mem_range.mpr hi
    · intro i₁ _ i₂ _ h
      exact Fin.ext h
    · intro m hm
      rw [Finset.mem_range] at hm
      refine ⟨⟨m, by omega⟩, ?_, rfl⟩
      simp [unaryCycleConfig, hm]
  rw [hbij, Finset.card_range]

private theorem unaryCycleSystem_step_eq (n : ℕ) (C : Config (Fin n)) :
    (unaryCycleSystem n).step C =
      unaryCycleConfig n ⟨(hammingWeight C + 1) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ := by
  have hle : hammingWeight C ≤ n := by
    rw [hammingWeight_eq_card_filter]
    simpa [Fintype.card_fin] using (Finset.card_filter_le (Finset.univ : Finset (Fin n))
      fun u ↦ C u = true)
  funext i
  rw [unaryCycleSystem, MSyDS.ofThreshold_step, xorMaster_two]
  have h1ne : (1 : Fin 2) ≠ 0 := by decide
  simp only [↓reduceIte, h1ne, thresholdFn_eq_decide, closedNbrCount_top, unaryCycleConfig]
  by_cases hfull : hammingWeight C = n
  · simp [hfull, le_of_lt i.isLt]
  · have hmod : (hammingWeight C + 1) % (n + 1) = hammingWeight C + 1 :=
      Nat.mod_eq_of_lt (by omega)
    have hnot : ¬(n ≤ hammingWeight C) := by omega
    simp only [hnot, decide_false, Bool.false_xor, hmod]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    omega

private theorem unaryCycleConfig_injective (n : ℕ) :
    Function.Injective (unaryCycleConfig n) := by
  intro j₁ j₂ h
  have hw := congrArg hammingWeight h
  rw [hammingWeight_unaryCycleConfig, hammingWeight_unaryCycleConfig] at hw
  exact Fin.ext hw

private theorem unaryCycleSystem_isCycle (n : ℕ) :
    (unaryCycleSystem n).IsCycle (n + 1) (unaryCycleConfig n) := by
  rw [MSyDS.isCycle_iff]
  refine ⟨Nat.succ_pos n, unaryCycleConfig_injective n, fun j ↦ ?_⟩
  rw [unaryCycleSystem_step_eq, hammingWeight_unaryCycleConfig]

/-- **Theorem 3.1** (`thm:unary-cycles`, `phase.tex:16-24`): For every `n ≥ 1`, there is a 2-layer
MSyDS `S_n` on `n` nodes with threshold local functions and `XOR` (hence symmetric) master
functions whose phase space contains a unique cycle, of length `n + 1`, and every transient has
length 1 (every configuration outside the cycle has no predecessor and transitions directly onto
the cycle in 1 step). -/
theorem exists_twoLayer_unaryCycle (n : ℕ) (_hn : 1 ≤ n) :
    ∃ (S : MSyDS (Fin n) 2) (γ : Fin (n + 1) → Config (Fin n)),
      S.AllThresholdLocal ∧
      S.AllXorMaster ∧
      S.AllSymmetricMaster ∧
      S.IsCycle (n + 1) γ ∧
      (∀ (L : ℕ) (δ : Fin L → Config (Fin n)),
        S.IsCycle L δ → L = n + 1 ∧ Set.range δ = Set.range γ) ∧
      (∀ C : Config (Fin n), C ∉ Set.range γ →
        S.step C ∈ Set.range γ ∧ ∀ C₀ : Config (Fin n), S.step C₀ ≠ C) := by
  refine ⟨unaryCycleSystem n, unaryCycleConfig n,
    MSyDS.ofThreshold_allThresholdLocal _ _ _,
    (MSyDS.allXorMaster_iff _).mpr fun _ ↦ MSyDS.ofThreshold_masterFn _ _ _ _,
    ((MSyDS.allXorMaster_iff _).mpr fun _ ↦ MSyDS.ofThreshold_masterFn _ _ _ _).allSymmetricMaster,
    unaryCycleSystem_isCycle n,
    ?_, ?_⟩
  · -- Uniqueness of the cycle
    intro L δ hδ
    have hcycle := unaryCycleSystem_isCycle n
    have hrange_sub : Set.range δ ⊆ Set.range (unaryCycleConfig n) := by
      rintro C ⟨i, rfl⟩
      have hL : 0 < L := ((MSyDS.isCycle_iff _ _ _).mp hδ).1
      let prev : Fin L := ⟨(i.val + L - 1) % L, Nat.mod_lt _ hL⟩
      have hstep_prev : (unaryCycleSystem n).step (δ prev) = δ i := by
        have h := ((MSyDS.isCycle_iff _ _ _).mp hδ).2.2 prev
        rw [h]
        congr 1
        ext
        dsimp only [prev]
        rw [Nat.mod_add_mod]
        have : i.val + L - 1 + 1 = i.val + L := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
      rw [← hstep_prev, unaryCycleSystem_step_eq]
      exact ⟨_, rfl⟩
    have hL : 0 < L := ((MSyDS.isCycle_iff _ _ _).mp hδ).1
    obtain ⟨j₀, hj₀⟩ : δ ⟨0, hL⟩ ∈ Set.range (unaryCycleConfig n) :=
      hrange_sub ⟨⟨0, hL⟩, rfl⟩
    have hiter : ∀ m : ℕ,
        δ ⟨m % L, Nat.mod_lt _ hL⟩ =
          unaryCycleConfig n ⟨(j₀.val + m) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ := by
      intro m
      have h1 := hδ.iterate_step m ⟨0, hL⟩
      have h2 := hcycle.iterate_step m j₀
      simp only [Nat.zero_add] at h1
      rw [← h1, ← hj₀, h2]
    have hL_eq : L = n + 1 := by
      have hle : L ≤ n + 1 := by
        by_contra hgt
        push Not at hgt
        have hEq := hiter (n + 1)
        have hEq0 := hiter 0
        have hfin_mod :
            (⟨(j₀.val + (n + 1)) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ : Fin (n + 1)) =
            ⟨(j₀.val + 0) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ := by
          ext; simp
        rw [hfin_mod, ← hEq0] at hEq
        have hfin := ((MSyDS.isCycle_iff _ _ _).mp hδ).2.1 hEq
        have hval := congrArg Fin.val hfin
        simp only [Nat.mod_eq_of_lt hgt, Nat.zero_mod] at hval
        omega
      have hge : n + 1 ≤ L := by
        have hEq := hiter L
        have hEq0 := hiter 0
        have hfin_L : (⟨L % L, Nat.mod_lt _ hL⟩ : Fin L) = ⟨0 % L, Nat.mod_lt _ hL⟩ := by
          ext; simp
        rw [hfin_L, hEq0] at hEq
        have hfin := unaryCycleConfig_injective n hEq
        have hval := congrArg Fin.val hfin
        dsimp only at hval
        rw [Nat.add_zero, Nat.mod_eq_of_lt j₀.isLt] at hval
        by_contra hlt
        push Not at hlt
        by_cases hsum : j₀.val + L < n + 1
        · rw [Nat.mod_eq_of_lt hsum] at hval
          omega
        · have hsub : (j₀.val + L) % (n + 1) = j₀.val + L - (n + 1) := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hsub] at hval
          omega
      omega
    refine ⟨hL_eq, Set.Subset.antisymm hrange_sub ?_⟩
    rintro C ⟨j, rfl⟩
    let m := (j.val + (n + 1) - j₀.val) % (n + 1)
    refine ⟨⟨m % L, Nat.mod_lt _ hL⟩, ?_⟩
    rw [hiter m]
    congr 1
    ext
    dsimp only [m]
    rw [Nat.add_mod_mod]
    have hsum : j₀.val + (j.val + (n + 1) - j₀.val) = j.val + (n + 1) := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
  · -- Transients have length 1
    intro C hC
    refine ⟨?_, ?_⟩
    · rw [unaryCycleSystem_step_eq]
      exact ⟨_, rfl⟩
    · intro C₀ hstep
      rw [unaryCycleSystem_step_eq] at hstep
      exact hC ⟨_, hstep⟩

/-! ### Theorem 3.2 (Part A): The paper's disjoint primorial union construction `Σ_q` -/

/-- The `j`-th prime (0-indexed: `nthPrime 0 = 2`, `nthPrime 1 = 3`, ...). -/
noncomputable def nthPrime (j : ℕ) : ℕ := Nat.nth Nat.Prime j

private theorem infinite_primes : {p : ℕ | p.Prime}.Infinite :=
  Set.infinite_of_forall_exists_gt fun n ↦ by
    obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (n + 1)
    exact ⟨p, hprime, by omega⟩

private theorem nthPrime_prime (j : ℕ) : (nthPrime j).Prime :=
  Nat.nth_mem_of_infinite infinite_primes j

private theorem nthPrime_strictMono : StrictMono nthPrime :=
  Nat.nth_strictMono infinite_primes

private theorem two_le_nthPrime (j : ℕ) : 2 ≤ nthPrime j :=
  (nthPrime_prime j).two_le

private theorem add_two_le_nthPrime (j : ℕ) : j + 2 ≤ nthPrime j := by
  induction j with
  | zero => exact two_le_nthPrime 0
  | succ j ih =>
    have hlt : nthPrime j < nthPrime (j + 1) := nthPrime_strictMono (Nat.lt_succ_self j)
    omega

/-- Node type for the primorial union MSyDS `Σ_q` (`phase.tex:59-68`): disjoint union of the node
sets of `S_{p_j - 1}` for `0 ≤ j < q`. -/
abbrev PrimorialNode (q : ℕ) : Type := Σ j : Fin q, Fin (nthPrime j - 1)

/-- The disjoint union of complete graphs on `PrimorialNode q`. -/
def primorialGraph (q : ℕ) : SimpleGraph (PrimorialNode q) where
  Adj u v := u.1 = v.1 ∧ u ≠ v
  symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨fun _ ⟨_, h⟩ ↦ h rfl⟩

/-- The 2-layer MSyDS `Σ_q` constructed in the proof of Theorem 3.2 (`phase.tex:59-68`). -/
noncomputable def primorialUnionSystem (q : ℕ) : MSyDS (PrimorialNode q) 2 :=
  MSyDS.ofThreshold
    (fun _ ↦ primorialGraph q)
    (fun l u ↦ if l = 0 then nthPrime u.1 - 1 else u.2.val)
    (fun _ ↦ xorMaster 2)

/-- The cycle configurations on `Σ_q` indexed by `t ∈ Fin (∏_{j < q} p_j)`. -/
noncomputable def primorialCycleConfig (q : ℕ)
    (t : Fin (∏ j : Fin q, nthPrime j)) : Config (PrimorialNode q) :=
  fun u ↦ unaryCycleConfig (nthPrime u.1 - 1)
    ⟨t.val % nthPrime u.1, by
      have hp := two_le_nthPrime u.1
      have hlt := Nat.mod_lt t.val (by omega : 0 < nthPrime u.1)
      omega⟩ u.2

private theorem closedNbr_primorial (q : ℕ) (u : PrimorialNode q) :
    closedNbr (primorialGraph q) u =
      (Finset.univ : Finset (Fin (nthPrime u.1 - 1))).map
        ⟨fun i ↦ ⟨u.1, i⟩, fun _ _ h ↦ by injection h⟩ := by
  ext v
  simp only [mem_closedNbr, primorialGraph, Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro (rfl | ⟨h1, _⟩)
    · exact ⟨v.2, rfl⟩
    · rcases v with ⟨j, idx⟩
      dsimp only at h1
      subst h1
      exact ⟨idx, rfl⟩
  · rintro ⟨i, rfl⟩
    by_cases h : (⟨u.1, i⟩ : PrimorialNode q) = u
    · exact Or.inl h
    · exact Or.inr ⟨rfl, Ne.symm h⟩

private theorem closedNbrCount_primorial (q : ℕ) (C : Config (PrimorialNode q))
    (u : PrimorialNode q) :
    closedNbrCount (primorialGraph q) C u =
      hammingWeight (fun i : Fin (nthPrime u.1 - 1) ↦ C ⟨u.1, i⟩) := by
  rw [closedNbrCount_eq_card_filter, hammingWeight_eq_card_filter, closedNbr_primorial,
    Finset.filter_map, Finset.card_map]
  rfl

private theorem primorialUnion_step_component (q : ℕ) (C : Config (PrimorialNode q))
    (u : PrimorialNode q) :
    (primorialUnionSystem q).step C u =
      (unaryCycleSystem (nthPrime u.1 - 1)).step (fun i ↦ C ⟨u.1, i⟩) u.2 := by
  rw [primorialUnionSystem, unaryCycleSystem, MSyDS.ofThreshold_step, MSyDS.ofThreshold_step,
    xorMaster_two, xorMaster_two]
  have h1ne : (1 : Fin 2) ≠ 0 := by decide
  simp only [↓reduceIte, h1ne, thresholdFn_eq_decide, closedNbrCount_top, closedNbrCount_primorial]

private theorem finset_prod_pos {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, 0 < f i) : 0 < ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact Nat.mul_pos (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem primorial_prod_pos (q : ℕ) : 0 < ∏ j : Fin q, nthPrime j :=
  finset_prod_pos Finset.univ (fun j : Fin q ↦ nthPrime j) fun j _ ↦ by
    have := two_le_nthPrime j; omega

private theorem dvd_of_forall_prime_dvd {q : ℕ} {d : ℕ}
    (h : ∀ j : Fin q, nthPrime j ∣ d) : (∏ j : Fin q, nthPrime j) ∣ d := by
  classical
  have hgen : ∀ s : Finset (Fin q), (∏ j ∈ s, nthPrime j) ∣ d := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have hcop : Nat.Coprime (nthPrime a) (∏ j ∈ s, nthPrime j) := by
        apply Nat.Coprime.prod_right
        intro j hj
        have hne : nthPrime a ≠ nthPrime j := fun heq ↦
          ha (Fin.ext (nthPrime_strictMono.injective heq) ▸ hj)
        exact (Nat.coprime_primes (nthPrime_prime a) (nthPrime_prime j)).mpr hne
      exact hcop.mul_dvd_of_dvd_of_dvd (h a) ih
  exact hgen Finset.univ

/-- Exact node count and cycle length of the primorial union `Σ_q` (`phase.tex:59-73`). -/
theorem primorialUnion_hasCycle (q : ℕ) :
    (primorialUnionSystem q).AllThresholdLocal ∧
    (primorialUnionSystem q).AllXorMaster ∧
    Fintype.card (PrimorialNode q) = ∑ j : Fin q, (nthPrime j - 1) ∧
    (primorialUnionSystem q).IsCycle (∏ j : Fin q, nthPrime j) (primorialCycleConfig q) := by
  refine ⟨MSyDS.ofThreshold_allThresholdLocal _ _ _,
    (MSyDS.allXorMaster_iff _).mpr fun _ ↦ MSyDS.ofThreshold_masterFn _ _ _ _,
    by simp [Fintype.card_sigma], ?_⟩
  rw [MSyDS.isCycle_iff]
  refine ⟨primorial_prod_pos q, ?_, ?_⟩
  · -- Injectivity via pairwise coprimality of distinct primes
    intro t₁ t₂ heq
    have hmod_eq : ∀ j : Fin q, t₁.val % nthPrime j = t₂.val % nthPrime j := by
      intro j
      have hcomp : unaryCycleConfig (nthPrime j - 1)
          ⟨t₁.val % nthPrime j, by
            have hp := two_le_nthPrime j
            have hlt := Nat.mod_lt t₁.val (by omega : 0 < nthPrime j)
            omega⟩ =
          unaryCycleConfig (nthPrime j - 1)
          ⟨t₂.val % nthPrime j, by
            have hp := two_le_nthPrime j
            have hlt := Nat.mod_lt t₂.val (by omega : 0 < nthPrime j)
            omega⟩ := funext fun i ↦ congrFun heq ⟨j, i⟩
      exact congrArg Fin.val (unaryCycleConfig_injective _ hcomp)
    rcases le_total t₁.val t₂.val with hle | hle
    · have hdvd : ∀ j : Fin q, nthPrime j ∣ t₂.val - t₁.val := fun j ↦
        (Nat.modEq_iff_dvd' hle).mp (hmod_eq j)
      have hprod := dvd_of_forall_prime_dvd hdvd
      have hzero : t₂.val - t₁.val = 0 :=
        Nat.eq_zero_of_dvd_of_lt hprod (by omega)
      exact Fin.ext (by omega)
    · have hdvd : ∀ j : Fin q, nthPrime j ∣ t₁.val - t₂.val := fun j ↦
        (Nat.modEq_iff_dvd' hle).mp (hmod_eq j).symm
      have hprod := dvd_of_forall_prime_dvd hdvd
      have hzero : t₁.val - t₂.val = 0 :=
        Nat.eq_zero_of_dvd_of_lt hprod (by omega)
      exact Fin.ext (by omega)
  · -- Step advances `t` by 1 modulo `∏ p_j`
    intro t
    funext u
    rw [primorialUnion_step_component]
    have hstep := unaryCycleSystem_step_eq (nthPrime u.1 - 1)
      (fun i ↦ primorialCycleConfig q t ⟨u.1, i⟩)
    have hcfg : (fun i ↦ primorialCycleConfig q t ⟨u.1, i⟩) =
        unaryCycleConfig (nthPrime u.1 - 1)
          ⟨t.val % nthPrime u.1, by
            have hp := two_le_nthPrime u.1
            have hlt := Nat.mod_lt t.val (by omega : 0 < nthPrime u.1)
            omega⟩ := rfl
    rw [hstep, hcfg, hammingWeight_unaryCycleConfig]
    simp only [primorialCycleConfig, unaryCycleConfig]
    have hp : 2 ≤ nthPrime u.1 := two_le_nthPrime u.1
    have hp_eq : nthPrime u.1 - 1 + 1 = nthPrime u.1 := by omega
    have hdvd : nthPrime u.1 ∣ ∏ j : Fin q, nthPrime j :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ u.1)
    have hmod : (t.val + 1) % (∏ j : Fin q, nthPrime j) % nthPrime u.1 =
        (t.val % nthPrime u.1 + 1) % (nthPrime u.1 - 1 + 1) := by
      rw [hp_eq, Nat.mod_mod_of_dvd _ hdvd, Nat.mod_add_mod]
    exact congrArg (fun x ↦ decide (u.2.val < x)) hmod.symm

private theorem pow_le_two_pow_sub_one (K : ℕ) :
    ∃ M : ℕ, ∀ n : ℕ, M ≤ n → n ^ K ≤ 2 ^ (n - 1) := by
  induction K with
  | zero =>
    exact ⟨1, fun n _ ↦ by simpa using Nat.one_le_two_pow (n := n - 1)⟩
  | succ K _ =>
    have hlin : ∀ c : ℕ, 1 ≤ c → ∃ M : ℕ, ∀ n : ℕ, M ≤ n → n ≤ 2 ^ ((n - 1) / c) := by
      intro c hc
      have hpow : ∀ m : ℕ, 2 * c + 2 ≤ m → c * (m + 1) + 1 ≤ 2 ^ m := by
        intro m hm
        induction m with
        | zero => omega
        | succ m ih' =>
          by_cases hbase : 2 * c + 2 ≤ m
          · have h1 := ih' hbase
            have h2 : c ≤ c * (m + 1) + 1 := by
              calc c = c * 1 := (Nat.mul_one c).symm
                _ ≤ c * (m + 1) := Nat.mul_le_mul_left c (by omega)
                _ ≤ c * (m + 1) + 1 := Nat.le_succ _
            have h3 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ, Nat.mul_two]
            have h4 : c * (m + 1 + 1) + 1 = (c * (m + 1) + 1) + c := by ring
            omega
          · have hmeq : m + 1 = 2 * c + 2 := by omega
            rw [hmeq]
            have hquad : ∀ t : ℕ, 1 ≤ t → t * (2 * t + 3) + 1 ≤ 2 ^ (2 * t + 2) := by
              intro t ht
              induction t with
              | zero => omega
              | succ t iht =>
                by_cases ht0 : t = 0
                · subst ht0; decide
                · have hprev := iht (by omega)
                  have hpow4 : 2 ^ (2 * (t + 1) + 2) = 4 * 2 ^ (2 * t + 2) := by
                    have : 2 * (t + 1) + 2 = (2 * t + 2) + 2 := by omega
                    rw [this, Nat.pow_add]
                    ring
                  have ht2 : 1 ≤ t * t := Nat.mul_pos (by omega) (by omega)
                  have hbound : (t + 1) * (2 * (t + 1) + 3) + 1 ≤
                      4 * (t * (2 * t + 3) + 1) := by
                    have h1 : (t + 1) * (2 * (t + 1) + 3) + 1 = 2 * (t * t) + 7 * t + 6 := by ring
                    have h2 : 4 * (t * (2 * t + 3) + 1) = 8 * (t * t) + 12 * t + 4 := by ring
                    omega
                  omega
            exact hquad c hc
      refine ⟨c * (2 * c + 2) + 1, fun n hn ↦ ?_⟩
      have hm : 2 * c + 2 ≤ (n - 1) / c := by
        rw [Nat.le_div_iff_mul_le (by omega), Nat.mul_comm]
        omega
      have h1 := hpow ((n - 1) / c) hm
      have h2 : n ≤ c * ((n - 1) / c + 1) + 1 := by
        have hrem := Nat.div_add_mod (n - 1) c
        have hlt := Nat.mod_lt (n - 1) (by omega : 0 < c)
        rw [Nat.mul_add, Nat.mul_one]
        omega
      exact h2.trans h1
    obtain ⟨M, hM⟩ := hlin (K + 1) (Nat.succ_pos K)
    refine ⟨M, fun n hn ↦ ?_⟩
    have h1 := hM n hn
    calc n ^ (K + 1) ≤ (2 ^ ((n - 1) / (K + 1))) ^ (K + 1) := Nat.pow_le_pow_left h1 (K + 1)
      _ = 2 ^ ((n - 1) / (K + 1) * (K + 1)) := (Nat.pow_mul 2 _ _).symm
      _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by omega) (Nat.div_mul_le_self (n - 1) (K + 1))

/-- **Formalization note on the primorial union `Σ_q` (`phase.tex:72-80`)**: The cycle length
`L_q = ∏_{j < q} p_j` of `Σ_q` grows subexponentially (`2^{o(N_q)}`) in its node count
`N_q = ∑_{j < q} (p_j - 1)`: for every integer exponent `K ≥ 1`, there exists `Q` such that for
all `q ≥ Q`, `L_q ^ K < 2 ^ N_q` (i.e., `L_q < (2 ^ (1 / K)) ^ N_q`). -/
theorem primorialUnion_subexponential (K : ℕ) (hK : 1 ≤ K) :
    ∃ Q : ℕ, ∀ q : ℕ, Q ≤ q →
      (∏ j : Fin q, nthPrime j) ^ K < 2 ^ (∑ j : Fin q, (nthPrime j - 1)) := by
  obtain ⟨M, hM⟩ := pow_le_two_pow_sub_one (2 * K)
  let M' := max M 4
  let C : ℕ := (∏ j : Fin M', nthPrime j) ^ K
  refine ⟨M' + C + 1, fun q hq ↦ ?_⟩
  have hsplit_prod :
      (∏ j : Fin q, nthPrime j) ^ K =
        (∏ j ∈ (Finset.univ : Finset (Fin q)).filter (fun j ↦ j.val < M'), nthPrime j) ^ K *
        (∏ j ∈ (Finset.univ : Finset (Fin q)).filter (fun j ↦ ¬(j.val < M')), nthPrime j) ^ K := by
    rw [← Nat.mul_pow, Finset.prod_filter_mul_prod_filter_not]
  have hsplit_sum :
      2 ^ (∑ j : Fin q, (nthPrime j - 1)) =
        2 ^ (∑ j ∈ (Finset.univ : Finset (Fin q)).filter (fun j ↦ j.val < M'), (nthPrime j - 1)) *
        2 ^ (∑ j ∈ (Finset.univ : Finset (Fin q)).filter (fun j ↦ ¬(j.val < M')),
          (nthPrime j - 1)) := by
    rw [← Nat.pow_add, Finset.sum_filter_add_sum_filter_not]
  have hsmall_eq :
      (∏ j ∈ (Finset.univ : Finset (Fin q)).filter (fun j ↦ j.val < M'), nthPrime j) =
        ∏ j : Fin M', nthPrime j := by
    refine Finset.prod_bij (fun j hj ↦ (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin M'))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ b _ h ↦ Fin.ext (congrArg (Fin.val : Fin M' → ℕ) h))
      (fun b _ ↦ ⟨⟨b.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  have hlarge_pt : ∀ j : Fin q, ¬(j.val < M') →
      2 * (nthPrime j) ^ K ≤ 2 ^ (nthPrime j - 1) := by
    intro j hj
    have hpM : M ≤ nthPrime j := by have := add_two_le_nthPrime j.val; omega
    have hp2 : 2 ≤ nthPrime j := two_le_nthPrime j.val
    have hpow := hM (nthPrime j) hpM
    have h2le : 2 * (nthPrime j) ^ K ≤ (nthPrime j) ^ (2 * K) := by
      have hK1 : 2 ≤ (nthPrime j) ^ K := by
        calc 2 ≤ nthPrime j := hp2
          _ = (nthPrime j) ^ 1 := (Nat.pow_one _).symm
          _ ≤ (nthPrime j) ^ K := Nat.pow_le_pow_right (by omega) hK
      calc 2 * (nthPrime j) ^ K ≤ (nthPrime j) ^ K * (nthPrime j) ^ K :=
            Nat.mul_le_mul_right _ hK1
        _ = (nthPrime j) ^ (K + K) := (Nat.pow_add _ _ _).symm
        _ = (nthPrime j) ^ (2 * K) := by rw [Nat.two_mul]
    exact h2le.trans hpow
  let Slarge : Finset (Fin q) := (Finset.univ : Finset (Fin q)).filter fun j ↦ ¬(j.val < M')
  have hlarge_prod :
      2 ^ Slarge.card * (∏ j ∈ Slarge, nthPrime j) ^ K ≤
        2 ^ (∑ j ∈ Slarge, (nthPrime j - 1)) := by
    rw [← Finset.prod_pow, ← Finset.prod_const, ← Finset.prod_mul_distrib,
      ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod fun j hj ↦ hlarge_pt j (Finset.mem_filter.mp hj).2
  have hcard_large : C + 1 ≤ Slarge.card := by
    have hsub : ((Finset.univ : Finset (Fin q)).filter fun j ↦ j.val < M').card + Slarge.card =
        (Finset.univ : Finset (Fin q)).card :=
      Finset.card_filter_add_card_filter_not _
    have hsmall_card :
        ((Finset.univ : Finset (Fin q)).filter fun j ↦ j.val < M').card = M' := by
      have h := Finset.card_bij
        (s := (Finset.univ : Finset (Fin q)).filter fun j ↦ j.val < M')
        (t := (Finset.univ : Finset (Fin M')))
        (fun j hj ↦ (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin M'))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun a _ b _ h ↦ Fin.ext (congrArg (Fin.val : Fin M' → ℕ) h))
        (fun b _ ↦ ⟨⟨b.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩, rfl⟩)
      simpa [Fintype.card_fin] using h
    simp only [Finset.card_univ, Fintype.card_fin, hsmall_card] at hsub
    omega
  have hC_lt : C < 2 ^ Slarge.card := by
    calc C < C + 1 := Nat.lt_succ_self C
      _ ≤ Slarge.card := hcard_large
      _ < 2 ^ Slarge.card := Nat.lt_two_pow_self
  have hpos_large : 0 < (∏ j ∈ Slarge, nthPrime j) ^ K :=
    Nat.pow_pos (finset_prod_pos Slarge (fun j : Fin q ↦ nthPrime j) fun j _ ↦ by
      have := two_le_nthPrime j; omega)
  have hpos_small : 1 ≤ 2 ^ (∑ j ∈ (Finset.univ : Finset (Fin q)).filter (fun j ↦ j.val < M'),
      (nthPrime j - 1)) := Nat.one_le_two_pow
  rw [hsplit_prod, hsplit_sum, hsmall_eq]
  calc C * (∏ j ∈ Slarge, nthPrime j) ^ K
      < 2 ^ Slarge.card * (∏ j ∈ Slarge, nthPrime j) ^ K :=
        Nat.mul_lt_mul_of_pos_right hC_lt hpos_large
    _ ≤ 2 ^ (∑ j ∈ Slarge, (nthPrime j - 1)) := hlarge_prod
    _ = 1 * 2 ^ (∑ j ∈ Slarge, (nthPrime j - 1)) := (Nat.one_mul _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ hpos_small

/-! ### Theorem 3.2 (Part B): Strongly exponential cycles in 2-layer threshold/`XOR` MSyDSs -/

/-- The 6 logical roles in our 4-stage bipartite 2-copy binary counter construction. -/
inductive CounterRole
  /-- Stage A (`Even`): holds current `m`-bit counter value. -/
  | stageA
  /-- Stage B (`Odd`): copies stage A bits. -/
  | stageB_bit
  /-- Stage B (`Odd`): computes carry bits `⋀_{k < i} a_k`. -/
  | stageB_carry
  /-- Stage C (`Even`): computes `b_i ∨ c_i`. -/
  | stageC_or
  /-- Stage C (`Even`): computes `¬(b_i ∧ c_i)`. -/
  | stageC_nand
  /-- Stage D (`Odd`): computes `(b_i ∨ c_i) ∧ ¬(b_i ∧ c_i) = b_i ⊕ c_i`. -/
  | stageD
  deriving DecidableEq, Repr

/-- Explicit `Fintype` instance for `CounterRole` with cardinality 6. -/
def counterRoleEquiv : CounterRole ≃ Fin 6 where
  toFun
    | .stageA => 0
    | .stageB_bit => 1
    | .stageB_carry => 2
    | .stageC_or => 3
    | .stageC_nand => 4
    | .stageD => 5
  invFun
    | ⟨0, _⟩ => .stageA
    | ⟨1, _⟩ => .stageB_bit
    | ⟨2, _⟩ => .stageB_carry
    | ⟨3, _⟩ => .stageC_or
    | ⟨4, _⟩ => .stageC_nand
    | ⟨5, _⟩ => .stageD
  left_inv x := by cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

/-- `Fintype` instance on `CounterRole`. -/
instance instFintypeCounterRole : Fintype CounterRole :=
  Fintype.ofEquiv (Fin 6) counterRoleEquiv.symm

/-- Nodes of the 4-stage 2-copy binary counter (`12 * m` nodes total). -/
abbrev CounterNode (m : ℕ) : Type := CounterRole × Fin m × Fin 2

/-- Cardinality of `CounterNode m` is `12 * m`. -/
theorem card_counterNode (m : ℕ) : Fintype.card (CounterNode m) = 12 * m := by
  have h6 : Fintype.card CounterRole = 6 := Fintype.card_congr counterRoleEquiv
  simp only [Fintype.card_prod, h6, Fintype.card_fin]
  omega

/-- Directed input relation for Layer 0 (edges from `Odd` nodes to `Even` nodes). -/
def counterDir0 {m : ℕ} (src dst : CounterNode m) : Prop :=
  (dst.1 = .stageA ∧ src.1 = .stageD ∧ src.2.1 = dst.2.1) ∨
  ((dst.1 = .stageC_or ∨ dst.1 = .stageC_nand) ∧
    (src.1 = .stageB_bit ∨ src.1 = .stageB_carry) ∧ src.2.1 = dst.2.1)

/-- Directed input relation for Layer 1 (edges from `Even` nodes to `Odd` nodes). -/
def counterDir1 {m : ℕ} (src dst : CounterNode m) : Prop :=
  (dst.1 = .stageB_bit ∧ src.1 = .stageA ∧ src.2.1 = dst.2.1) ∨
  (dst.1 = .stageB_carry ∧ src.1 = .stageA ∧ src.2.1.val < dst.2.1.val) ∨
  (dst.1 = .stageD ∧ (src.1 = .stageC_or ∨ src.1 = .stageC_nand) ∧ src.2.1 = dst.2.1)

/-- Undirected Layer-0 graph of the 2-layer binary counter. -/
def counterGraph0 (m : ℕ) : SimpleGraph (CounterNode m) where
  Adj u v := counterDir0 u v ∨ counterDir0 v u
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun x h ↦ by
    rcases h with h | h <;> rcases h with ⟨h1, h2, _⟩ | ⟨h1 | h1, h2 | h2, _⟩ <;>
      rw [h1] at h2 <;> cases h2⟩

/-- Undirected Layer-1 graph of the 2-layer binary counter. -/
def counterGraph1 (m : ℕ) : SimpleGraph (CounterNode m) where
  Adj u v := counterDir1 u v ∨ counterDir1 v u
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun x h ↦ by
    rcases h with h | h <;>
      rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2 | h2, _⟩ <;>
      rw [h1] at h2 <;> cases h2⟩

/-- Threshold assignment for the 2-layer binary counter. -/
def counterThreshold (m : ℕ) (l : Fin 2) (u : CounterNode m) : ℕ :=
  let constZero := 12 * m + 2
  match u.1 with
  | .stageA => if l = 0 then 2 else constZero
  | .stageB_bit => if l = 0 then constZero else 2
  | .stageB_carry =>
      if u.2.1.val = 0 then (if l = 0 then 0 else constZero)
      else (if l = 0 then constZero else 2 * u.2.1.val)
  | .stageC_or => if l = 0 then 2 else constZero
  | .stageC_nand => if l = 0 then 4 else 0
  | .stageD => if l = 0 then constZero else 4

/-- The 2-layer MSyDS on `12 * m` nodes with threshold local functions and `XOR` master functions
achieving a cycle of length `4 * 2 ^ m`. -/
noncomputable def twoLayerCounterSystem (m : ℕ) : MSyDS (CounterNode m) 2 :=
  MSyDS.ofThreshold
    (fun l ↦ if l = 0 then counterGraph0 m else counterGraph1 m)
    (counterThreshold m)
    (fun _ ↦ xorMaster 2)

/-- Build a paired-copy configuration on `CounterNode m` from four counter values
`(vA, vB, vC, vD)`. -/
def counterState (m vA vB vC vD : ℕ) : Config (CounterNode m) :=
  fun u ↦
    let i := u.2.1.val
    match u.1 with
    | .stageA => vA.testBit i
    | .stageB_bit => vB.testBit i
    | .stageB_carry => carryBit vB i
    | .stageC_or => vC.testBit i || carryBit vC i
    | .stageC_nand => !(vC.testBit i && carryBit vC i)
    | .stageD => (vD + 1).testBit i

private theorem card_pair_copies {m : ℕ} {C : Config (CounterNode m)}
    {r : CounterRole} {i : Fin m}
    (hpair : C (r, i, 0) = C (r, i, 1)) :
    (({(r, i, 0), (r, i, 1)} : Finset (CounterNode m)).filter fun u ↦ C u = true).card =
      if C (r, i, 0) = true then 2 else 0 := by
  have hne : ((r, i, 0) : CounterNode m) ≠ (r, i, 1) := by simp
  cases h0 : C (r, i, 0)
  · have h1 : C (r, i, 1) = false := hpair.symm.trans h0
    simp [Finset.filter_insert, Finset.filter_singleton, h0, h1]
  · have h1 : C (r, i, 1) = true := hpair.symm.trans h0
    simp [Finset.filter_insert, Finset.filter_singleton, h0, h1, Finset.card_pair hne]

private theorem twoLayerCounter_step_state (m vA vB vC vD : ℕ) :
    (twoLayerCounterSystem m).step (counterState m vA vB vC vD) =
      counterState m (vD + 1) vA vB vC := by
  have hconstZero : ∀ (G : SimpleGraph (CounterNode m)) (u : CounterNode m)
      (C : Config (CounterNode m)), thresholdFn G u (12 * m + 2) C = false := by
    intro G u C
    apply thresholdFn_eq_false_of_card_lt
    have hle : (closedNbr G u).card ≤ Fintype.card (CounterNode m) := Finset.card_le_univ _
    rw [card_counterNode] at hle
    omega
  have hsingle : ∀ (G : SimpleGraph (CounterNode m)) (u : CounterNode m)
      (r : CounterRole) (i : Fin m) (C : Config (CounterNode m)),
      u.1 ≠ r →
      closedNbr G u = {u, (r, i, 0), (r, i, 1)} →
      C (r, i, 0) = C (r, i, 1) →
      thresholdFn G u 2 C = C (r, i, 0) := by
    intro G u r i C hne_r hnbr hpair
    apply Bool.eq_iff_iff.mpr
    rw [thresholdFn_eq_true_iff, closedNbrCount_eq_card_filter, hnbr]
    have hu_not : u ∉ ({(r, i, 0), (r, i, 1)} : Finset (CounterNode m)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h ↦ hne_r (congrArg Prod.fst h), fun h ↦ hne_r (congrArg Prod.fst h)⟩
    have hu_not_f : u ∉ ({(r, i, 0), (r, i, 1)} : Finset (CounterNode m)).filter
        fun x ↦ C x = true := fun hm ↦ hu_not (Finset.mem_filter.mp hm).1
    rw [Finset.filter_insert]
    have h2 := card_pair_copies hpair
    cases hCu : C u <;> cases hC0 : C (r, i, 0) <;>
      simp [h2, hC0, Finset.card_insert_of_notMem hu_not_f]
  have hdouble : ∀ (G : SimpleGraph (CounterNode m)) (u : CounterNode m)
      (r₁ r₂ : CounterRole) (i : Fin m) (C : Config (CounterNode m)),
      u.1 ≠ r₁ → u.1 ≠ r₂ → r₁ ≠ r₂ →
      closedNbr G u = {u, (r₁, i, 0), (r₁, i, 1), (r₂, i, 0), (r₂, i, 1)} →
      C (r₁, i, 0) = C (r₁, i, 1) → C (r₂, i, 0) = C (r₂, i, 1) →
      closedNbrCount G C u =
        (if C u = true then 1 else 0) +
        (if C (r₁, i, 0) = true then 2 else 0) +
        (if C (r₂, i, 0) = true then 2 else 0) := by
    intro G u r₁ r₂ i C h1 h2 h12 hnbr hp1 hp2
    rw [closedNbrCount_eq_card_filter, hnbr]
    let S₁ : Finset (CounterNode m) := {(r₁, i, 0), (r₁, i, 1)}
    let S₂ : Finset (CounterNode m) := {(r₂, i, 0), (r₂, i, 1)}
    have hset : ({u, (r₁, i, 0), (r₁, i, 1), (r₂, i, 0), (r₂, i, 1)} : Finset (CounterNode m)) =
        insert u (S₁ ∪ S₂) := by
      ext x; simp only [S₁, S₂, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]; tauto
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [S₁, S₂, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;> exact h12 (congrArg Prod.fst h)
    have hu_not : u ∉ S₁ ∪ S₂ := by
      simp only [S₁, S₂, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨⟨fun h ↦ h1 (congrArg Prod.fst h), fun h ↦ h1 (congrArg Prod.fst h)⟩,
        ⟨fun h ↦ h2 (congrArg Prod.fst h), fun h ↦ h2 (congrArg Prod.fst h)⟩⟩
    rw [hset, Finset.filter_insert, Finset.filter_union]
    have hdisj_f : Disjoint (S₁.filter fun x ↦ C x = true) (S₂.filter fun x ↦ C x = true) :=
      Finset.disjoint_filter_filter hdisj
    have hu_not_f : u ∉ S₁.filter (fun x ↦ C x = true) ∪ S₂.filter (fun x ↦ C x = true) := by
      intro hm; rw [Finset.mem_union] at hm
      rcases hm with hm | hm
      · exact hu_not (Finset.mem_union_left _ (Finset.mem_filter.mp hm).1)
      · exact hu_not (Finset.mem_union_right _ (Finset.mem_filter.mp hm).1)
    have hc1 := card_pair_copies hp1
    have hc2 := card_pair_copies hp2
    cases hCu : C u
    · simp only [Bool.false_eq_true, ↓reduceIte, Finset.card_union_of_disjoint hdisj_f,
        Nat.zero_add]
      exact congrArg₂ (· + ·) hc1 hc2
    · simp only [↓reduceIte, Finset.card_insert_of_notMem hu_not_f,
        Finset.card_union_of_disjoint hdisj_f]
      rw [hc1, hc2]; omega
  funext ⟨role, i, copy⟩
  rw [twoLayerCounterSystem, MSyDS.ofThreshold_step, xorMaster_two]
  have h1ne : (1 : Fin 2) ≠ 0 := by decide
  simp only [↓reduceIte, h1ne]
  cases role with
  | stageA =>
    simp only [counterThreshold, ↓reduceIte, h1ne, hconstZero, Bool.xor_false]
    have hnbr : closedNbr (counterGraph0 m) (.stageA, i, copy) =
        {(.stageA, i, copy), (.stageD, i, 0), (.stageD, i, 1)} := by
      ext ⟨r, j, c⟩
      simp only [mem_closedNbr, counterGraph0, counterDir0, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq]
      cases r <;> fin_cases c <;> simp [eq_comm]
    rw [hsingle _ _ .stageD i _ CounterRole.noConfusion hnbr rfl]; rfl
  | stageB_bit =>
    simp only [counterThreshold, ↓reduceIte, h1ne, hconstZero, Bool.false_xor]
    have hnbr : closedNbr (counterGraph1 m) (.stageB_bit, i, copy) =
        {(.stageB_bit, i, copy), (.stageA, i, 0), (.stageA, i, 1)} := by
      ext ⟨r, j, c⟩
      simp only [mem_closedNbr, counterGraph1, counterDir1, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq]
      cases r <;> fin_cases c <;> simp [eq_comm]
    rw [hsingle _ _ .stageA i _ CounterRole.noConfusion hnbr rfl]; rfl
  | stageB_carry =>
    by_cases hi0 : i.val = 0
    · simp only [counterThreshold, hi0, ↓reduceIte, h1ne, thresholdFn_zero, hconstZero,
        Bool.true_xor, Bool.not_false]
      simp [counterState, hi0, carryBit]
    · simp only [counterThreshold, hi0, ↓reduceIte, h1ne, hconstZero, Bool.false_xor]
      apply Bool.eq_iff_iff.mpr
      rw [thresholdFn_eq_true_iff, closedNbrCount_eq_card_filter]
      let u : CounterNode m := (.stageB_carry, i, copy)
      let lowerA : Finset (CounterNode m) :=
        Finset.univ.filter fun x ↦ x.1 = .stageA ∧ x.2.1.val < i.val
      have hnbr : closedNbr (counterGraph1 m) u = insert u lowerA := by
        ext ⟨r, j, c⟩
        simp only [u, lowerA, mem_closedNbr, counterGraph1, counterDir1, Finset.mem_insert,
          Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
        cases r <;> simp
      have hu_not : u ∉ lowerA := by simp [u, lowerA]
      rw [hnbr, Finset.filter_insert]
      have hlower_card :
          (lowerA.filter fun x ↦ counterState m vA vB vC vD x = true).card =
            2 * ((Finset.range i.val).filter fun k ↦ vA.testBit k = true).card := by
        let S := (Finset.range i.val).filter fun k ↦ vA.testBit k = true
        have hbij : (lowerA.filter fun x ↦ counterState m vA vB vC vD x = true).card =
            (S ×ˢ (Finset.univ : Finset (Fin 2))).card := by
          refine Finset.card_bij (fun x _ ↦ (x.2.1.val, x.2.2)) ?_ ?_ ?_
          · intro x hx
            simp only [lowerA, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
              Finset.mem_range, and_true] at hx ⊢
            rcases x with ⟨r, j, c⟩
            dsimp only at hx ⊢
            rcases hx with ⟨⟨rfl, hlt⟩, hst⟩
            exact ⟨hlt, hst⟩
          · intro x₁ hx₁ x₂ hx₂ heq
            simp only [lowerA, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
            rcases x₁ with ⟨r₁, j₁, c₁⟩; rcases x₂ with ⟨r₂, j₂, c₂⟩
            dsimp only at hx₁ hx₂ heq
            rcases hx₁ with ⟨⟨rfl, _⟩, _⟩; rcases hx₂ with ⟨⟨rfl, _⟩, _⟩
            have hc : c₁ = c₂ := congrArg Prod.snd heq
            rw [Fin.ext (congrArg Prod.fst heq), hc]
          · intro p hp
            simp only [S, Finset.mem_product, Finset.mem_filter, Finset.mem_range,
              Finset.mem_univ, and_true] at hp
            refine ⟨(.stageA, ⟨p.1, lt_trans hp.1 i.isLt⟩, p.2), ?_, rfl⟩
            rw [Finset.mem_filter, Finset.mem_filter]
            exact ⟨⟨Finset.mem_univ _, rfl, hp.1⟩, hp.2⟩
        rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin, Nat.mul_comm]
      have hcard_le : ((Finset.range i.val).filter fun k ↦ vA.testBit k = true).card ≤ i.val := by
        simpa [Finset.card_range] using
          Finset.card_filter_le (Finset.range i.val) fun k ↦ vA.testBit k = true
      have hcard_eq_iff :
          ((Finset.range i.val).filter fun k ↦ vA.testBit k = true).card = i.val ↔
            ∀ k < i.val, vA.testBit k = true := by
        constructor
        · intro heq k hk
          have hfull : ((Finset.range i.val).filter fun k ↦ vA.testBit k = true) =
              Finset.range i.val :=
            Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
              (by rw [Finset.card_range, heq])
          have hmem : k ∈ (Finset.range i.val).filter fun k ↦ vA.testBit k = true :=
            hfull.symm ▸ Finset.mem_range.mpr hk
          exact (Finset.mem_filter.mp hmem).2
        · intro hall
          have hfull : ((Finset.range i.val).filter fun k ↦ vA.testBit k = true) =
              Finset.range i.val := by
            ext k
            simp only [Finset.mem_filter, Finset.mem_range, and_iff_left_iff_imp]
            exact hall k
          rw [hfull, Finset.card_range]
      have hu_not_f : u ∉ lowerA.filter fun x ↦ counterState m vA vB vC vD x = true :=
        fun hm ↦ hu_not (Finset.mem_filter.mp hm).1
      have hrhs : counterState m (vD + 1) vA vB vC u = true ↔
          ((Finset.range i.val).filter fun k ↦ vA.testBit k = true).card = i.val := by
        simp only [u, counterState, carryBit, decide_eq_true_eq, hcard_eq_iff]
      rw [hrhs]
      cases hCu : counterState m vA vB vC vD u
      · simp only [Bool.false_eq_true, ↓reduceIte, hlower_card]; omega
      · simp only [↓reduceIte, Finset.card_insert_of_notMem hu_not_f, hlower_card]; omega
  | stageC_or =>
    simp only [counterThreshold, ↓reduceIte, h1ne, hconstZero, Bool.xor_false]
    have hnbr : closedNbr (counterGraph0 m) (.stageC_or, i, copy) =
        {(.stageC_or, i, copy), (.stageB_bit, i, 0), (.stageB_bit, i, 1),
          (.stageB_carry, i, 0), (.stageB_carry, i, 1)} := by
      ext ⟨r, j, c⟩
      simp only [mem_closedNbr, counterGraph0, counterDir0, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq]
      cases r <;> fin_cases c <;> simp [eq_comm]
    have hcnt := hdouble (counterGraph0 m) (.stageC_or, i, copy) .stageB_bit .stageB_carry i
      (counterState m vA vB vC vD) CounterRole.noConfusion CounterRole.noConfusion
      CounterRole.noConfusion hnbr rfl rfl
    apply Bool.eq_iff_iff.mpr
    rw [thresholdFn_eq_true_iff, hcnt]
    simp only [counterState]
    have hbool : ∀ a b c : Bool,
        (2 ≤ ((if a = true then 1 else 0) + (if b = true then 2 else 0)) +
          (if c = true then 2 else 0)) ↔ (b || c) = true := by decide
    exact hbool _ _ _
  | stageC_nand =>
    simp only [counterThreshold, ↓reduceIte, h1ne, thresholdFn_zero, Bool.xor_true]
    have hnbr : closedNbr (counterGraph0 m) (.stageC_nand, i, copy) =
        {(.stageC_nand, i, copy), (.stageB_bit, i, 0), (.stageB_bit, i, 1),
          (.stageB_carry, i, 0), (.stageB_carry, i, 1)} := by
      ext ⟨r, j, c⟩
      simp only [mem_closedNbr, counterGraph0, counterDir0, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq]
      cases r <;> fin_cases c <;> simp [eq_comm]
    have hcnt := hdouble (counterGraph0 m) (.stageC_nand, i, copy) .stageB_bit .stageB_carry i
      (counterState m vA vB vC vD) CounterRole.noConfusion CounterRole.noConfusion
      CounterRole.noConfusion hnbr rfl rfl
    apply Bool.eq_iff_iff.mpr
    rw [Bool.not_eq_true', thresholdFn_eq_false_iff, hcnt]
    simp only [counterState]
    have hbool : ∀ a b c : Bool,
        (((if a = true then 1 else 0) + (if b = true then 2 else 0)) +
          (if c = true then 2 else 0) < 4) ↔ (!(b && c)) = true := by decide
    exact hbool _ _ _
  | stageD =>
    simp only [counterThreshold, ↓reduceIte, h1ne, hconstZero, Bool.false_xor]
    have hnbr : closedNbr (counterGraph1 m) (.stageD, i, copy) =
        {(.stageD, i, copy), (.stageC_or, i, 0), (.stageC_or, i, 1),
          (.stageC_nand, i, 0), (.stageC_nand, i, 1)} := by
      ext ⟨r, j, c⟩
      simp only [mem_closedNbr, counterGraph1, counterDir1, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq]
      cases r <;> fin_cases c <;> simp [eq_comm]
    have hcnt := hdouble (counterGraph1 m) (.stageD, i, copy) .stageC_or .stageC_nand i
      (counterState m vA vB vC vD) CounterRole.noConfusion CounterRole.noConfusion
      CounterRole.noConfusion hnbr rfl rfl
    apply Bool.eq_iff_iff.mpr
    rw [thresholdFn_eq_true_iff, hcnt]
    simp only [counterState, testBit_succ_eq_xor_carryBit]
    have hbool : ∀ a b c : Bool,
        (4 ≤ ((if a = true then 1 else 0) + (if (b || c) = true then 2 else 0)) +
          (if (!(b && c)) = true then 2 else 0)) ↔ (b ^^ c) = true := by decide
    exact hbool _ _ _

private theorem counterState_mod_two_pow (m vA vB vC vD : ℕ) :
    counterState m (vA % 2 ^ m) (vB % 2 ^ m) (vC % 2 ^ m) (vD % 2 ^ m) =
      counterState m vA vB vC vD := by
  have hcarry : ∀ x (i : Fin m), carryBit (x % 2 ^ m) i.val = carryBit x i.val := by
    intro x i
    apply Bool.eq_iff_iff.mpr
    simp only [carryBit, decide_eq_true_eq]
    constructor <;> intro h k hk <;>
      have hk_m : k < m := lt_trans hk i.isLt
    · simpa [Nat.testBit_mod_two_pow, hk_m] using h k hk
    · simpa [Nat.testBit_mod_two_pow, hk_m] using h k hk
  funext ⟨role, i, copy⟩
  cases role with
  | stageA => simp [counterState, Nat.testBit_mod_two_pow, i.isLt]
  | stageB_bit => simp [counterState, Nat.testBit_mod_two_pow, i.isLt]
  | stageB_carry => simp [counterState, hcarry]
  | stageC_or => simp [counterState, Nat.testBit_mod_two_pow, i.isLt, hcarry]
  | stageC_nand => simp [counterState, Nat.testBit_mod_two_pow, i.isLt, hcarry]
  | stageD =>
    simp only [counterState]
    have h1 : ((vD % 2 ^ m + 1) % 2 ^ m).testBit i.val = (vD % 2 ^ m + 1).testBit i.val := by
      rw [Nat.testBit_mod_two_pow, decide_eq_true i.isLt, Bool.true_and]
    have h2 : ((vD + 1) % 2 ^ m).testBit i.val = (vD + 1).testBit i.val := by
      rw [Nat.testBit_mod_two_pow, decide_eq_true i.isLt, Bool.true_and]
    rw [← h1, Nat.mod_add_mod, h2]

/-- The cycle of `4 * 2 ^ m` configurations in `twoLayerCounterSystem m`. -/
def twoLayerCounterConfig (m : ℕ) (t : Fin (4 * 2 ^ m)) : Config (CounterNode m) :=
  let k := t.val / 4
  let r := t.val % 4
  counterState m
    (if r = 0 then k else k + 1)
    (if r ≤ 1 then k else k + 1)
    (if r ≤ 2 then k else k + 1)
    k

/-- For every `m ≥ 1`, `twoLayerCounterSystem m` is a 2-layer threshold/`XOR` MSyDS on `12 * m`
nodes containing a simple cycle of length `4 * 2 ^ m`. -/
theorem twoLayerCounterSystem_isCycle (m : ℕ) (hm : 1 ≤ m) :
    (twoLayerCounterSystem m).AllThresholdLocal ∧
    (twoLayerCounterSystem m).AllXorMaster ∧
    (twoLayerCounterSystem m).IsCycle (4 * 2 ^ m) (twoLayerCounterConfig m) := by
  refine ⟨MSyDS.ofThreshold_allThresholdLocal _ _ _,
    (MSyDS.allXorMaster_iff _).mpr fun _ ↦ MSyDS.ofThreshold_masterFn _ _ _ _, ?_⟩
  rw [MSyDS.isCycle_iff]
  have hpos : 0 < 4 * 2 ^ m := Nat.mul_pos (by omega) (Nat.two_pow_pos m)
  refine ⟨hpos, ?_, ?_⟩
  · -- Injectivity on `Fin (4 * 2 ^ m)`
    intro t₁ t₂ heq
    have h2m : 2 ≤ 2 ^ m := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
    let k₁ := t₁.val / 4
    let r₁ := t₁.val % 4
    let k₂ := t₂.val / 4
    let r₂ := t₂.val % 4
    have hk₁ : k₁ < 2 ^ m := Nat.div_lt_of_lt_mul (by omega)
    have hk₂ : k₂ < 2 ^ m := Nat.div_lt_of_lt_mul (by omega)
    have hD : bitsOfNat m ((k₁ + 1) % 2 ^ m) = bitsOfNat m ((k₂ + 1) % 2 ^ m) := by
      rw [bitsOfNat_mod_two_pow, bitsOfNat_mod_two_pow]
      funext i; exact congrFun heq (.stageD, i, 0)
    have hk_mod : (k₁ + 1) % 2 ^ m = (k₂ + 1) % 2 ^ m :=
      bitsOfNat_injective_mod m (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) hD
    have hk_eq : k₁ = k₂ := by
      have h1 : (k₁ + 1) % 2 ^ m = if k₁ + 1 = 2 ^ m then 0 else k₁ + 1 := by
        split
        · next h => rw [h, Nat.mod_self]
        · next h => exact Nat.mod_eq_of_lt (by omega)
      have h2 : (k₂ + 1) % 2 ^ m = if k₂ + 1 = 2 ^ m then 0 else k₂ + 1 := by
        split
        · next h => rw [h, Nat.mod_self]
        · next h => exact Nat.mod_eq_of_lt (by omega)
      rw [h1, h2] at hk_mod
      split at hk_mod <;> split at hk_mod <;> omega
    have hne_succ : k₁ % 2 ^ m ≠ (k₁ + 1) % 2 ^ m := by
      rw [Nat.mod_eq_of_lt hk₁]
      by_cases htop : k₁ + 1 = 2 ^ m
      · rw [htop, Nat.mod_self]; omega
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hite_iff : ∀ {P Q : Prop} [Decidable P] [Decidable Q] {a b : ℕ}, a ≠ b →
        (if P then a else b) = (if Q then a else b) → (P ↔ Q) := by
      intro P Q _ _ a b hne he
      by_cases h1 : P <;> by_cases h2 : Q <;> simp only [h1, h2, ↓reduceIte] at he
      · exact iff_of_true h1 h2
      · exact absurd he hne
      · exact absurd he.symm hne
      · exact iff_of_false h1 h2
    have hr0 : (r₁ = 0) ↔ (r₂ = 0) := by
      have hA : bitsOfNat m ((if r₁ = 0 then k₁ else k₁ + 1) % 2 ^ m) =
          bitsOfNat m ((if r₂ = 0 then k₂ else k₂ + 1) % 2 ^ m) := by
        rw [bitsOfNat_mod_two_pow, bitsOfNat_mod_two_pow]
        exact funext fun i ↦ congrFun heq (.stageA, i, 0)
      have hmod := bitsOfNat_injective_mod m (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) hA
      rw [← hk_eq, apply_ite (· % 2 ^ m), apply_ite (· % 2 ^ m)] at hmod
      exact hite_iff hne_succ hmod
    have hr1 : (r₁ ≤ 1) ↔ (r₂ ≤ 1) := by
      have hB : bitsOfNat m ((if r₁ ≤ 1 then k₁ else k₁ + 1) % 2 ^ m) =
          bitsOfNat m ((if r₂ ≤ 1 then k₂ else k₂ + 1) % 2 ^ m) := by
        rw [bitsOfNat_mod_two_pow, bitsOfNat_mod_two_pow]
        exact funext fun i ↦ congrFun heq (.stageB_bit, i, 0)
      have hmod := bitsOfNat_injective_mod m (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) hB
      rw [← hk_eq, apply_ite (· % 2 ^ m), apply_ite (· % 2 ^ m)] at hmod
      exact hite_iff hne_succ hmod
    have hr2 : (r₁ ≤ 2) ↔ (r₂ ≤ 2) := by
      have hC : bitsOfNat m (((if r₁ ≤ 2 then k₁ else k₁ + 1) + 1) % 2 ^ m) =
          bitsOfNat m (((if r₂ ≤ 2 then k₂ else k₂ + 1) + 1) % 2 ^ m) := by
        rw [bitsOfNat_mod_two_pow, bitsOfNat_mod_two_pow]
        funext i
        have hBoth : (twoLayerCounterConfig m t₁ (.stageC_or, i, 0) &&
            twoLayerCounterConfig m t₁ (.stageC_nand, i, 0)) =
            (twoLayerCounterConfig m t₂ (.stageC_or, i, 0) &&
            twoLayerCounterConfig m t₂ (.stageC_nand, i, 0)) := by
          rw [congrFun heq (.stageC_or, i, 0), congrFun heq (.stageC_nand, i, 0)]
        simp only [twoLayerCounterConfig, counterState, bitsOfNat, testBit_succ_eq_xor_carryBit]
          at hBoth ⊢
        have hxor : ∀ a b : Bool, ((a || b) && !(a && b)) = xor a b := by decide
        simpa only [hxor] using hBoth
      have hmod := bitsOfNat_injective_mod m (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) hC
      rw [← hk_eq] at hmod
      have hne_succ2 : (k₁ + 1) % 2 ^ m ≠ (k₁ + 1 + 1) % 2 ^ m := by
        intro hEq
        let a := (k₁ + 1) % 2 ^ m
        have h1 : a = (a + 1) % 2 ^ m := by dsimp only [a]; rw [Nat.mod_add_mod]; exact hEq
        have hlt : a < 2 ^ m := Nat.mod_lt (k₁ + 1) (by omega : 0 < 2 ^ m)
        by_cases htop : a + 1 = 2 ^ m
        · rw [htop, Nat.mod_self] at h1; omega
        · have hlt1 : a + 1 < 2 ^ m := by omega
          rw [Nat.mod_eq_of_lt hlt1] at h1; omega
      rw [apply_ite (fun x ↦ (x + 1) % 2 ^ m), apply_ite (fun x ↦ (x + 1) % 2 ^ m)] at hmod
      exact hite_iff hne_succ2 hmod
    have hr_eq : r₁ = r₂ := by omega
    exact Fin.ext (by omega)
  · -- Transition step
    intro t
    rw [twoLayerCounterConfig, twoLayerCounter_step_state]
    unfold twoLayerCounterConfig
    have h4 : (t.val % 4 = 0) ∨ (t.val % 4 = 1) ∨ (t.val % 4 = 2) ∨ (t.val % 4 = 3) := by omega
    rcases h4 with h0 | h1 | h2 | h3
    · have hlt : t.val + 1 < 4 * 2 ^ m := by omega
      have hdiv : (t.val + 1) % (4 * 2 ^ m) / 4 = t.val / 4 := by rw [Nat.mod_eq_of_lt hlt]; omega
      have hmod : (t.val + 1) % (4 * 2 ^ m) % 4 = 1 := by rw [Nat.mod_eq_of_lt hlt]; omega
      simp [h0, hdiv, hmod]
    · have hlt : t.val + 1 < 4 * 2 ^ m := by omega
      have hdiv : (t.val + 1) % (4 * 2 ^ m) / 4 = t.val / 4 := by rw [Nat.mod_eq_of_lt hlt]; omega
      have hmod : (t.val + 1) % (4 * 2 ^ m) % 4 = 2 := by rw [Nat.mod_eq_of_lt hlt]; omega
      simp [h1, hdiv, hmod]
    · have hlt : t.val + 1 < 4 * 2 ^ m := by omega
      have hdiv : (t.val + 1) % (4 * 2 ^ m) / 4 = t.val / 4 := by rw [Nat.mod_eq_of_lt hlt]; omega
      have hmod : (t.val + 1) % (4 * 2 ^ m) % 4 = 3 := by rw [Nat.mod_eq_of_lt hlt]; omega
      simp [h2, hdiv, hmod]
    · by_cases hwrap : t.val + 1 = 4 * 2 ^ m
      · have hdiv0 : (t.val + 1) % (4 * 2 ^ m) / 4 = 0 := by rw [hwrap, Nat.mod_self]
        have hmod0 : (t.val + 1) % (4 * 2 ^ m) % 4 = 0 := by rw [hwrap, Nat.mod_self]
        have hk_top : t.val / 4 + 1 = 2 ^ m := by omega
        simp only [h3, hdiv0, hmod0, show ¬(3 = 0) by omega, show ¬(3 ≤ 1) by omega,
          show ¬(3 ≤ 2) by omega, ↓reduceIte, hk_top]
        rw [← counterState_mod_two_pow, Nat.mod_self]
        rfl
      · have hlt : t.val + 1 < 4 * 2 ^ m := by omega
        have hdiv : (t.val + 1) % (4 * 2 ^ m) / 4 = t.val / 4 + 1 := by
          rw [Nat.mod_eq_of_lt hlt]; omega
        have hmod : (t.val + 1) % (4 * 2 ^ m) % 4 = 0 := by rw [Nat.mod_eq_of_lt hlt]; omega
        simp [h3, hdiv, hmod]

/-- **Theorem 3.2** (`thm:two_layers_exponential_cycles`, `phase.tex:53-55`): For every `n ≥ 12`,
there exists a 2-layer MSyDS on `Fin n` with threshold local functions and `XOR` master functions
whose phase space contains a simple cycle of length `4 * 2 ^ (n / 12) ≥ 2 ^ (n / 12)` (hence
exponential in the number of nodes `n`). -/
theorem exists_twoLayer_exponential_cycle (n : ℕ) (hn : 12 ≤ n) :
    ∃ (S : MSyDS (Fin n) 2) (L : ℕ),
      S.AllThresholdLocal ∧
      S.AllXorMaster ∧
      S.HasCycleOfLength L ∧
      2 ^ (n / 12) ≤ L := by
  let m := n / 12
  have hm : 1 ≤ m := by omega
  have h12m : 12 * m ≤ n := by omega
  let e : CounterNode m ≃ Fin (12 * m) :=
    Fintype.equivFinOfCardEq (card_counterNode m)
  let baseGraph : Fin 2 → SimpleGraph (CounterNode m) :=
    fun l ↦ if l = 0 then counterGraph0 m else counterGraph1 m
  let liftGraph : Fin 2 → SimpleGraph (Fin n) := fun l ↦
    { Adj := fun u v ↦
        ∃ (hu : u.val < 12 * m) (hv : v.val < 12 * m),
          (baseGraph l).Adj (e.symm ⟨u.val, hu⟩) (e.symm ⟨v.val, hv⟩)
      symm := ⟨fun _ _ ⟨hu, hv, hadj⟩ ↦ ⟨hv, hu, hadj.symm⟩⟩
      loopless := ⟨fun _ ⟨_, _, hadj⟩ ↦ hadj.ne rfl⟩ }
  let liftThr : Fin 2 → Fin n → ℕ := fun l u ↦
    if hu : u.val < 12 * m then counterThreshold m l (e.symm ⟨u.val, hu⟩) else 0
  let S : MSyDS (Fin n) 2 := MSyDS.ofThreshold liftGraph liftThr (fun _ ↦ xorMaster 2)
  let liftCfg : Config (CounterNode m) → Config (Fin n) := fun C u ↦
    if hu : u.val < 12 * m then C (e.symm ⟨u.val, hu⟩) else false
  have hstep_lift : ∀ C : Config (CounterNode m),
      S.step (liftCfg C) = liftCfg ((twoLayerCounterSystem m).step C) := by
    intro C
    funext u
    rw [MSyDS.ofThreshold_step, xorMaster_two]
    by_cases hu : u.val < 12 * m
    · simp only [liftCfg, hu, ↓reduceDIte]
      rw [twoLayerCounterSystem, MSyDS.ofThreshold_step, xorMaster_two]
      have hcnt : ∀ l : Fin 2,
          closedNbrCount (liftGraph l) (liftCfg C) u =
            closedNbrCount (baseGraph l) C (e.symm ⟨u.val, hu⟩) := by
        intro l
        rw [closedNbrCount_eq_card_filter, closedNbrCount_eq_card_filter]
        refine Finset.card_bij (fun v hv ↦ by
          have hvlt : v.val < 12 * m := by
            have hmem := (Finset.mem_filter.mp hv).1
            rw [mem_closedNbr] at hmem
            rcases hmem with rfl | ⟨_, hvlt, _⟩
            · exact hu
            · exact hvlt
          exact e.symm ⟨v.val, hvlt⟩) ?_ ?_ ?_
        · intro v hv
          have hmem := (Finset.mem_filter.mp hv).1
          have hCv := (Finset.mem_filter.mp hv).2
          have hvlt : v.val < 12 * m := by
            rw [mem_closedNbr] at hmem
            rcases hmem with rfl | ⟨_, hvlt, _⟩
            · exact hu
            · exact hvlt
          simp only [Finset.mem_filter]
          refine ⟨?_, ?_⟩
          · rw [mem_closedNbr] at hmem ⊢
            rcases hmem with rfl | ⟨_, _, hadj⟩
            · exact Or.inl rfl
            · exact Or.inr hadj
          · simpa [liftCfg, hvlt] using hCv
        · intro v₁ hv₁ v₂ hv₂ heq
          have hfin := e.symm.injective heq
          exact Fin.ext (congrArg (Fin.val : Fin (12 * m) → ℕ) hfin)
        · intro w hw
          simp only [Finset.mem_filter] at hw
          let v : Fin n := ⟨(e w).val, lt_of_lt_of_le (e w).isLt h12m⟩
          have hvlt : v.val < 12 * m := (e w).isLt
          refine ⟨v, Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
          · rw [mem_closedNbr]
            rw [mem_closedNbr] at hw
            rcases hw.1 with hweq | hadj
            · left
              apply Fin.ext
              have := congrArg e hweq
              simpa [v] using congrArg Fin.val this
            · right
              refine ⟨hu, hvlt, ?_⟩
              simpa [v] using hadj
          · simp [liftCfg, v, hvlt, hw.2]
          · simp [v]
      have h0 := hcnt 0
      have h1 := hcnt 1
      simp only [liftThr, hu, ↓reduceDIte, thresholdFn_eq_decide]
      change (decide (counterThreshold m 0 (e.symm ⟨u.val, hu⟩) ≤
            closedNbrCount (liftGraph 0) (liftCfg C) u) ^^
          decide (counterThreshold m 1 (e.symm ⟨u.val, hu⟩) ≤
            closedNbrCount (liftGraph 1) (liftCfg C) u)) =
        (decide (counterThreshold m 0 (e.symm ⟨u.val, hu⟩) ≤
            closedNbrCount (baseGraph 0) C (e.symm ⟨u.val, hu⟩)) ^^
          decide (counterThreshold m 1 (e.symm ⟨u.val, hu⟩) ≤
            closedNbrCount (baseGraph 1) C (e.symm ⟨u.val, hu⟩)))
      rw [h0, h1]
    · simp only [liftCfg, liftThr, hu, ↓reduceDIte, thresholdFn_zero, Bool.xor_self]
  obtain ⟨_, _, hcyc⟩ := twoLayerCounterSystem_isCycle m hm
  refine ⟨S, 4 * 2 ^ m,
    MSyDS.ofThreshold_allThresholdLocal _ _ _,
    (MSyDS.allXorMaster_iff _).mpr fun _ ↦ MSyDS.ofThreshold_masterFn _ _ _ _,
    (MSyDS.hasCycleOfLength_iff _ _).mpr ⟨fun t ↦ liftCfg (twoLayerCounterConfig m t), ?_⟩, ?_⟩
  · rw [MSyDS.isCycle_iff] at hcyc ⊢
    refine ⟨hcyc.1, ?_, fun t ↦ ?_⟩
    · intro t₁ t₂ h
      apply hcyc.2.1
      funext w
      have hw := congrFun h ⟨(e w).val, lt_of_lt_of_le (e w).isLt h12m⟩
      simpa [liftCfg, (e w).isLt] using hw
    · rw [hstep_lift, hcyc.2.2 t]
  · calc 2 ^ m = 1 * 2 ^ m := (Nat.one_mul _).symm
      _ ≤ 4 * 2 ^ m := Nat.mul_le_mul_right _ (by omega)

/-! ### Theorem 3.3: `(2n - 1)`-layer MSyDS whose entire phase space is a single `2 ^ n`-cycle -/

/-- Layer graph `G_j` (`j ≥ 1`) for Theorem 3.3 (`phase.tex:112-114`): edges `{v_j, v_i}` for all
`i < j`. -/
def prefixStarGraph (n : ℕ) (j : Fin n) : SimpleGraph (Fin n) where
  Adj u v := (u = j ∧ v.val < j.val) ∨ (v = j ∧ u.val < j.val)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun x h ↦ by rcases h with ⟨rfl, hlt⟩ | ⟨rfl, hlt⟩ <;> omega⟩

/-- The `(2n - 1)`-layer MSyDS `S_n` on `Fin n` from Theorem 3.3 (`phase.tex:109-127`).
Layer `0` is the empty graph; for `1 ≤ j < n`, layer `j` and layer `n - 1 + j` both use
`prefixStarGraph n j` with thresholds `j` and `j + 1` at node `j`, and constant `0` elsewhere. -/
noncomputable def binaryCounterSystem (n : ℕ) : MSyDS (Fin n) (2 * n - 1) :=
  MSyDS.ofThreshold
    (fun l ↦
      if l.val = 0 then ⊥
      else if h1 : l.val < n then prefixStarGraph n ⟨l.val, h1⟩
      else prefixStarGraph n ⟨l.val - (n - 1), by omega⟩)
    (fun l v ↦
      if l.val = 0 then 1
      else if l.val < n then (if v.val = l.val then v.val else n + 2)
      else (if v.val = l.val - (n - 1) then v.val + 1 else n + 2))
    (fun v ↦
      if v.val = 0 then norMaster (2 * n - 1)
      else fun w ↦
        let c := (Finset.univ.filter fun i : Fin (2 * n - 1) ↦ w i = true).card
        decide (c = 1 ∨ c = 2))

private theorem closedNbr_prefixStar_center (n : ℕ) (j : Fin n) :
    closedNbr (prefixStarGraph n j) j = Finset.univ.filter fun u : Fin n ↦ u.val ≤ j.val := by
  ext u
  simp only [mem_closedNbr, prefixStarGraph, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (rfl | hlt | ⟨_, hlt⟩)
    · exact le_rfl
    · exact le_of_lt hlt
    · omega
  · intro hle
    by_cases heq : u = j
    · exact Or.inl heq
    · have hne : u.val ≠ j.val := fun h ↦ heq (Fin.ext h)
      exact Or.inr (Or.inl (by omega))

private theorem binaryCounterSystem_step (n : ℕ) (hn : 2 ≤ n) (x : ℕ) :
    (binaryCounterSystem n).step (bitsOfNat n x) = bitsOfNat n ((x + 1) % 2 ^ n) := by
  rw [bitsOfNat_mod_two_pow]
  have hconstZero : ∀ (G : SimpleGraph (Fin n)) (v : Fin n) (C : Config (Fin n)),
      thresholdFn G v (n + 2) C = false := by
    intro G v C
    apply thresholdFn_eq_false_of_card_lt
    have hle : (closedNbr G v).card ≤ Fintype.card (Fin n) := Finset.card_le_univ _
    simp only [Fintype.card_fin] at hle
    omega
  funext v
  rw [binaryCounterSystem, MSyDS.ofThreshold_step]
  simp only [bitsOfNat, testBit_succ_eq_xor_carryBit]
  by_cases hv0 : v.val = 0
  · simp only [hv0, ↓reduceIte]
    have hcarry0 : carryBit x 0 = true := by simp [carryBit]
    rw [hcarry0, Bool.xor_true]
    apply Bool.eq_iff_iff.mpr
    rw [norMaster_eq_true_iff, Bool.not_eq_true']
    constructor
    · intro hall
      have h0 := hall ⟨0, by omega⟩
      simp only [↓reduceIte, thresholdFn_eq_false_iff, closedNbrCount_bot, bitsOfNat, hv0] at h0
      cases hb : x.testBit 0
      · rfl
      · simp [hb] at h0
    · intro hfalse l
      by_cases hl0 : l.val = 0
      · simp only [hl0, ↓reduceIte]
        rw [thresholdFn_eq_false_iff, closedNbrCount_bot]; simp [bitsOfNat, hv0, hfalse]
      · by_cases hl1 : l.val < n
        · have hne : ¬(0 = l.val) := by omega
          simp [hl0, hl1, hne, hconstZero]
        · have hne : ¬(0 = l.val - (n - 1)) := by omega
          simp [hl0, hl1, hne, hconstZero]
  · simp only [hv0, ↓reduceIte]
    let l0 : Fin (2 * n - 1) := ⟨0, by omega⟩
    let l1 : Fin (2 * n - 1) := ⟨v.val, by omega⟩
    let l2 : Fin (2 * n - 1) := ⟨v.val + (n - 1), by omega⟩
    let w : Fin (2 * n - 1) → Bool := fun l ↦
      thresholdFn
        (if l.val = 0 then ⊥
          else if h1 : l.val < n then prefixStarGraph n ⟨l.val, h1⟩
          else prefixStarGraph n ⟨l.val - (n - 1), by omega⟩)
        v
        (if l.val = 0 then 1
          else if l.val < n then (if v.val = l.val then v.val else n + 2)
          else (if v.val = l.val - (n - 1) then v.val + 1 else n + 2))
        (bitsOfNat n x)
    have hother : ∀ l : Fin (2 * n - 1), l ≠ l0 → l ≠ l1 → l ≠ l2 → w l = false := by
      intro l hne0 hne1 hne2
      have hval0 : l.val ≠ 0 := fun h ↦ hne0 (Fin.ext h)
      have hval1 : l.val ≠ v.val := fun h ↦ hne1 (Fin.ext h)
      have hval2 : l.val ≠ v.val + (n - 1) := fun h ↦ hne2 (Fin.ext h)
      dsimp only [w]
      by_cases hlt : l.val < n
      · have hne : ¬(v.val = l.val) := fun h ↦ hval1 h.symm
        simp [hval0, hlt, hne, hconstZero]
      · have hne : ¬(v.val = l.val - (n - 1)) := by omega
        simp [hval0, hlt, hne, hconstZero]
    have hsub : (Finset.univ.filter fun l : Fin (2 * n - 1) ↦ w l = true) =
        ({l0, l1, l2} : Finset (Fin (2 * n - 1))).filter fun l ↦ w l = true := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      refine ⟨fun hw ↦ ⟨?_, hw⟩, fun h ↦ h.2⟩
      by_contra hnot; push Not at hnot
      rw [hother l hnot.1 hnot.2.1 hnot.2.2] at hw; exact Bool.noConfusion hw
    have h01 : l0 ≠ l1 := fun h ↦ hv0 (congrArg Fin.val h).symm
    have h02 : l0 ≠ l2 := fun h ↦ by have := congrArg Fin.val h; dsimp [l0, l2] at this; omega
    have h12 : l1 ≠ l2 := fun h ↦ by have := congrArg Fin.val h; dsimp [l1, l2] at this; omega
    have hcard_w : (Finset.univ.filter fun l : Fin (2 * n - 1) ↦ w l = true).card =
        (if w l0 = true then 1 else 0) + (if w l1 = true then 1 else 0) +
        (if w l2 = true then 1 else 0) := by
      rw [hsub]
      cases hw0 : w l0 <;> cases hw1 : w l1 <;> cases hw2 : w l2 <;>
        simp [Finset.filter_insert, Finset.filter_singleton, hw0, hw1, hw2, h01, h02, h12]
    let s : ℕ := ((Finset.range v.val).filter fun i ↦ x.testBit i = true).card
    have hs_le : s ≤ v.val := by
      simpa [Finset.card_range] using
        Finset.card_filter_le (Finset.range v.val) fun i ↦ x.testBit i = true
    have hs_eq_iff : s = v.val ↔ carryBit x v.val = true := by
      simp only [carryBit, decide_eq_true_eq, s]
      constructor
      · intro heq i hi
        have hfull : ((Finset.range v.val).filter fun i ↦ x.testBit i = true) =
            Finset.range v.val :=
          Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [Finset.card_range, heq])
        have hmem : i ∈ (Finset.range v.val).filter fun i ↦ x.testBit i = true :=
          hfull.symm ▸ Finset.mem_range.mpr hi
        exact (Finset.mem_filter.mp hmem).2
      · intro hall
        have hfull : ((Finset.range v.val).filter fun i ↦ x.testBit i = true) =
            Finset.range v.val := by
          ext i; simp only [Finset.mem_filter, Finset.mem_range, and_iff_left_iff_imp]; exact hall i
        rw [hfull, Finset.card_range]
    have hprefix_count :
        closedNbrCount (prefixStarGraph n v) (bitsOfNat n x) v =
          s + (if x.testBit v.val = true then 1 else 0) := by
      rw [closedNbrCount_eq_card_filter, closedNbr_prefixStar_center, Finset.filter_filter]
      have hset : (Finset.univ.filter fun u : Fin n ↦ u.val ≤ v.val ∧ bitsOfNat n x u = true) =
          (Finset.univ.filter fun u : Fin n ↦ u.val < v.val ∧ x.testBit u.val = true) ∪
          (if x.testBit v.val = true then {v} else ∅) := by
        ext u
        rw [Finset.mem_filter, Finset.mem_union, Finset.mem_filter]
        cases hbv : x.testBit v.val
        · simp only [Finset.mem_univ, true_and, Bool.false_eq_true, ↓reduceIte,
            Finset.notMem_empty, or_false, bitsOfNat]
          refine ⟨fun ⟨hle, hbu⟩ ↦ ?_, fun ⟨hlt, hbu⟩ ↦ ⟨le_of_lt hlt, hbu⟩⟩
          have hne : u.val ≠ v.val := fun h' ↦ by rw [h', hbv] at hbu; exact Bool.noConfusion hbu
          exact ⟨by omega, hbu⟩
        · simp only [Finset.mem_univ, true_and, ↓reduceIte, Finset.mem_singleton, bitsOfNat]
          constructor
          · rintro ⟨hle, hbu⟩
            by_cases heq : u = v
            · exact Or.inr heq
            · have hne : u.val ≠ v.val := fun h' ↦ heq (Fin.ext h')
              exact Or.inl ⟨by omega, hbu⟩
          · rintro (⟨hlt, hbu⟩ | rfl)
            · exact ⟨le_of_lt hlt, hbu⟩
            · exact ⟨le_rfl, hbv⟩
      have hdisj : Disjoint
          (Finset.univ.filter fun u : Fin n ↦ u.val < v.val ∧ x.testBit u.val = true)
          (if x.testBit v.val = true then ({v} : Finset (Fin n)) else ∅) := by
        split <;> simp [Finset.disjoint_singleton_right]
      have hlower :
          (Finset.univ.filter fun u : Fin n ↦ u.val < v.val ∧ x.testBit u.val = true).card = s := by
        refine Finset.card_bij (fun u _ ↦ u.val) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_
        · intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu.1, hu.2⟩
        · intro m hm
          simp only [Finset.mem_filter, Finset.mem_range] at hm
          exact ⟨⟨m, lt_trans hm.1 v.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.1, hm.2⟩,
            rfl⟩
      rw [hset, Finset.card_union_of_disjoint hdisj, hlower]
      split <;> simp
    have hw0_eq : w l0 = x.testBit v.val := by
      dsimp only [w, l0]
      simp only [↓reduceIte]
      apply Bool.eq_iff_iff.mpr
      rw [thresholdFn_eq_true_iff, closedNbrCount_bot]
      cases h : x.testBit v.val <;> simp [bitsOfNat, h]
    have hw1_eq : w l1 = decide (v.val ≤ s + if x.testBit v.val = true then 1 else 0) := by
      dsimp only [w, l1]
      simp only [hv0, v.isLt, ↓reduceDIte, ↓reduceIte, Fin.eta]
      rw [thresholdFn_eq_decide, hprefix_count]
    have hw2_eq : w l2 = decide (v.val + 1 ≤ s + if x.testBit v.val = true then 1 else 0) := by
      dsimp only [w, l2]
      have h2_0 : ¬(v.val + (n - 1) = 0) := by omega
      have h2_n : ¬(v.val + (n - 1) < n) := by omega
      have hsub_eq : v.val + (n - 1) - (n - 1) = v.val := by omega
      simp only [h2_0, h2_n, ↓reduceDIte, ↓reduceIte, hsub_eq, Fin.eta]
      rw [thresholdFn_eq_decide, hprefix_count]
    change decide ((Finset.univ.filter fun l : Fin (2 * n - 1) ↦ w l = true).card = 1 ∨
      (Finset.univ.filter fun l : Fin (2 * n - 1) ↦ w l = true).card = 2) = _
    rw [hcard_w, hw0_eq, hw1_eq, hw2_eq]
    apply Bool.eq_iff_iff.mpr
    cases hbv : x.testBit v.val
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Bool.false_xor, decide_eq_true_eq]
      rw [← hs_eq_iff]
      by_cases hseq : s = v.val
      · simp [hseq]
      · have hnot1 : ¬(v.val ≤ s) := by omega
        have hnot2 : ¬(v.val + 1 ≤ s) := by omega
        simp [hseq, hnot1, hnot2]
    · simp only [↓reduceIte, Bool.true_xor, Bool.not_eq_true', Bool.eq_false_iff,
        decide_eq_true_eq]
      rw [ne_eq, ← hs_eq_iff]
      by_cases hseq : s = v.val
      · simp [hseq]
      · have hnot2 : ¬(v.val + 1 ≤ s + 1) := by omega
        by_cases hs1 : v.val ≤ s + 1 <;> simp [hseq, hs1, hnot2]

/-- **Theorem 3.3** (`thm:exponential-cycles`, `phase.tex:87-92`): For every `n ≥ 2`, there is a
`(2n - 1)`-layer MSyDS on `Fin n` with threshold local functions and symmetric master functions
whose entire phase space consists of a single simple cycle of length `2 ^ n`. -/
theorem exists_singleCycle_twoPow (n : ℕ) (hn : 2 ≤ n) :
    ∃ (k : ℕ) (S : MSyDS (Fin n) k),
      k = 2 * n - 1 ∧
      S.AllThresholdLocal ∧
      S.AllSymmetricMaster ∧
      S.IsSingleCyclePhaseSpace := by
  refine ⟨2 * n - 1, binaryCounterSystem n, rfl,
    MSyDS.ofThreshold_allThresholdLocal _ _ _, ?_, ?_⟩
  · rw [MSyDS.allSymmetricMaster_iff]
    intro v
    rw [binaryCounterSystem, MSyDS.ofThreshold_masterFn]
    by_cases hv0 : v.val = 0
    · simp only [hv0, ↓reduceIte]
      exact isSymmetricMaster_norMaster (2 * n - 1)
    · simp only [hv0, ↓reduceIte]
      exact (isSymmetricMaster_iff _ _).mpr ⟨fun c ↦ decide (c = 1 ∨ c = 2), fun _ ↦ rfl⟩
  · rw [MSyDS.isSingleCyclePhaseSpace_iff]
    have hcard : 2 ^ Fintype.card (Fin n) = 2 ^ n := by simp [Fintype.card_fin]
    rw [hcard]
    refine ⟨fun t : Fin (2 ^ n) ↦ bitsOfNat n t.val, ?_⟩
    rw [MSyDS.isCycle_iff]
    refine ⟨Nat.two_pow_pos n, fun t₁ t₂ h ↦ Fin.ext (bitsOfNat_injective_mod n t₁.isLt t₂.isLt h),
      fun t ↦ binaryCounterSystem_step n hn t.val⟩

end Papers.arxiv_2503_12684
