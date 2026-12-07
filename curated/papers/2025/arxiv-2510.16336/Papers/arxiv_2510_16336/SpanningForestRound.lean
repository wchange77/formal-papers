module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pachara Sawettamalya, Huacheng Yu, "A
   (Very) Nearly Optimal Sketch for $k$-Edge Connectivity Certificates", arXiv:2510.16336,
   https://arxiv.org/abs/2510.16336. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.Finset.Density
public import CslibFrontier.Probability.HashFamily.Polynomial
public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2510_16336.Defs
public import Papers.arxiv_2510_16336.SparseRecovery
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Probability.KWiseIndependent
import CslibFrontier.Probability.KWiseIndependent.Polynomial
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2510_16336.SupportFind

/-!
# Single-Round 1-Support-Find and Space Bounds for the AGM Sketch ($\mathcal{M}_0$)

Single-round linear sketching layer and bit-space bounds for the Ahn–Guha–McGregor (SODA 2012)
spanning-forest sketch $\mathcal{M}_0$ used in `arXiv:2510.16336` (`main.tex:310, 330`):

* Concrete parameters `agmLevels n`, `agmHashPrime n`, `agmVerifyPrime n`, and `agmRounds n`.
* Per-round linear encoder `agmRoundEncode` and multi-round encoder `agmEncode` maintaining
  `OneSparseSketch (agmVerifyPrime n)` across `agmLevels n + 1` geometric subsampling levels
  driven by a pairwise-independent polynomial hash (`Fin 2 → ZMod (agmHashPrime n)`).
* Single-round false-positive bound `dens_agmCutFP_le` (`≤ (B + 1) * C(n,2) / p`) and
  pairwise-independence active-cut recovery bound `dens_agmRound_finds_edge_ge` (`≥ 1 / 16`).
* Exact and asymptotic bit-space bounds `agm_space_bound`: `O(log^3 n)` bits per vertex and
  `O(n * log^3 n)` bits total including the shared seed.
-/

public section

namespace Papers.arxiv_2510_16336

open Cslib.Probability Finset Fintype
open scoped BigOperators

/-! ### Concrete AGM sketch parameters -/

/-- Number of geometric subsampling levels `B = ⌈log₂(max C(n,2) 2)⌉ + 2`. -/
def agmLevels (n : ℕ) : ℕ :=
  Nat.clog 2 (max (n.choose 2) 2) + 2

/-- Prime modulus `q ∈ (2^B, 2^(B+1)]` for pairwise-independent subsampling. -/
noncomputable def agmHashPrime (n : ℕ) : ℕ :=
  choosePrime (2 ^ agmLevels n)

/-- Prime modulus `p ∈ (2^16 * (max n 2)^12, 2^17 * (max n 2)^12]` for verified 1-sparse
recovery. -/
noncomputable def agmVerifyPrime (n : ℕ) : ℕ :=
  choosePrime (2 ^ 16 * (max n 2) ^ 12)

/-- Number of independent Borůvka rounds `L = 200 * (⌈log₂(max n 2)⌉ + 1)`. -/
def agmRounds (n : ℕ) : ℕ :=
  200 * (Nat.clog 2 (max n 2) + 1)

/-- `agmHashPrime n` is prime. -/
theorem agmHashPrime_prime (n : ℕ) : (agmHashPrime n).Prime :=
  choosePrime_prime _

instance instNeZeroAgmHashPrime (n : ℕ) : NeZero (agmHashPrime n) :=
  ⟨(agmHashPrime_prime n).ne_zero⟩

/-- `agmVerifyPrime n` is prime. -/
theorem agmVerifyPrime_prime (n : ℕ) : (agmVerifyPrime n).Prime :=
  choosePrime_prime _

instance instNeZeroAgmVerifyPrime (n : ℕ) : NeZero (agmVerifyPrime n) :=
  ⟨(agmVerifyPrime_prime n).ne_zero⟩

/-- `2 ^ 16 * (max n 2) ^ 12 < agmVerifyPrime n`. -/
theorem lt_agmVerifyPrime (n : ℕ) : 2 ^ 16 * (max n 2) ^ 12 < agmVerifyPrime n :=
  lt_choosePrime _

/-- Lower bound `22 * (9 * (Nat.clog 2 n + 1)) ≤ agmRounds n` for `2 ≤ n`. -/
theorem agmRounds_ge {n : ℕ} (hn : 2 ≤ n) :
    22 * (9 * (Nat.clog 2 n + 1)) ≤ agmRounds n := by
  unfold agmRounds
  rw [max_eq_left hn]
  omega

/-- Coarse upper bound `agmRounds n ≤ 400 * n` for `2 ≤ n`. -/
theorem agmRounds_le {n : ℕ} (hn : 2 ≤ n) : agmRounds n ≤ 400 * n := by
  have hclog : Nat.clog 2 n ≤ n := by
    rw [Nat.clog_le_iff_le_pow (by decide)]
    exact Nat.le_of_lt Nat.lt_two_pow_self
  unfold agmRounds
  rw [max_eq_left hn]
  omega

/-- Coarse upper bound `agmLevels n + 1 ≤ 4 * n` for `2 ≤ n`. -/
theorem agmLevels_succ_le {n : ℕ} (hn : 2 ≤ n) : agmLevels n + 1 ≤ 4 * n := by
  have hchoose : n.choose 2 ≤ n ^ 2 := by
    rw [Nat.choose_two_right]
    calc n * (n - 1) / 2 ≤ n * (n - 1) := Nat.div_le_self _ _
      _ ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
      _ = n ^ 2 := (sq n).symm
  have hclog : Nat.clog 2 (max (n.choose 2) 2) ≤ 2 * n := by
    rw [Nat.clog_le_iff_le_pow (by decide)]
    have h2n : n ≤ 2 ^ n := Nat.le_of_lt Nat.lt_two_pow_self
    have hsq : n ^ 2 ≤ 2 ^ (2 * n) := by
      rw [mul_comm 2 n, pow_mul, sq, sq]
      exact Nat.mul_le_mul h2n h2n
    have h2 : 2 ≤ 2 ^ (2 * n) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (2 * n) := Nat.pow_le_pow_right (by decide) (by omega)
    exact max_le (hchoose.trans hsq) h2
  unfold agmLevels
  omega

/-- `4 * C(n, 2) ≤ 2 ^ agmLevels n`. -/
theorem four_mul_choose_le_two_pow_agmLevels (n : ℕ) :
    4 * n.choose 2 ≤ 2 ^ agmLevels n := by
  unfold agmLevels
  rw [pow_add]
  have h1 : max (n.choose 2) 2 ≤ 2 ^ Nat.clog 2 (max (n.choose 2) 2) :=
    Nat.le_pow_clog (by decide) _
  have hm : n.choose 2 ≤ max (n.choose 2) 2 := le_max_left _ _
  norm_num
  omega

/-- `C(n, 2) < agmHashPrime n`. -/
theorem choose_lt_agmHashPrime (n : ℕ) : n.choose 2 < agmHashPrime n := by
  have h1 := four_mul_choose_le_two_pow_agmLevels n
  have h2 : 2 ^ agmLevels n < agmHashPrime n := lt_choosePrime _
  omega

/-- `C(n, 2) ≤ agmVerifyPrime n`. -/
theorem choose_le_agmVerifyPrime (n : ℕ) : n.choose 2 ≤ agmVerifyPrime n := by
  have h1 : n.choose 2 ≤ n ^ 2 := by
    rw [Nat.choose_two_right]
    calc n * (n - 1) / 2 ≤ n * (n - 1) := Nat.div_le_self _ _
      _ ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
      _ = n ^ 2 := (sq n).symm
  have h2 : n ^ 2 ≤ (max n 2) ^ 12 := by
    calc n ^ 2 ≤ (max n 2) ^ 2 := Nat.pow_le_pow_left (le_max_left _ _) 2
      _ ≤ (max n 2) ^ 12 := Nat.pow_le_pow_right (by omega) (by decide)
  have h3 : 2 ^ 16 * (max n 2) ^ 12 < agmVerifyPrime n := lt_choosePrime _
  have h4 : (max n 2) ^ 12 ≤ 2 ^ 16 * (max n 2) ^ 12 :=
    Nat.le_mul_of_pos_left _ (by positivity)
  omega

/-- `2 < agmVerifyPrime n`. -/
theorem two_lt_agmVerifyPrime (n : ℕ) : 2 < agmVerifyPrime n := by
  have h3 : 2 ^ 16 * (max n 2) ^ 12 < agmVerifyPrime n := lt_choosePrime _
  have hpos : 2 ≤ 2 ^ 16 * (max n 2) ^ 12 := by
    have : 1 ≤ (max n 2) ^ 12 := Nat.one_le_pow _ _ (by omega)
    nlinarith
  omega

/-! ### Single Borůvka round: linear sketch, decoder, and probability bounds -/

/-- Seed for one Borůvka round: a pairwise-independent linear hash `(c₀, c₁)` over
`ZMod (agmHashPrime n)` and a verification point `α : ZMod (agmVerifyPrime n)`. -/
abbrev AgmRoundSeed (n : ℕ) : Type :=
  (Fin 2 → ZMod (agmHashPrime n)) × ZMod (agmVerifyPrime n)

/-- Full seed across all `agmRounds n` independent Borůvka rounds. -/
abbrev AgmSeed (n : ℕ) : Type :=
  Fin (agmRounds n) → AgmRoundSeed n

/-- Per-vertex sketch state for one Borůvka round: `B + 1` verified 1-sparse sketches. -/
abbrev AgmRoundVertexSketch (n : ℕ) : Type :=
  Fin (agmLevels n + 1) → OneSparseSketch (agmVerifyPrime n)

/-- Full per-vertex AGM sketch across all `agmRounds n` rounds. -/
abbrev AgmVertexSketch (n : ℕ) : Type :=
  Fin (agmRounds n) → AgmRoundVertexSketch n

/-- Subsampling predicate for round hash `c` at level `j`: level `0` keeps all edges; level
`j ≥ 1` keeps edges `e` with `(polynomialHash c e).val < 2^(B - j)`. -/
noncomputable def agmInLevel {n : ℕ} (c : Fin 2 → ZMod (agmHashPrime n))
    (j : Fin (agmLevels n + 1)) (e : Fin (n.choose 2)) : Prop :=
  j.val = 0 ∨
    (polynomialHash c (e.val : ZMod (agmHashPrime n))).val < 2 ^ (agmLevels n - j.val)

noncomputable instance instDecidableAgmInLevel {n : ℕ} (c : Fin 2 → ZMod (agmHashPrime n))
    (j : Fin (agmLevels n + 1)) (e : Fin (n.choose 2)) :
    Decidable (agmInLevel c j e) :=
  inferInstanceAs (Decidable (j.val = 0 ∨
    (polynomialHash c (e.val : ZMod (agmHashPrime n))).val < 2 ^ (agmLevels n - j.val)))

/-- Restrict a `ZMod p` vector to coordinates selected by `agmInLevel c j`. -/
noncomputable def agmRestrict {n p : ℕ} (c : Fin 2 → ZMod (agmHashPrime n))
    (j : Fin (agmLevels n + 1)) (x : Fin (n.choose 2) → ZMod p) :
    Fin (n.choose 2) → ZMod p :=
  fun e ↦ if agmInLevel c j e then x e else 0

private theorem agmRestrict_zero {n p : ℕ} (c : Fin 2 → ZMod (agmHashPrime n))
    (j : Fin (agmLevels n + 1)) :
    agmRestrict c j (0 : Fin (n.choose 2) → ZMod p) = 0 := by
  ext e; simp [agmRestrict]

private theorem agmRestrict_add {n p : ℕ} (c : Fin 2 → ZMod (agmHashPrime n))
    (j : Fin (agmLevels n + 1)) (x y : Fin (n.choose 2) → ZMod p) :
    agmRestrict c j (x + y) = agmRestrict c j x + agmRestrict c j y := by
  ext e; simp only [agmRestrict, Pi.add_apply]; split_ifs <;> simp

/-- One-round per-vertex linear encoder. -/
noncomputable def agmRoundEncode (n : ℕ) (seed : AgmRoundSeed n)
    (x : Fin (n.choose 2) → ℤ) : AgmRoundVertexSketch n :=
  fun j ↦ oneSparseEncode (agmVerifyPrime n) (n.choose 2) seed.2
    (agmRestrict seed.1 j (intVecMod (agmVerifyPrime n) x))

/-- `agmRoundEncode` maps `0` to `0`. -/
theorem agmRoundEncode_zero (n : ℕ) (seed : AgmRoundSeed n) :
    agmRoundEncode n seed 0 = 0 := by
  funext j
  simp [agmRoundEncode, intVecMod_zero, agmRestrict_zero]

/-- `agmRoundEncode` is additive. -/
theorem agmRoundEncode_add (n : ℕ) (seed : AgmRoundSeed n) (x y : Fin (n.choose 2) → ℤ) :
    agmRoundEncode n seed (x + y) = agmRoundEncode n seed x + agmRoundEncode n seed y := by
  funext j
  simp only [agmRoundEncode, Pi.add_apply, intVecMod_add, agmRestrict_add, oneSparseEncode_add]

/-- `agmRoundEncode` commutes with finite sums. -/
theorem agmRoundEncode_sum (n : ℕ) (seed : AgmRoundSeed n) {ι : Type*} (s : Finset ι)
    (f : ι → Fin (n.choose 2) → ℤ) :
    agmRoundEncode n seed (∑ i ∈ s, f i) = ∑ i ∈ s, agmRoundEncode n seed (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [agmRoundEncode_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, agmRoundEncode_add, ih]

/-- Full multi-round per-vertex linear encoder. -/
noncomputable def agmEncode (n : ℕ) (seeds : AgmSeed n) (x : Fin (n.choose 2) → ℤ) :
    AgmVertexSketch n :=
  fun r ↦ agmRoundEncode n (seeds r) x

/-- Round-`r` projection of `agmEncode`. -/
theorem agmEncode_apply (n : ℕ) (seeds : AgmSeed n) (x : Fin (n.choose 2) → ℤ)
    (r : Fin (agmRounds n)) :
    agmEncode n seeds x r = agmRoundEncode n (seeds r) x := by
  rfl

/-- `agmEncode` maps `0` to `0`. -/
theorem agmEncode_zero (n : ℕ) (seeds : AgmSeed n) :
    agmEncode n seeds 0 = 0 := by
  funext r; exact agmRoundEncode_zero n (seeds r)

/-- `agmEncode` is additive. -/
theorem agmEncode_add (n : ℕ) (seeds : AgmSeed n) (x y : Fin (n.choose 2) → ℤ) :
    agmEncode n seeds (x + y) = agmEncode n seeds x + agmEncode n seeds y := by
  funext r; exact agmRoundEncode_add n (seeds r) x y

/-- `agmEncode` commutes with finite sums. -/
theorem agmEncode_sum (n : ℕ) (seeds : AgmSeed n) {ι : Type*} (s : Finset ι)
    (f : ι → Fin (n.choose 2) → ℤ) :
    agmEncode n seeds (∑ i ∈ s, f i) = ∑ i ∈ s, agmEncode n seeds (f i) := by
  funext r
  simp only [agmEncode, Finset.sum_apply, agmRoundEncode_sum]

/-- One-round decoder returning the first decoded edge across levels `j = 0, ..., B`. -/
noncomputable def agmRoundDecode (n : ℕ) (seed : AgmRoundSeed n)
    (sk : AgmRoundVertexSketch n) : Option (OrderedPair n) :=
  let _ : Fact (agmVerifyPrime n).Prime := ⟨agmVerifyPrime_prime n⟩
  ((List.finRange (agmLevels n + 1)).findSome? fun j ↦
    oneSparseDecode (agmVerifyPrime n) (n.choose 2) seed.2 (sk j)).map
    (orderedPairEquivFin n).symm

/-- Encoded incidence vector of vertex `v` in `G` indexed by `Fin (n.choose 2)`. -/
noncomputable def vertexIncidenceFin {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    Fin (n.choose 2) → ℤ :=
  fun idx ↦ vertexIncidence G v ((orderedPairEquivFin n).symm idx)

/-- Coordinate evaluation of `vertexIncidenceFin`. -/
theorem vertexIncidenceFin_apply {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    (idx : Fin (n.choose 2)) :
    vertexIncidenceFin G v idx = vertexIncidence G v ((orderedPairEquivFin n).symm idx) := by
  rfl

/-- Cut incidence vector `x_S = ∑ v ∈ S, vertexIncidenceFin G v`. -/
noncomputable def cutIncidenceFin {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    Fin (n.choose 2) → ℤ :=
  ∑ v ∈ S, vertexIncidenceFin G v

/-- Linearity expansion of `cutIncidenceFin` as the sum of vertex incidence vectors. -/
theorem cutIncidenceFin_eq_sum {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    cutIncidenceFin G S = ∑ v ∈ S, vertexIncidenceFin G v := by
  rfl

/-- Every coordinate of `cutIncidenceFin G S` has absolute value at most `1`. -/
theorem cutIncidenceFin_abs_le_one {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (idx : Fin (n.choose 2)) :
    |cutIncidenceFin G S idx| ≤ 1 := by
  unfold cutIncidenceFin vertexIncidenceFin
  rw [Finset.sum_apply]
  exact sum_vertexIncidence_abs_le_one G S _

/-- Support membership of `cutIncidenceFin G S` matches `cutEdges G S`. -/
theorem mem_vectorSupport_cutIncidenceFin {n : ℕ} (G : SimpleGraph (Fin n))
    (S : Finset (Fin n)) (idx : Fin (n.choose 2)) :
    idx ∈ vectorSupport (cutIncidenceFin G S) ↔
      (orderedPairEquivFin n).symm idx ∈ cutEdges G S := by
  rw [mem_vectorSupport]
  unfold cutIncidenceFin vertexIncidenceFin
  rw [Finset.sum_apply]
  exact sum_vertexIncidence_ne_zero_iff G S _

/-- Cardinality of `vectorSupport (cutIncidenceFin G S)` equals `(cutEdges G S).card`. -/
theorem card_vectorSupport_cutIncidenceFin {n : ℕ} (G : SimpleGraph (Fin n))
    (S : Finset (Fin n)) :
    (vectorSupport (cutIncidenceFin G S)).card = (cutEdges G S).card := by
  refine Finset.card_bij (fun idx _ ↦ (orderedPairEquivFin n).symm idx) ?_ ?_ ?_
  · intro idx hidx; exact (mem_vectorSupport_cutIncidenceFin G S idx).mp hidx
  · intro _ _ _ _ h; exact (orderedPairEquivFin n).symm.injective h
  · intro e he
    refine ⟨orderedPairEquivFin n e, ?_, (orderedPairEquivFin n).symm_apply_apply e⟩
    rw [mem_vectorSupport_cutIncidenceFin, (orderedPairEquivFin n).symm_apply_apply]
    exact he

/-- False-positive event on cut `S` in a single round: some level `j` decodes to a non-crossing
coordinate. -/
def AgmCutFP {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (seed : AgmRoundSeed n) : Prop :=
  let _ : Fact (agmVerifyPrime n).Prime := ⟨agmVerifyPrime_prime n⟩
  ∃ j : Fin (agmLevels n + 1), ∃ e : Fin (n.choose 2),
    oneSparseDecode (agmVerifyPrime n) (n.choose 2) seed.2
      (agmRoundEncode n seed (cutIncidenceFin G S) j) = some e ∧
    cutIncidenceFin G S e = 0

/-- If `¬ AgmCutFP G S seed` and `agmRoundDecode` returns `some e`, then `e ∈ cutEdges G S`. -/
theorem mem_cutEdges_of_agmRoundDecode_of_not_fp {n : ℕ} {G : SimpleGraph (Fin n)}
    {S : Finset (Fin n)} {seed : AgmRoundSeed n} (hnofp : ¬ AgmCutFP G S seed)
    {e : OrderedPair n}
    (hdec : agmRoundDecode n seed (agmRoundEncode n seed (cutIncidenceFin G S)) = some e) :
    e ∈ cutEdges G S := by
  unfold agmRoundDecode at hdec
  dsimp only at hdec
  rw [Option.map_eq_some_iff] at hdec
  obtain ⟨idx, hfs, rfl⟩ := hdec
  obtain ⟨j, _, hj⟩ := List.exists_of_findSome?_eq_some hfs
  have hne0 : cutIncidenceFin G S idx ≠ 0 := fun h0 ↦ hnofp ⟨j, idx, hj, h0⟩
  exact (mem_vectorSupport_cutIncidenceFin G S idx).mp ((mem_vectorSupport _ _).mpr hne0)

/-- Exact false-positive density bound for a single cut `S` in one round: at most
`(B + 1) * C(n, 2) / p`. -/
theorem dens_agmCutFP_le {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    [DecidablePred (AgmCutFP G S)] :
    ((Finset.univ.filter (AgmCutFP G S)).dens : ℝ) ≤
      ((agmLevels n + 1 : ℕ) : ℝ) * (n.choose 2 : ℝ) / (agmVerifyPrime n : ℝ) := by
  classical
  have : Fact (agmVerifyPrime n).Prime := ⟨agmVerifyPrime_prime n⟩
  set p := agmVerifyPrime n
  set m := n.choose 2
  set B := agmLevels n
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (agmVerifyPrime_prime n).pos
  have hcard_c_pos : (0 : ℝ) < (Fintype.card (Fin 2 → ZMod (agmHashPrime n)) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hper_c : ∀ c : Fin 2 → ZMod (agmHashPrime n),
      (Finset.univ.filter fun α : ZMod p ↦ AgmCutFP G S (c, α)).card ≤ (B + 1) * m := by
    intro c
    let badLevel (j : Fin (B + 1)) : Finset (ZMod p) :=
      Finset.univ.filter fun α : ZMod p ↦
        ∃ e : Fin m,
          oneSparseDecode p m α
            (oneSparseEncode p m α (agmRestrict c j (intVecMod p (cutIncidenceFin G S)))) =
            some e ∧
          agmRestrict c j (intVecMod p (cutIncidenceFin G S)) e = 0
    have hsub : (Finset.univ.filter fun α : ZMod p ↦ AgmCutFP G S (c, α)) ⊆
        Finset.univ.biUnion badLevel := by
      intro α hα
      obtain ⟨-, j, e, hdec, hzero⟩ := Finset.mem_filter.mp hα
      refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr
        ⟨Finset.mem_univ α, e, hdec, ?_⟩⟩
      unfold agmRestrict
      rw [intVecMod_apply, hzero]
      simp
    calc (Finset.univ.filter fun α : ZMod p ↦ AgmCutFP G S (c, α)).card
        ≤ (Finset.univ.biUnion badLevel).card := Finset.card_le_card hsub
      _ ≤ ∑ j : Fin (B + 1), (badLevel j).card := Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin (B + 1), m := Finset.sum_le_sum fun j _ ↦
          oneSparseDecode_falsePositive_card_le _
      _ = (B + 1) * m := by simp
  have htot : (Finset.univ.filter (AgmCutFP G S)).card ≤
      Fintype.card (Fin 2 → ZMod (agmHashPrime n)) * ((B + 1) * m) := by
    have hfib : (Finset.univ.filter (AgmCutFP G S)).card =
        ∑ c : Fin 2 → ZMod (agmHashPrime n),
          (Finset.univ.filter fun α : ZMod p ↦ AgmCutFP G S (c, α)).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun s _ ↦ ⟨s.1, s.2⟩) ?_ ?_ ?_
      · intro s hs
        rw [Finset.mem_sigma]
        exact ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hs).2⟩⟩
      · intro s₁ _ s₂ _ heq
        exact Prod.ext (congrArg Sigma.fst heq) (by simpa using congrArg Sigma.snd heq)
      · intro x hx
        rw [Finset.mem_sigma] at hx
        exact ⟨(x.1, x.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hx.2).2⟩, rfl⟩
    rw [hfib]
    calc ∑ c : Fin 2 → ZMod (agmHashPrime n),
            (Finset.univ.filter fun α : ZMod p ↦ AgmCutFP G S (c, α)).card
        ≤ ∑ _c : Fin 2 → ZMod (agmHashPrime n), (B + 1) * m :=
          Finset.sum_le_sum fun c _ ↦ hper_c c
      _ = Fintype.card (Fin 2 → ZMod (agmHashPrime n)) * ((B + 1) * m) := by simp
  have hden_pos : (0 : ℝ) <
      ((Fintype.card (Fin 2 → ZMod (agmHashPrime n)) * p : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos Fintype.card_pos (agmVerifyPrime_prime n).pos
  have htot_r : ((Finset.univ.filter (AgmCutFP G S)).card : ℝ) ≤
      (Fintype.card (Fin 2 → ZMod (agmHashPrime n)) : ℝ) * (((B + 1 : ℕ) : ℝ) * (m : ℝ)) := by
    exact_mod_cast htot
  simp only [Finset.dens, NNRat.cast_div, NNRat.cast_natCast, Fintype.card_prod, ZMod.card]
  rw [div_le_div_iff₀ hden_pos hp_pos, Nat.cast_mul]
  nlinarith

/-- Pairwise-independence hitting lemma: if `(cutEdges G S).Nonempty`, then with hash density at
least `1 / 8`, some level `j` isolates a unique crossing edge of `S`. -/
private theorem dens_agmRound_isolates_ge {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (hact : (cutEdges G S).Nonempty)
    [DecidablePred fun c : Fin 2 → ZMod (agmHashPrime n) ↦
      ∃ j : Fin (agmLevels n + 1),
        ((vectorSupport (cutIncidenceFin G S)).filter (agmInLevel c j)).card = 1] :
    ((1 : ℝ) / 8) ≤
      ((Finset.univ.filter fun c : Fin 2 → ZMod (agmHashPrime n) ↦
        ∃ j : Fin (agmLevels n + 1),
          ((vectorSupport (cutIncidenceFin G S)).filter (agmInLevel c j)).card = 1).dens : ℝ) := by
  have : Fact (agmHashPrime n).Prime := ⟨agmHashPrime_prime n⟩
  set R := vectorSupport (cutIncidenceFin G S)
  set d := R.card
  set B := agmLevels n
  set q := agmHashPrime n
  have hd_pos : 1 ≤ d := by
    rw [show d = (cutEdges G S).card from card_vectorSupport_cutIncidenceFin G S]
    exact Finset.one_le_card.mpr hact
  by_cases hd1 : d = 1
  · refine (by norm_num : (1 : ℝ) / 8 ≤ (1 : ℝ)).trans_eq ?_
    have h1 : (1 : ℝ) = ((Finset.univ : Finset (Fin 2 → ZMod (agmHashPrime n))).dens : ℝ) := by
      rw [Finset.dens_univ]; norm_num
    rw [h1]
    congr 2
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, true_iff]
    refine ⟨⟨0, Nat.zero_lt_succ B⟩, ?_⟩
    have hfilt : R.filter (agmInLevel c ⟨0, Nat.zero_lt_succ B⟩) = R := by
      ext e
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro _; exact Or.inl rfl
    change (R.filter (agmInLevel c ⟨0, Nat.zero_lt_succ B⟩)).card = 1
    rw [hfilt]
    exact hd1
  · have hd2 : 2 ≤ d := by omega
    have hq_lo : 2 ^ B < q := lt_choosePrime _
    have hq_hi : q ≤ 2 ^ (B + 1) := by
      have h := choosePrime_le_two_mul (n := 2 ^ B) Nat.one_le_two_pow
      rw [pow_succ']
      exact h
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (agmHashPrime_prime n).pos
    have hd_le_m : d ≤ n.choose 2 := (Finset.card_le_univ R).trans (by simp)
    let pProb : ℕ → ℝ := fun j ↦ ((2 ^ (B - j) : ℕ) : ℝ) / (q : ℝ)
    have hp1 : (1 : ℝ) / 2 ≤ (d : ℝ) * pProb 1 := by
      dsimp only [pProb]
      rw [← mul_div_assoc, le_div_iff₀ hq_pos]
      have hB2 : 2 ≤ B := by unfold B agmLevels; omega
      have hpow : 2 ^ (B + 1) = 4 * 2 ^ (B - 1) := by
        have : B + 1 = (B - 1) + 2 := by omega
        rw [this, pow_add]; ring
      have hq_r : (q : ℝ) ≤ 4 * ((2 ^ (B - 1) : ℕ) : ℝ) := by
        exact_mod_cast (hq_hi.trans_eq hpow)
      have hd_r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
      nlinarith [show (0 : ℝ) ≤ ((2 ^ (B - 1) : ℕ) : ℝ) by positivity]
    have hpB : (d : ℝ) * pProb B < (1 : ℝ) / 4 := by
      dsimp only [pProb]
      rw [Nat.sub_self, pow_zero, Nat.cast_one, ← mul_div_assoc, mul_one, div_lt_iff₀ hq_pos]
      have h4m : 4 * n.choose 2 < q :=
        lt_of_le_of_lt (four_mul_choose_le_two_pow_agmLevels n) hq_lo
      have hd_r : (d : ℝ) ≤ (n.choose 2 : ℝ) := by exact_mod_cast hd_le_m
      have h4m_r : 4 * (n.choose 2 : ℝ) < (q : ℝ) := by exact_mod_cast h4m
      linarith
    let goodJ : Finset ℕ := (Finset.Icc 1 B).filter fun j ↦ (1 : ℝ) / 4 ≤ (d : ℝ) * pProb j
    have hB1 : 1 ≤ B := by unfold B agmLevels; omega
    have h1_mem : 1 ∈ goodJ :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hB1⟩, by linarith⟩
    set jStar := goodJ.max' ⟨1, h1_mem⟩
    have hj_mem : jStar ∈ goodJ := Finset.max'_mem goodJ ⟨1, h1_mem⟩
    have hj_icc : 1 ≤ jStar ∧ jStar ≤ B := Finset.mem_Icc.mp (Finset.mem_filter.mp hj_mem).1
    have hj_lo : (1 : ℝ) / 4 ≤ (d : ℝ) * pProb jStar := (Finset.mem_filter.mp hj_mem).2
    have hj_lt_B : jStar < B := by
      by_contra hge
      have heq : jStar = B := by omega
      linarith [heq ▸ hj_lo, hpB]
    have hj_succ_lt : (d : ℝ) * pProb (jStar + 1) < (1 : ℝ) / 4 := by
      by_contra hge
      push Not at hge
      have hmem : jStar + 1 ∈ goodJ :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hge⟩
      exact not_lt_of_ge (Finset.le_max' goodJ (jStar + 1) hmem) (Nat.lt_succ_self jStar)
    have hj_hi : (d : ℝ) * pProb jStar < (1 : ℝ) / 2 := by
      have hdouble : pProb jStar = 2 * pProb (jStar + 1) := by
        dsimp only [pProb]
        have hsub : B - jStar = (B - (jStar + 1)) + 1 := by omega
        rw [hsub, pow_succ]
        push_cast
        ring
      rw [hdouble]
      linarith
    have hinj : Function.Injective (fun e : Fin (n.choose 2) ↦ (e.val : ZMod q)) := by
      intro e₁ e₂ heq
      have hlt1 : e₁.val < q := lt_trans e₁.isLt (choose_lt_agmHashPrime n)
      have hlt2 : e₂.val < q := lt_trans e₂.isLt (choose_lt_agmHashPrime n)
      have hval := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hval
      exact Fin.ext hval
    have hh2 : IsKWiseIndependentHash 2
        (fun (c : Fin 2 → ZMod q) (e : Fin (n.choose 2)) ↦ polynomialHash c (e.val : ZMod q)) :=
      (isKWiseIndependentHash_polynomialHash (F := ZMod q) 2).comp hinj
    let jFin : Fin (B + 1) := ⟨jStar, by omega⟩
    let ind : ZMod q → ℝ := fun y ↦ if y.val < 2 ^ (B - jStar) then 1 else 0
    have hcard_ind : #{y : ZMod q | y.val < 2 ^ (B - jStar)} = 2 ^ (B - jStar) := by
      have hhi : 2 ^ (B - jStar) ≤ q :=
        (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le B jStar)).trans hq_lo.le
      have hbij : #{y : ZMod q | y.val < 2 ^ (B - jStar)} =
          (Finset.range (2 ^ (B - jStar))).card := by
        refine Finset.card_bij (fun (y : ZMod q) _ ↦ y.val) ?_ ?_ ?_
        · intro y hy; rw [Finset.mem_range]; exact (Finset.mem_filter.mp hy).2
        · intro y₁ _ y₂ _ heq; exact ZMod.val_injective q heq
        · intro a ha
          rw [Finset.mem_range] at ha
          refine ⟨(a : ZMod q), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            ZMod.val_natCast_of_lt (lt_of_lt_of_le ha hhi)⟩
          rwa [ZMod.val_natCast_of_lt (lt_of_lt_of_le ha hhi)]
      rw [hbij, Finset.card_range]
    have hexp_ind : (𝔼 y : ZMod q, ind y) = pProb jStar := by
      dsimp only [ind, pProb]
      rw [Fintype.expect_boole, Finset.dens, NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_natCast,
        ZMod.card, hcard_ind]
    have hX_eq : ∀ c : Fin 2 → ZMod q,
        ((R.filter (agmInLevel c jFin)).card : ℝ) =
          ∑ e ∈ R, ind (polynomialHash c (e.val : ZMod q)) := by
      intro c
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      have hiff : agmInLevel c jFin e ↔
          (polynomialHash c (e.val : ZMod q)).val < 2 ^ (B - jStar) := by
        unfold agmInLevel
        simp only [jFin, B, show jStar ≠ 0 by omega, false_or]
      dsimp only [ind]
      by_cases hcond : (polynomialHash c (e.val : ZMod q)).val < 2 ^ (B - jStar)
      · have h1 : agmInLevel c jFin e := hiff.mpr hcond
        simp [h1, hcond]
      · have h1 : ¬ agmInLevel c jFin e := fun h ↦ hcond (hiff.mp h)
        simp [h1, hcond]
    have hbonf : ∀ c : Fin 2 → ZMod q,
        (∑ e ∈ R, ind (polynomialHash c (e.val : ZMod q))) -
          (∑ e₁ ∈ R, ∑ e₂ ∈ R.erase e₁,
            ind (polynomialHash c (e₁.val : ZMod q)) *
              ind (polynomialHash c (e₂.val : ZMod q))) ≤
          if (R.filter (agmInLevel c jFin)).card = 1 then (1 : ℝ) else 0 := by
      intro c
      set k : ℕ := (R.filter (agmInLevel c jFin)).card
      have h1 : ∑ e ∈ R, ind (polynomialHash c (e.val : ZMod q)) = (k : ℝ) := (hX_eq c).symm
      have h2 : (∑ e₁ ∈ R, ∑ e₂ ∈ R.erase e₁,
          ind (polynomialHash c (e₁.val : ZMod q)) *
            ind (polynomialHash c (e₂.val : ZMod q))) = (k : ℝ) * ((k : ℝ) - 1) := by
        have hsq : (∑ e₁ ∈ R, ∑ e₂ ∈ R,
            ind (polynomialHash c (e₁.val : ZMod q)) *
              ind (polynomialHash c (e₂.val : ZMod q))) = (k : ℝ) ^ 2 := by
          rw [sq, ← Finset.sum_mul_sum, h1]
        have hdiag : ∀ e₁ ∈ R,
            (∑ e₂ ∈ R, ind (polynomialHash c (e₁.val : ZMod q)) *
              ind (polynomialHash c (e₂.val : ZMod q))) =
            ind (polynomialHash c (e₁.val : ZMod q)) +
              ∑ e₂ ∈ R.erase e₁, ind (polynomialHash c (e₁.val : ZMod q)) *
                ind (polynomialHash c (e₂.val : ZMod q)) := by
          intro e₁ he₁
          rw [← Finset.add_sum_erase _ _ he₁]
          congr 1
          dsimp only [ind]; split_ifs <;> norm_num
        have hsum_split : (∑ e₁ ∈ R, ∑ e₂ ∈ R,
            ind (polynomialHash c (e₁.val : ZMod q)) *
              ind (polynomialHash c (e₂.val : ZMod q))) =
            (∑ e₁ ∈ R, ind (polynomialHash c (e₁.val : ZMod q))) +
              ∑ e₁ ∈ R, ∑ e₂ ∈ R.erase e₁,
                ind (polynomialHash c (e₁.val : ZMod q)) *
                  ind (polynomialHash c (e₂.val : ZMod q)) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl hdiag
        linarith
      rw [h1, h2]
      rcases k with _ | _ | k'
      · simp
      · simp
      · simp only [show k' + 1 + 1 ≠ 1 by omega, ↓reduceIte]
        have hk2 : (2 : ℝ) ≤ ((k' + 1 + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 2 ≤ k' + 1 + 1)
        nlinarith
    have hE1 : (𝔼 c : Fin 2 → ZMod q, ∑ e ∈ R, ind (polynomialHash c (e.val : ZMod q))) =
        (d : ℝ) * pProb jStar := by
      rw [expect_sum_comm]
      have hterm : ∀ e ∈ R, (𝔼 c : Fin 2 → ZMod q, ind (polynomialHash c (e.val : ZMod q))) =
          pProb jStar := by
        intro e _
        have h := (hh2.mono (by decide : 1 ≤ 2)).expect_prod (T := {e}) (by simp) (fun _ y ↦ ind y)
        simpa [hexp_ind] using h
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hE2 : (𝔼 c : Fin 2 → ZMod q, ∑ e₁ ∈ R, ∑ e₂ ∈ R.erase e₁,
        ind (polynomialHash c (e₁.val : ZMod q)) *
          ind (polynomialHash c (e₂.val : ZMod q))) =
        (d : ℝ) * ((d : ℝ) - 1) * (pProb jStar) ^ 2 := by
      rw [expect_sum_comm]
      have houter : ∀ e₁ ∈ R,
          (𝔼 c : Fin 2 → ZMod q, ∑ e₂ ∈ R.erase e₁,
            ind (polynomialHash c (e₁.val : ZMod q)) *
              ind (polynomialHash c (e₂.val : ZMod q))) =
          ((d : ℝ) - 1) * (pProb jStar) ^ 2 := by
        intro e₁ he₁
        rw [expect_sum_comm]
        have hinner : ∀ e₂ ∈ R.erase e₁,
            (𝔼 c : Fin 2 → ZMod q,
              ind (polynomialHash c (e₁.val : ZMod q)) *
                ind (polynomialHash c (e₂.val : ZMod q))) = (pProb jStar) ^ 2 := by
          intro e₂ he₂
          have hne : e₁ ≠ e₂ := (Finset.ne_of_mem_erase he₂).symm
          have hcard2 : ({e₁, e₂} : Finset (Fin (n.choose 2))).card ≤ 2 := by
            rw [Finset.card_pair hne]
          have h := hh2.expect_prod (T := {e₁, e₂}) hcard2 (fun _ y ↦ ind y)
          simp_rw [Finset.prod_pair hne] at h
          rw [hexp_ind, ← sq] at h
          exact h
        rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul,
          Finset.card_erase_of_mem he₁, Nat.cast_sub hd_pos, Nat.cast_one]
      rw [Finset.sum_congr rfl houter, Finset.sum_const, nsmul_eq_mul]
      ring
    have hdens_jFin : ((1 : ℝ) / 8) ≤
        ((Finset.univ.filter fun c : Fin 2 → ZMod q ↦
          (R.filter (agmInLevel c jFin)).card = 1).dens : ℝ) := by
      rw [← Fintype.expect_boole (𝕜 := ℝ)]
      have hexp_le : (𝔼 c : Fin 2 → ZMod q,
          ((∑ e ∈ R, ind (polynomialHash c (e.val : ZMod q))) -
            (∑ e₁ ∈ R, ∑ e₂ ∈ R.erase e₁,
              ind (polynomialHash c (e₁.val : ZMod q)) *
                ind (polynomialHash c (e₂.val : ZMod q))))) ≤
          𝔼 c : Fin 2 → ZMod q, if (R.filter (agmInLevel c jFin)).card = 1 then (1 : ℝ) else 0 :=
        expect_le_expect fun c _ ↦ hbonf c
      rw [expect_sub_distrib, hE1, hE2] at hexp_le
      have hp_nn : 0 ≤ pProb jStar := by dsimp only [pProb]; positivity
      have hquad : (1 : ℝ) / 8 ≤
          (d : ℝ) * pProb jStar - (d : ℝ) * ((d : ℝ) - 1) * (pProb jStar) ^ 2 := by
        nlinarith [sq_nonneg ((d : ℝ) * pProb jStar)]
      exact hquad.trans hexp_le
    refine hdens_jFin.trans ?_
    have hle_q : (Finset.univ.filter fun c : Fin 2 → ZMod q ↦
          (R.filter (agmInLevel c jFin)).card = 1).dens ≤
        (Finset.univ.filter fun c : Fin 2 → ZMod (agmHashPrime n) ↦
          ∃ j : Fin (agmLevels n + 1),
            ((vectorSupport (cutIncidenceFin G S)).filter (agmInLevel c j)).card = 1).dens := by
      apply Finset.dens_le_dens
      intro c hc
      rw [Finset.mem_filter] at hc ⊢
      exact ⟨Finset.mem_univ _, ⟨jFin, hc.2⟩⟩
    exact_mod_cast (show _ ≤ _ from by convert hle_q using 2; ext c; simp)

/-- Combined single-round success probability for an active cut `S`: when `2 ≤ n`, with seed
density at least `1 / 16`, `agmRoundDecode` returns a genuine crossing edge in `cutEdges G S`. -/
theorem dens_agmRound_finds_edge_ge {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n))
    (S : Finset (Fin n)) (hact : (cutEdges G S).Nonempty)
    [DecidablePred fun seed : AgmRoundSeed n ↦
      ∃ e ∈ cutEdges G S,
        agmRoundDecode n seed (agmRoundEncode n seed (cutIncidenceFin G S)) = some e] :
    ((1 : ℝ) / 16) ≤
      ((Finset.univ.filter fun seed : AgmRoundSeed n ↦
        ∃ e ∈ cutEdges G S,
          agmRoundDecode n seed (agmRoundEncode n seed (cutIncidenceFin G S)) = some e).dens :
        ℝ) := by
  classical
  have : Fact (agmVerifyPrime n).Prime := ⟨agmVerifyPrime_prime n⟩
  set p := agmVerifyPrime n
  set m := n.choose 2
  set B := agmLevels n
  set q := agmHashPrime n
  let evIso : Finset (AgmRoundSeed n) :=
    Finset.univ.filter fun seed ↦
      ∃ j : Fin (B + 1),
        ((vectorSupport (cutIncidenceFin G S)).filter (agmInLevel seed.1 j)).card = 1
  let evFP : Finset (AgmRoundSeed n) := Finset.univ.filter (AgmCutFP G S)
  let evGood : Finset (AgmRoundSeed n) :=
    Finset.univ.filter fun seed ↦
      ∃ e ∈ cutEdges G S,
        agmRoundDecode n seed (agmRoundEncode n seed (cutIncidenceFin G S)) = some e
  have hsub : evIso \ evFP ⊆ evGood := by
    intro seed hseed
    obtain ⟨hiso, hnofp⟩ := Finset.mem_sdiff.mp hseed
    obtain ⟨-, j₀, hcard1⟩ := Finset.mem_filter.mp hiso
    have hnofp' : ¬ AgmCutFP G S seed := fun h ↦
      hnofp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    obtain ⟨e₀, he₀_eq⟩ := Finset.card_eq_one.mp hcard1
    have hlt_p : ∀ idx, |cutIncidenceFin G S idx| < (p : ℤ) := fun idx ↦ by
      have h1 := cutIncidenceFin_abs_le_one G S idx
      have h2 : (2 : ℤ) < (p : ℤ) := by exact_mod_cast two_lt_agmVerifyPrime n
      linarith
    have hsupp_j₀ :
        zmodSupport (agmRestrict seed.1 j₀ (intVecMod p (cutIncidenceFin G S))) = {e₀} := by
      rw [← he₀_eq]
      ext idx
      simp only [mem_zmodSupport, Finset.mem_filter, agmRestrict]
      rw [← zmodSupport_intVecMod_eq (cutIncidenceFin G S) hlt_p, mem_zmodSupport]
      by_cases h : agmInLevel seed.1 j₀ idx <;> simp [h]
    have he₀_mem : e₀ ∈ vectorSupport (cutIncidenceFin G S) := by
      have hm1 : e₀ ∈ (vectorSupport (cutIncidenceFin G S)).filter (agmInLevel seed.1 j₀) := by
        rw [he₀_eq]; exact Finset.mem_singleton_self e₀
      exact (Finset.mem_filter.mp hm1).1
    have he₀_in : agmInLevel seed.1 j₀ e₀ := by
      have hm1 : e₀ ∈ (vectorSupport (cutIncidenceFin G S)).filter (agmInLevel seed.1 j₀) := by
        rw [he₀_eq]; exact Finset.mem_singleton_self e₀
      exact (Finset.mem_filter.mp hm1).2
    have hpm : agmRestrict seed.1 j₀ (intVecMod p (cutIncidenceFin G S)) e₀ = 1 ∨
        agmRestrict seed.1 j₀ (intVecMod p (cutIncidenceFin G S)) e₀ = -1 := by
      have habs := cutIncidenceFin_abs_le_one G S e₀
      have hne : cutIncidenceFin G S e₀ ≠ 0 := (mem_vectorSupport _ _).mp he₀_mem
      have hcases : cutIncidenceFin G S e₀ = 1 ∨ cutIncidenceFin G S e₀ = -1 := by
        rcases abs_le.mp habs with ⟨hlo, hhi⟩; omega
      unfold agmRestrict
      rw [ite_eq_left he₀_in, intVecMod_apply]
      rcases hcases with h1 | hm1
      · left; rw [h1]; simp
      · right; rw [hm1]; simp
    have hdec_j₀ :
        oneSparseDecode p m seed.2 (agmRoundEncode n seed (cutIncidenceFin G S) j₀) = some e₀ :=
      oneSparseDecode_exact (choose_le_agmVerifyPrime n) seed.2 hsupp_j₀ hpm
    have hfind_some : ∃ j : Fin (B + 1), ∃ e : Fin m,
        ((List.finRange (B + 1)).findSome? fun j ↦
          oneSparseDecode p m seed.2 (agmRoundEncode n seed (cutIncidenceFin G S) j)) = some e ∧
        oneSparseDecode p m seed.2 (agmRoundEncode n seed (cutIncidenceFin G S) j) = some e := by
      cases hfs : (List.finRange (B + 1)).findSome?
          (fun j ↦ oneSparseDecode p m seed.2 (agmRoundEncode n seed (cutIncidenceFin G S) j)) with
      | none =>
        have hnone := List.findSome?_eq_none_iff.mp hfs j₀ (List.mem_finRange j₀)
        rw [hdec_j₀] at hnone
        simp at hnone
      | some e =>
        obtain ⟨j, _, hj⟩ := List.exists_of_findSome?_eq_some hfs
        exact ⟨j, e, rfl, hj⟩
    obtain ⟨j, e, hfs, hj_dec⟩ := hfind_some
    have he_ne0 : cutIncidenceFin G S e ≠ 0 := fun h0 ↦ hnofp' ⟨j, e, hj_dec, h0⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (orderedPairEquivFin n).symm e, ?_, ?_⟩
    · exact (mem_vectorSupport_cutIncidenceFin G S e).mp ((mem_vectorSupport _ _).mpr he_ne0)
    · unfold agmRoundDecode
      dsimp only
      rw [hfs]
      rfl
  have hiso_dens : ((1 : ℝ) / 8) ≤ (evIso.dens : ℝ) := by
    have h1 := dens_agmRound_isolates_ge G S hact
    have heq : (evIso.dens : ℝ) =
        ((Finset.univ.filter fun c : Fin 2 → ZMod q ↦
          ∃ j : Fin (B + 1),
            ((vectorSupport (cutIncidenceFin G S)).filter (agmInLevel c j)).card = 1).dens :
          ℝ) := by
      rw [← Fintype.expect_boole (𝕜 := ℝ), ← Fintype.expect_boole (𝕜 := ℝ)]
      exact Fintype.expect_comp_fst
        (fun c : Fin 2 → ZMod q ↦
          if ∃ j : Fin (B + 1),
              ((vectorSupport (cutIncidenceFin G S)).filter (agmInLevel c j)).card = 1
            then (1 : ℝ) else 0)
    linarith
  have hfp_dens : (evFP.dens : ℝ) ≤ ((1 : ℝ) / 16) := by
    have h1 := dens_agmCutFP_le G S
    have hB_le : B + 1 ≤ 4 * n := by
      have hchoose : n.choose 2 ≤ n ^ 2 := by
        rw [Nat.choose_two_right]
        calc n * (n - 1) / 2 ≤ n * (n - 1) := Nat.div_le_self _ _
          _ ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
          _ = n ^ 2 := (sq n).symm
      have hclog : Nat.clog 2 (max (n.choose 2) 2) ≤ 2 * n := by
        rw [Nat.clog_le_iff_le_pow (by decide)]
        have h2n : n ≤ 2 ^ n := Nat.le_of_lt Nat.lt_two_pow_self
        have hsq : n ^ 2 ≤ 2 ^ (2 * n) := by
          rw [mul_comm 2 n, pow_mul, sq, sq]
          exact Nat.mul_le_mul h2n h2n
        have h2 : 2 ≤ 2 ^ (2 * n) := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (2 * n) := Nat.pow_le_pow_right (by decide) (by omega)
        exact max_le (hchoose.trans hsq) h2
      unfold B agmLevels
      omega
    have hm_le : m ≤ n ^ 2 := by
      rw [show m = n.choose 2 from rfl, Nat.choose_two_right]
      calc n * (n - 1) / 2 ≤ n * (n - 1) := Nat.div_le_self _ _
        _ ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
        _ = n ^ 2 := (sq n).symm
    have hp_ge : 2 ^ 16 * n ^ 12 < p := by
      have hmax : max n 2 = n := max_eq_left hn
      have hlt : 2 ^ 16 * (max n 2) ^ 12 < p := lt_choosePrime _
      rwa [hmax] at hlt
    have hnum_le : (B + 1) * m * 16 ≤ p := by
      have hn12 : n ^ 3 ≤ n ^ 12 := Nat.pow_le_pow_right (by omega) (by decide)
      calc (B + 1) * m * 16 ≤ (4 * n) * (n ^ 2) * 16 := by gcongr
        _ = 64 * n ^ 3 := by ring
        _ ≤ 2 ^ 16 * n ^ 12 := by nlinarith
        _ ≤ p := hp_ge.le
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (agmVerifyPrime_prime n).pos
    refine h1.trans ?_
    rw [div_le_iff₀ hp_pos]
    have hnum_r : ((B + 1 : ℕ) : ℝ) * (m : ℝ) * 16 ≤ (p : ℝ) := by exact_mod_cast hnum_le
    linarith
  have hsdiff : (evIso.dens : ℝ) - (evFP.dens : ℝ) ≤ ((evIso \ evFP).dens : ℝ) := by
    have hc : evIso.card ≤ (evIso \ evFP).card + evFP.card := by
      have hsub_u : evIso ⊆ (evIso \ evFP) ∪ evFP := by
        intro x hx; by_cases h : x ∈ evFP <;> simp [hx, h]
      exact (Finset.card_le_card hsub_u).trans (Finset.card_union_le _ _)
    have hc_r : (evIso.card : ℝ) ≤ ((evIso \ evFP).card : ℝ) + (evFP.card : ℝ) := by
      exact_mod_cast hc
    have hden_pos : (0 : ℝ) < (Fintype.card (AgmRoundSeed n) : ℝ) := by
      exact_mod_cast Fintype.card_pos
    simp only [Finset.dens, NNRat.cast_div, NNRat.cast_natCast]
    rw [sub_le_iff_le_add, ← add_div]
    exact div_le_div_of_nonneg_right hc_r hden_pos.le
  have hmono : ((evIso \ evFP).dens : ℝ) ≤ (evGood.dens : ℝ) := by
    exact_mod_cast Finset.dens_le_dens hsub
  have heq_good : (evGood.dens : ℝ) =
      ((Finset.univ.filter fun seed : AgmRoundSeed n ↦
        ∃ e ∈ cutEdges G S,
          agmRoundDecode n seed (agmRoundEncode n seed (cutIncidenceFin G S)) = some e).dens :
        ℝ) := by
    congr 2
  linarith

/-! ### AGM exact and asymptotic bit-space bounds (`main.tex:330`) -/

/-- Exact bit-length of one per-vertex AGM sketch `AgmVertexSketch n`. -/
noncomputable def agmVertexBits (n : ℕ) : ℕ :=
  agmRounds n * ((agmLevels n + 1) * (3 * Nat.clog 2 (agmVerifyPrime n)))

/-- Exact bit-length of the shared AGM seed `AgmSeed n`. -/
noncomputable def agmSeedBits (n : ℕ) : ℕ :=
  agmRounds n * (2 * Nat.clog 2 (agmHashPrime n) + Nat.clog 2 (agmVerifyPrime n))

/-- Cardinality of `AgmVertexSketch n` is at most `2 ^ agmVertexBits n`. -/
theorem card_agmVertexSketch_le_two_pow (n : ℕ) :
    Fintype.card (AgmVertexSketch n) ≤ 2 ^ agmVertexBits n := by
  unfold AgmVertexSketch AgmRoundVertexSketch agmVertexBits
  rw [Fintype.card_fun, Fintype.card_fin]
  have h1 : Fintype.card (Fin (agmLevels n + 1) → OneSparseSketch (agmVerifyPrime n)) ≤
      2 ^ ((agmLevels n + 1) * (3 * Nat.clog 2 (agmVerifyPrime n))) := by
    rw [Fintype.card_fun, Fintype.card_fin, card_oneSparseSketch]
    calc ((agmVerifyPrime n) ^ 3) ^ (agmLevels n + 1)
        ≤ ((2 ^ Nat.clog 2 (agmVerifyPrime n)) ^ 3) ^ (agmLevels n + 1) :=
          Nat.pow_le_pow_left
            (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) _) 3) _
      _ = 2 ^ ((agmLevels n + 1) * (3 * Nat.clog 2 (agmVerifyPrime n))) := by
          rw [← pow_mul, ← pow_mul]; congr 1; ring
  calc (Fintype.card (Fin (agmLevels n + 1) → OneSparseSketch (agmVerifyPrime n))) ^ agmRounds n
      ≤ (2 ^ ((agmLevels n + 1) * (3 * Nat.clog 2 (agmVerifyPrime n)))) ^ agmRounds n :=
        Nat.pow_le_pow_left h1 _
    _ = 2 ^ (agmRounds n * ((agmLevels n + 1) * (3 * Nat.clog 2 (agmVerifyPrime n)))) := by
        rw [← pow_mul, mul_comm]

/-- Cardinality of `AgmSeed n` is at most `2 ^ agmSeedBits n`. -/
theorem card_agmSeed_le_two_pow (n : ℕ) :
    Fintype.card (AgmSeed n) ≤ 2 ^ agmSeedBits n := by
  unfold AgmSeed AgmRoundSeed agmSeedBits
  rw [Fintype.card_fun, Fintype.card_fin]
  have h1 : Fintype.card ((Fin 2 → ZMod (agmHashPrime n)) × ZMod (agmVerifyPrime n)) ≤
      2 ^ (2 * Nat.clog 2 (agmHashPrime n) + Nat.clog 2 (agmVerifyPrime n)) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card, ZMod.card, pow_add]
    refine Nat.mul_le_mul ?_ (Nat.le_pow_clog (by decide : 1 < 2) _)
    rw [mul_comm 2, pow_mul (2 : ℕ)]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) _) 2
  calc (Fintype.card ((Fin 2 → ZMod (agmHashPrime n)) × ZMod (agmVerifyPrime n))) ^ agmRounds n
      ≤ (2 ^ (2 * Nat.clog 2 (agmHashPrime n) + Nat.clog 2 (agmVerifyPrime n))) ^ agmRounds n :=
        Nat.pow_le_pow_left h1 _
    _ = 2 ^ (agmRounds n * (2 * Nat.clog 2 (agmHashPrime n) + Nat.clog 2 (agmVerifyPrime n))) := by
        rw [← pow_mul, mul_comm]

/-- Asymptotic AGM bit-space bound (`main.tex:330`): there exists `C > 0` such that for all
`2 ≤ n`, each per-vertex sketch uses at most `C * (log n)^3` bits and the full sketch (including
shared seed) uses at most `C * n * (log n)^3` bits. -/
theorem agm_space_bound :
    ∃ C > (0 : ℝ), ∀ {n : ℕ}, 2 ≤ n →
      (agmVertexBits n : ℝ) ≤ C * (Real.log (n : ℝ)) ^ 3 ∧
      ((agmSeedBits n + n * agmVertexBits n : ℕ) : ℝ) ≤ C * (n : ℝ) * (Real.log (n : ℝ)) ^ 3 := by
  refine ⟨100000000, by norm_num, fun {n} hn ↦ ?_⟩
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlogn : (1 : ℝ) / 2 ≤ Real.log (n : ℝ) :=
    hlog2.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  have hlog2_le : Real.log 2 ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hrounds : (agmRounds n : ℝ) ≤ 1200 * Real.log (n : ℝ) := by
    unfold agmRounds
    rw [max_eq_left hn]
    have hcl := nat_clog_two_le_four_mul_log hn
    push_cast
    linarith
  have hm_le_sq : max (n.choose 2) 2 ≤ n ^ 2 := by
    refine max_le ?_ (by nlinarith)
    rw [Nat.choose_two_right]
    calc n * (n - 1) / 2 ≤ n * (n - 1) := Nat.div_le_self _ _
      _ ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
      _ = n ^ 2 := (sq n).symm
  have hlevels : ((agmLevels n + 1 : ℕ) : ℝ) ≤ 14 * Real.log (n : ℝ) := by
    unfold agmLevels
    have hcl1 : Nat.clog 2 (max (n.choose 2) 2) ≤ Nat.clog 2 (n ^ 2) :=
      Nat.clog_mono_right 2 hm_le_sq
    have hcl2 := nat_clog_two_le_four_mul_log (a := n ^ 2) (by nlinarith)
    have hlogsq : Real.log ((n ^ 2 : ℕ) : ℝ) = 2 * Real.log (n : ℝ) := by
      push_cast; rw [Real.log_pow]; ring
    have hcl_r : (Nat.clog 2 (max (n.choose 2) 2) : ℝ) ≤ 8 * Real.log (n : ℝ) := by
      have h1 : (Nat.clog 2 (max (n.choose 2) 2) : ℝ) ≤ (Nat.clog 2 (n ^ 2) : ℝ) := by
        exact_mod_cast hcl1
      linarith
    push_cast
    linarith
  have hp_le : agmVerifyPrime n ≤ 2 ^ 17 * n ^ 12 := by
    unfold agmVerifyPrime
    rw [max_eq_left hn]
    have hpos : 1 ≤ 2 ^ 16 * n ^ 12 := by
      have : 1 ≤ n ^ 12 := Nat.one_le_pow 12 _ (by omega)
      nlinarith
    have h1 := choosePrime_le_two_mul hpos
    have h2 : 2 * (2 ^ 16 * n ^ 12) = 2 ^ 17 * n ^ 12 := by ring
    exact h1.trans_eq h2
  have hclog_p : (Nat.clog 2 (agmVerifyPrime n) : ℝ) ≤ 120 * Real.log (n : ℝ) := by
    have h1 := nat_clog_two_le_four_mul_log (agmVerifyPrime_prime n).two_le
    have hp_pos : (0 : ℝ) < (agmVerifyPrime n : ℝ) := by
      exact_mod_cast (agmVerifyPrime_prime n).pos
    have h2 : Real.log (agmVerifyPrime n : ℝ) ≤ Real.log ((2 ^ 17 * n ^ 12 : ℕ) : ℝ) :=
      Real.log_le_log hp_pos (by exact_mod_cast hp_le)
    have h3 : Real.log ((2 ^ 17 * n ^ 12 : ℕ) : ℝ) = 17 * Real.log 2 + 12 * Real.log (n : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      push_cast
      ring
    linarith
  have hq_le : agmHashPrime n ≤ 16 * n ^ 2 := by
    have h1 : agmHashPrime n ≤ 2 * 2 ^ agmLevels n :=
      choosePrime_le_two_mul Nat.one_le_two_pow
    have h2 : 2 ^ agmLevels n < 8 * max (n.choose 2) 2 := by
      unfold agmLevels
      have hpos : 1 < max (n.choose 2) 2 := by omega
      have hclog : 1 ≤ Nat.clog 2 (max (n.choose 2) 2) := Nat.clog_pos (by decide) hpos
      have hpred : 2 ^ (Nat.clog 2 (max (n.choose 2) 2) - 1) < max (n.choose 2) 2 :=
        Nat.pow_pred_clog_lt_self 2 hpos
      have hpow : 2 ^ (Nat.clog 2 (max (n.choose 2) 2) + 2) =
          8 * 2 ^ (Nat.clog 2 (max (n.choose 2) 2) - 1) := by
        have : Nat.clog 2 (max (n.choose 2) 2) + 2 =
            (Nat.clog 2 (max (n.choose 2) 2) - 1) + 3 := by omega
        rw [this, pow_add]; ring
      rw [hpow]; omega
    omega
  have hclog_q : (Nat.clog 2 (agmHashPrime n) : ℝ) ≤ 24 * Real.log (n : ℝ) := by
    have h1 := nat_clog_two_le_four_mul_log (agmHashPrime_prime n).two_le
    have hq_pos : (0 : ℝ) < (agmHashPrime n : ℝ) := by exact_mod_cast (agmHashPrime_prime n).pos
    have h2 : Real.log (agmHashPrime n : ℝ) ≤ Real.log ((16 * n ^ 2 : ℕ) : ℝ) :=
      Real.log_le_log hq_pos (by exact_mod_cast hq_le)
    have h3 : Real.log ((16 * n ^ 2 : ℕ) : ℝ) = 4 * Real.log 2 + 2 * Real.log (n : ℝ) := by
      push_cast
      rw [Real.log_mul (by norm_num) (by positivity),
        show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, Real.log_pow, Real.log_pow]
      ring
    linarith
  have hvtx : (agmVertexBits n : ℝ) ≤ 7000000 * (Real.log (n : ℝ)) ^ 3 := by
    unfold agmVertexBits
    push_cast
    have hprod : (agmRounds n : ℝ) * (((agmLevels n : ℝ) + 1) *
        (3 * (Nat.clog 2 (agmVerifyPrime n) : ℝ))) ≤
        (1200 * Real.log (n : ℝ)) *
          ((14 * Real.log (n : ℝ)) * (3 * (120 * Real.log (n : ℝ)))) := by
      gcongr
      exact_mod_cast hlevels
    have hconst : (1200 * Real.log (n : ℝ)) *
        ((14 * Real.log (n : ℝ)) * (3 * (120 * Real.log (n : ℝ)))) =
        6048000 * (Real.log (n : ℝ)) ^ 3 := by ring
    linarith [hprod, hconst, pow_nonneg (by linarith : (0 : ℝ) ≤ Real.log (n : ℝ)) 3]
  have hseed : (agmSeedBits n : ℝ) ≤ 1000000 * (Real.log (n : ℝ)) ^ 3 := by
    unfold agmSeedBits
    push_cast
    have hprod : (agmRounds n : ℝ) *
        (2 * (Nat.clog 2 (agmHashPrime n) : ℝ) + (Nat.clog 2 (agmVerifyPrime n) : ℝ)) ≤
        (1200 * Real.log (n : ℝ)) *
          (2 * (24 * Real.log (n : ℝ)) + 120 * Real.log (n : ℝ)) := by
      gcongr
    have hconst : (1200 * Real.log (n : ℝ)) *
        (2 * (24 * Real.log (n : ℝ)) + 120 * Real.log (n : ℝ)) =
        201600 * (Real.log (n : ℝ)) ^ 2 := by ring
    have hsq_le : 201600 * (Real.log (n : ℝ)) ^ 2 ≤ 403200 * (Real.log (n : ℝ)) ^ 3 := by
      have : (Real.log (n : ℝ)) ^ 3 = (Real.log (n : ℝ)) ^ 2 * Real.log (n : ℝ) := by ring
      rw [this]
      nlinarith [sq_nonneg (Real.log (n : ℝ))]
    linarith [pow_nonneg (by linarith : (0 : ℝ) ≤ Real.log (n : ℝ)) 3]
  have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  refine ⟨?_, ?_⟩
  · linarith [pow_nonneg (by linarith : (0 : ℝ) ≤ Real.log (n : ℝ)) 3]
  · push_cast
    have htot1 : (agmSeedBits n : ℝ) + (n : ℝ) * (agmVertexBits n : ℝ) ≤
        1000000 * (Real.log (n : ℝ)) ^ 3 + (n : ℝ) * (7000000 * (Real.log (n : ℝ)) ^ 3) := by
      gcongr
    have hseed_n : 1000000 * (Real.log (n : ℝ)) ^ 3 ≤
        1000000 * (n : ℝ) * (Real.log (n : ℝ)) ^ 3 := by
      have hnn : 0 ≤ 1000000 * (Real.log (n : ℝ)) ^ 3 := by positivity
      calc 1000000 * (Real.log (n : ℝ)) ^ 3
          = 1000000 * (Real.log (n : ℝ)) ^ 3 * 1 := (mul_one _).symm
        _ ≤ 1000000 * (Real.log (n : ℝ)) ^ 3 * (n : ℝ) := mul_le_mul_of_nonneg_left hn_r hnn
        _ = 1000000 * (n : ℝ) * (Real.log (n : ℝ)) ^ 3 := by ring
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ n)
      (pow_nonneg (by linarith : (0 : ℝ) ≤ Real.log (n : ℝ)) 3)]

end Papers.arxiv_2510_16336
