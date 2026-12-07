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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.InformationTheory.Hamming

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Hyperdimensional Hashing (`arXiv:2205.07850`)

Core mathematical definitions and semantic APIs for the formalization of
*Hyperdimensional Hashing: A Robust and Efficient Dynamic Hash Table*
(`main.tex`, `arXiv:2205.07850`), proved under standard Lean
axioms:

* **Binary hypervectors, bipolar Euclidean embedding, and similarity metrics** (Section 2.3,
  `main.tex:341-354`; Section 3, `main.tex:373-377`): `Hypervector`, `bipolarCoord`,
  `bipolarEmbed`, `bipolarCosSim`, `invHammingSim`, `recipHammingSim`.
* **Cyclic circle distance on `Fin n`** (Section 3, `main.tex:381`; Section 4,
  `main.tex:399-439`): `cycDist` and its metric/symmetry/subsampling API.
* **Modular, consistent, rendezvous, and hyperdimensional hashing** (Section 2.1,
  `main.tex:327-332`; Section 2.2, `main.tex:333-340`; Section 3, Eq. (1)–(2), `main.tex:367-377`):
  `modularHash`, `cwDist`, `IsConsistentAssignment`, `IsRendezvousAssignment`,
  `IsStrictRendezvousAssignment`, `hdEncode`, `IsHDAssignment`, `IsStrictHDAssignment`,
  `IsNoisyHDAssignment`, `IsStrictNoisyHDAssignment`.
* **Level-hypervectors and circular-hypervectors** (Section 4, Algorithm 1
  `\label{alg:create_periodic}`, Footnote 1, `main.tex:390-439`):
  `levelHypervectors`, `Alg1QueueState`, `alg1RunLiteral`, `alg1RunRepaired`,
  `circularHypervectors`, `oddCircularHypervectors`, `HasDisjointEqualSupports`,
  `weightKSphere`.
* **Pearson's $\chi^2$ goodness-of-fit uniformity statistic** (Section 5.3, `main.tex:482-486`):
  `serverLoad`, `pearsonChiSquared`.
-/

public section

namespace Papers.arxiv_2205_07850

/-! ### 1. Hypervectors, Bipolar Embedding, and Similarity Metrics -/

/-- A `d`-dimensional binary hypervector over `ZMod 2`, where addition `+` is bitwise XOR
(HDC binding `⊕`) and `0` is the all-zeros vector `0^d` (`main.tex:344-350, 401-425`). -/
abbrev Hypervector (d : ℕ) : Type := Fin d → ZMod 2

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · left; rfl
  · right; rfl

/-- Map a single bit `b : ZMod 2` to its bipolar coordinate in `{-1, +1} ⊂ ℝ`:
`0 ↦ 1` and `1 ↦ -1`. -/
def bipolarCoord (b : ZMod 2) : ℝ :=
  if b = 0 then 1 else -1

/-- Bipolar coordinate of `0 : ZMod 2` is `1`. -/
@[simp]
theorem bipolarCoord_zero : bipolarCoord 0 = 1 := by rfl

/-- Bipolar coordinate of `1 : ZMod 2` is `-1`. -/
@[simp]
theorem bipolarCoord_one : bipolarCoord 1 = -1 := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  simp [bipolarCoord, h10]

/-- Every bipolar coordinate squares to `1`. -/
@[simp]
theorem bipolarCoord_sq (b : ZMod 2) : bipolarCoord b ^ 2 = 1 := by
  rcases zmod2_eq_zero_or_one b with rfl | rfl <;> norm_num

/-- Every bipolar coordinate has absolute value `1`. -/
@[simp]
theorem abs_bipolarCoord (b : ZMod 2) : |bipolarCoord b| = 1 := by
  rcases zmod2_eq_zero_or_one b with rfl | rfl <;> norm_num

/-- Bitwise XOR (`+` in `ZMod 2`) corresponds to multiplication of bipolar coordinates. -/
theorem bipolarCoord_add (a b : ZMod 2) :
    bipolarCoord (a + b) = bipolarCoord a * bipolarCoord b := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    simp [h11]

/-- Product of two bipolar coordinates equals `1` if the bits coincide and `-1` otherwise. -/
theorem bipolarCoord_mul_eq_ite (a b : ZMod 2) :
    bipolarCoord a * bipolarCoord b = if a = b then 1 else -1 := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    simp [h10, h10.symm]

/-- Bipolar Euclidean embedding of a binary hypervector into `EuclideanSpace ℝ (Fin d)`
sending coordinate `0 ↦ 1` and `1 ↦ -1`. -/
noncomputable def bipolarEmbed {d : ℕ} (u : Hypervector d) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ bipolarCoord (u i))

/-- Coordinate access for `bipolarEmbed`. -/
@[simp]
theorem bipolarEmbed_apply {d : ℕ} (u : Hypervector d) (i : Fin d) :
    bipolarEmbed u i = bipolarCoord (u i) := by rfl

/-- Cosine similarity between two `d`-dimensional hypervectors via their bipolar Euclidean
embeddings and Mathlib's `InnerProductGeometry.angle` (`main.tex:350, 377, 396`). -/
noncomputable def bipolarCosSim {d : ℕ} (u v : Hypervector d) : ℝ :=
  Real.cos (InnerProductGeometry.angle (bipolarEmbed u) (bipolarEmbed v))

/-- Cosine-angle expression for `bipolarCosSim`. -/
theorem bipolarCosSim_eq_cos_angle {d : ℕ} (u v : Hypervector d) :
    bipolarCosSim u v =
      Real.cos (InnerProductGeometry.angle (bipolarEmbed u) (bipolarEmbed v)) := by rfl

/-- Linear inverse Hamming similarity `d - hammingDist u v` (`main.tex:350, 377`). -/
def invHammingSim {d : ℕ} (u v : Hypervector d) : ℝ :=
  (d : ℝ) - (hammingDist u v : ℝ)

/-- Formula for linear inverse Hamming similarity. -/
theorem invHammingSim_eq {d : ℕ} (u v : Hypervector d) :
    invHammingSim u v = (d : ℝ) - (hammingDist u v : ℝ) := by rfl

/-- Reciprocal inverse Hamming similarity `(1 + hammingDist u v)⁻¹` (`main.tex:350, 377`). -/
noncomputable def recipHammingSim {d : ℕ} (u v : Hypervector d) : ℝ :=
  (1 + (hammingDist u v : ℝ))⁻¹

/-- Formula for reciprocal inverse Hamming similarity. -/
theorem recipHammingSim_eq {d : ℕ} (u v : Hypervector d) :
    recipHammingSim u v = (1 + (hammingDist u v : ℝ))⁻¹ := by rfl

/-- In characteristic 2, adding a binary hypervector to itself yields `0`. -/
@[simp]
theorem hypervector_add_self {d : ℕ} (u : Hypervector d) : u + u = 0 := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  ext i
  change u i + u i = 0
  rcases zmod2_eq_zero_or_one (u i) with h | h <;> simp [h, h11]

/-- In characteristic 2, `-u = u` for every binary hypervector `u`. -/
@[simp]
theorem hypervector_neg {d : ℕ} (u : Hypervector d) : -u = u := by
  have hneg1 : -(1 : ZMod 2) = 1 := by decide
  ext i
  change -(u i) = u i
  rcases zmod2_eq_zero_or_one (u i) with h | h <;> simp [h, hneg1]

/-- In characteristic 2, `u - v = u + v` for binary hypervectors. -/
theorem hypervector_sub_eq_add {d : ℕ} (u v : Hypervector d) : u - v = u + v := by
  rw [sub_eq_add_neg, hypervector_neg]

/-- Hamming distance between binary hypervectors equals the Hamming weight of their XOR. -/
theorem hammingDist_eq_hammingNorm_add {d : ℕ} (u v : Hypervector d) :
    hammingDist u v = hammingNorm (u + v) := by
  rw [hammingDist_eq_hammingNorm, hypervector_neg]

/-- Binding with any fixed hypervector is an isometry for Hamming distance. -/
@[simp]
theorem hammingDist_add_right {d : ℕ} (u v w : Hypervector d) :
    hammingDist (u + w) (v + w) = hammingDist u v := by
  rw [hammingDist_eq_hammingNorm_add, hammingDist_eq_hammingNorm_add]
  have h : (u + w) + (v + w) = u + v := by
    calc
      (u + w) + (v + w) = (u + v) + (w + w) := by abel
      _ = u + v := by rw [hypervector_add_self, add_zero]
  rw [h]

/-- Binding on the left with any fixed hypervector is an isometry for Hamming distance. -/
@[simp]
theorem hammingDist_add_left {d : ℕ} (w u v : Hypervector d) :
    hammingDist (w + u) (w + v) = hammingDist u v := by
  rw [add_comm w u, add_comm w v, hammingDist_add_right]

/-! ### 2. Cyclic Distance on the Discrete Circle `Fin n` -/

/-- Shortest arc distance between two nodes `a, b : Fin n` on the discrete circle of size `n`
(`main.tex:381, 399`). -/
def cycDist {n : ℕ} (a b : Fin n) : ℕ :=
  let δ := if a.val ≤ b.val then b.val - a.val else a.val - b.val
  min δ (n - δ)

/-- Cyclic distance from a node to itself is `0`. -/
@[simp]
theorem cycDist_self {n : ℕ} (a : Fin n) : cycDist a a = 0 := by
  simp [cycDist]

/-- Cyclic distance is symmetric. -/
theorem cycDist_comm {n : ℕ} (a b : Fin n) : cycDist a b = cycDist b a := by
  unfold cycDist
  by_cases h : a.val ≤ b.val
  · by_cases h' : b.val ≤ a.val
    · have heq : a.val = b.val := le_antisymm h h'
      simp [heq]
    · simp [h, h']
  · have h' : b.val ≤ a.val := le_of_not_ge h
    simp [h, h']

/-- Cyclic distance vanishes if and only if the two circle nodes coincide. -/
theorem cycDist_eq_zero_iff {n : ℕ} {a b : Fin n} : cycDist a b = 0 ↔ a = b := by
  constructor
  · intro h
    unfold cycDist at h
    have ha := a.isLt
    have hb := b.isLt
    simp only [min_def] at h
    split_ifs at h <;> ext <;> omega
  · rintro rfl; exact cycDist_self a

/-- Cyclic distance on an `n`-node circle is bounded by `n / 2`. -/
theorem cycDist_le_half {n : ℕ} (a b : Fin n) : cycDist a b ≤ n / 2 := by
  unfold cycDist
  have ha := a.isLt
  have hb := b.isLt
  simp only [min_def]
  split_ifs <;> omega

/-- Cyclic distance satisfies the triangle inequality. -/
theorem cycDist_triangle {n : ℕ} (a b c : Fin n) :
    cycDist a c ≤ cycDist a b + cycDist b c := by
  unfold cycDist
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  simp only [min_def]
  split_ifs <;> omega

/-- Cyclic distance when `a.val ≤ b.val`. -/
theorem cycDist_of_le {n : ℕ} {a b : Fin n} (h : a.val ≤ b.val) :
    cycDist a b = min (b.val - a.val) (n - (b.val - a.val)) := by
  simp [cycDist, h]

/-- Cyclic distance when `b.val < a.val`. -/
theorem cycDist_of_gt {n : ℕ} {a b : Fin n} (h : b.val < a.val) :
    cycDist a b = min (a.val - b.val) (n - (a.val - b.val)) := by
  have hnot : ¬ a.val ≤ b.val := not_le.mpr h
  simp [cycDist, hnot]

/-- Reversal of the discrete circle `i ↦ (n - i) % n`. -/
def circleRev {n : ℕ} (hn : 0 < n) (a : Fin n) : Fin n :=
  ⟨(n - a.val) % n, Nat.mod_lt _ hn⟩

/-- Underlying index of `circleRev`. -/
@[simp]
theorem circleRev_val {n : ℕ} (hn : 0 < n) (a : Fin n) :
    (circleRev hn a).val = (n - a.val) % n := by rfl

/-- Reversing the circle is an involution. -/
theorem circleRev_involutive {n : ℕ} (hn : 0 < n) (a : Fin n) :
    circleRev hn (circleRev hn a) = a := by
  ext
  simp only [circleRev_val]
  have ha := a.isLt
  by_cases h0 : a.val = 0
  · simp [h0]
  · have hlt : n - a.val < n := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have hlt2 : n - (n - a.val) = a.val := by omega
    rw [hlt2, Nat.mod_eq_of_lt ha]

/-- Reversing the circle preserves cyclic distance (`main.tex:364`). -/
theorem cycDist_circleRev {n : ℕ} (hn : 0 < n) (a b : Fin n) :
    cycDist (circleRev hn a) (circleRev hn b) = cycDist a b := by
  unfold cycDist
  simp only [circleRev_val, min_def]
  have ha := a.isLt
  have hb := b.isLt
  by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
  · simp [ha0, hb0]
  · have hblt : n - b.val < n := by omega
    simp only [ha0, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt hblt]
    split_ifs <;> omega
  · have halt : n - a.val < n := by omega
    simp only [hb0, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt halt]
    split_ifs <;> omega
  · have halt : n - a.val < n := by omega
    have hblt : n - b.val < n := by omega
    simp only [Nat.mod_eq_of_lt halt, Nat.mod_eq_of_lt hblt]
    split_ifs <;> omega

/-- Cyclic shift `i ↦ (i + s) % n` on `Fin n`. -/
def circleShift {n : ℕ} (hn : 0 < n) (s : ℕ) (a : Fin n) : Fin n :=
  ⟨(a.val + s) % n, Nat.mod_lt _ hn⟩

/-- Underlying index of `circleShift`. -/
@[simp]
theorem circleShift_val {n : ℕ} (hn : 0 < n) (s : ℕ) (a : Fin n) :
    (circleShift hn s a).val = (a.val + s) % n := by rfl

/-- Cyclic shifts preserve cyclic distance on `Fin n`. -/
theorem cycDist_circleShift {n : ℕ} (hn : 0 < n) (s : ℕ) (a b : Fin n) :
    cycDist (circleShift hn s a) (circleShift hn s b) = cycDist a b := by
  unfold cycDist
  simp only [circleShift_val, min_def]
  have ha := a.isLt
  have hb := b.isLt
  set r := s % n with hr_def
  have hr : r < n := Nat.mod_lt s hn
  have hstep : ∀ x < n, (x + s) % n = if x + r < n then x + r else x + r - n := by
    intro x hx
    have hmod : (x + s) % n = (x + r) % n := by
      simp [Nat.add_mod, hr_def]
    rw [hmod]
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · have hge : n ≤ x + r := le_of_not_gt hlt
      have hlt2 : x + r - n < n := by omega
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2]
  rw [hstep a.val ha, hstep b.val hb]
  split_ifs <;> omega

/-- Doubling indices from `Fin n` into `Fin (2 * n)` scales cyclic distance by exactly `2`
(key to the repaired Footnote 1 odd-cardinality circular-hypervector construction,
`main.tex:439`). -/
theorem cycDist_two_mul {n : ℕ} (a b : Fin n) :
    cycDist (⟨2 * a.val, by omega⟩ : Fin (2 * n)) ⟨2 * b.val, by omega⟩ =
      2 * cycDist a b := by
  unfold cycDist
  have ha := a.isLt
  have hb := b.isLt
  simp only [min_def]
  split_ifs <;> omega

/-! ### 3. Modular, Consistent, Rendezvous, and HD Hashing Definitions -/

/-- Modular hashing maps a request `r` with hash value `h r` to bucket `h r mod n`
(`main.tex:307, 331`). -/
def modularHash {R : Type*} (n : ℕ) (hn : 0 < n) (h : R → ℕ) (r : R) : Fin n :=
  ⟨h r % n, Nat.mod_lt _ hn⟩

/-- Underlying bucket index of `modularHash`. -/
@[simp]
theorem modularHash_val {R : Type*} (n : ℕ) (hn : 0 < n) (h : R → ℕ) (r : R) :
    (modularHash n hn h r).val = h r % n := by rfl

/-- Clockwise circular distance from `x` to `y` on the unit circle `[0, 1)` used in
consistent hashing (`main.tex:331`). -/
noncomputable def cwDist (x y : ℝ) : ℝ :=
  if x ≤ y then y - x else 1 - (x - y)

/-- Clockwise distance when `x ≤ y`. -/
theorem cwDist_of_le {x y : ℝ} (h : x ≤ y) : cwDist x y = y - x := by
  simp [cwDist, h]

/-- Clockwise distance when `y < x`. -/
theorem cwDist_of_gt {x y : ℝ} (h : y < x) : cwDist x y = 1 - (x - y) := by
  have hnot : ¬ x ≤ y := not_le.mpr h
  simp [cwDist, hnot]

/-- Clockwise distance from a point to itself is `0`. -/
@[simp]
theorem cwDist_self (x : ℝ) : cwDist x x = 0 := by
  simp [cwDist]

/-- Clockwise distance between points in `[0, 1)` lies in `[0, 1)`. -/
theorem cwDist_mem_Ico {x y : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) (hy : y ∈ Set.Ico (0 : ℝ) 1) :
    cwDist x y ∈ Set.Ico (0 : ℝ) 1 := by
  unfold cwDist
  split_ifs with h <;> constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

/-- Consistent hashing assignment predicate: server `s ∈ servers` succeeds request `r`
first in clockwise order on the unit circle `[0, 1)` (`main.tex:331`). -/
def IsConsistentAssignment {S R : Type*} (servers : Finset S) (hS : S → ℝ) (hR : R → ℝ)
    (r : R) (s : S) : Prop :=
  s ∈ servers ∧ ∀ s' ∈ servers, cwDist (hR r) (hS s) ≤ cwDist (hR r) (hS s')

/-- Characterization of `IsConsistentAssignment`. -/
theorem isConsistentAssignment_iff {S R : Type*} {servers : Finset S} {hS : S → ℝ}
    {hR : R → ℝ} {r : R} {s : S} :
    IsConsistentAssignment servers hS hR r s ↔
      s ∈ servers ∧ ∀ s' ∈ servers, cwDist (hR r) (hS s) ≤ cwDist (hR r) (hS s') := by rfl

/-- Strict (unique) consistent hashing assignment predicate. -/
def IsStrictConsistentAssignment {S R : Type*} (servers : Finset S) (hS : S → ℝ) (hR : R → ℝ)
    (r : R) (s : S) : Prop :=
  s ∈ servers ∧ ∀ s' ∈ servers, s' ≠ s → cwDist (hR r) (hS s) < cwDist (hR r) (hS s')

/-- Characterization of `IsStrictConsistentAssignment`. -/
theorem isStrictConsistentAssignment_iff {S R : Type*} {servers : Finset S} {hS : S → ℝ}
    {hR : R → ℝ} {r : R} {s : S} :
    IsStrictConsistentAssignment servers hS hR r s ↔
      s ∈ servers ∧ ∀ s' ∈ servers, s' ≠ s → cwDist (hR r) (hS s) < cwDist (hR r) (hS s') := by
  rfl

/-- Rendezvous (highest random weight) hashing assignment predicate:
`s ∈ argmax_{s' ∈ S} h(s', r)` (`main.tex:335-338`). -/
def IsRendezvousAssignment {S R α : Type*} [LE α] (servers : Finset S) (h : S → R → α)
    (r : R) (s : S) : Prop :=
  s ∈ servers ∧ ∀ s' ∈ servers, h s' r ≤ h s r

/-- Characterization of `IsRendezvousAssignment`. -/
theorem isRendezvousAssignment_iff {S R α : Type*} [LE α] {servers : Finset S}
    {h : S → R → α} {r : R} {s : S} :
    IsRendezvousAssignment servers h r s ↔ s ∈ servers ∧ ∀ s' ∈ servers, h s' r ≤ h s r := by
  rfl

/-- Computable decidability of `IsRendezvousAssignment` over finite server pools. -/
instance instDecidableIsRendezvousAssignment {S R α : Type*} [DecidableEq S] [LE α]
    [DecidableRel (α := α) (· ≤ ·)] (servers : Finset S) (h : S → R → α) (r : R) (s : S) :
    Decidable (IsRendezvousAssignment servers h r s) :=
  decidable_of_iff (s ∈ servers ∧ ∀ s' ∈ servers, h s' r ≤ h s r) isRendezvousAssignment_iff.symm

/-- Strict (unique) rendezvous hashing assignment predicate. -/
def IsStrictRendezvousAssignment {S R α : Type*} [LT α] (servers : Finset S) (h : S → R → α)
    (r : R) (s : S) : Prop :=
  s ∈ servers ∧ ∀ s' ∈ servers, s' ≠ s → h s' r < h s r

/-- Characterization of `IsStrictRendezvousAssignment`. -/
theorem isStrictRendezvousAssignment_iff {S R α : Type*} [LT α] {servers : Finset S}
    {h : S → R → α} {r : R} {s : S} :
    IsStrictRendezvousAssignment servers h r s ↔
      s ∈ servers ∧ ∀ s' ∈ servers, s' ≠ s → h s' r < h s r := by rfl

/-- Equation (1) (`\label{eq:encoding}`, `main.tex:368-370`):
`Enc(x) = C[h(x) mod n]`, encoding a server or request into the codebook `C`. -/
def hdEncode {X : Type*} {n d : ℕ} (hn : 0 < n) (C : Fin n → Hypervector d)
    (h : X → ℕ) (x : X) : Hypervector d :=
  C ⟨h x % n, Nat.mod_lt _ hn⟩

/-- Evaluation formula for `hdEncode`. -/
theorem hdEncode_eq {X : Type*} {n d : ℕ} (hn : 0 < n) (C : Fin n → Hypervector d)
    (h : X → ℕ) (x : X) :
    hdEncode hn C h x = C ⟨h x % n, Nat.mod_lt _ hn⟩ := by rfl

/-- Equation (2) (`\label{eq:inference}`, `main.tex:374-376`):
HD hashing maps request `r` to server `s ∈ argmax_{s' ∈ S} δ(Enc(s'), Enc(r))`. -/
def IsHDAssignment {S R : Type*} {n d : ℕ} (hn : 0 < n) (servers : Finset S)
    (C : Fin n → Hypervector d) (hS : S → ℕ) (hR : R → ℕ)
    (sim : Hypervector d → Hypervector d → ℝ) (r : R) (s : S) : Prop :=
  s ∈ servers ∧
    ∀ s' ∈ servers,
      sim (hdEncode hn C hS s') (hdEncode hn C hR r) ≤
        sim (hdEncode hn C hS s) (hdEncode hn C hR r)

/-- Characterization of `IsHDAssignment`. -/
theorem isHDAssignment_iff {S R : Type*} {n d : ℕ} {hn : 0 < n} {servers : Finset S}
    {C : Fin n → Hypervector d} {hS : S → ℕ} {hR : R → ℕ}
    {sim : Hypervector d → Hypervector d → ℝ} {r : R} {s : S} :
    IsHDAssignment hn servers C hS hR sim r s ↔
      s ∈ servers ∧
        ∀ s' ∈ servers,
          sim (hdEncode hn C hS s') (hdEncode hn C hR r) ≤
            sim (hdEncode hn C hS s) (hdEncode hn C hR r) := by rfl

/-- Strict (unique) HD hashing assignment predicate. -/
def IsStrictHDAssignment {S R : Type*} {n d : ℕ} (hn : 0 < n) (servers : Finset S)
    (C : Fin n → Hypervector d) (hS : S → ℕ) (hR : R → ℕ)
    (sim : Hypervector d → Hypervector d → ℝ) (r : R) (s : S) : Prop :=
  s ∈ servers ∧
    ∀ s' ∈ servers, s' ≠ s →
      sim (hdEncode hn C hS s') (hdEncode hn C hR r) <
        sim (hdEncode hn C hS s) (hdEncode hn C hR r)

/-- Characterization of `IsStrictHDAssignment`. -/
theorem isStrictHDAssignment_iff {S R : Type*} {n d : ℕ} {hn : 0 < n} {servers : Finset S}
    {C : Fin n → Hypervector d} {hS : S → ℕ} {hR : R → ℕ}
    {sim : Hypervector d → Hypervector d → ℝ} {r : R} {s : S} :
    IsStrictHDAssignment hn servers C hS hR sim r s ↔
      s ∈ servers ∧
        ∀ s' ∈ servers, s' ≠ s →
          sim (hdEncode hn C hS s') (hdEncode hn C hR r) <
            sim (hdEncode hn C hS s) (hdEncode hn C hR r) := by rfl

/-- Noisy HD hashing assignment predicate under memory-corrupted server hypervectors `uS`
and request hypervector `uR` (`main.tex:478-481`). -/
def IsNoisyHDAssignment {S R : Type*} {d : ℕ} (servers : Finset S)
    (uS : S → Hypervector d) (uR : R → Hypervector d)
    (sim : Hypervector d → Hypervector d → ℝ) (r : R) (s : S) : Prop :=
  s ∈ servers ∧ ∀ s' ∈ servers, sim (uS s') (uR r) ≤ sim (uS s) (uR r)

/-- Characterization of `IsNoisyHDAssignment`. -/
theorem isNoisyHDAssignment_iff {S R : Type*} {d : ℕ} {servers : Finset S}
    {uS : S → Hypervector d} {uR : R → Hypervector d}
    {sim : Hypervector d → Hypervector d → ℝ} {r : R} {s : S} :
    IsNoisyHDAssignment servers uS uR sim r s ↔
      s ∈ servers ∧ ∀ s' ∈ servers, sim (uS s') (uR r) ≤ sim (uS s) (uR r) := by rfl

/-- Strict (unique) noisy HD hashing assignment predicate. -/
def IsStrictNoisyHDAssignment {S R : Type*} {d : ℕ} (servers : Finset S)
    (uS : S → Hypervector d) (uR : R → Hypervector d)
    (sim : Hypervector d → Hypervector d → ℝ) (r : R) (s : S) : Prop :=
  s ∈ servers ∧ ∀ s' ∈ servers, s' ≠ s → sim (uS s') (uR r) < sim (uS s) (uR r)

/-- Characterization of `IsStrictNoisyHDAssignment`. -/
theorem isStrictNoisyHDAssignment_iff {S R : Type*} {d : ℕ} {servers : Finset S}
    {uS : S → Hypervector d} {uR : R → Hypervector d}
    {sim : Hypervector d → Hypervector d → ℝ} {r : R} {s : S} :
    IsStrictNoisyHDAssignment servers uS uR sim r s ↔
      s ∈ servers ∧ ∀ s' ∈ servers, s' ≠ s → sim (uS s') (uR r) < sim (uS s) (uR r) := by rfl

/-- A strict consistent assignment is a consistent assignment. -/
theorem IsStrictConsistentAssignment.toAssignment {S R : Type*} {servers : Finset S}
    {hS : S → ℝ} {hR : R → ℝ} {r : R} {s : S}
    (h : IsStrictConsistentAssignment servers hS hR r s) :
    IsConsistentAssignment servers hS hR r s := by
  refine ⟨h.1, fun s' hs' ↦ ?_⟩
  by_cases heq : s' = s
  · subst heq; exact le_rfl
  · exact le_of_lt (h.2 s' hs' heq)

/-- A strict rendezvous assignment is a rendezvous assignment. -/
theorem IsStrictRendezvousAssignment.toAssignment {S R α : Type*} [Preorder α]
    {servers : Finset S} {h : S → R → α} {r : R} {s : S}
    (hs : IsStrictRendezvousAssignment servers h r s) :
    IsRendezvousAssignment servers h r s := by
  refine ⟨hs.1, fun s' hs' ↦ ?_⟩
  by_cases heq : s' = s
  · subst heq; exact le_rfl
  · exact le_of_lt (hs.2 s' hs' heq)

/-- A strict HD assignment is an HD assignment. -/
theorem IsStrictHDAssignment.toAssignment {S R : Type*} {n d : ℕ} {hn : 0 < n}
    {servers : Finset S} {C : Fin n → Hypervector d} {hS : S → ℕ} {hR : R → ℕ}
    {sim : Hypervector d → Hypervector d → ℝ} {r : R} {s : S}
    (h : IsStrictHDAssignment hn servers C hS hR sim r s) :
    IsHDAssignment hn servers C hS hR sim r s := by
  refine ⟨h.1, fun s' hs' ↦ ?_⟩
  by_cases heq : s' = s
  · subst heq; exact le_rfl
  · exact le_of_lt (h.2 s' hs' heq)

/-- A strict noisy HD assignment is a noisy HD assignment. -/
theorem IsStrictNoisyHDAssignment.toAssignment {S R : Type*} {d : ℕ}
    {servers : Finset S} {uS : S → Hypervector d} {uR : R → Hypervector d}
    {sim : Hypervector d → Hypervector d → ℝ} {r : R} {s : S}
    (h : IsStrictNoisyHDAssignment servers uS uR sim r s) :
    IsNoisyHDAssignment servers uS uR sim r s := by
  refine ⟨h.1, fun s' hs' ↦ ?_⟩
  by_cases heq : s' = s
  · subst heq; exact le_rfl
  · exact le_of_lt (h.2 s' hs' heq)

/-- Uniqueness of strict noisy HD assignments: any noisy assignment equals the strict one. -/
theorem IsStrictNoisyHDAssignment.eq_of_isNoisyHDAssignment {S R : Type*} {d : ℕ}
    {servers : Finset S} {uS : S → Hypervector d} {uR : R → Hypervector d}
    {sim : Hypervector d → Hypervector d → ℝ} {r : R} {s s' : S}
    (hstrict : IsStrictNoisyHDAssignment servers uS uR sim r s)
    (hassign : IsNoisyHDAssignment servers uS uR sim r s') :
    s' = s := by
  by_contra hne
  have hlt := hstrict.2 s' hassign.1 hne
  have hle := hassign.2 s hstrict.1
  linarith

/-! ### 4. Level-Hypervectors and Circular-Hypervectors (Algorithm 1 & Footnote 1) -/

/-- Level-hypervectors formed by `m` successive XOR transformations `t 0, ..., t (m - 1)`
starting from an initial hypervector `c₀` (`main.tex:390`). -/
def levelHypervectors {m d : ℕ} (c₀ : Hypervector d) (t : Fin m → Hypervector d)
    (i : Fin (m + 1)) : Hypervector d :=
  c₀ + ∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ r.val < i.val), t r

/-- Evaluation formula for `levelHypervectors`. -/
theorem levelHypervectors_eq {m d : ℕ} (c₀ : Hypervector d) (t : Fin m → Hypervector d)
    (i : Fin (m + 1)) :
    levelHypervectors c₀ t i =
      c₀ + ∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ r.val < i.val), t r := by rfl

/-- Closed-form circular-hypervectors of even cardinality `2 * h` generated from an initial
hypervector `c₀` and `h` transformation hypervectors `t : Fin h → Hypervector d`
(repaired Algorithm 1, `main.tex:401-438`).

For `0 ≤ i ≤ h`, `circularHypervectors c₀ t i = c₀ + ∑_{r < i} t r`;
for `h ≤ i < 2h`, `circularHypervectors c₀ t i = c₀ + ∑_{i - h ≤ r} t r`. -/
def circularHypervectors {h d : ℕ} (c₀ : Hypervector d) (t : Fin h → Hypervector d)
    (i : Fin (2 * h)) : Hypervector d :=
  if i.val ≤ h then
    c₀ + ∑ r ∈ Finset.univ.filter (fun r : Fin h ↦ r.val < i.val), t r
  else
    c₀ + ∑ r ∈ Finset.univ.filter (fun r : Fin h ↦ i.val - h ≤ r.val), t r

/-- Forward-half formula for `circularHypervectors` when `i.val ≤ h`. -/
theorem circularHypervectors_of_le {h d : ℕ} (c₀ : Hypervector d) (t : Fin h → Hypervector d)
    {i : Fin (2 * h)} (hi : i.val ≤ h) :
    circularHypervectors c₀ t i =
      c₀ + ∑ r ∈ Finset.univ.filter (fun r : Fin h ↦ r.val < i.val), t r := by
  simp [circularHypervectors, hi]

/-- Backward-half formula for `circularHypervectors` when `h < i.val`. -/
theorem circularHypervectors_of_gt {h d : ℕ} (c₀ : Hypervector d) (t : Fin h → Hypervector d)
    {i : Fin (2 * h)} (hi : h < i.val) :
    circularHypervectors c₀ t i =
      c₀ + ∑ r ∈ Finset.univ.filter (fun r : Fin h ↦ i.val - h ≤ r.val), t r := by
  have hnot : ¬ i.val ≤ h := not_le.mpr hi
  simp [circularHypervectors, hnot]

/-- Repaired Footnote 1 construction (`main.tex:439`) for arbitrary (in particular odd)
cardinality `n`: generate `2 * n` circular-hypervectors and keep the `n` odd-numbered
(0-based even-indexed) entries `c₁, c₃, ..., c_{2n-1}`. -/
def oddCircularHypervectors {n d : ℕ} (c₀ : Hypervector d) (t : Fin n → Hypervector d)
    (i : Fin n) : Hypervector d :=
  circularHypervectors c₀ t ⟨2 * i.val, by omega⟩

/-- Evaluation formula for `oddCircularHypervectors`. -/
theorem oddCircularHypervectors_eq {n d : ℕ} (c₀ : Hypervector d) (t : Fin n → Hypervector d)
    (i : Fin n) :
    oddCircularHypervectors c₀ t i = circularHypervectors c₀ t ⟨2 * i.val, by omega⟩ := by rfl

/-- FIFO queue execution state for Algorithm 1 (`\label{alg:create_periodic}`,
`main.tex:416-435`): `queue` stores enqueued transformation hypervectors in FIFO order
(front at head), `curr` is the latest generated hypervector, and `emitted` lists all
generated hypervectors in order. -/
@[ext]
structure Alg1QueueState (d : ℕ) where
  /-- FIFO queue `Q` of transformation hypervectors (head = oldest / next to dequeue). -/
  queue : List (Hypervector d)
  /-- Most recently generated hypervector `c_{i-1}`. -/
  curr : Hypervector d
  /-- Hypervectors generated so far `[c₁, ..., c_{i-1}]`. -/
  emitted : List (Hypervector d)

/-- One forward iteration of Algorithm 1 (`main.tex:419-426`): bind `curr` with `t`,
append the new hypervector, and enqueue `t` at the back of FIFO queue `Q`. -/
def alg1ForwardStep {d : ℕ} (st : Alg1QueueState d) (t : Hypervector d) : Alg1QueueState d :=
  let next := st.curr + t
  { queue := st.queue ++ [t]
    curr := next
    emitted := st.emitted ++ [next] }

/-- Queue projection after `alg1ForwardStep`. -/
@[simp]
theorem alg1ForwardStep_queue {d : ℕ} (st : Alg1QueueState d) (t : Hypervector d) :
    (alg1ForwardStep st t).queue = st.queue ++ [t] := by rfl

/-- Current vector after `alg1ForwardStep`. -/
@[simp]
theorem alg1ForwardStep_curr {d : ℕ} (st : Alg1QueueState d) (t : Hypervector d) :
    (alg1ForwardStep st t).curr = st.curr + t := by rfl

/-- Emitted list after `alg1ForwardStep`. -/
@[simp]
theorem alg1ForwardStep_emitted {d : ℕ} (st : Alg1QueueState d) (t : Hypervector d) :
    (alg1ForwardStep st t).emitted = st.emitted ++ [st.curr + t] := by rfl

/-- One backward iteration of Algorithm 1 (`main.tex:428-432`): dequeue the front element `t`
of FIFO queue `Q` and bind `curr` with `t`; returns `none` on queue underflow. -/
def alg1BackwardStep {d : ℕ} (st : Alg1QueueState d) : Option (Alg1QueueState d) :=
  match st.queue with
  | [] => none
  | t :: rest =>
    let next := st.curr + t
    some { queue := rest, curr := next, emitted := st.emitted ++ [next] }

/-- Backward step returns `none` when the queue is empty. -/
@[simp]
theorem alg1BackwardStep_nil {d : ℕ} (curr : Hypervector d) (emitted : List (Hypervector d)) :
    alg1BackwardStep ⟨[], curr, emitted⟩ = none := by rfl

/-- Backward step dequeues the head of a nonempty queue. -/
@[simp]
theorem alg1BackwardStep_cons {d : ℕ} (t : Hypervector d) (rest : List (Hypervector d))
    (curr : Hypervector d) (emitted : List (Hypervector d)) :
    alg1BackwardStep ⟨t :: rest, curr, emitted⟩ =
      some ⟨rest, curr + t, emitted ++ [curr + t]⟩ := by rfl

/-- Iterate `k` backward dequeue steps of Algorithm 1, propagating `none` on underflow. -/
def alg1BackwardLoop {d : ℕ} : ℕ → Alg1QueueState d → Option (Alg1QueueState d)
  | 0, st => some st
  | k + 1, st => (alg1BackwardStep st).bind (alg1BackwardLoop k)

/-- Zero iterations of `alg1BackwardLoop` leave the state unchanged. -/
@[simp]
theorem alg1BackwardLoop_zero {d : ℕ} (st : Alg1QueueState d) :
    alg1BackwardLoop 0 st = some st := by rfl

/-- Successor unfolding of `alg1BackwardLoop`. -/
@[simp]
theorem alg1BackwardLoop_succ {d : ℕ} (k : ℕ) (st : Alg1QueueState d) :
    alg1BackwardLoop (k + 1) st = (alg1BackwardStep st).bind (alg1BackwardLoop k) := by rfl

/-- Initial state of Algorithm 1 after lines 416–417 (`Q := []`, `c₁ := c₀`). -/
def alg1Init {d : ℕ} (c₀ : Hypervector d) : Alg1QueueState d :=
  { queue := [], curr := c₀, emitted := [c₀] }

/-- Initial queue of Algorithm 1 is empty. -/
@[simp]
theorem alg1Init_queue {d : ℕ} (c₀ : Hypervector d) : (alg1Init c₀).queue = [] := by rfl

/-- Initial current vector of Algorithm 1 is `c₀`. -/
@[simp]
theorem alg1Init_curr {d : ℕ} (c₀ : Hypervector d) : (alg1Init c₀).curr = c₀ := by rfl

/-- Initial emitted list of Algorithm 1 is `[c₀]`. -/
@[simp]
theorem alg1Init_emitted {d : ℕ} (c₀ : Hypervector d) : (alg1Init c₀).emitted = [c₀] := by rfl

/-- Literal execution of Algorithm 1 (`main.tex:419-435`) for even `n = 2 * h` (`h ≥ 1`):
forward loop `i ∈ {2, ..., h}` executes `h - 1` enqueues, followed by backward loop
`i ∈ {h + 1, ..., 2h}` attempting `h` dequeues. -/
def alg1RunLiteral {h d : ℕ} (c₀ : Hypervector d)
    (t : Fin (h - 1) → Hypervector d) : Option (Alg1QueueState d) :=
  let fwd := (List.ofFn t).foldl alg1ForwardStep (alg1Init c₀)
  alg1BackwardLoop h fwd

/-- Evaluation equation for `alg1RunLiteral`. -/
theorem alg1RunLiteral_eq {h d : ℕ} (c₀ : Hypervector d) (t : Fin (h - 1) → Hypervector d) :
    alg1RunLiteral c₀ t =
      alg1BackwardLoop h ((List.ofFn t).foldl alg1ForwardStep (alg1Init c₀)) := by rfl

/-- Repaired execution of Algorithm 1 for even `n = 2 * h`:
forward loop executes `h` enqueues (`i ∈ {2, ..., h + 1}`), followed by backward loop
executing `h - 1` FIFO dequeues (`i ∈ {h + 2, ..., 2h}`). -/
def alg1RunRepaired {h d : ℕ} (c₀ : Hypervector d)
    (t : Fin h → Hypervector d) : Option (Alg1QueueState d) :=
  let fwd := (List.ofFn t).foldl alg1ForwardStep (alg1Init c₀)
  alg1BackwardLoop (h - 1) fwd

/-- Evaluation equation for `alg1RunRepaired`. -/
theorem alg1RunRepaired_eq {h d : ℕ} (c₀ : Hypervector d) (t : Fin h → Hypervector d) :
    alg1RunRepaired c₀ t =
      alg1BackwardLoop (h - 1) ((List.ofFn t).foldl alg1ForwardStep (alg1Init c₀)) := by rfl

/-- Disjoint equal-weight support condition on transformation hypervectors
`t : Fin h → Hypervector d`: every `t r` has Hamming weight `w`, and distinct transformation
vectors flip disjoint bit positions (`main.tex:390, 423`). -/
def HasDisjointEqualSupports {h d : ℕ} (w : ℕ) (t : Fin h → Hypervector d) : Prop :=
  (∀ r : Fin h, hammingNorm (t r) = w) ∧
    (∀ r₁ r₂ : Fin h, r₁ ≠ r₂ → ∀ k : Fin d, t r₁ k = 0 ∨ t r₂ k = 0)

/-- Characterization of `HasDisjointEqualSupports`. -/
theorem hasDisjointEqualSupports_iff {h d : ℕ} {w : ℕ} {t : Fin h → Hypervector d} :
    HasDisjointEqualSupports w t ↔
      (∀ r : Fin h, hammingNorm (t r) = w) ∧
        (∀ r₁ r₂ : Fin h, r₁ ≠ r₂ → ∀ k : Fin d, t r₁ k = 0 ∨ t r₂ k = 0) := by rfl

/-- Canonical disjoint-block transformation hypervectors in dimension `h * w`:
`t r` has ones precisely on the `r`-th contiguous block `[r * w, (r + 1) * w)`. -/
def canonicalBlockTransforms (h w : ℕ) (r : Fin h) : Hypervector (h * w) :=
  fun k ↦ if r.val * w ≤ k.val ∧ k.val < (r.val + 1) * w then 1 else 0

/-- Coordinate formula for `canonicalBlockTransforms`. -/
theorem canonicalBlockTransforms_apply (h w : ℕ) (r : Fin h) (k : Fin (h * w)) :
    canonicalBlockTransforms h w r k =
      if r.val * w ≤ k.val ∧ k.val < (r.val + 1) * w then 1 else 0 := by rfl

/-- Canonical half-space disjoint-block transformation hypervectors in dimension `2 * h * w`:
`t r` flips block `[r * w, (r + 1) * w)` in the first half of coordinates so antipodal
circular-hypervectors differ in `h * w = d / 2` bits (exact orthogonality). -/
def canonicalHalfBlockTransforms (h w : ℕ) (r : Fin h) : Hypervector (2 * h * w) :=
  fun k ↦ if r.val * w ≤ k.val ∧ k.val < (r.val + 1) * w then 1 else 0

/-- Coordinate formula for `canonicalHalfBlockTransforms`. -/
theorem canonicalHalfBlockTransforms_apply (h w : ℕ) (r : Fin h) (k : Fin (2 * h * w)) :
    canonicalHalfBlockTransforms h w r k =
      if r.val * w ≤ k.val ∧ k.val < (r.val + 1) * w then 1 else 0 := by rfl

/-- Finite Hamming sphere of all `d`-dimensional binary hypervectors of exact Hamming weight `k`
(the uniform sample space for Algorithm 1 line 423, `main.tex:423`). -/
def weightKSphere (d k : ℕ) : Finset (Hypervector d) :=
  Finset.univ.filter (fun v : Hypervector d ↦ hammingNorm v = k)

/-- Membership characterization for `weightKSphere`. -/
theorem mem_weightKSphere_iff {d k : ℕ} {v : Hypervector d} :
    v ∈ weightKSphere d k ↔ hammingNorm v = k := by
  simp [weightKSphere]

/-! ### 5. Server Load and Pearson's $\chi^2$ Goodness-of-Fit Statistic -/

/-- Number of requests `R(s)` mapped to server `s` by `assign` (`main.tex:484-486`). -/
def serverLoad {S R : Type*} [DecidableEq S] (requests : Finset R)
    (assign : R → S) (s : S) : ℕ :=
  (requests.filter (fun r ↦ assign r = s)).card

/-- Formula for `serverLoad`. -/
theorem serverLoad_eq {S R : Type*} [DecidableEq S] (requests : Finset R)
    (assign : R → S) (s : S) :
    serverLoad requests assign s = (requests.filter (fun r ↦ assign r = s)).card := by rfl

/-- Pearson's $\chi^2$ goodness-of-fit statistic measuring deviation of observed server loads
`R(s)` from the uniform expectation `E = |R| / |S|` (`main.tex:484`). -/
noncomputable def pearsonChiSquared {S R : Type*} [DecidableEq S]
    (servers : Finset S) (requests : Finset R) (assign : R → S) : ℝ :=
  let E : ℝ := (requests.card : ℝ) / (servers.card : ℝ)
  ∑ s ∈ servers, ((serverLoad requests assign s : ℝ) - E) ^ 2 / E

/-- Sum formula for `pearsonChiSquared`. -/
theorem pearsonChiSquared_eq {S R : Type*} [DecidableEq S]
    (servers : Finset S) (requests : Finset R) (assign : R → S) :
    pearsonChiSquared servers requests assign =
      ∑ s ∈ servers,
        ((serverLoad requests assign s : ℝ) - (requests.card : ℝ) / (servers.card : ℝ)) ^ 2 /
          ((requests.card : ℝ) / (servers.card : ℝ)) := by rfl

end Papers.arxiv_2205_07850
