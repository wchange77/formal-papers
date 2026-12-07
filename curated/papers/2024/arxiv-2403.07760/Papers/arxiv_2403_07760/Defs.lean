module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Kosolobov, "Simplified Tight Bounds
   for Monotone Minimal Perfect Hashing", arXiv:2403.07760, https://arxiv.org/abs/2403.07760.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Hom.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Monotone Minimal Perfect Hashing

This module defines the fundamental mathematical objects of Dmitry Kosolobov's paper
*Simplified Tight Bounds for Monotone Minimal Perfect Hashing* (`arXiv:2403.07760`):

* `DeterministicMMPHF u n S`: a deterministic $S$-bit monotone minimal perfect hash function
  on increasing sequences of size $n$ from $[0..u)$ (Section 3).
* `Coloring u n`, `Encodes`, and `IsAllEncoding`: colorings of $[0..u)$ into $n$ colors and
  all-encoding families of colorings (Section 3), together with the equivalence between $S$-bit
  deterministic MMPHFs and all-encoding families of size at most $2^S$.
* `RandomizedMMPHF u n R` and `maxExpectedSpace`: randomized MMPHFs with access to a free
  random tape $r \in R$ (Remark 1).
* `iterLog3`: the paper's standing $\max(1, \log_2 \log_2 \log_2 x)$ convention (Section 2).
* The concrete $u = 17$, $n = 5$ coloring example from Section 3 (`exampleColoring`).
-/

public section

namespace Papers.arxiv_2403_07760

/-- An increasing sequence $x_0 < x_1 < \dots < x_{n-1}$ of $n$ integers from $[0..u)$,
represented canonically as a Mathlib order embedding `Fin n ↪o Fin u`. -/
abbrev IncSeq (u n : ℕ) : Type := Fin n ↪o Fin u

/-- A coloring of the universe $[0..u)$ into $n$ colors $[0..n)$ (representing $[1..n]$ in
the paper, Section 3). -/
abbrev Coloring (u n : ℕ) : Type := Fin u → Fin n

/-- A deterministic $S$-bit monotone minimal perfect hash function (MMPHF) on size-$n$
increasing sequences from $[0..u)$ (Section 3): a query function
`rank : [0..u) × {0,1}^S → [0..n)` such that every increasing sequence $x_0 < \dots < x_{n-1}$
admits at least one $S$-bit memory content `c` answering `rank (x i) c = i` for all `i`. -/
@[ext]
structure DeterministicMMPHF (u n S : ℕ) where
  /-- The rank query function taking a universe element and an $S$-bit memory state. -/
  rank : Fin u → Cslib.BitString S → Fin n
  /-- Every increasing sequence of size $n$ in $[0..u)$ has at least one valid $S$-bit
  encoding. -/
  correct : ∀ x : IncSeq u n, ∃ c : Cslib.BitString S, ∀ i : Fin n, rank (x i) c = i

/-- A coloring `f : Fin u → Fin n` *encodes* an increasing sequence `x : IncSeq u n` if every
element `x i` receives color `i` (Section 3). -/
def Encodes {u n : ℕ} (f : Coloring u n) (x : IncSeq u n) : Prop :=
  ∀ i : Fin n, f (x i) = i

/-- Semantic characterization of `Encodes`. -/
theorem encodes_iff {u n : ℕ} {f : Coloring u n} {x : IncSeq u n} :
    Encodes f x ↔ ∀ i : Fin n, f (x i) = i :=
  Iff.rfl

/-- Decidability of `Encodes` for finite sequences. -/
instance instDecidableEncodes {u n : ℕ} (f : Coloring u n) (x : IncSeq u n) :
    Decidable (Encodes f x) :=
  decidable_of_iff (∀ i : Fin n, f (x i) = i) encodes_iff.symm

/-- A finite family `F` of colorings of $[0..u)$ is *all-encoding* if every size-$n$ increasing
sequence from $[0..u)$ is encoded by at least one coloring in `F` (Section 3). -/
def IsAllEncoding {u n : ℕ} (F : Finset (Coloring u n)) : Prop :=
  ∀ x : IncSeq u n, ∃ f ∈ F, Encodes f x

/-- Semantic characterization of `IsAllEncoding`. -/
theorem isAllEncoding_iff {u n : ℕ} {F : Finset (Coloring u n)} :
    IsAllEncoding F ↔ ∀ x : IncSeq u n, ∃ f ∈ F, Encodes f x :=
  Iff.rfl

/-- A randomized MMPHF on size-$n$ increasing sequences from $[0..u)$ with random tape space `R`
(Remark 1): given a tape `r : R`, `encode r x` outputs a variable-length
bitstring in `{0,1}*` and `rank r` answers rank queries for `x` given `encode r x`. -/
@[ext]
structure RandomizedMMPHF (u n : ℕ) (R : Type*) where
  /-- Encodes a sequence `x` using random tape `r` into a variable-length bitstring. -/
  encode : R → IncSeq u n → List Bool
  /-- Deterministic query function once the random tape `r` is fixed. -/
  rank : R → Fin u → List Bool → Fin n
  /-- For every random tape `r` and sequence `x`, queries on `encode r x` return exact ranks. -/
  correct : ∀ (r : R) (x : IncSeq u n) (i : Fin n), rank r (x i) (encode r x) = i

/-- The worst-case expected bit length $d = \max_{x \in X} \mathbb{E}_r[|d^r(x)|]$ of a
randomized MMPHF under tape distribution `μ : PMF R`, valued in `ℝ≥0∞` (Remark 1). -/
noncomputable def maxExpectedSpace {u n : ℕ} {R : Type*}
    (M : RandomizedMMPHF u n R) (μ : PMF R) : ENNReal :=
  ⨆ x : IncSeq u n, ∑' r : R, μ r * ((M.encode r x).length : ENNReal)

/-- Upper-bound characterization of `maxExpectedSpace`. -/
theorem maxExpectedSpace_le_iff {u n : ℕ} {R : Type*} {M : RandomizedMMPHF u n R}
    {μ : PMF R} {b : ENNReal} :
    maxExpectedSpace M μ ≤ b ↔
      ∀ x : IncSeq u n, ∑' r : R, μ r * ((M.encode r x).length : ENNReal) ≤ b :=
  iSup_le_iff

/-- The paper's standing $\Omega(1)$-floored triple iterated base-2 logarithm convention
`log₂ log₂ log₂ (max 16 x)`, which equals `1` for `x ≤ 16` and `log₂ log₂ log₂ x` for `x ≥ 16`
without triggering Mathlib's `log (-y) = log y` junk values (Section 2). -/
noncomputable def iterLog3 (x : ℝ) : ℝ :=
  Real.logb 2 (Real.logb 2 (Real.logb 2 (max 16 x)))

/-- `iterLog3 x` equals `log₂ log₂ log₂ x` whenever `16 ≤ x`. -/
theorem iterLog3_of_ge_sixteen {x : ℝ} (hx : 16 ≤ x) :
    iterLog3 x = Real.logb 2 (Real.logb 2 (Real.logb 2 x)) := by
  simp [iterLog3, max_eq_right hx]

/-- `iterLog3 x` is always at least `1`. -/
theorem one_le_iterLog3 (x : ℝ) : 1 ≤ iterLog3 x := by
  unfold iterLog3
  have h16 : (16 : ℝ) ≤ max 16 x := le_max_left _ _
  have hlog1 : (4 : ℝ) ≤ Real.logb 2 (max 16 x) := by
    calc
      (4 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (4 : ℕ)) := by simpa using (Real.logb_two_pow 4).symm
      _ ≤ Real.logb 2 (max 16 x) :=
        Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith)
  have hlog2 : (2 : ℝ) ≤ Real.logb 2 (Real.logb 2 (max 16 x)) := by
    calc
      (2 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (2 : ℕ)) := by simpa using (Real.logb_two_pow 2).symm
      _ ≤ Real.logb 2 (Real.logb 2 (max 16 x)) :=
        Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num; linarith)
  calc
    (1 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (1 : ℕ)) := by simp
    _ ≤ Real.logb 2 (Real.logb 2 (Real.logb 2 (max 16 x))) :=
      Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num; linarith)

/-- `iterLog3 x` is always strictly positive. -/
theorem iterLog3_pos (x : ℝ) : 0 < iterLog3 x := by
  linarith [one_le_iterLog3 x]

/-- `iterLog3` is globally monotone on `ℝ`. -/
@[gcongr]
theorem iterLog3_mono {x y : ℝ} (hxy : x ≤ y) : iterLog3 x ≤ iterLog3 y := by
  unfold iterLog3
  have hmax : max (16 : ℝ) x ≤ max (16 : ℝ) y := max_le_max_left 16 hxy
  have hx16 : (16 : ℝ) ≤ max 16 x := le_max_left _ _
  have hlog1 : (4 : ℝ) ≤ Real.logb 2 (max 16 x) := by
    calc
      (4 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (4 : ℕ)) := by simpa using (Real.logb_two_pow 4).symm
      _ ≤ Real.logb 2 (max 16 x) :=
        Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith)
  have hlog2 : (2 : ℝ) ≤ Real.logb 2 (Real.logb 2 (max 16 x)) := by
    calc
      (2 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (2 : ℕ)) := by simpa using (Real.logb_two_pow 2).symm
      _ ≤ Real.logb 2 (Real.logb 2 (max 16 x)) :=
        Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num; linarith)
  have h1 : Real.logb 2 (max 16 x) ≤ Real.logb 2 (max 16 y) :=
    Real.logb_le_logb_of_le (by norm_num) (by linarith) hmax
  have h2 : Real.logb 2 (Real.logb 2 (max 16 x)) ≤ Real.logb 2 (Real.logb 2 (max 16 y)) :=
    Real.logb_le_logb_of_le (by norm_num) (by linarith) h1
  exact Real.logb_le_logb_of_le (by norm_num) (by linarith) h2

/-- Value of `iterLog3` at `2 ^ 256` is `3`. -/
theorem iterLog3_two_pow_256 : iterLog3 ((2 : ℝ) ^ (256 : ℕ)) = 3 := by
  have hge : (16 : ℝ) ≤ (2 : ℝ) ^ (256 : ℕ) := by norm_num
  rw [iterLog3_of_ge_sixteen hge, Real.logb_two_pow]
  have h256 : ((256 : ℕ) : ℝ) = (2 : ℝ) ^ (8 : ℕ) := by norm_num
  rw [h256, Real.logb_two_pow]
  have h8 : ((8 : ℕ) : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
  rw [h8, Real.logb_two_pow]
  norm_num

/-- Equivalence between `IncSeq u n` and size-$n$ subsets of `Fin u`. -/
def incSeqEquivFinset (u n : ℕ) : IncSeq u n ≃ {s : Finset (Fin u) // s.card = n} where
  toFun x := ⟨Finset.univ.map x.toEmbedding, by simp⟩
  invFun s := s.1.orderEmbOfFin s.2
  left_inv x := by
    apply (Finset.orderEmbOfFin_unique' _ _).symm
    intro i
    simp
  right_inv s := by
    ext a
    simp only [Finset.mem_map, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨i, rfl⟩
      exact Finset.orderEmbOfFin_mem s.1 s.2 i
    · intro ha
      have hrange : Set.range (s.1.orderEmbOfFin s.2) = (s.1 : Set (Fin u)) :=
        Finset.range_orderEmbOfFin s.1 s.2
      have : a ∈ Set.range (s.1.orderEmbOfFin s.2) := by
        rw [hrange]
        exact ha
      exact this

/-- `IncSeq u n` is a finite type. -/
instance instFintypeIncSeq (u n : ℕ) : Fintype (IncSeq u n) :=
  Fintype.ofEquiv {s : Finset (Fin u) // s.card = n} (incSeqEquivFinset u n).symm

/-- The number of size-$n$ increasing sequences from $[0..u)$ equals $\binom{u}{n}$. -/
theorem card_incSeq (u n : ℕ) : Fintype.card (IncSeq u n) = u.choose n := by
  rw [Fintype.card_congr (incSeqEquivFinset u n)]
  have h1 : Fintype.card {s : Finset (Fin u) // s.card = n} =
      (Finset.powersetCard n (Finset.univ : Finset (Fin u))).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun s => ⟨s.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.2⟩⟩
        invFun := fun s => ⟨s.1, (Finset.mem_powersetCard.mp s.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [h1, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Whenever `n ≤ u`, there exists an increasing sequence of size `n` in `[0..u)`. -/
def canonicalIncSeq {u n : ℕ} (h : n ≤ u) : IncSeq u n :=
  ⟨⟨fun i => ⟨i.val, lt_of_lt_of_le i.isLt h⟩, fun a b hab => Fin.ext (by simpa using hab)⟩,
    fun {_ _} => Iff.rfl⟩

/-- `IncSeq u n` is nonempty whenever `n ≤ u`. -/
theorem incSeq_nonempty {u n : ℕ} (h : n ≤ u) : Nonempty (IncSeq u n) :=
  ⟨canonicalIncSeq h⟩

/-- The family of colorings induced by a deterministic $S$-bit MMPHF (Section 3). -/
noncomputable def DeterministicMMPHF.toColoringFamily {u n S : ℕ}
    (M : DeterministicMMPHF u n S) : Finset (Coloring u n) := by
  classical
  exact Finset.univ.image (fun c : Cslib.BitString S => fun x : Fin u => M.rank x c)

/-- Every deterministic $S$-bit MMPHF yields an all-encoding family of colorings (Section 3). -/
theorem DeterministicMMPHF.isAllEncoding_toColoringFamily {u n S : ℕ}
    (M : DeterministicMMPHF u n S) : IsAllEncoding M.toColoringFamily := by
  classical
  intro x
  obtain ⟨c, hc⟩ := M.correct x
  refine ⟨fun y => M.rank y c, ?_, hc⟩
  exact Finset.mem_image.mpr ⟨c, Finset.mem_univ c, rfl⟩

/-- The coloring family of an $S$-bit deterministic MMPHF has cardinality at most $2^S$
(Section 3). -/
theorem DeterministicMMPHF.card_toColoringFamily_le {u n S : ℕ}
    (M : DeterministicMMPHF u n S) : M.toColoringFamily.card ≤ 2 ^ S := by
  classical
  calc
    M.toColoringFamily.card ≤ (Finset.univ : Finset (Cslib.BitString S)).card :=
      Finset.card_image_le
    _ = 2 ^ S := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- Conversely, any all-encoding family of at most $2^S$ colorings (when `0 < n` or `u = 0`)
induces a deterministic $S$-bit MMPHF (Section 3). -/
noncomputable def DeterministicMMPHF.ofAllEncodingFamily {u n S : ℕ}
    (F : Finset (Coloring u n)) (hF : IsAllEncoding F) (hcard : F.card ≤ 2 ^ S)
    (hne : F.Nonempty) : DeterministicMMPHF u n S := by
  classical
  have hcard' : F.card ≤ Fintype.card (Cslib.BitString S) := by
    have hbit : Fintype.card (Cslib.BitString S) = 2 ^ S := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    omega
  have hinj : ∃ e : F ↪ Cslib.BitString S, True :=
    ⟨Function.Embedding.nonempty_of_card_le (by simpa using hcard') |>.some, trivial⟩
  let e : F ↪ Cslib.BitString S := hinj.choose
  let defaultF : Coloring u n := hne.choose
  let decode : Cslib.BitString S → Coloring u n := fun c =>
    if h : ∃ f : F, e f = c then h.choose.1 else defaultF
  refine ⟨fun x c => decode c x, ?_⟩
  intro x
  obtain ⟨f, hfF, hfx⟩ := hF x
  refine ⟨e ⟨f, hfF⟩, ?_⟩
  intro i
  have hex : ∃ g : F, e g = e ⟨f, hfF⟩ := ⟨⟨f, hfF⟩, rfl⟩
  have huniq : hex.choose = ⟨f, hfF⟩ := e.injective hex.choose_spec
  simp only [decode, hex, ↓reduceDIte, huniq]
  exact hfx i

/-- Helper constructor: if a finite collection of colorings indexed by `α` with
`Fintype.card α ≤ 2 ^ S` encodes all increasing sequences, it yields a `DeterministicMMPHF`. -/
noncomputable def DeterministicMMPHF.ofIndexedFamily {u n S : ℕ} {α : Type*} [Fintype α]
    [Nonempty α] (family : α → Coloring u n) (hcard : Fintype.card α ≤ 2 ^ S)
    (hcov : ∀ x : IncSeq u n, ∃ a : α, Encodes (family a) x) : DeterministicMMPHF u n S := by
  classical
  let F : Finset (Coloring u n) := Finset.univ.image family
  have hF : IsAllEncoding F := by
    intro x
    obtain ⟨a, ha⟩ := hcov x
    exact ⟨family a, Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩, ha⟩
  have hFcard : F.card ≤ 2 ^ S := le_trans Finset.card_image_le (by simpa using hcard)
  have hFne : F.Nonempty := ⟨family (Classical.arbitrary α), Finset.mem_image_of_mem _ (by simp)⟩
  exact DeterministicMMPHF.ofAllEncodingFamily F hF hFcard hFne

/-- The concrete coloring of `[0..17)` into `5` colors from the Example in Section 3
(lines 128–135; 0-indexed colors `0..4` correspond to the paper's `1..5`). -/
def exampleColoring : Coloring 17 5 :=
  ![0, 0, 1, 0, 2, 2, 1, 2, 0, 3, 3, 2, 4, 1, 4, 3, 4]

/-- Helper to build an `IncSeq 17 5` from a strictly increasing 5-tuple in `Fin 17`. -/
private def mkSeq17 (a b c d e : Fin 17)
    (h1 : a < b) (h2 : b < c) (h3 : c < d) (h4 : d < e) : IncSeq 17 5 :=
  OrderEmbedding.ofStrictMono ![a, b, c, d, e] (by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all <;> omega)

/-- The first sequence `3, 6, 7, 10, 14` from Section 3 Example. -/
def exampleSeq1 : IncSeq 17 5 :=
  mkSeq17 3 6 7 10 14 (by decide) (by decide) (by decide) (by decide)

/-- The second sequence `1, 2, 4, 9, 12` from Section 3 Example. -/
def exampleSeq2 : IncSeq 17 5 :=
  mkSeq17 1 2 4 9 12 (by decide) (by decide) (by decide) (by decide)

/-- The third sequence `1, 6, 11, 15, 16` from Section 3 Example. -/
def exampleSeq3 : IncSeq 17 5 :=
  mkSeq17 1 6 11 15 16 (by decide) (by decide) (by decide) (by decide)

/-- Verification of Section 3 Example (lines 128–135): `exampleColoring` encodes the three
explicit sequences `(3, 6, 7, 10, 14)`, `(1, 2, 4, 9, 12)`, and `(1, 6, 11, 15, 16)`. -/
theorem exampleColoring_encodes :
    Encodes exampleColoring exampleSeq1 ∧
    Encodes exampleColoring exampleSeq2 ∧
    Encodes exampleColoring exampleSeq3 := by
  refine ⟨?_, ?_, ?_⟩ <;> intro i <;> fin_cases i <;> decide

end Papers.arxiv_2403_07760
