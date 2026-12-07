module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jesús J. Domenech, Samir Genaim,
   "Termination Analysis of Programs with Multiphase Control-Flow", arXiv:2109.04630,
   https://arxiv.org/abs/2109.04630, DOI: https://doi.org/10.4204/EPTCS.344.2. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Relation.Termination
public import Cslib.Foundations.Semantics.LTS.Basic
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Multiphase Termination Analysis

This module formalizes the foundational program representations, ranking-function classes,
and termination/runtime-bound properties from Sections 1–2 of
*Termination Analysis of Programs with Multiphase Control-Flow* (`arXiv:2109.04630`,
`main.tex`).

## Main definitions

* `Papers.arxiv_2109_04630.IsRun`: finite execution trace of length `k` of a binary relation.
* `Papers.arxiv_2109_04630.AffineFun`: affine linear function `ρ(x) = a ⬝ᵥ x + c`.
* `Papers.arxiv_2109_04630.SLCLoop`: single-path linear-constraint (SLC) loop represented
  by a transition polyhedron `matX *ᵥ x + matX' *ᵥ x' ≤ rhs`.
* `Papers.arxiv_2109_04630.DispLoop`: displacement representation `matX *ᵥ x + matY *ᵥ y ≤ rhs`
  with `y = x' - x` (`main.tex:518-526`).
* `Papers.arxiv_2109_04630.IsLRF`, `IsMPhiRF`, `IsNRF`, `IsLLRF`: linear, multiphase-linear,
  nested, and lexicographic-linear ranking functions.
* `Papers.arxiv_2109_04630.RecurrentSet`: nonempty closed recurrent set witnessing
  non-termination (`main.tex:500-501`).

## Main results

* `terminating_of_ranking_function`: ranking into any well-founded order implies termination
  (`main.tex:140-146`).
* `step_bound_of_nat_ranking`, `step_bound_of_field_ranking`: iteration bounds from ranking
  functions (`main.tex:148-150, 334-344`).
* `isNRF_imp_isMPhiRF`, `isMPhiRF_imp_isLLRF`: containment hierarchy of linear ranking classes.
* `terminating_of_isLRF`, `terminating_of_isMPhiRF`, `terminating_of_isLLRF`: soundness of
  LRFs, MΦRFs, and LLRFs for termination.
* `isMPhiRF_phase_monotone`: once a component of an MΦRF becomes negative along an execution,
  it remains negative forever and cannot be used again (`main.tex:404-412`).
* `not_terminating_of_recurrentSet`: any nonempty recurrent set witnesses non-termination.
-/

public section

open Matrix

namespace Papers.arxiv_2109_04630

/-! ### General Ranking Functions, Executions, and Termination -/

section GeneralRanking

variable {α W : Type*}

/-- A finite execution (run) of length `k` for a binary transition relation `r` starting at `x₀`. -/
def IsRun (r : α → α → Prop) (x₀ : α) (k : ℕ) (s : Fin (k + 1) → α) : Prop :=
  s 0 = x₀ ∧ ∀ i : Fin k, r (s i.castSucc) (s i.succ)

/-- Construct a run from its initial state and per-step transitions. -/
theorem IsRun.of_steps {r : α → α → Prop} {x₀ : α} {k : ℕ} {s : Fin (k + 1) → α}
    (h0 : s 0 = x₀) (hstep : ∀ i : Fin k, r (s i.castSucc) (s i.succ)) :
    IsRun r x₀ k s :=
  ⟨h0, hstep⟩

/-- A run starts at `x₀`. -/
theorem IsRun.start {r : α → α → Prop} {x₀ : α} {k : ℕ} {s : Fin (k + 1) → α}
    (hs : IsRun r x₀ k s) : s 0 = x₀ :=
  hs.1

/-- Every consecutive pair along a run is a valid transition. -/
theorem IsRun.step {r : α → α → Prop} {x₀ : α} {k : ℕ} {s : Fin (k + 1) → α}
    (hs : IsRun r x₀ k s) (i : Fin k) : r (s i.castSucc) (s i.succ) :=
  hs.2 i

/-- Every zero-step constant trace is a valid run of length `0`. -/
theorem isRun_zero (r : α → α → Prop) (x₀ : α) : IsRun r x₀ 0 (fun _ ↦ x₀) :=
  ⟨rfl, fun i ↦ i.elim0⟩

/-- A prefix of a run of length `k` is a run of any smaller length `j ≤ k`. -/
theorem IsRun.prefix {r : α → α → Prop} {x₀ : α} {k j : ℕ} {s : Fin (k + 1) → α}
    (hs : IsRun r x₀ k s) (hjk : j ≤ k) :
    IsRun r x₀ j (fun i ↦ s ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.add_le_add_right hjk 1)⟩) := by
  refine ⟨hs.1, fun i ↦ ?_⟩
  exact hs.2 ⟨i.val, Nat.lt_of_lt_of_le i.isLt hjk⟩

/-- A ranking function into a well-founded ordered set `(W, lt)` proves termination of `r`
(`main.tex:140-146`). -/
theorem terminating_of_ranking_function {r : α → α → Prop} {lt : W → W → Prop}
    (hwf : WellFounded lt) (ρ : α → W) (hdec : ∀ ⦃x y⦄, r x y → lt (ρ y) (ρ x)) :
    Relation.Terminating r := by
  refine Subrelation.wf (r := InvImage lt ρ) ?_ (InvImage.wf ρ hwf)
  intro x y hxy
  exact hdec hxy

/-- Existence of a ranking function into a well-founded order rules out infinite executions
(`main.tex:145-146`). -/
theorem no_infinite_chain_of_ranking_function {r : α → α → Prop} {lt : W → W → Prop}
    (hwf : WellFounded lt) (ρ : α → W) (hdec : ∀ ⦃x y⦄, r x y → lt (ρ y) (ρ x)) :
    ¬∃ f : ℕ → α, ∀ n, r (f n) (f (n + 1)) := by
  have hterm := terminating_of_ranking_function hwf ρ hdec
  rw [Relation.Terminating.iff_isEmpty_chain] at hterm
  rintro ⟨f, hf⟩
  exact hterm.false ⟨f, hf⟩

/-- A natural-number ranking function directly bounds the number of steps of any finite run
(`main.tex:148-150`). -/
theorem step_bound_of_nat_ranking {r : α → α → Prop} (ρ : α → ℕ)
    (hdec : ∀ ⦃x y⦄, r x y → ρ y < ρ x) {x₀ : α} {k : ℕ} {s : Fin (k + 1) → α}
    (hs : IsRun r x₀ k s) : k ≤ ρ x₀ := by
  have haux : ∀ m (hm : m ≤ k),
      ρ (s ⟨m, Nat.lt_succ_of_le hm⟩) + m ≤ ρ x₀ := by
    intro m hm
    induction m with
    | zero =>
      simp [hs.1]
    | succ m ih =>
      have hm_lt : m < k := hm
      have hstep : ρ (s ⟨m + 1, Nat.lt_succ_of_le hm⟩) < ρ (s ⟨m, Nat.lt_succ_of_le hm_lt.le⟩) :=
        hdec (hs.2 ⟨m, hm_lt⟩)
      have hprev := ih hm_lt.le
      omega
  have hlast := haux k le_rfl
  omega

/-- A ranking function valued in a linearly ordered floor field `K` (such as `ℚ`) that is
nonnegative on enabled states and drops by at least `1` per step implies termination
(`main.tex:334-344`). -/
theorem terminating_of_field_ranking {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [FloorRing K]
    {r : α → α → Prop} (ρ : α → K)
    (hpos : ∀ ⦃x y⦄, r x y → 0 ≤ ρ x)
    (hdec : ∀ ⦃x y⦄, r x y → 1 ≤ ρ x - ρ y) :
    Relation.Terminating r := by
  refine terminating_of_ranking_function (lt := (· < ·)) wellFounded_lt
    (fun x ↦ if 0 ≤ ρ x then Int.toNat ⌊ρ x⌋ + 1 else 0) ?_
  intro x y hxy
  have hx0 : 0 ≤ ρ x := hpos hxy
  have hdrop : ρ y ≤ ρ x - 1 := by linarith [hdec hxy]
  simp only [hx0, ↓reduceIte]
  split_ifs with hy0
  · have hfl : ⌊ρ y⌋ < ⌊ρ x⌋ := by
      have h1 : ⌊ρ y⌋ ≤ ⌊ρ x - 1⌋ := Int.floor_mono hdrop
      have h2 : ⌊ρ x - 1⌋ = ⌊ρ x⌋ - 1 := by
        simpa [sub_eq_add_neg] using Int.floor_add_intCast (ρ x) (-1)
      omega
    have hy_nonneg : 0 ≤ ⌊ρ y⌋ := Int.floor_nonneg.mpr hy0
    have hx_nonneg : 0 ≤ ⌊ρ x⌋ := Int.floor_nonneg.mpr hx0
    omega
  · omega

/-- Along any run of length `k`, a ranking function dropping by at least `1` per step satisfies
`ρ (s m) + m ≤ ρ x₀` for every `m ≤ k`. -/
theorem field_ranking_descent {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    {r : α → α → Prop} (ρ : α → K)
    (hdec : ∀ ⦃x y⦄, r x y → 1 ≤ ρ x - ρ y)
    {x₀ : α} {k : ℕ} {s : Fin (k + 1) → α} (hs : IsRun r x₀ k s)
    (m : ℕ) (hm : m ≤ k) :
    ρ (s ⟨m, Nat.lt_succ_of_le hm⟩) + (m : K) ≤ ρ x₀ := by
  induction m with
  | zero =>
    simp [hs.1]
  | succ m ih =>
    have hm_lt : m < k := hm
    have hstep : 1 ≤ ρ (s ⟨m, Nat.lt_succ_of_le hm_lt.le⟩) -
        ρ (s ⟨m + 1, Nat.lt_succ_of_le hm⟩) := hdec (hs.2 ⟨m, hm_lt⟩)
    have hprev := ih hm_lt.le
    push_cast
    linarith

/-- Any run of length `k ≥ 1` under a nonnegative `1`-decreasing ranking function satisfies
`(k : K) ≤ ρ x₀ + 1` (`main.tex:148-150, 334-344`). -/
theorem step_bound_of_field_ranking {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    {r : α → α → Prop} (ρ : α → K)
    (hpos : ∀ ⦃x y⦄, r x y → 0 ≤ ρ x)
    (hdec : ∀ ⦃x y⦄, r x y → 1 ≤ ρ x - ρ y)
    {x₀ : α} {k : ℕ} {s : Fin (k + 1) → α} (hs : IsRun r x₀ k s) (hk : 1 ≤ k) :
    (k : K) ≤ ρ x₀ + 1 := by
  have hm : k - 1 < k := Nat.sub_lt hk Nat.zero_lt_one
  have hprev := field_ranking_descent ρ hdec hs (k - 1) hm.le
  have hnn : 0 ≤ ρ (s ⟨k - 1, Nat.lt_succ_of_le hm.le⟩) := hpos (hs.2 ⟨k - 1, hm⟩)
  have hcast : ((k - 1 : ℕ) : K) + 1 = (k : K) := by
    have : k - 1 + 1 = k := Nat.sub_add_cancel hk
    exact_mod_cast this
  linarith

/-- A nonempty recurrent set `S` for a relation `r`: every state in `S` has a successor in `S`
(`main.tex:500-501`). -/
def RecurrentSet (r : α → α → Prop) (S : Set α) : Prop :=
  S.Nonempty ∧ ∀ x ∈ S, ∃ y ∈ S, r x y

/-- Construct a recurrent set from nonemptiness and closure under successors. -/
theorem RecurrentSet.of_nonempty {r : α → α → Prop} {S : Set α}
    (hne : S.Nonempty) (hstep : ∀ x ∈ S, ∃ y ∈ S, r x y) : RecurrentSet r S :=
  ⟨hne, hstep⟩

/-- A recurrent set is nonempty. -/
theorem RecurrentSet.nonempty {r : α → α → Prop} {S : Set α} (hS : RecurrentSet r S) :
    S.Nonempty :=
  hS.1

/-- Every element of a recurrent set has a successor in the set. -/
theorem RecurrentSet.exists_succ {r : α → α → Prop} {S : Set α} (hS : RecurrentSet r S)
    {x : α} (hx : x ∈ S) : ∃ y ∈ S, r x y :=
  hS.2 x hx

/-- Any recurrent set witnesses an infinite execution, hence non-termination
(`main.tex:500-501`). -/
theorem exists_infinite_chain_of_recurrentSet {r : α → α → Prop} {S : Set α}
    (hS : RecurrentSet r S) : ∃ f : ℕ → α, (∀ n, f n ∈ S) ∧ ∀ n, r (f n) (f (n + 1)) := by
  classical
  obtain ⟨⟨x₀, hx₀⟩, hstep⟩ := hS
  let next : {x // x ∈ S} → {x // x ∈ S} := fun ⟨x, hx⟩ ↦
    let h := hstep x hx
    ⟨h.choose, h.choose_spec.1⟩
  let seq : ℕ → {x // x ∈ S} := Nat.rec ⟨x₀, hx₀⟩ (fun _ cur ↦ next cur)
  refine ⟨fun n ↦ (seq n).1, fun n ↦ (seq n).2, fun n ↦ ?_⟩
  change r (seq n).1 (next (seq n)).1
  exact (hstep (seq n).1 (seq n).2).choose_spec.2

/-- A relation admitting a nonempty recurrent set is not terminating (`main.tex:500-501`). -/
theorem not_terminating_of_recurrentSet {r : α → α → Prop} {S : Set α}
    (hS : RecurrentSet r S) : ¬ Relation.Terminating r := by
  rw [Relation.Terminating.iff_isEmpty_chain]
  intro hEmpty
  obtain ⟨f, _, hf⟩ := exists_infinite_chain_of_recurrentSet hS
  exact hEmpty.false ⟨f, hf⟩

end GeneralRanking

/-! ### Affine Linear Functions -/

section AffineFun

/-- An affine linear function `ρ(x) = coeff ⬝ᵥ x + const` on `K^n` (`main.tex:334-336`). -/
@[ext]
structure AffineFun (K : Type*) (n : ℕ) where
  /-- Linear coefficient vector `(a₁, ..., aₙ)`. -/
  coeff : Fin n → K
  /-- Constant term `a₀`. -/
  const : K

variable {K : Type*} {n : ℕ}

/-- Evaluate an affine linear function at a state vector `x : Fin n → K`. -/
def AffineFun.eval [Semiring K] (ρ : AffineFun K n) (x : Fin n → K) : K :=
  ρ.coeff ⬝ᵥ x + ρ.const

/-- Evaluate an affine function defined over `ℚ` on an integer state vector `x : Fin n → ℤ`. -/
def AffineFun.evalInt (ρ : AffineFun ℚ n) (x : Fin n → ℤ) : ℚ :=
  ρ.eval (fun i ↦ (x i : ℚ))

/-- The constant-zero affine function. -/
def AffineFun.zero [Zero K] : AffineFun K n :=
  ⟨0, 0⟩

/-- Constant shift of an affine function: `(ρ.shift c)(x) = ρ(x) + c`. -/
def AffineFun.shift [Add K] (ρ : AffineFun K n) (c : K) : AffineFun K n :=
  ⟨ρ.coeff, ρ.const + c⟩

/-- Pointwise sum of two affine functions. -/
def AffineFun.add [Add K] (ρ₁ ρ₂ : AffineFun K n) : AffineFun K n :=
  ⟨ρ₁.coeff + ρ₂.coeff, ρ₁.const + ρ₂.const⟩

/-- Scalar multiple of an affine function. -/
def AffineFun.smul [Mul K] (c : K) (ρ : AffineFun K n) : AffineFun K n :=
  ⟨fun i ↦ c * ρ.coeff i, c * ρ.const⟩

/-- Evaluation of a constructed affine function. -/
@[simp]
theorem AffineFun.eval_mk [Semiring K] (a : Fin n → K) (c : K) (x : Fin n → K) :
    (AffineFun.mk a c).eval x = a ⬝ᵥ x + c := by
  rfl

/-- Evaluation of an affine function as `ρ.coeff ⬝ᵥ x + ρ.const`. -/
theorem AffineFun.eval_eq_dotProduct_add [Semiring K] (ρ : AffineFun K n) (x : Fin n → K) :
    ρ.eval x = ρ.coeff ⬝ᵥ x + ρ.const := by
  rfl

/-- Evaluation of the zero affine function. -/
@[simp]
theorem AffineFun.eval_zero [Semiring K] (x : Fin n → K) :
    (AffineFun.zero : AffineFun K n).eval x = 0 := by
  simp [AffineFun.zero, AffineFun.eval]

/-- Evaluation of a shifted affine function. -/
@[simp]
theorem AffineFun.eval_shift [Semiring K] (ρ : AffineFun K n) (c : K)
    (x : Fin n → K) : (ρ.shift c).eval x = ρ.eval x + c := by
  simp [AffineFun.shift, AffineFun.eval, add_assoc]

/-- Evaluation of a sum of affine functions. -/
@[simp]
theorem AffineFun.eval_add [Semiring K] (ρ₁ ρ₂ : AffineFun K n) (x : Fin n → K) :
    (ρ₁.add ρ₂).eval x = ρ₁.eval x + ρ₂.eval x := by
  simp only [AffineFun.add, AffineFun.eval, add_dotProduct]
  ac_rfl

/-- Evaluation of a scaled affine function. -/
@[simp]
theorem AffineFun.eval_smul [CommSemiring K] (c : K) (ρ : AffineFun K n) (x : Fin n → K) :
    (ρ.smul c).eval x = c * ρ.eval x := by
  simp only [AffineFun.smul, AffineFun.eval, dotProduct, mul_add, Finset.mul_sum, mul_assoc]

/-- The drop `ρ(x) - ρ(x')` depends only on the linear part and the displacement `x - x'`. -/
theorem AffineFun.eval_sub_eval [Ring K] (ρ : AffineFun K n) (x x' : Fin n → K) :
    ρ.eval x - ρ.eval x' = ρ.coeff ⬝ᵥ (x - x') := by
  simp only [AffineFun.eval, dotProduct_sub]
  abel

/-- The drop `ρ(x) - ρ(x + y)` in displacement coordinates equals `-(ρ.coeff ⬝ᵥ y)`. -/
theorem AffineFun.eval_sub_eval_add [CommRing K] (ρ : AffineFun K n) (x y : Fin n → K) :
    ρ.eval x - ρ.eval (x + y) = -(ρ.coeff ⬝ᵥ y) := by
  rw [AffineFun.eval_sub_eval, sub_add_cancel_left, dotProduct_neg]

/-- Evaluation of `evalInt` unfolds to `eval` on cast coordinates. -/
@[simp]
theorem AffineFun.evalInt_eq (ρ : AffineFun ℚ n) (x : Fin n → ℤ) :
    ρ.evalInt x = ρ.eval (fun i ↦ (x i : ℚ)) := by
  rfl

/-- Affine evaluation preserves affine combinations `(1 - t) • x + t • x₀`. -/
theorem AffineFun.eval_affineCombo [CommRing K] (ρ : AffineFun K n) (t : K)
    (x x₀ : Fin n → K) :
    ρ.eval ((1 - t) • x + t • x₀) = (1 - t) * ρ.eval x + t * ρ.eval x₀ := by
  simp only [AffineFun.eval, dotProduct_add, dotProduct_smul, smul_eq_mul]
  ring

end AffineFun

/-! ### Single-Path Linear-Constraint (SLC) Loops and Displacement Representation -/

section SLCLoops

/-- A Single-Path Linear-Constraint (SLC) loop with `m` linear inequalities over `n` variables:
a transition `(x, x')` is enabled iff `matX *ᵥ x + matX' *ᵥ x' ≤ rhs` (`main.tex:170-191`). -/
@[ext]
structure SLCLoop (K : Type*) (m n : ℕ) where
  /-- Coefficient matrix for the pre-state variables `x`. -/
  matX : Matrix (Fin m) (Fin n) K
  /-- Coefficient matrix for the post-state variables `x'`. -/
  matX' : Matrix (Fin m) (Fin n) K
  /-- Right-hand side bound vector `c`. -/
  rhs : Fin m → K

/-- Displacement representation of an SLC loop (`main.tex:518-526`): a pair `(x, y)` with
displacement `y = x' - x` belongs to the loop iff `matX *ᵥ x + matY *ᵥ y ≤ rhs`. -/
@[ext]
structure DispLoop (K : Type*) (m n : ℕ) where
  /-- Coefficient matrix for the pre-state variables `x`. -/
  matX : Matrix (Fin m) (Fin n) K
  /-- Coefficient matrix for the displacement variables `y = x' - x`. -/
  matY : Matrix (Fin m) (Fin n) K
  /-- Right-hand side bound vector `c`. -/
  rhs : Fin m → K

variable {K : Type*} {m n : ℕ}

/-- One-step transition relation of an SLC loop. -/
def SLCLoop.step [Semiring K] [LE K] (L : SLCLoop K m n) (x x' : Fin n → K) : Prop :=
  L.matX *ᵥ x + L.matX' *ᵥ x' ≤ L.rhs

/-- Transition polyhedron `Q ⊆ K^n × K^n` of an SLC loop (`main.tex:187-191`). -/
def SLCLoop.polyhedron [Semiring K] [LE K] (L : SLCLoop K m n) :
    Set ((Fin n → K) × (Fin n → K)) :=
  { p | L.step p.1 p.2 }

/-- Set of enabled states of an SLC loop (`main.tex:489-490`). -/
def SLCLoop.enabled [Semiring K] [LE K] (L : SLCLoop K m n) : Set (Fin n → K) :=
  { x | ∃ x', L.step x x' }

/-- Integer-domain transition relation of a rational SLC loop (`main.tex:207-209, 353-357`). -/
def SLCLoop.intStep (L : SLCLoop ℚ m n) (x x' : Fin n → ℤ) : Prop :=
  L.step (fun i ↦ (x i : ℚ)) (fun i ↦ (x' i : ℚ))

/-- Canonical `Cslib.LTS` semantics of an SLC loop. -/
def SLCLoop.toLTS [Semiring K] [LE K] (L : SLCLoop K m n) :
    Cslib.LTS (Fin n → K) Unit :=
  ⟨fun x _ x' ↦ L.step x x'⟩

/-- Membership in the displacement polyhedron `matX *ᵥ x + matY *ᵥ y ≤ rhs`. -/
def DispLoop.mem [Semiring K] [LE K] (D : DispLoop K m n) (x y : Fin n → K) : Prop :=
  D.matX *ᵥ x + D.matY *ᵥ y ≤ D.rhs

/-- Membership in the recession cone `matX *ᵥ u + matY *ᵥ v ≤ 0` of a displacement loop. -/
def DispLoop.homMem [Semiring K] [LE K] (D : DispLoop K m n) (u v : Fin n → K) : Prop :=
  D.matX *ᵥ u + D.matY *ᵥ v ≤ 0

/-- Convert an SLC loop to its displacement representation (`y = x' - x`, `main.tex:518-526`). -/
def SLCLoop.toDisp [Add K] (L : SLCLoop K m n) : DispLoop K m n :=
  ⟨L.matX + L.matX', L.matX', L.rhs⟩

/-- Convert a displacement loop back to standard `(x, x')` SLC representation. -/
def DispLoop.toSLC [Sub K] (D : DispLoop K m n) : SLCLoop K m n :=
  ⟨D.matX - D.matY, D.matY, D.rhs⟩

/-- Characterization of `SLCLoop.step`. -/
theorem SLCLoop.step_iff [Semiring K] [LE K] (L : SLCLoop K m n) (x x' : Fin n → K) :
    L.step x x' ↔ L.matX *ᵥ x + L.matX' *ᵥ x' ≤ L.rhs := by
  rfl

/-- Characterization of `SLCLoop.polyhedron`. -/
@[simp]
theorem SLCLoop.mem_polyhedron_iff [Semiring K] [LE K] (L : SLCLoop K m n)
    (p : (Fin n → K) × (Fin n → K)) : p ∈ L.polyhedron ↔ L.step p.1 p.2 := by
  rfl

/-- Characterization of `SLCLoop.enabled`. -/
theorem SLCLoop.mem_enabled_iff [Semiring K] [LE K] (L : SLCLoop K m n) (x : Fin n → K) :
    x ∈ L.enabled ↔ ∃ x', L.step x x' := by
  rfl

/-- Characterization of `SLCLoop.intStep`. -/
theorem SLCLoop.intStep_iff (L : SLCLoop ℚ m n) (x x' : Fin n → ℤ) :
    L.intStep x x' ↔ L.step (fun i ↦ (x i : ℚ)) (fun i ↦ (x' i : ℚ)) := by
  rfl

/-- Characterization of `DispLoop.mem`. -/
theorem DispLoop.mem_iff [Semiring K] [LE K] (D : DispLoop K m n) (x y : Fin n → K) :
    D.mem x y ↔ D.matX *ᵥ x + D.matY *ᵥ y ≤ D.rhs := by
  rfl

/-- Characterization of `DispLoop.homMem`. -/
theorem DispLoop.homMem_iff [Semiring K] [LE K] (D : DispLoop K m n) (u v : Fin n → K) :
    D.homMem u v ↔ D.matX *ᵥ u + D.matY *ᵥ v ≤ 0 := by
  rfl

/-- Roundtrip `toDisp` followed by `toSLC` is the identity. -/
@[simp]
theorem SLCLoop.toDisp_toSLC [AddCommGroup K] (L : SLCLoop K m n) :
    L.toDisp.toSLC = L := by
  ext i j <;> simp [SLCLoop.toDisp, DispLoop.toSLC]

/-- Roundtrip `toSLC` followed by `toDisp` is the identity. -/
@[simp]
theorem DispLoop.toSLC_toDisp [AddCommGroup K] (D : DispLoop K m n) :
    D.toSLC.toDisp = D := by
  ext i j <;> simp [SLCLoop.toDisp, DispLoop.toSLC]

/-- Exact equivalence between SLC transitions `(x, x')` and displacement transitions `(x, x' - x)`
(`main.tex:523-526`). -/
theorem SLCLoop.step_iff_toDisp_mem [Ring K] [LE K] (L : SLCLoop K m n) (x x' : Fin n → K) :
    L.step x x' ↔ L.toDisp.mem x (x' - x) := by
  simp only [SLCLoop.step, DispLoop.mem, SLCLoop.toDisp]
  have h : (L.matX + L.matX') *ᵥ x + L.matX' *ᵥ (x' - x) = L.matX *ᵥ x + L.matX' *ᵥ x' := by
    rw [add_mulVec, mulVec_sub]
    abel
  rw [h]

/-- Exact equivalence between displacement membership `(x, y)` and SLC step `(x, x + y)`. -/
theorem DispLoop.mem_iff_toSLC_step [Ring K] [LE K] (D : DispLoop K m n) (x y : Fin n → K) :
    D.mem x y ↔ D.toSLC.step x (x + y) := by
  rw [SLCLoop.step_iff_toDisp_mem, DispLoop.toSLC_toDisp, add_sub_cancel_left]

/-- Adding a nonnegative multiple of a recession vector preserves `DispLoop.mem`. -/
theorem DispLoop.mem_add_smul_homMem [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (D : DispLoop K m n) {x y u v : Fin n → K} {t : K}
    (hxy : D.mem x y) (huv : D.homMem u v) (ht : 0 ≤ t) :
    D.mem (x + t • u) (y + t • v) := by
  intro i
  have h1 : (D.matX *ᵥ x + D.matY *ᵥ y) i ≤ D.rhs i := hxy i
  have h2 : (D.matX *ᵥ u + D.matY *ᵥ v) i ≤ 0 := huv i
  simp only [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
  nlinarith

/-- Nonnegative linear combinations preserve `DispLoop.homMem`. -/
theorem DispLoop.homMem_add_smul [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (D : DispLoop K m n) {u₁ v₁ u₂ v₂ : Fin n → K} {t : K}
    (h₁ : D.homMem u₁ v₁) (h₂ : D.homMem u₂ v₂) (ht : 0 ≤ t) :
    D.homMem (u₁ + t • u₂) (v₁ + t • v₂) := by
  intro i
  have h1 := h₁ i
  have h2 := h₂ i
  simp only [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
    smul_eq_mul] at h1 h2 ⊢
  nlinarith

/-- The `Cslib.LTS` unlabelled transition relation of `L.toLTS` coincides with `L.step`. -/
theorem SLCLoop.toLTS_unlabelledTr [Semiring K] [LE K] (L : SLCLoop K m n) :
    L.toLTS.UnlabelledTr = L.step := by
  funext x x'
  exact propext ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨(), h⟩⟩

/-- Termination of `L.step` is equivalent to `Cslib.LTS.Terminating` for `L.toLTS`. -/
theorem SLCLoop.terminating_iff_toLTS [Semiring K] [LE K] (L : SLCLoop K m n) :
    Relation.Terminating L.step ↔ L.toLTS.Terminating := by
  constructor
  · intro h
    exact ⟨by rwa [L.toLTS_unlabelledTr]⟩
  · intro ⟨h⟩
    rwa [L.toLTS_unlabelledTr] at h

/-- An SLC loop is bounded if all coordinates of all enabled transitions lie in a uniform box
(`main.tex:535-537`). -/
def SLCLoop.IsBounded [Ring K] [LinearOrder K] (L : SLCLoop K m n) : Prop :=
  ∃ R : K, ∀ x x', L.step x x' → ∀ i, |x i| ≤ R ∧ |x' i| ≤ R

/-- A displacement loop is bounded if all coordinates of `(x, y)` lie in a uniform box. -/
def DispLoop.IsBounded [Ring K] [LinearOrder K] (D : DispLoop K m n) : Prop :=
  ∃ R : K, ∀ x y, D.mem x y → ∀ i, |x i| ≤ R ∧ |y i| ≤ R

/-- Characterization of `SLCLoop.IsBounded`. -/
theorem SLCLoop.isBounded_iff [Ring K] [LinearOrder K] (L : SLCLoop K m n) :
    L.IsBounded ↔ ∃ R : K, ∀ x x', L.step x x' → ∀ i, |x i| ≤ R ∧ |x' i| ≤ R := by
  rfl

/-- Characterization of `DispLoop.IsBounded`. -/
theorem DispLoop.isBounded_iff [Ring K] [LinearOrder K] (D : DispLoop K m n) :
    D.IsBounded ↔ ∃ R : K, ∀ x y, D.mem x y → ∀ i, |x i| ≤ R ∧ |y i| ≤ R := by
  rfl

/-- Boundedness is preserved between standard SLC and displacement representations. -/
theorem SLCLoop.isBounded_iff_toDisp [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (L : SLCLoop K m n) : L.IsBounded ↔ L.toDisp.IsBounded := by
  constructor
  · rintro ⟨R, hR⟩
    refine ⟨2 * max R 0, fun x y hxy i ↦ ?_⟩
    have hstep : L.step x (x + y) := by
      rw [L.step_iff_toDisp_mem, add_sub_cancel_left]
      exact hxy
    obtain ⟨hx, hx'⟩ := hR x (x + y) hstep i
    have hR0 : 0 ≤ max R 0 := le_max_right R 0
    have hx'm : |x i + y i| ≤ max R 0 := hx'.trans (le_max_left R 0)
    have hxm : |x i| ≤ max R 0 := hx.trans (le_max_left R 0)
    refine ⟨by linarith, ?_⟩
    have hy : |y i| ≤ |x i + y i| + |x i| := by
      calc |y i| = |(x i + y i) + -(x i)| := congrArg abs (by ring)
        _ ≤ |x i + y i| + |-(x i)| := abs_add_le _ _
        _ = |x i + y i| + |x i| := by rw [abs_neg]
    linarith
  · rintro ⟨R, hR⟩
    refine ⟨2 * max R 0, fun x x' hxx' i ↦ ?_⟩
    have hmem : L.toDisp.mem x (x' - x) := (L.step_iff_toDisp_mem x x').mp hxx'
    obtain ⟨hx, hy⟩ := hR x (x' - x) hmem i
    have hR0 : 0 ≤ max R 0 := le_max_right R 0
    have hxm : |x i| ≤ max R 0 := hx.trans (le_max_left R 0)
    have hym : |x' i - x i| ≤ max R 0 := hy.trans (le_max_left R 0)
    refine ⟨by linarith, ?_⟩
    have hx' : |x' i| ≤ |x' i - x i| + |x i| := by
      calc |x' i| = |(x' i - x i) + x i| := congrArg abs (by ring)
        _ ≤ |x' i - x i| + |x i| := abs_add_le _ _
    linarith

end SLCLoops

/-! ### Linear, Multiphase, Nested, and Lexicographic Ranking Functions -/

section RankingClasses

variable {K : Type*} [CommRing K] [LinearOrder K]
variable {n : ℕ}

/-- A Linear Ranking Function (LRF) for a transition relation `R` on `K^n` (`main.tex:334-344`):
for every transition `R x x'`, `ρ(x) ≥ 0` and `ρ(x) - ρ(x') ≥ 1`. -/
def IsLRF (R : (Fin n → K) → (Fin n → K) → Prop) (ρ : AffineFun K n) : Prop :=
  ∀ x x', R x x' → 0 ≤ ρ.eval x ∧ 1 ≤ ρ.eval x - ρ.eval x'

/-- A Multiphase-Linear Ranking Function (MΦRF) of depth `d` for a transition relation `R` on
`K^n` (`main.tex:400-418, 434-436`; Ben-Amram & Genaim 2017): for every transition `R x x'`,
some phase `i : Fin d` satisfies `ρᵢ(x) ≥ 0`, all phases `j ≤ i` decrease by at least `1`,
and all earlier phases `j < i` are strictly negative at `x`. -/
def IsMPhiRF (R : (Fin n → K) → (Fin n → K) → Prop) {d : ℕ}
    (ρ : Fin d → AffineFun K n) : Prop :=
  ∀ x x', R x x' →
    ∃ i : Fin d,
      0 ≤ (ρ i).eval x ∧
      (∀ j : Fin d, j ≤ i → 1 ≤ (ρ j).eval x - (ρ j).eval x') ∧
      (∀ j : Fin d, j < i → (ρ j).eval x < 0)

/-- A Nested Ranking Function (NRF) of depth `d` for a transition relation `R` on `K^n`
(`main.tex:452-455`; Leike & Heizmann 2015, Ben-Amram & Genaim 2017):
for `d = 0`, `R` is empty; for `d > 0`, every transition satisfies `ρ₀(x) - ρ₀(x') ≥ 1`,
`ρᵢ(x) - ρᵢ(x') + ρᵢ₋₁(x) ≥ 1` for `i > 0`, and `ρ_{d-1}(x) ≥ 0`. -/
def IsNRF (R : (Fin n → K) → (Fin n → K) → Prop) {d : ℕ}
    (ρ : Fin d → AffineFun K n) : Prop :=
  ∀ x x', R x x' →
    ∃ hd : 0 < d,
      1 ≤ (ρ ⟨0, hd⟩).eval x - (ρ ⟨0, hd⟩).eval x' ∧
      (∀ i : Fin d, 0 < i.val →
        1 ≤ (ρ i).eval x - (ρ i).eval x' +
          (ρ ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩).eval x) ∧
      0 ≤ (ρ ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩).eval x

/-- A Lexicographic-Linear Ranking Function (LLRF) of depth `d` for a transition relation `R` on
`K^n` (`main.tex:362-397`): for every transition `R x x'`, some component `i : Fin d` satisfies
`ρᵢ(x) ≥ 0`, `ρᵢ(x) - ρᵢ(x') ≥ 1`, and every earlier component `j < i` is non-increasing. -/
def IsLLRF (R : (Fin n → K) → (Fin n → K) → Prop) {d : ℕ}
    (ρ : Fin d → AffineFun K n) : Prop :=
  ∀ x x', R x x' →
    ∃ i : Fin d,
      0 ≤ (ρ i).eval x ∧
      1 ≤ (ρ i).eval x - (ρ i).eval x' ∧
      (∀ j : Fin d, j < i → 0 ≤ (ρ j).eval x - (ρ j).eval x')

/-- Characterization of `IsLRF`. -/
theorem isLRF_iff {R : (Fin n → K) → (Fin n → K) → Prop} {ρ : AffineFun K n} :
    IsLRF R ρ ↔ ∀ x x', R x x' → 0 ≤ ρ.eval x ∧ 1 ≤ ρ.eval x - ρ.eval x' := by
  rfl

/-- Characterization of `IsMPhiRF`. -/
theorem isMPhiRF_iff {R : (Fin n → K) → (Fin n → K) → Prop} {d : ℕ}
    {ρ : Fin d → AffineFun K n} :
    IsMPhiRF R ρ ↔
      ∀ x x', R x x' →
        ∃ i : Fin d,
          0 ≤ (ρ i).eval x ∧
          (∀ j : Fin d, j ≤ i → 1 ≤ (ρ j).eval x - (ρ j).eval x') ∧
          (∀ j : Fin d, j < i → (ρ j).eval x < 0) := by
  rfl

/-- Characterization of `IsNRF`. -/
theorem isNRF_iff {R : (Fin n → K) → (Fin n → K) → Prop} {d : ℕ}
    {ρ : Fin d → AffineFun K n} :
    IsNRF R ρ ↔
      ∀ x x', R x x' →
        ∃ hd : 0 < d,
          1 ≤ (ρ ⟨0, hd⟩).eval x - (ρ ⟨0, hd⟩).eval x' ∧
          (∀ i : Fin d, 0 < i.val →
            1 ≤ (ρ i).eval x - (ρ i).eval x' +
              (ρ ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩).eval x) ∧
          0 ≤ (ρ ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩).eval x := by
  rfl

/-- Characterization of `IsLLRF`. -/
theorem isLLRF_iff {R : (Fin n → K) → (Fin n → K) → Prop} {d : ℕ}
    {ρ : Fin d → AffineFun K n} :
    IsLLRF R ρ ↔
      ∀ x x', R x x' →
        ∃ i : Fin d,
          0 ≤ (ρ i).eval x ∧
          1 ≤ (ρ i).eval x - (ρ i).eval x' ∧
          (∀ j : Fin d, j < i → 0 ≤ (ρ j).eval x - (ρ j).eval x') := by
  rfl

/-- Depth-1 MΦRFs are equivalent to LRFs. -/
theorem isMPhiRF_one_iff_isLRF {R : (Fin n → K) → (Fin n → K) → Prop} (ρ : AffineFun K n) :
    IsMPhiRF R (fun _ : Fin 1 ↦ ρ) ↔ IsLRF R ρ := by
  constructor
  · intro h x x' hR
    obtain ⟨i, h0, hdec, _⟩ := h x x' hR
    exact ⟨h0, hdec 0 (Fin.zero_le i)⟩
  · intro h x x' hR
    obtain ⟨h0, hdec⟩ := h x x' hR
    refine ⟨0, h0, fun j _ ↦ hdec, fun j hj ↦ (Nat.not_lt_zero j.val hj).elim⟩

/-- Depth-1 LLRFs are equivalent to LRFs. -/
theorem isLLRF_one_iff_isLRF {R : (Fin n → K) → (Fin n → K) → Prop} (ρ : AffineFun K n) :
    IsLLRF R (fun _ : Fin 1 ↦ ρ) ↔ IsLRF R ρ := by
  constructor
  · intro h x x' hR
    obtain ⟨_, h0, hdec, _⟩ := h x x' hR
    exact ⟨h0, hdec⟩
  · intro h x x' hR
    obtain ⟨h0, hdec⟩ := h x x' hR
    exact ⟨0, h0, hdec, fun j hj ↦ (Nat.not_lt_zero j.val hj).elim⟩

/-- Depth-1 NRFs are equivalent to LRFs. -/
theorem isNRF_one_iff_isLRF {R : (Fin n → K) → (Fin n → K) → Prop} (ρ : AffineFun K n) :
    IsNRF R (fun _ : Fin 1 ↦ ρ) ↔ IsLRF R ρ := by
  constructor
  · intro h x x' hR
    obtain ⟨_, hdec, _, h0⟩ := h x x' hR
    exact ⟨h0, hdec⟩
  · intro h x x' hR
    obtain ⟨h0, hdec⟩ := h x x' hR
    refine ⟨Nat.zero_lt_one, hdec, fun i hi ↦ ?_, h0⟩
    omega

/-- In any MΦRF, the first component always decreases by at least `1` (`main.tex:405`). -/
theorem isMPhiRF_first_decreases {R : (Fin n → K) → (Fin n → K) → Prop} {d : ℕ} (hd : 0 < d)
    {ρ : Fin d → AffineFun K n} (h : IsMPhiRF R ρ) {x x' : Fin n → K} (hR : R x x') :
    1 ≤ (ρ ⟨0, hd⟩).eval x - (ρ ⟨0, hd⟩).eval x' := by
  obtain ⟨i, _, hdec, _⟩ := h x x' hR
  exact hdec ⟨0, hd⟩ (Nat.zero_le i.val)

section OrderedRanking

variable [IsStrictOrderedRing K]

/-- Every Nested Ranking Function is literally a Multiphase-Linear Ranking Function of the same
depth (`main.tex:453-455`). -/
theorem isNRF_imp_isMPhiRF {R : (Fin n → K) → (Fin n → K) → Prop} {d : ℕ}
    {ρ : Fin d → AffineFun K n} (h : IsNRF R ρ) : IsMPhiRF R ρ := by
  classical
  intro x x' hR
  obtain ⟨hd, h0dec, hnest, hlast⟩ := h x x' hR
  have hex : ∃ k : ℕ, ∃ hk : k < d, 0 ≤ (ρ ⟨k, hk⟩).eval x :=
    ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one, hlast⟩
  let iVal := Nat.find hex
  obtain ⟨hi_lt, hi_nn⟩ := Nat.find_spec hex
  let i : Fin d := ⟨iVal, hi_lt⟩
  have hneg : ∀ j : Fin d, j < i → (ρ j).eval x < 0 := by
    intro j hj
    by_contra hnot
    push Not at hnot
    have hle : iVal ≤ j.val := Nat.find_min' hex ⟨j.isLt, hnot⟩
    exact Nat.not_lt_of_ge hle hj
  refine ⟨i, hi_nn, ?_, hneg⟩
  intro j hji
  by_cases hj0 : j.val = 0
  · have hjeq : j = ⟨0, hd⟩ := Fin.ext hj0
    rw [hjeq]
    exact h0dec
  · have hjpos : 0 < j.val := Nat.pos_of_ne_zero hj0
    let jPrev : Fin d := ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
    have hjPrev_lt : jPrev < i := by
      change j.val - 1 < iVal
      exact Nat.lt_of_lt_of_le (Nat.sub_lt hjpos Nat.zero_lt_one) hji
    have hprev_neg : (ρ jPrev).eval x < 0 := hneg jPrev hjPrev_lt
    have hstep := hnest j hjpos
    linarith

/-- Every MΦRF is an LLRF of the same depth (`main.tex:400-412`). -/
theorem isMPhiRF_imp_isLLRF {R : (Fin n → K) → (Fin n → K) → Prop} {d : ℕ}
    {ρ : Fin d → AffineFun K n} (h : IsMPhiRF R ρ) : IsLLRF R ρ := by
  intro x x' hR
  obtain ⟨i, h0, hdec, _⟩ := h x x' hR
  refine ⟨i, h0, hdec i le_rfl, fun j hj ↦ ?_⟩
  have := hdec j hj.le
  linarith

/-- Monotonicity of MΦRF phases (`main.tex:404-412`): along any transition `R x x'`, if a
component `j` is strictly negative at `x` and every earlier component `k < j` is also strictly
negative at `x`, then `ρ_j` drops by at least `1` and therefore remains strictly negative at `x'`.
In particular, once a phase becomes negative it can never become nonnegative again. -/
theorem isMPhiRF_phase_monotone {R : (Fin n → K) → (Fin n → K) → Prop} {d : ℕ}
    {ρ : Fin d → AffineFun K n} (h : IsMPhiRF R ρ) {x x' : Fin n → K} (hR : R x x')
    {j : Fin d} (hj_neg : (ρ j).eval x < 0) (hprev : ∀ k : Fin d, k < j → (ρ k).eval x < 0) :
    1 ≤ (ρ j).eval x - (ρ j).eval x' ∧ (ρ j).eval x' < 0 := by
  obtain ⟨i, hi_nn, hdec, _⟩ := h x x' hR
  have hji : j ≤ i := by
    by_contra hlt
    push Not at hlt
    have hi_neg := hprev i hlt
    linarith
  have hdrop := hdec j hji
  exact ⟨hdrop, by linarith⟩

end OrderedRanking

/-- Every LRF over a linearly ordered floor field implies termination (`main.tex:334-344`). -/
theorem terminating_of_isLRF {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [FloorRing F]
    {R : (Fin n → F) → (Fin n → F) → Prop} {ρ : AffineFun F n} (h : IsLRF R ρ) :
    Relation.Terminating R :=
  terminating_of_field_ranking ρ.eval (fun x y hxy ↦ (h x y hxy).1)
    (fun x y hxy ↦ (h x y hxy).2)

/-- Every LLRF over an Archimedean linearly ordered field implies termination
(`main.tex:362-366`). -/
theorem terminating_of_isLLRF {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [Archimedean F]
    {R : (Fin n → F) → (Fin n → F) → Prop} {d : ℕ} {ρ : Fin d → AffineFun F n}
    (h : IsLLRF R ρ) : Relation.Terminating R := by
  induction d generalizing R with
  | zero =>
    rw [Relation.Terminating.iff_isEmpty_chain]
    refine ⟨fun ⟨f, hf⟩ ↦ ?_⟩
    obtain ⟨i, _⟩ := h (f 0) (f 1) (hf 0)
    exact i.elim0
  | succ d ih =>
    rw [Relation.Terminating.iff_isEmpty_chain]
    refine ⟨fun ⟨f, hf⟩ ↦ ?_⟩
    -- Either `ρ 0` decreases by ≥ 1 with `0 ≤ (ρ 0).eval (f k)` infinitely often, or eventually
    -- every step uses an index `i ≥ 1`, contradicting the inductive hypothesis on the suffix.
    have hnoninc : ∀ k, (ρ 0).eval (f (k + 1)) ≤ (ρ 0).eval (f k) := by
      intro k
      obtain ⟨i, _, hdec, hprev⟩ := h (f k) (f (k + 1)) (hf k)
      by_cases hi : i = 0
      · subst hi; linarith
      · have h0lt : (0 : Fin (d + 1)) < i := Fin.pos_of_ne_zero hi
        linarith [hprev 0 h0lt]
    have hmono : ∀ a b, a ≤ b → (ρ 0).eval (f b) ≤ (ρ 0).eval (f a) := by
      intro a b hab
      induction hab with
      | refl => exact le_rfl
      | step _ ihab => exact (hnoninc _).trans ihab
    have hfin : ∃ N, ∀ k ≥ N, ¬(0 ≤ (ρ 0).eval (f k) ∧
        1 ≤ (ρ 0).eval (f k) - (ρ 0).eval (f (k + 1))) := by
      by_contra hinf
      push Not at hinf
      -- Construct a strictly increasing subsequence of indices where `ρ 0` drops by at least `1`.
      let nextIdx : ℕ → ℕ := fun m ↦ (hinf m).choose
      have hnext_ge : ∀ m, m ≤ nextIdx m := fun m ↦ (hinf m).choose_spec.1
      have hnext_pos : ∀ m, 0 ≤ (ρ 0).eval (f (nextIdx m)) :=
        fun m ↦ (hinf m).choose_spec.2.1
      have hnext_drop : ∀ m, 1 ≤ (ρ 0).eval (f (nextIdx m)) - (ρ 0).eval (f (nextIdx m + 1)) :=
        fun m ↦ (hinf m).choose_spec.2.2
      let idx : ℕ → ℕ := Nat.rec (nextIdx 0) (fun _ cur ↦ nextIdx (cur + 1))
      have hstep_drop : ∀ m, (ρ 0).eval (f (idx (m + 1))) ≤ (ρ 0).eval (f (idx m)) - 1 := by
        intro m
        have hle1 : idx m + 1 ≤ idx (m + 1) := hnext_ge (idx m + 1)
        have hle2 : (ρ 0).eval (f (idx (m + 1))) ≤ (ρ 0).eval (f (idx m + 1)) := hmono _ _ hle1
        have hdrop_m : 1 ≤ (ρ 0).eval (f (idx m)) - (ρ 0).eval (f (idx m + 1)) := by
          cases m with
          | zero => exact hnext_drop 0
          | succ m => exact hnext_drop (idx m + 1)
        linarith
      have hbound : ∀ m : ℕ, (ρ 0).eval (f (idx m)) + (m : F) ≤ (ρ 0).eval (f (idx 0)) := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          have hs := hstep_drop m
          push_cast
          linarith
      obtain ⟨M, hM⟩ := exists_nat_gt ((ρ 0).eval (f (idx 0)))
      have hposM : 0 ≤ (ρ 0).eval (f (idx M)) := by
        cases M with
        | zero => exact hnext_pos 0
        | succ M => exact hnext_pos (idx M + 1)
      have hbM := hbound M
      linarith
    obtain ⟨N, hN⟩ := hfin
    let R' : (Fin n → F) → (Fin n → F) → Prop :=
      fun x y ↦ R x y ∧ ¬(0 ≤ (ρ 0).eval x ∧ 1 ≤ (ρ 0).eval x - (ρ 0).eval y)
    have hllrf' : IsLLRF R' (fun i : Fin d ↦ ρ i.succ) := by
      intro x y ⟨hRxy, hnot0⟩
      obtain ⟨i, hi0, hidec, hiprev⟩ := h x y hRxy
      have hi_ne : i ≠ 0 := by
        intro h0
        subst h0
        exact hnot0 ⟨hi0, hidec⟩
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hi_ne
      refine ⟨j, hi0, hidec, fun k hk ↦ hiprev k.succ (Fin.succ_lt_succ_iff.mpr hk)⟩
    have hterm' := ih hllrf'
    rw [Relation.Terminating.iff_isEmpty_chain] at hterm'
    exact hterm'.false ⟨fun k ↦ f (N + k), fun k ↦ ⟨hf (N + k), hN (N + k) (Nat.le_add_right N k)⟩⟩

/-- Every MΦRF over an Archimedean linearly ordered field implies termination
(`main.tex:400-412`). -/
theorem terminating_of_isMPhiRF {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [Archimedean F]
    {R : (Fin n → F) → (Fin n → F) → Prop} {d : ℕ} {ρ : Fin d → AffineFun F n}
    (h : IsMPhiRF R ρ) : Relation.Terminating R :=
  terminating_of_isLLRF (isMPhiRF_imp_isLLRF h)

/-- Lifting an integer-domain relation to rational vectors by casting coordinates. -/
def liftIntRel (R : (Fin n → ℤ) → (Fin n → ℤ) → Prop) (x y : Fin n → ℚ) : Prop :=
  ∃ u v : Fin n → ℤ, (∀ i, x i = (u i : ℚ)) ∧ (∀ i, y i = (v i : ℚ)) ∧ R u v

/-- A rational LLRF on `liftIntRel R` implies termination of the integer relation `R`. -/
theorem terminating_int_of_isLLRF {R : (Fin n → ℤ) → (Fin n → ℤ) → Prop} {d : ℕ}
    {ρ : Fin d → AffineFun ℚ n}
    (h : ∀ u v, R u v → ∃ i : Fin d, 0 ≤ (ρ i).evalInt u ∧
      1 ≤ (ρ i).evalInt u - (ρ i).evalInt v ∧
      ∀ j : Fin d, j < i → 0 ≤ (ρ j).evalInt u - (ρ j).evalInt v) :
    Relation.Terminating R := by
  have hq : IsLLRF (liftIntRel R) ρ := by
    rintro x y ⟨u, v, hx, hy, hR⟩
    have hxe : x = fun i ↦ (u i : ℚ) := funext hx
    have hye : y = fun i ↦ (v i : ℚ) := funext hy
    subst hxe hye
    exact h u v hR
  have ht := terminating_of_isLLRF hq
  rw [Relation.Terminating.iff_isEmpty_chain] at ht ⊢
  refine ⟨fun ⟨f, hf⟩ ↦ ht.false ⟨fun k i ↦ (f k i : ℚ), fun k ↦
    ⟨f k, f (k + 1), fun _ ↦ rfl, fun _ ↦ rfl, hf k⟩⟩⟩

/-- A rational MΦRF on an integer transition relation implies termination over `ℤ`. -/
theorem terminating_int_of_isMPhiRF {R : (Fin n → ℤ) → (Fin n → ℤ) → Prop} {d : ℕ}
    {ρ : Fin d → AffineFun ℚ n}
    (h : ∀ u v, R u v → ∃ i : Fin d, 0 ≤ (ρ i).evalInt u ∧
      (∀ j : Fin d, j ≤ i → 1 ≤ (ρ j).evalInt u - (ρ j).evalInt v) ∧
      (∀ j : Fin d, j < i → (ρ j).evalInt u < 0)) :
    Relation.Terminating R := by
  refine terminating_int_of_isLLRF (ρ := ρ) fun u v hR ↦ ?_
  obtain ⟨i, hi0, hdec, _⟩ := h u v hR
  exact ⟨i, hi0, hdec i le_rfl, fun j hj ↦ by linarith [hdec j hj.le]⟩

end RankingClasses

end Papers.arxiv_2109_04630
