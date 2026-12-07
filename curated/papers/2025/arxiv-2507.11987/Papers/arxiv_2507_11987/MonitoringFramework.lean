module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas A. Henzinger, Konstantin Kueffner,
   Emily Yu, "Formal Verification of Neural Certificates Done Dynamically", arXiv:2507.11987,
   https://arxiv.org/abs/2507.11987. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Data.Finset.Card
public import Papers.arxiv_2507_11987.ControlBarrier

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Runtime Certificate Monitoring Framework

Formalization of Section 3 (Monitoring Framework, lines 232–365) of Henzinger, Kueffner, and Yu,
*Formal Verification of Neural Certificates Done Dynamically* (`arXiv:2507.11987`).

## Main definitions

* `Papers.arxiv_2507_11987.hypercubeGrid` and `Papers.arxiv_2507_11987.traceGrid`: uniform
  $c/L$-grid discretization of $[0, 1]^d$ versus a $1$-dimensional trace (Example,
  `main.tex:240-242`).
* `Papers.arxiv_2507_11987.Trace`, `Papers.arxiv_2507_11987.traceSegment`,
  `Papers.arxiv_2507_11987.discretizeGrid`, and `Papers.arxiv_2507_11987.observedTrace`:
  continuous-time traces $w$, trace segments $w_{[a, b)}$, $\varepsilon$-discretization
  $[a, b)_\varepsilon$, and observed finite traces $w_{[0, t)}^\varepsilon$ (`main.tex:247-249`).
* `Papers.arxiv_2507_11987.IsSoundAbstraction`, `Papers.arxiv_2507_11987.IsSoundVerifier`, and
  `Papers.arxiv_2507_11987.IsSoundMonitor`: Conditions (`eq:orac`), (`eq:veri`), and (`eq:sound`).
* `Papers.arxiv_2507_11987.schematicInitLiteral`,
  `Papers.arxiv_2507_11987.schematicInitVerified`, `Papers.arxiv_2507_11987.schematicNext`,
  and `Papers.arxiv_2507_11987.timedMonitorVerdict`: Algorithm 1 (`alg:monitor-abstract`,
  `main.tex:340-360`) and its continuous-time runtime semantics.
* `Papers.arxiv_2507_11987.parallelNext`, `Papers.arxiv_2507_11987.activeThreads`, and
  `Papers.arxiv_2507_11987.timedParallelMonitorVerdict`: parallelized multi-thread monitoring
  for execution times exceeding $\varepsilon$ (Remark, `main.tex:362-364`).

## Main results

* `Papers.arxiv_2507_11987.hypercubeGrid_cover` and
  `Papers.arxiv_2507_11987.card_hypercubeGrid`: exact $N^d$ vs. $N$ covering comparison
  (Example, `main.tex:240-242`).
* `Papers.arxiv_2507_11987.local_verification_sound`: Lemma 1 (`lemma:local`,
  `main.tex:293-303`) and sharpness witness `local_verification_unsound_without_downwardClosed`.
* `Papers.arxiv_2507_11987.theorem_monitor_timed_sound` and
  `Papers.arxiv_2507_11987.theorem_monitor_sound`: Theorem 1 (`main.tex:313-330`) under
  initial-interval verification (`main.tex:323`), together with the counterexample
  `literal_alg1_unsound_counterexample` for unverified literal `Init` (`v_0 := 1`, `main.tex:346`)
  and timing-bound sharpness `repaired_alg1_unsound_without_timing_bound`.
* `Papers.arxiv_2507_11987.activeThreads_ncard_le` and
  `Papers.arxiv_2507_11987.parallel_monitor_timed_sound`: Remark (`main.tex:362-364`).
-/

public section

namespace Papers.arxiv_2507_11987

open Set

section GridExample

/-- Coordinate value $k / N$ of a uniform $1/N$-grid point in $[0, 1]$. -/
noncomputable def gridCoord (N : ℕ) (k : Fin N) : ℝ :=
  (k.val : ℝ) / (N : ℝ)

/-- Uniform $d$-dimensional grid of $N^d$ points in $[0, 1]^d$ (Example, `main.tex:240-242`). -/
noncomputable def hypercubeGrid (d N : ℕ) : Finset (Fin d → ℝ) :=
  Finset.univ.image fun k : Fin d → Fin N ↦ fun i ↦ gridCoord N (k i)

/-- The uniform $d$-dimensional grid on $[0, 1]^d$ has exact cardinality $N^d$. -/
theorem card_hypercubeGrid (d N : ℕ) : (hypercubeGrid d N).card = N ^ d := by
  by_cases hN : N = 0
  · subst hN
    cases d with
    | zero =>
      simp [hypercubeGrid]
    | succ d' =>
      have : IsEmpty (Fin (d' + 1) → Fin 0) := ⟨fun f ↦ Fin.elim0 (f 0)⟩
      simp [hypercubeGrid]
  · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    rw [hypercubeGrid, Finset.card_image_of_injective]
    · simp
    · intro k₁ k₂ hk
      funext i
      have hi : (k₁ i : ℝ) / (N : ℝ) = (k₂ i : ℝ) / (N : ℝ) := congrFun hk i
      have hval : (k₁ i : ℝ) = (k₂ i : ℝ) := (div_left_inj₀ hNpos.ne').mp hi
      exact Fin.ext (Nat.cast_injective hval)

/-- Every point $x \in [0, 1]^d$ lies within $\ell_\infty$-distance $1/N \le c/L$ of a point in
`hypercubeGrid d N` when $N = \lceil L / c \rceil$ (Example, `main.tex:240-242`). -/
theorem hypercubeGrid_cover {d : ℕ} {L c : ℝ} (hL : 0 < L) (hc : 0 < c)
    {x : Fin d → ℝ} (hx : ∀ i, x i ∈ Icc (0 : ℝ) 1) :
    let N := Nat.ceil (L / c)
    ∃ p ∈ hypercubeGrid d N, ∀ i, |x i - p i| ≤ c / L := by
  intro N
  have hNpos : 0 < N := Nat.ceil_pos.mpr (div_pos hL hc)
  have hNreal : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
  have hbound : (1 : ℝ) / N ≤ c / L := by
    have hceil : L / c ≤ (N : ℝ) := Nat.le_ceil (L / c)
    rw [div_le_div_iff₀ hNreal hL]
    have hmul : L ≤ (N : ℝ) * c := (div_le_iff₀ hc).mp hceil
    linarith
  let k : Fin d → Fin N := fun i ↦
    if hlt : x i < 1 then
      ⟨Nat.floor ((N : ℝ) * x i), by
        have hmul : (N : ℝ) * x i < (N : ℝ) := by
          simpa using mul_lt_mul_of_pos_left hlt hNreal
        exact (Nat.floor_lt (mul_nonneg hNreal.le (hx i).1)).mpr hmul⟩
    else ⟨N - 1, Nat.sub_lt hNpos Nat.one_pos⟩
  refine ⟨fun i ↦ gridCoord N (k i),
    Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩, fun i ↦ ?_⟩
  have hstep : |x i - gridCoord N (k i)| ≤ 1 / (N : ℝ) := by
    by_cases hlt : x i < 1
    · have hk : (k i).val = Nat.floor ((N : ℝ) * x i) := by simp [k, hlt]
      rw [gridCoord, hk]
      have hnonneg : 0 ≤ (N : ℝ) * x i := mul_nonneg hNreal.le (hx i).1
      have hlo : (Nat.floor ((N : ℝ) * x i) : ℝ) ≤ (N : ℝ) * x i := Nat.floor_le hnonneg
      have hhi : (N : ℝ) * x i < (Nat.floor ((N : ℝ) * x i) : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [abs_le]
      constructor
      · have : 0 ≤ x i - (Nat.floor ((N : ℝ) * x i) : ℝ) / (N : ℝ) := by
          rw [sub_nonneg, div_le_iff₀ hNreal]
          linarith
        linarith [show (0 : ℝ) ≤ 1 / (N : ℝ) by positivity]
      · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hNreal]
        linarith
    · have hx1 : x i = 1 := le_antisymm (hx i).2 (not_lt.mp hlt)
      have hk : (k i).val = N - 1 := by simp [k, hlt]
      rw [gridCoord, hk, hx1, Nat.cast_sub (Nat.succ_le_of_lt hNpos), Nat.cast_one]
      have hEq : (1 : ℝ) - ((N : ℝ) - 1) / (N : ℝ) = 1 / (N : ℝ) := by
        field_simp [hNreal.ne']
        ring
      rw [hEq, abs_of_nonneg (by positivity)]
  exact hstep.trans hbound

/-- Uniform $N$-point grid sampled along a 1-dimensional trace $\gamma : [0, 1] \to \mathbb{R}^d$
(Example, `main.tex:240-242`). -/
noncomputable def traceGrid {d : ℕ} (γ : ℝ → Fin d → ℝ) (N : ℕ) : Finset (Fin d → ℝ) :=
  Finset.univ.image fun k : Fin N ↦ γ (gridCoord N k)

/-- A 1-dimensional trace grid requires at most $N$ vertices, compared to $N^d$ vertices for the
ambient $d$-dimensional cube $[0, 1]^d$ (Example, `main.tex:240-242`). -/
theorem card_traceGrid_le {d : ℕ} (γ : ℝ → Fin d → ℝ) (N : ℕ) :
    (traceGrid γ N).card ≤ N := by
  calc
    (traceGrid γ N).card ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_image_le
    _ = N := by simp

/-- Every point on a $1$-Lipschitz trace $\gamma([0, 1])$ lies within $\ell_\infty$-distance
$1/N \le c/L$ of a point in `traceGrid γ N` with at most $N = \lceil L/c \rceil$ vertices. -/
theorem traceGrid_cover {d : ℕ} {γ : ℝ → Fin d → ℝ} {L c : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hγ : ∀ s t, ∀ i, |γ s i - γ t i| ≤ |s - t|) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    let N := Nat.ceil (L / c)
    ∃ p ∈ traceGrid γ N, ∀ i, |γ t i - p i| ≤ c / L := by
  intro N
  have hcover := hypercubeGrid_cover (d := 1) hL hc (x := fun _ ↦ t) (fun _ ↦ ht)
  rcases hcover with ⟨q, hq, hdist⟩
  rw [hypercubeGrid, Finset.mem_image] at hq
  rcases hq with ⟨k, -, rfl⟩
  refine ⟨γ (gridCoord N (k 0)), Finset.mem_image.mpr ⟨k 0, Finset.mem_univ _, rfl⟩, fun i ↦ ?_⟩
  exact (hγ t (gridCoord N (k 0)) i).trans (hdist 0)

end GridExample

section TracesAndConditions

variable {X : Type*}

/-- A continuous-time state trace $w = (x_t)_{t \in \mathbb{R}_+}$ (`main.tex:247`). -/
abbrev Trace (X : Type*) : Type _ :=
  ℝ → X

/-- The set of states visited by a trace $w$ on the half-open time interval $[a, b)$, written
$w_{[a, b)}$ (`main.tex:248`). -/
def traceSegment (w : Trace X) (a b : ℝ) : Set X :=
  w '' Ico a b

/-- Membership characterization for `traceSegment`. -/
theorem mem_traceSegment_iff {w : Trace X} {a b : ℝ} {y : X} :
    y ∈ traceSegment w a b ↔ ∃ s ∈ Ico a b, w s = y :=
  Iff.rfl

/-- Monotonicity of `traceSegment` in the interval endpoints. -/
theorem traceSegment_subset_of_le {w : Trace X} {a₁ b₁ a₂ b₂ : ℝ}
    (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) :
    traceSegment w a₁ b₁ ⊆ traceSegment w a₂ b₂ :=
  image_mono (Ico_subset_Ico ha hb)

/-- Union of overlapping or adjacent trace segments $[a, b)$ and $[b', c)$ with $a \le b' \le b$
and $b \le c$. -/
theorem traceSegment_union {w : Trace X} {a b b' c : ℝ}
    (hab' : a ≤ b') (hb'b : b' ≤ b) (hbc : b ≤ c) :
    traceSegment w a b ∪ traceSegment w b' c = traceSegment w a c := by
  unfold traceSegment
  rw [← image_union]
  congr 1
  ext t
  simp only [mem_union, mem_Ico]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨h1, h2.trans_le hbc⟩
    · exact ⟨hab'.trans h1, h2⟩
  · rintro ⟨h1, h2⟩
    by_cases ht : t < b
    · exact Or.inl ⟨h1, ht⟩
    · exact Or.inr ⟨hb'b.trans (not_lt.mp ht), h2⟩

/-- The finite $\varepsilon$-discretization $[a, b)_\varepsilon = \{a + k \varepsilon \mid
k \in \mathbb{N} \land a + k \varepsilon < b\}$ (`main.tex:248`). -/
def discretizeGrid (a b ε : ℝ) : Set ℝ :=
  {s | ∃ k : ℕ, s = a + (k : ℝ) * ε ∧ a + (k : ℝ) * ε < b}

/-- Number of observation times $k \in \mathbb{N}$ with $k \varepsilon < t$. -/
noncomputable def discretizeCount (ε t : ℝ) : ℕ :=
  if 0 < t then Nat.ceil (t / ε) else 0

/-- For $\varepsilon > 0$, $k < \mathrm{discretizeCount}\,\varepsilon\,t$ iff $k\varepsilon < t$. -/
theorem lt_discretizeCount_iff {ε t : ℝ} (hε : 0 < ε) (k : ℕ) :
    k < discretizeCount ε t ↔ (k : ℝ) * ε < t := by
  unfold discretizeCount
  split_ifs with ht
  · rw [Nat.lt_ceil, lt_div_iff₀ hε]
  · have hnonpos : t ≤ 0 := not_lt.mp ht
    have hnonneg : (0 : ℝ) ≤ (k : ℝ) * ε := mul_nonneg (Nat.cast_nonneg k) hε.le
    constructor
    · intro hk
      exact absurd hk (Nat.not_lt_zero k)
    · intro hlt
      linarith

/-- At $t = 0$, zero observations have been taken. -/
@[simp]
theorem discretizeCount_zero (ε : ℝ) : discretizeCount ε 0 = 0 := by
  simp [discretizeCount]

/-- At $t = k \varepsilon$ with $\varepsilon > 0$, exactly $k$ observations occur in $[0, t)$. -/
theorem discretizeCount_mul {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    discretizeCount ε ((k : ℝ) * ε) = k := by
  cases k with
  | zero =>
    simp [discretizeCount]
  | succ m =>
    have hpos : 0 < ((m + 1 : ℕ) : ℝ) * ε := by positivity
    simp only [discretizeCount, hpos, ↓reduceIte]
    rw [mul_div_cancel_right₀ _ hε.ne', Nat.ceil_natCast]

/-- The finite observable trace $w_{[0, t)}^\varepsilon = (x_{k\varepsilon})_{k\varepsilon < t}$
(`main.tex:248`). -/
noncomputable def observedTrace (w : Trace X) (ε t : ℝ) : List X :=
  List.ofFn fun k : Fin (discretizeCount ε t) ↦ w ((k : ℕ) * ε)

/-- At $t = 0$, the observed trace is empty. -/
@[simp]
theorem observedTrace_zero (w : Trace X) (ε : ℝ) : observedTrace w ε 0 = [] := by
  simp [observedTrace]

/-- The length of `observedTrace w ε t` equals `discretizeCount ε t`. -/
@[simp]
theorem length_observedTrace (w : Trace X) (ε t : ℝ) :
    (observedTrace w ε t).length = discretizeCount ε t := by
  simp [observedTrace]

/-- Advancing from $k \varepsilon$ to $(k + 1) \varepsilon$ appends the newly observed state
$w(k \varepsilon)$ (`main.tex:349`). -/
theorem observedTrace_mul_succ (w : Trace X) {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    observedTrace w ε (((k + 1 : ℕ) : ℝ) * ε) =
      observedTrace w ε ((k : ℝ) * ε) ++ [w ((k : ℝ) * ε)] := by
  have h1 : discretizeCount ε (((k + 1 : ℕ) : ℝ) * ε) = k + 1 := discretizeCount_mul hε (k + 1)
  have h0 : discretizeCount ε ((k : ℝ) * ε) = k := discretizeCount_mul hε k
  apply List.ext_getElem
  · simp only [length_observedTrace, List.length_append, List.length_singleton, h1, h0]
  · intro i hi₁ hi₂
    have hi : i < k + 1 := by
      simp only [length_observedTrace, h1] at hi₁
      exact hi₁
    by_cases hlt : i < k
    · have hlen : i < (observedTrace w ε ((k : ℝ) * ε)).length := by
        simp only [length_observedTrace, h0]
        exact hlt
      rw [List.getElem_append_left hlen]
      simp [observedTrace]
    · have heq : i = k := by omega
      subst heq
      have hlen : (observedTrace w ε ((i : ℝ) * ε)).length = i := by
        simp only [length_observedTrace, h0]
      rw [List.getElem_append_right (by omega)]
      simp [observedTrace]

/-- The set of elements of `observedTrace w ε t` equals the image of `discretizeGrid 0 t ε`
under `w`. -/
theorem mem_observedTrace_iff (w : Trace X) {ε t : ℝ} (hε : 0 < ε) {x : X} :
    x ∈ observedTrace w ε t ↔ x ∈ w '' discretizeGrid 0 t ε := by
  simp only [observedTrace, List.mem_ofFn, mem_image, discretizeGrid, mem_ofPred_eq, zero_add]
  constructor
  · rintro ⟨⟨k, hk⟩, rfl⟩
    exact ⟨(k : ℝ) * ε, ⟨k, rfl, (lt_discretizeCount_iff hε k).mp hk⟩, rfl⟩
  · rintro ⟨s, ⟨k, rfl, hlt⟩, rfl⟩
    exact ⟨⟨k, (lt_discretizeCount_iff hε k).mpr hlt⟩, rfl⟩

/-- A certificate condition $\varphi(\mathcal{F}, B, \mathcal{Y}) \in \{0, 1\}$ (`main.tex:237`). -/
abbrev CertificateCondition (Sys Cert X : Type*) : Type _ :=
  Sys → Cert → Set X → Bool

/-- A set-indexed certificate condition $\varphi : \mathcal{P}(\mathcal{X}) \to \mathrm{Bool}$ is
downward-closed (hereditary) if holding on $\mathcal{Y}_2$ implies holding on every subset
$\mathcal{Y}_1 \subseteq \mathcal{Y}_2$. -/
def IsDownwardClosed (φ : Set X → Bool) : Prop :=
  ∀ ⦃Y₁ Y₂ : Set X⦄, Y₁ ⊆ Y₂ → φ Y₂ = true → φ Y₁ = true

/-- A set-indexed certificate condition $\varphi$ is union-closed if holding on $\mathcal{Y}_1$ and
$\mathcal{Y}_2$ implies holding on $\mathcal{Y}_1 \cup \mathcal{Y}_2$. -/
def IsUnionClosed (φ : Set X → Bool) : Prop :=
  ∀ ⦃Y₁ Y₂ : Set X⦄, φ Y₁ = true → φ Y₂ = true → φ (Y₁ ∪ Y₂) = true

/-- A certificate condition $\varphi$ is pointwise if it tests a state property for every state
in the region (`main.tex:262, 292`). -/
def IsPointwiseCondition (φ : Set X → Bool) : Prop :=
  ∃ P : X → Prop, ∀ Y : Set X, φ Y = true ↔ ∀ x ∈ Y, P x

/-- Every pointwise certificate condition is downward-closed. -/
theorem IsPointwiseCondition.downwardClosed {φ : Set X → Bool} (hφ : IsPointwiseCondition φ) :
    IsDownwardClosed φ := by
  rcases hφ with ⟨P, hP⟩
  intro Y₁ Y₂ hsub h2
  rw [hP] at h2 ⊢
  exact fun x hx ↦ h2 x (hsub hx)

/-- Every pointwise certificate condition is union-closed. -/
theorem IsPointwiseCondition.unionClosed {φ : Set X → Bool} (hφ : IsPointwiseCondition φ) :
    IsUnionClosed φ := by
  rcases hφ with ⟨P, hP⟩
  intro Y₁ Y₂ h1 h2
  rw [hP] at h1 h2 ⊢
  rintro x (hx | hx)
  · exact h1 x hx
  · exact h2 x hx

/-- Canonical Boolean certificate condition lifted from a state predicate
$P : X \to \mathrm{Prop}$. -/
noncomputable def pointwiseCondition (P : X → Prop) (Y : Set X) : Bool := by
  classical
  exact decide (∀ x ∈ Y, P x)

/-- Characterization of `pointwiseCondition P`. -/
theorem pointwiseCondition_eq_true_iff (P : X → Prop) (Y : Set X) :
    pointwiseCondition P Y = true ↔ ∀ x ∈ Y, P x := by
  classical
  simp [pointwiseCondition]

/-- `pointwiseCondition P` is a pointwise certificate condition. -/
theorem isPointwiseCondition_pointwiseCondition (P : X → Prop) :
    IsPointwiseCondition (pointwiseCondition P) :=
  ⟨P, pointwiseCondition_eq_true_iff P⟩

/-- Certificate condition induced by a Control Barrier Function (Definition 1, `def:barrier`,
`main.tex:161-170, 237`) on a subset $\mathcal{Y} \subseteq \mathcal{X}$. -/
noncomputable def cbfCertificateCondition {m n : ℕ}
    (sys : ControlAffineSystem m n)
    (π : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (X₀ X_u : Set (EuclideanSpace ℝ (Fin m)))
    (α : ℝ → ℝ)
    (B : EuclideanSpace ℝ (Fin m) → ℝ) :
    Set (EuclideanSpace ℝ (Fin m)) → Bool :=
  pointwiseCondition fun x ↦
    (x ∈ X₀ → 0 ≤ B x) ∧
    (x ∈ X_u → B x < 0) ∧
    (x ∈ forwardInvariantSet sys.stateSpace B →
      0 ≤ inner ℝ (gradient B x) (sys.closedLoop π x) + α (B x))

/-- The CBF certificate condition is pointwise (hence both downward-closed and union-closed). -/
theorem isPointwiseCondition_cbfCertificateCondition {m n : ℕ}
    (sys : ControlAffineSystem m n)
    (π : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (X₀ X_u : Set (EuclideanSpace ℝ (Fin m)))
    (α : ℝ → ℝ)
    (B : EuclideanSpace ℝ (Fin m) → ℝ) :
    IsPointwiseCondition (cbfCertificateCondition sys π X₀ X_u α B) :=
  isPointwiseCondition_pointwiseCondition _

/-- Soundness of a local abstraction function $\mathbf{A} : \mathcal{X}^* \times \mathbb{R}_+ \to
\mathcal{P}(\mathcal{X})$ (Equation `eq:orac`, `main.tex:272-275`): for all $t \ge 0$ and
$h \ge 0$, every trace state $x_s$ for $s \in [t, t + h)$ lies in
$\mathbf{A}(w_{[0, t)}^\varepsilon, h)$. -/
def IsSoundAbstraction (A : List X → ℝ → Set X) (w : Trace X) (ε : ℝ) : Prop :=
  ∀ t ≥ 0, ∀ h ≥ 0, traceSegment w t (t + h) ⊆ A (observedTrace w ε t) h

/-- Characterization of `IsSoundAbstraction`. -/
theorem isSoundAbstraction_iff {A : List X → ℝ → Set X} {w : Trace X} {ε : ℝ} :
    IsSoundAbstraction A w ε ↔
      ∀ t ≥ 0, ∀ h ≥ 0, traceSegment w t (t + h) ⊆ A (observedTrace w ε t) h :=
  Iff.rfl

/-- Soundness and completeness of a certificate verifier $\mathbf{V} : \mathcal{P}(\mathcal{X}) \to
\{0, 1\}$ (Equation `eq:veri`, `main.tex:277-280`). -/
def IsSoundVerifier (V : Set X → Bool) (φ : Set X → Bool) : Prop :=
  ∀ Y : Set X, V Y = true ↔ φ Y = true

/-- Every certificate condition is a sound verifier for itself. -/
theorem isSoundVerifier_self (φ : Set X → Bool) : IsSoundVerifier φ φ :=
  fun _ ↦ Iff.rfl

/-- Soundness of a monitor $\mathbf{M} : \mathcal{X}^* \to \{0, 1\}$ for safety horizon $h$
(Equation `eq:sound`, `main.tex:250-253`). -/
def IsSoundMonitor (M : List X → Bool) (φ : Set X → Bool) (w : Trace X) (ε h : ℝ) : Prop :=
  ∀ t ≥ 0, M (observedTrace w ε t) = true → φ (traceSegment w 0 (t + h)) = true

end TracesAndConditions

section LocalVerification

variable {X : Type*}

/-- Lemma 1 (`lemma:local`, `main.tex:293-303`): combining a sound local abstraction function
$\mathbf{A}$ (Condition `eq:orac`) and a sound verifier $\mathbf{V}$ (Condition `eq:veri`) for a
downward-closed certificate condition $\varphi$ yields local soundness over $[t, t + h_t)$. -/
theorem local_verification_sound {A : List X → ℝ → Set X} {V : Set X → Bool}
    {φ : Set X → Bool} {w : Trace X} {ε t h_t : ℝ}
    (hA : IsSoundAbstraction A w ε)
    (hV : IsSoundVerifier V φ)
    (hdown : IsDownwardClosed φ)
    (ht : 0 ≤ t) (hh : 0 ≤ h_t) :
    V (A (observedTrace w ε t) h_t) = true → φ (traceSegment w t (t + h_t)) = true := by
  intro hverify
  have hφZ : φ (A (observedTrace w ε t) h_t) = true := (hV _).mp hverify
  exact hdown (hA t ht h_t hh) hφZ

/-- Sharpness of downward-closure in Lemma 1: without `IsDownwardClosed φ`, Conditions (`eq:orac`)
and (`eq:veri`) alone do not imply local soundness. -/
theorem local_verification_unsound_without_downwardClosed :
    ∃ (A : List ℝ → ℝ → Set ℝ) (V : Set ℝ → Bool) (φ : Set ℝ → Bool) (w : Trace ℝ),
      IsSoundAbstraction A w 1 ∧ IsSoundVerifier V φ ∧
      V (A (observedTrace w 1 0) 1) = true ∧ φ (traceSegment w 0 (0 + 1)) = false := by
  classical
  let w : Trace ℝ := id
  let A : List ℝ → ℝ → Set ℝ := fun _ _ ↦ Set.univ
  let φ : Set ℝ → Bool := fun Y ↦ decide (Y = Set.univ)
  refine ⟨A, φ, φ, w, ?_, fun _ ↦ Iff.rfl, ?_, ?_⟩
  · intro _ _ _ _
    exact subset_univ _
  · simp [A, φ]
  · have hne : traceSegment w 0 1 ≠ Set.univ := by
      intro hEq
      have hmem : (2 : ℝ) ∈ traceSegment w 0 1 := by
        rw [hEq]
        trivial
      rcases hmem with ⟨s, hs, rfl⟩
      linarith [hs.2]
    simpa [φ] using hne

end LocalVerification

section SchematicMonitor

variable {X : Type*}

/-- Internal state of the schematic monitor (Algorithm 1, `alg:monitor-abstract`,
`main.tex:340-360`): the accumulated observed trace and current verdict. -/
@[ext]
structure MonitorState (X : Type*) where
  /-- Accumulated discrete trace observed so far. -/
  trace : List X
  /-- Current monitor verdict (`true` = 1, `false` = 0). -/
  verdict : Bool

/-- Literal `Init` of Algorithm 1 (`main.tex:334, 345-347`), initializing an empty trace and
setting $v_0 \gets 1$ without verifying $[0, \varepsilon + h)$. -/
def schematicInitLiteral : MonitorState X where
  trace := []
  verdict := true

/-- Verified `Init` matching the base case in the proof of Theorem 1 (`main.tex:323`): initializes
an empty trace and sets $v_0 \gets \mathbf{V}(\mathbf{A}(\varepsilon_0, \varepsilon + h))$ to
verify the initial $[0, \varepsilon + h)$ interval. -/
def schematicInitVerified (A : List X → ℝ → Set X) (V : Set X → Bool) (ε h : ℝ) :
    MonitorState X where
  trace := []
  verdict := V (A [] (ε + h))

/-- Initial verdict of `schematicInitVerified`. -/
theorem schematicInitVerified_verdict (A : List X → ℝ → Set X) (V : Set X → Bool) (ε h : ℝ) :
    (schematicInitVerified A V ε h).verdict = V (A [] (ε + h)) := by
  rfl

/-- Parameterized `Next` subroutine with lookahead `lookahead` (Algorithm 1 uses
`lookahead = 2 * ε + h`, `main.tex:348-358`; Remark 1 uses `(m + 1) * ε + h`). -/
def monitorNextWithHorizon (A : List X → ℝ → Set X) (V : Set X → Bool) (lookahead : ℝ)
    (st : MonitorState X) (x : X) : MonitorState X :=
  let w' := st.trace ++ [x]
  let vBuf := V (A w' lookahead)
  ⟨w', if st.verdict then vBuf else false⟩

/-- Verdict update equation of `monitorNextWithHorizon`. -/
theorem monitorNextWithHorizon_verdict (A : List X → ℝ → Set X) (V : Set X → Bool)
    (lookahead : ℝ) (st : MonitorState X) (x : X) :
    (monitorNextWithHorizon A V lookahead st x).verdict =
      if st.verdict then V (A (st.trace ++ [x]) lookahead) else false := by
  rfl

/-- The `Next` subroutine of Algorithm 1 (`alg:monitor-abstract`, `main.tex:348-358`) with
lookahead horizon $2\varepsilon + h$. -/
def schematicNext (A : List X → ℝ → Set X) (V : Set X → Bool) (ε h : ℝ)
    (st : MonitorState X) (x : X) : MonitorState X :=
  monitorNextWithHorizon A V (2 * ε + h) st x

/-- Running the monitor over a finite observed trace `xs` from initial state `init`. -/
def monitorRunWithHorizon (init : MonitorState X) (A : List X → ℝ → Set X) (V : Set X → Bool)
    (lookahead : ℝ) (xs : List X) : MonitorState X :=
  xs.foldl (monitorNextWithHorizon A V lookahead) init

/-- Running Algorithm 1 (`alg:monitor-abstract`) over a finite observed trace `xs`. -/
def schematicRun (init : MonitorState X) (A : List X → ℝ → Set X) (V : Set X → Bool)
    (ε h : ℝ) (xs : List X) : MonitorState X :=
  monitorRunWithHorizon init A V (2 * ε + h) xs

/-- The monitor state after processing the first $k$ observations $w(0), \dots, w((k-1)\varepsilon)$
with lookahead `lookahead`. -/
noncomputable def monitorStateAt (init : MonitorState X) (A : List X → ℝ → Set X)
    (V : Set X → Bool) (ε lookahead : ℝ) (w : Trace X) (k : ℕ) : MonitorState X :=
  monitorRunWithHorizon init A V lookahead (observedTrace w ε ((k : ℝ) * ε))

/-- The trace accumulated by `monitorRunWithHorizon` equals `init.trace ++ xs`. -/
theorem monitorRunWithHorizon_trace (init : MonitorState X) (A : List X → ℝ → Set X)
    (V : Set X → Bool) (lookahead : ℝ) (xs : List X) :
    (monitorRunWithHorizon init A V lookahead xs).trace = init.trace ++ xs := by
  induction xs generalizing init with
  | nil =>
    simp [monitorRunWithHorizon]
  | cons x xs ih =>
    simp only [monitorRunWithHorizon, List.foldl_cons] at ih ⊢
    rw [ih]
    simp [monitorNextWithHorizon]

/-- Once the verdict becomes `false` (0), `monitorNextWithHorizon` keeps it `false` forever
(`main.tex:336-337, 351`). -/
theorem monitorNextWithHorizon_verdict_false (A : List X → ℝ → Set X) (V : Set X → Bool)
    (lookahead : ℝ) {st : MonitorState X} (hf : st.verdict = false) (x : X) :
    (monitorNextWithHorizon A V lookahead st x).verdict = false := by
  simp [monitorNextWithHorizon, hf]

/-- Sticky-false property over any sequence of future observations (`main.tex:336-337`). -/
theorem monitorRunWithHorizon_verdict_false {init : MonitorState X} (A : List X → ℝ → Set X)
    (V : Set X → Bool) (lookahead : ℝ) (hf : init.verdict = false) (xs : List X) :
    (monitorRunWithHorizon init A V lookahead xs).verdict = false := by
  induction xs generalizing init with
  | nil =>
    simpa [monitorRunWithHorizon] using hf
  | cons x xs ih =>
    simp only [monitorRunWithHorizon, List.foldl_cons]
    exact ih (monitorNextWithHorizon_verdict_false A V lookahead hf x)

/-- At $k = 0$, `monitorStateAt` equals `init`. -/
@[simp]
theorem monitorStateAt_zero (init : MonitorState X) (A : List X → ℝ → Set X)
    (V : Set X → Bool) (ε lookahead : ℝ) (w : Trace X) :
    monitorStateAt init A V ε lookahead w 0 = init := by
  simp [monitorStateAt, monitorRunWithHorizon]

/-- Step recursion for `monitorStateAt`: step $k + 1$ feeds $w(k \varepsilon)$ into `Next`. -/
theorem monitorStateAt_succ (init : MonitorState X) (A : List X → ℝ → Set X)
    (V : Set X → Bool) {ε : ℝ} (hε : 0 < ε) (lookahead : ℝ) (w : Trace X) (k : ℕ) :
    monitorStateAt init A V ε lookahead w (k + 1) =
      monitorNextWithHorizon A V lookahead (monitorStateAt init A V ε lookahead w k)
        (w ((k : ℝ) * ε)) := by
  unfold monitorStateAt monitorRunWithHorizon
  rw [observedTrace_mul_succ w hε k, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- Maximum number `m` of consecutive `Next` invocations (started at $0, \varepsilon, \dots,
(m - 1)\varepsilon$ with durations $\tau(0), \dots, \tau(m - 1)$) that have all completed by
real time $t$. -/
noncomputable def completedSteps (ε : ℝ) (τ : ℕ → ℝ) (t : ℝ) : ℕ := by
  classical
  exact if h : 0 < ε ∧ 0 ≤ t then
    ((Finset.range (Nat.floor (t / ε) + 2)).filter
      (fun m : ℕ ↦ ∀ j : ℕ, j < m → (j : ℝ) * ε + τ j ≤ t)).max'
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _),
        fun _ hj ↦ absurd hj (Nat.not_lt_zero _)⟩⟩
  else 0

/-- Every step strictly below `completedSteps ε τ t` has completed by time $t$. -/
theorem completedSteps_spec {ε : ℝ} {τ : ℕ → ℝ} {t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t)
    {j : ℕ} (hj : j < completedSteps ε τ t) :
    (j : ℝ) * ε + τ j ≤ t := by
  classical
  have hmem : completedSteps ε τ t ∈
      (Finset.range (Nat.floor (t / ε) + 2)).filter
        (fun m : ℕ ↦ ∀ j : ℕ, j < m → (j : ℝ) * ε + τ j ≤ t) := by
    simp only [completedSteps, hε, ht, and_self, ↓reduceDIte]
    exact Finset.max'_mem _ _
  exact (Finset.mem_filter.mp hmem).2 j hj

/-- Lower bound on `completedSteps`: if every invocation $j < m$ finishes by time $t$ and
$m \le \lfloor t / \varepsilon \rfloor + 1$, then $m \le \mathrm{completedSteps}\,\varepsilon\,
\tau\,t$. -/
theorem le_completedSteps {ε : ℝ} {τ : ℕ → ℝ} {t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t)
    {m : ℕ} (hm : m ≤ Nat.floor (t / ε) + 1)
    (hdone : ∀ j : ℕ, j < m → (j : ℝ) * ε + τ j ≤ t) :
    m ≤ completedSteps ε τ t := by
  classical
  simp only [completedSteps, hε, ht, and_self, ↓reduceDIte]
  exact Finset.le_max' _ m
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hm), hdone⟩)

/-- Upper bound on `completedSteps` when all durations are nonnegative: if invocation `j` has not
yet finished by time `t`, then `completedSteps ε τ t ≤ j`. -/
theorem completedSteps_le_of_lt {ε : ℝ} {τ : ℕ → ℝ} {t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t)
    {j : ℕ} (hnot : t < (j : ℝ) * ε + τ j) :
    completedSteps ε τ t ≤ j := by
  by_contra hgt
  push Not at hgt
  have hle := completedSteps_spec hε ht hgt
  linarith

/-- Real-time monitor verdict at time $t \ge 0$ under execution durations $\tau$: returns the
latest sequentially completed verdict among `Init` and completed `Next` calls. -/
noncomputable def timedMonitorVerdict (init : MonitorState X) (A : List X → ℝ → Set X)
    (V : Set X → Bool) (ε h : ℝ) (w : Trace X) (τ : ℕ → ℝ) (t : ℝ) : Bool :=
  (monitorStateAt init A V ε (2 * ε + h) w (completedSteps ε τ t)).verdict

/-- Characterization of `timedMonitorVerdict` in terms of `monitorStateAt`. -/
theorem timedMonitorVerdict_eq (init : MonitorState X) (A : List X → ℝ → Set X)
    (V : Set X → Bool) (ε h : ℝ) (w : Trace X) (τ : ℕ → ℝ) (t : ℝ) :
    timedMonitorVerdict init A V ε h w τ t =
      (monitorStateAt init A V ε (2 * ε + h) w (completedSteps ε τ t)).verdict := by
  rfl

/-- Inductive invariant for the general $m$-thread lookahead monitor (`m ≥ 1`, initial verified
interval $[0, m \varepsilon + h)$, `Next` lookahead $(m + 1)\varepsilon + h$): at every step $k$,
$v_k = 1$ certifies the trace segment $[0, (k + m)\varepsilon + h)$. -/
theorem parallelMonitor_inductive_sound {init : MonitorState X}
    {A : List X → ℝ → Set X} {V : Set X → Bool} {φ : Set X → Bool}
    {w : Trace X} {ε h : ℝ} {m : ℕ}
    (hm : 1 ≤ m) (hε : 0 < ε) (hh : 0 ≤ h)
    (hA : IsSoundAbstraction A w ε)
    (hV : IsSoundVerifier V φ)
    (hdown : IsDownwardClosed φ)
    (hunion : IsUnionClosed φ)
    (htrace : init.trace = [])
    (hinit : init.verdict = true → φ (traceSegment w 0 ((m : ℝ) * ε + h)) = true)
    (k : ℕ) :
    (monitorStateAt init A V ε (((m + 1 : ℕ) : ℝ) * ε + h) w k).verdict = true →
      φ (traceSegment w 0 (((k + m : ℕ) : ℝ) * ε + h)) = true := by
  induction k with
  | zero =>
    simpa using hinit
  | succ k ih =>
    intro hv
    rw [monitorStateAt_succ init A V hε] at hv
    simp only [monitorNextWithHorizon] at hv
    cases hprev : (monitorStateAt init A V ε (((m + 1 : ℕ) : ℝ) * ε + h) w k).verdict
    · simp only [hprev, Bool.false_eq_true, ↓reduceIte] at hv
    · simp only [hprev, ↓reduceIte] at hv
      have hbuf := hv
      have hih : φ (traceSegment w 0 (((k + m : ℕ) : ℝ) * ε + h)) = true := ih hprev
      have htr : (monitorStateAt init A V ε (((m + 1 : ℕ) : ℝ) * ε + h) w k).trace ++
          [w ((k : ℝ) * ε)] = observedTrace w ε (((k + 1 : ℕ) : ℝ) * ε) := by
        rw [monitorStateAt, monitorRunWithHorizon_trace, htrace, List.nil_append,
          observedTrace_mul_succ w hε k]
      rw [htr] at hbuf
      have hloc : φ (traceSegment w (((k + 1 : ℕ) : ℝ) * ε)
          ((((k + 1 : ℕ) : ℝ) * ε) + ((((m + 1 : ℕ) : ℝ) * ε) + h))) = true :=
        local_verification_sound hA hV hdown (by positivity) (by positivity) hbuf
      have hcomb := hunion hih hloc
      have hunion_eq :
          traceSegment w 0 (((k + m : ℕ) : ℝ) * ε + h) ∪
            traceSegment w (((k + 1 : ℕ) : ℝ) * ε)
              ((((k + 1 : ℕ) : ℝ) * ε) + ((((m + 1 : ℕ) : ℝ) * ε) + h)) =
            traceSegment w 0 ((((k + 1 : ℕ) : ℝ) * ε) + ((((m + 1 : ℕ) : ℝ) * ε) + h)) := by
        apply traceSegment_union
        · positivity
        · have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          push_cast
          nlinarith
        · push_cast
          nlinarith
      rw [hunion_eq] at hcomb
      refine hdown ?_ hcomb
      apply traceSegment_subset_of_le le_rfl
      push_cast
      nlinarith

/-- Inductive soundness invariant of Algorithm 1 (Proof of Theorem 1, `main.tex:322-330`):
assuming the initial interval $[0, \varepsilon + h)$ is verified, $v_k = 1$ guarantees
$\varphi(\mathcal{F}, B, w_{[0, (k + 1)\varepsilon + h)}) = 1$ for every $k \in \mathbb{N}$. -/
theorem schematicMonitor_inductive_sound {A : List X → ℝ → Set X} {V : Set X → Bool}
    {φ : Set X → Bool} {w : Trace X} {ε h : ℝ}
    (hε : 0 < ε) (hh : 0 ≤ h)
    (hA : IsSoundAbstraction A w ε)
    (hV : IsSoundVerifier V φ)
    (hdown : IsDownwardClosed φ)
    (hunion : IsUnionClosed φ) (k : ℕ) :
    (monitorStateAt (schematicInitVerified A V ε h) A V ε (2 * ε + h) w k).verdict = true →
      φ (traceSegment w 0 (((k + 1 : ℕ) : ℝ) * ε + h)) = true := by
  have h2 : (((1 + 1 : ℕ) : ℝ) * ε + h) = 2 * ε + h := by norm_num
  rw [← h2]
  apply parallelMonitor_inductive_sound (m := 1) le_rfl hε hh hA hV hdown hunion rfl
  intro hv0
  have hloc := local_verification_sound (t := 0) (h_t := ε + h) hA hV hdown le_rfl (by linarith)
    (by simpa [schematicInitVerified] using hv0)
  simpa [zero_add, one_mul] using hloc

/-- Theorem 1 (`main.tex:313-330`, timed continuous-time soundness): if the local abstraction
function $\mathbf{A}$ satisfies (`eq:orac`), the verifier $\mathbf{V}$ satisfies (`eq:veri`),
$\varphi$ is downward- and union-closed, the initial interval $[0, \varepsilon + h)$ is verified
(`main.tex:323`), and every `Next` call executes in strictly less than $\varepsilon$ time, then at
every time $t \ge 0$, a positive monitor verdict certifies $\varphi$ over $w_{[0, t + h)}$. -/
theorem theorem_monitor_timed_sound {A : List X → ℝ → Set X} {V : Set X → Bool}
    {φ : Set X → Bool} {w : Trace X} {ε h : ℝ} {τ : ℕ → ℝ}
    (hε : 0 < ε) (hh : 0 ≤ h)
    (hA : IsSoundAbstraction A w ε)
    (hV : IsSoundVerifier V φ)
    (hdown : IsDownwardClosed φ)
    (hunion : IsUnionClosed φ)
    (hτ : ∀ j : ℕ, 0 ≤ τ j ∧ τ j < ε)
    {t : ℝ} (ht : 0 ≤ t) :
    timedMonitorVerdict (schematicInitVerified A V ε h) A V ε h w τ t = true →
      φ (traceSegment w 0 (t + h)) = true := by
  intro hv
  have hind := schematicMonitor_inductive_sound hε hh hA hV hdown hunion
    (completedSteps ε τ t) hv
  let q := Nat.floor (t / ε)
  have hq_le : q ≤ completedSteps ε τ t := by
    apply le_completedSteps hε ht (by omega)
    intro j hj
    have hj_le : (j + 1 : ℕ) ≤ q := hj
    have hq_mul : (q : ℝ) * ε ≤ t :=
      (le_div_iff₀ hε).mp (Nat.floor_le (div_nonneg ht hε.le))
    have hj_real : ((j : ℝ) + 1) * ε ≤ (q : ℝ) * ε := by
      have hcast : ((j + 1 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast hj_le
      push_cast at hcast
      exact mul_le_mul_of_nonneg_right hcast hε.le
    linarith [(hτ j).2]
  have ht_lt : t < ((q + 1 : ℕ) : ℝ) * ε := by
    have hlt : t / ε < (q : ℝ) + 1 := Nat.lt_floor_add_one (t / ε)
    have hmul := (div_lt_iff₀ hε).mp hlt
    push_cast
    exact hmul
  refine hdown ?_ hind
  apply traceSegment_subset_of_le le_rfl
  have hcast : ((q + 1 : ℕ) : ℝ) ≤ ((completedSteps ε τ t + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_le_add_right hq_le 1
  have hmul : ((q + 1 : ℕ) : ℝ) * ε ≤ ((completedSteps ε τ t + 1 : ℕ) : ℝ) * ε :=
    mul_le_mul_of_nonneg_right hcast hε.le
  linarith

/-- Theorem 1 (`main.tex:313-320`, Equation `eq:sound` formulation): the repaired Algorithm 1
monitor (with verified initial interval $[0, \varepsilon + h)$) is a sound certificate monitor
$\mathbf{M}_h(w_{[0, t)}^\varepsilon) = 1 \implies \varphi(\mathcal{F}, B, w_{[0, t + h)}) = 1$
for all $t \ge 0$. -/
theorem theorem_monitor_sound {A : List X → ℝ → Set X} {V : Set X → Bool}
    {φ : Set X → Bool} {w : Trace X} {ε h : ℝ}
    (hε : 0 < ε) (hh : 0 ≤ h)
    (hA : IsSoundAbstraction A w ε)
    (hV : IsSoundVerifier V φ)
    (hdown : IsDownwardClosed φ)
    (hunion : IsUnionClosed φ) :
    IsSoundMonitor
      (fun xs ↦ (schematicRun (schematicInitVerified A V ε h) A V ε h xs).verdict)
      φ w ε h := by
  intro t ht hv
  let k := discretizeCount ε t
  have hobs : observedTrace w ε t = observedTrace w ε ((k : ℝ) * ε) := by
    apply List.ext_getElem
    · simp [k, discretizeCount_mul hε]
    · intro i hi₁ hi₂
      simp [observedTrace]
  have hv' : (monitorStateAt (schematicInitVerified A V ε h) A V ε (2 * ε + h) w k).verdict =
      true := by
    simpa [monitorStateAt, schematicRun, hobs] using hv
  have hind := schematicMonitor_inductive_sound hε hh hA hV hdown hunion k hv'
  have ht_le : t ≤ (k : ℝ) * ε := by
    by_cases hpos : 0 < t
    · have hk : k = Nat.ceil (t / ε) := by simp [k, discretizeCount, hpos]
      rw [hk]
      exact (div_le_iff₀ hε).mp (Nat.le_ceil (t / ε))
    · have ht0 : t = 0 := le_antisymm (not_lt.mp hpos) ht
      simp [ht0, k]
  refine hdown ?_ hind
  apply traceSegment_subset_of_le le_rfl
  push_cast
  nlinarith

private lemma observedTrace_one_ne_nil_of_pos (w : Trace X) {s : ℝ} (hspos : 0 < s) :
    observedTrace w 1 s ≠ [] ∧ discretizeCount 1 s = Nat.ceil s := by
  have hcnt : discretizeCount 1 s = Nat.ceil s := by
    simp [discretizeCount, hspos]
  refine ⟨?_, hcnt⟩
  intro hnil
  have hlen := congrArg List.length hnil
  simp only [length_observedTrace, hcnt, List.length_nil] at hlen
  exact (Nat.ceil_pos.mpr hspos).ne' hlen

/-- Counterexample showing that Algorithm 1 with literal `Init` (`v_0 := 1`, `main.tex:334, 346`),
omitting verification of the initial $[0, \varepsilon + h)$ interval assumed in the proof
(`main.tex:323`), fails timed soundness even under a genuine 1D control-affine system, smooth
barrier function, pointwise certificate condition, exact abstraction, exact verifier, and execution
time $\tau = \varepsilon / 2 < \varepsilon$. -/
theorem literal_alg1_unsound_counterexample :
    ∃ (sys : ControlAffineSystem 1 1)
      (π : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (B : EuclideanSpace ℝ (Fin 1) → ℝ)
      (w : Trace (EuclideanSpace ℝ (Fin 1)))
      (φ : Set (EuclideanSpace ℝ (Fin 1)) → Bool)
      (A : List (EuclideanSpace ℝ (Fin 1)) → ℝ → Set (EuclideanSpace ℝ (Fin 1)))
      (V : Set (EuclideanSpace ℝ (Fin 1)) → Bool)
      (τ : ℕ → ℝ) (t : ℝ),
      ContDiff ℝ 1 B ∧
      sys.IsClosedLoopTrajectory π w ∧
      IsPointwiseCondition φ ∧
      IsSoundAbstraction A w 1 ∧
      IsSoundVerifier V φ ∧
      (∀ j, 0 ≤ τ j ∧ τ j < 1) ∧
      0 ≤ t ∧
      timedMonitorVerdict schematicInitLiteral A V 1 1 w τ t = true ∧
      φ (traceSegment w 0 (t + 1)) = false := by
  let e1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let sys : ControlAffineSystem 1 1 :=
    { stateSpace := Set.univ
      actionSpace := Set.univ
      drift := fun _ ↦ e1
      controlMatrix := fun _ ↦ 0 }
  let π : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let B : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0 - 1 / 4
  let w : Trace (EuclideanSpace ℝ (Fin 1)) := fun s ↦ s • e1
  let φ : Set (EuclideanSpace ℝ (Fin 1)) → Bool := pointwiseCondition fun x ↦ 0 ≤ B x
  let A : List (EuclideanSpace ℝ (Fin 1)) → ℝ → Set (EuclideanSpace ℝ (Fin 1)) :=
    fun ws H ↦
      if ws = [] then traceSegment w 0 H
      else traceSegment w ((ws.length - 1 : ℝ)) ((ws.length : ℝ) + H)
  let τ : ℕ → ℝ := fun _ ↦ 1 / 2
  refine ⟨sys, π, B, w, φ, A, φ, τ, 1 / 4, ?_, ?_, ?_, ?_, fun _ ↦ Iff.rfl, ?_, ?_, ?_, ?_⟩
  · have hproj : ContDiff ℝ 1 (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
    exact hproj.sub contDiff_const
  · rw [ControlAffineSystem.isClosedLoopTrajectory_iff]
    refine ⟨fun s _ ↦ ?_, fun _ _ ↦ trivial⟩
    have hcl : sys.closedLoop π (w s) = e1 := by
      ext i
      simp [sys, ControlAffineSystem.closedLoop_apply]
    dsimp only
    rw [hcl]
    simpa [w] using ((hasDerivAt_id s).smul_const e1).hasDerivWithinAt
  · exact isPointwiseCondition_pointwiseCondition _
  · intro s hs H hH
    by_cases hs0 : s = 0
    · subst hs0
      simp [A]
    · have hspos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
      rcases observedTrace_one_ne_nil_of_pos w hspos with ⟨hne, hcnt⟩
      simp only [A, hne, ↓reduceIte, length_observedTrace, hcnt]
      apply traceSegment_subset_of_le
      · have hlt : (Nat.ceil s : ℝ) - 1 < s := by
          have := Nat.ceil_lt_add_one hs
          linarith
        linarith
      · have hle : s ≤ (Nat.ceil s : ℝ) := Nat.le_ceil s
        linarith
  · intro _
    norm_num [τ]
  · norm_num
  · have hsteps : completedSteps 1 τ (1 / 4) = 0 := by
      apply Nat.le_zero.mp
      apply completedSteps_le_of_lt zero_lt_one (by norm_num) (j := 0)
      norm_num [τ]
    rw [timedMonitorVerdict, hsteps, monitorStateAt_zero]
    rfl
  · have hnot : ¬ (∀ x ∈ traceSegment w 0 (1 / 4 + 1), 0 ≤ B x) := by
      intro hall
      have h0mem : w 0 ∈ traceSegment w 0 (1 / 4 + 1) :=
        ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩
      have hB0 : 0 ≤ B (w 0) := hall (w 0) h0mem
      have hval : B (w 0) = -(1 / 4) := by
        simp [B, w]
      linarith
    have hfalse : φ (traceSegment w 0 (1 / 4 + 1)) ≠ true := by
      intro hall
      exact hnot ((pointwiseCondition_eq_true_iff _ _).mp hall)
    exact Bool.eq_false_iff.mpr hfalse

/-- Even with instantaneous `Next` execution ($\tau \equiv 0$), literal `Init` (`v_0 := 1`) fails
`IsSoundMonitor` at every time $t \ge 0$ when a violation occurs at $t = 0$. -/
theorem literal_alg1_unsound_zero_latency :
    ∃ (w : Trace ℝ) (φ : Set ℝ → Bool) (A : List ℝ → ℝ → Set ℝ) (V : Set ℝ → Bool),
      IsPointwiseCondition φ ∧
      IsSoundAbstraction A w 1 ∧
      IsSoundVerifier V φ ∧
      ∀ t ≥ 0,
        (schematicRun schematicInitLiteral A V 1 1 (observedTrace w 1 t)).verdict = true ∧
        φ (traceSegment w 0 (t + 1)) = false := by
  let w : Trace ℝ := id
  let φ : Set ℝ → Bool := pointwiseCondition fun x ↦ x ≠ 0
  let A : List ℝ → ℝ → Set ℝ := fun ws H ↦
    if ws = [] then Ico 0 H
    else Ioo ((ws.length : ℝ) - 1) ((ws.length : ℝ) + H)
  refine ⟨w, φ, A, φ, isPointwiseCondition_pointwiseCondition _, ?_, fun _ ↦ Iff.rfl, ?_⟩
  · intro s hs H hH
    by_cases hs0 : s = 0
    · subst hs0
      simp [A, traceSegment, w]
    · have hspos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
      rcases observedTrace_one_ne_nil_of_pos w hspos with ⟨hne, hcnt⟩
      simp only [A, hne, ↓reduceIte, length_observedTrace, hcnt]
      rintro y ⟨u, ⟨hsu, huH⟩, rfl⟩
      dsimp only [w, id_eq]
      refine ⟨?_, ?_⟩
      · have hlt : (Nat.ceil s : ℝ) - 1 < s := by
          have := Nat.ceil_lt_add_one hs
          linarith
        linarith
      · have hle : s ≤ (Nat.ceil s : ℝ) := Nat.le_ceil s
        linarith
  · intro t ht
    have hrun : ∀ xs : List ℝ, (schematicRun schematicInitLiteral A φ 1 1 xs).verdict = true := by
      intro xs
      have hgen : ∀ (st : MonitorState ℝ) (ys : List ℝ),
          st.verdict = true →
            (schematicRun st A φ 1 1 ys).verdict = true := by
        intro st ys
        induction ys generalizing st with
        | nil =>
          intro hst
          simpa [schematicRun, monitorRunWithHorizon] using hst
        | cons y ys ih =>
          intro hst
          simp only [schematicRun, monitorRunWithHorizon, List.foldl_cons]
          apply ih
          simp only [monitorNextWithHorizon, hst, ↓reduceIte]
          have hne : st.trace ++ [y] ≠ [] := by simp
          simp only [φ, pointwiseCondition_eq_true_iff]
          intro z hz
          simp only [A, hne, ↓reduceIte, List.length_append, List.length_singleton,
            Nat.cast_add, Nat.cast_one] at hz
          have hpos : (0 : ℝ) < z := by linarith [hz.1, Nat.cast_nonneg (α := ℝ) st.trace.length]
          exact hpos.ne'
      exact hgen schematicInitLiteral xs rfl
    refine ⟨hrun _, ?_⟩
    have hfalse : φ (traceSegment w 0 (t + 1)) ≠ true := by
      intro hall
      exact (pointwiseCondition_eq_true_iff _ _).mp hall 0 ⟨0, ⟨le_rfl, by linarith⟩, rfl⟩ rfl
    exact Bool.eq_false_iff.mpr hfalse

/-- Sharpness of the execution-time bound $\tau < \varepsilon$ in Theorem 1: even with verified
initialization `schematicInitVerified`, if $\tau(0) = 3/2 \ge 1 = \varepsilon$, then timed
soundness fails at $t = 5/4$. -/
theorem repaired_alg1_unsound_without_timing_bound :
    ∃ (w : Trace ℝ) (φ : Set ℝ → Bool) (A : List ℝ → ℝ → Set ℝ) (V : Set ℝ → Bool)
      (τ : ℕ → ℝ) (t : ℝ),
      IsPointwiseCondition φ ∧
      IsSoundAbstraction A w 1 ∧
      IsSoundVerifier V φ ∧
      (∀ j, 0 ≤ τ j) ∧
      0 ≤ t ∧
      timedMonitorVerdict (schematicInitVerified A V 1 1) A V 1 1 w τ t = true ∧
      φ (traceSegment w 0 (t + 1)) = false := by
  let w : Trace ℝ := id
  let φ : Set ℝ → Bool := pointwiseCondition fun x ↦ x < 2
  let A : List ℝ → ℝ → Set ℝ := fun ws H ↦
    if ws = [] then Ico 0 H
    else Ico ((ws.length : ℝ) - 1) ((ws.length : ℝ) + H)
  let τ : ℕ → ℝ := fun _ ↦ 3 / 2
  refine ⟨w, φ, A, φ, τ, 5 / 4, isPointwiseCondition_pointwiseCondition _, ?_,
    fun _ ↦ Iff.rfl, fun _ ↦ by norm_num [τ], by norm_num, ?_, ?_⟩
  · intro s hs H hH
    by_cases hs0 : s = 0
    · subst hs0
      simp [A, traceSegment, w]
    · have hspos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
      rcases observedTrace_one_ne_nil_of_pos w hspos with ⟨hne, hcnt⟩
      simp only [A, hne, ↓reduceIte, length_observedTrace, hcnt]
      rintro y ⟨u, ⟨hsu, huH⟩, rfl⟩
      dsimp only [w, id_eq]
      refine ⟨?_, ?_⟩
      · have := Nat.ceil_lt_add_one hs
        linarith
      · have := Nat.le_ceil s
        linarith
  · have hsteps : completedSteps 1 τ (5 / 4) = 0 := by
      apply Nat.le_zero.mp
      apply completedSteps_le_of_lt zero_lt_one (by norm_num) (j := 0)
      norm_num [τ]
    rw [timedMonitorVerdict, hsteps, monitorStateAt_zero]
    simp only [schematicInitVerified, φ, pointwiseCondition_eq_true_iff]
    intro x hx
    simp only [A, ↓reduceIte, mem_Ico] at hx
    linarith [hx.2]
  · have hfalse : φ (traceSegment w 0 (5 / 4 + 1)) ≠ true := by
      intro hall
      have h2 : (2 : ℝ) ∈ traceSegment w 0 (5 / 4 + 1) :=
        ⟨2, ⟨by norm_num, by norm_num⟩, rfl⟩
      linarith [(pointwiseCondition_eq_true_iff _ _).mp hall 2 h2]
    exact Bool.eq_false_iff.mpr hfalse

end SchematicMonitor

section ParallelMonitor

variable {X : Type*}

/-- Verified initial state for the $m$-thread parallel monitor covering $[0, m \varepsilon + h)$
(Remark, `main.tex:362-364`). -/
def parallelInitVerified (m : ℕ) (A : List X → ℝ → Set X) (V : Set X → Bool) (ε h : ℝ) :
    MonitorState X where
  trace := []
  verdict := V (A [] ((m : ℝ) * ε + h))

/-- Real-time verdict of the $m$-thread parallelized monitor with lookahead $(m + 1)\varepsilon + h$
(Remark, `main.tex:362-364`). -/
noncomputable def timedParallelMonitorVerdict (m : ℕ) (A : List X → ℝ → Set X) (V : Set X → Bool)
    (ε h : ℝ) (w : Trace X) (τ : ℕ → ℝ) (t : ℝ) : Bool :=
  (monitorStateAt (parallelInitVerified m A V ε h) A V ε
    (((m + 1 : ℕ) : ℝ) * ε + h) w (completedSteps ε τ t)).verdict

/-- The set of verification threads active at time $t$: thread $j$ starts at $j\varepsilon$ and
finishes at $j\varepsilon + \tau(j)$ (Remark, `main.tex:362-364`). -/
def activeThreads (ε : ℝ) (τ : ℕ → ℝ) (t : ℝ) : Set ℕ :=
  {j : ℕ | (j : ℝ) * ε ≤ t ∧ t < (j : ℝ) * ε + τ j}

/-- Thread-count bound (Remark, `main.tex:362-364`): if each thread executes in time strictly less
than $m \varepsilon$, then at every time $t \ge 0$, at most $m$ verification threads are active
simultaneously. -/
theorem activeThreads_ncard_le {ε t : ℝ} {τ : ℕ → ℝ} {m : ℕ}
    (hε : 0 < ε) (ht : 0 ≤ t) (hτ : ∀ j : ℕ, τ j < (m : ℝ) * ε) :
    (activeThreads ε τ t).Finite ∧ (activeThreads ε τ t).ncard ≤ m := by
  let q := Nat.floor (t / ε)
  let window : Finset ℕ := Finset.Ico (q + 1 - m) (q + 1)
  have hsub : activeThreads ε τ t ⊆ (window : Set ℕ) := by
    intro j hj
    simp only [window, Finset.coe_Ico, mem_Ico]
    have hj_le_q : j ≤ q := by
      exact Nat.le_floor ((le_div_iff₀ hε).mpr hj.1)
    have hq_lt : t < ((q + 1 : ℕ) : ℝ) * ε := by
      have := (div_lt_iff₀ hε).mp (Nat.lt_floor_add_one (t / ε))
      push_cast
      exact this
    have hq_le : (q : ℝ) * ε ≤ t :=
      (le_div_iff₀ hε).mp (Nat.floor_le (div_nonneg ht hε.le))
    have hjm : q < j + m := by
      by_contra hle
      push Not at hle
      have hcast : ((j + m : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast hle
      push_cast at hcast
      have hmul : ((j : ℝ) + (m : ℝ)) * ε ≤ (q : ℝ) * ε :=
        mul_le_mul_of_nonneg_right hcast hε.le
      linarith [hj.2, hτ j]
    omega
  refine ⟨window.finite_toSet.subset hsub, ?_⟩
  calc
    (activeThreads ε τ t).ncard ≤ (window : Set ℕ).ncard :=
      Set.ncard_le_ncard hsub window.finite_toSet
    _ = window.card := Set.ncard_coe_finset window
    _ = (q + 1) - (q + 1 - m) := Nat.card_Ico _ _
    _ ≤ m := by omega

/-- Soundness of the parallelized $m$-thread monitor (Remark, `main.tex:362-364`): when `Next`
runs in time $< m \varepsilon$ ($m \ge 1$) on concurrent threads using lookahead
$(m + 1)\varepsilon + h$ and initial verified interval $[0, m \varepsilon + h)$, a positive verdict
at any time $t \ge 0$ guarantees $\varphi(\mathcal{F}, B, w_{[0, t + h)}) = 1$. -/
theorem parallel_monitor_timed_sound {A : List X → ℝ → Set X} {V : Set X → Bool}
    {φ : Set X → Bool} {w : Trace X} {ε h : ℝ} {τ : ℕ → ℝ} {m : ℕ}
    (hm : 1 ≤ m) (hε : 0 < ε) (hh : 0 ≤ h)
    (hA : IsSoundAbstraction A w ε)
    (hV : IsSoundVerifier V φ)
    (hdown : IsDownwardClosed φ)
    (hunion : IsUnionClosed φ)
    (hτ : ∀ j : ℕ, 0 ≤ τ j ∧ τ j < (m : ℝ) * ε)
    {t : ℝ} (ht : 0 ≤ t) :
    timedParallelMonitorVerdict m A V ε h w τ t = true →
      φ (traceSegment w 0 (t + h)) = true := by
  intro hv
  have hind : φ (traceSegment w 0 (((completedSteps ε τ t + m : ℕ) : ℝ) * ε + h)) = true := by
    apply parallelMonitor_inductive_sound hm hε hh hA hV hdown hunion rfl _ _ hv
    intro hv0
    have hloc := local_verification_sound (t := 0) (h_t := (m : ℝ) * ε + h)
      hA hV hdown le_rfl (by positivity) (by simpa [parallelInitVerified] using hv0)
    simpa [zero_add] using hloc
  let q := Nat.floor (t / ε)
  have hqm : q + 1 ≤ completedSteps ε τ t + m := by
    by_cases hlt : q < m
    · omega
    · have hneed : q + 1 - m ≤ completedSteps ε τ t := by
        apply le_completedSteps hε ht (by omega)
        intro j hj
        have hjm : j + m ≤ q := by omega
        have hq_mul : (q : ℝ) * ε ≤ t :=
          (le_div_iff₀ hε).mp (Nat.floor_le (div_nonneg ht hε.le))
        have hcast : ((j + m : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast hjm
        push_cast at hcast
        have hmul : ((j : ℝ) + (m : ℝ)) * ε ≤ (q : ℝ) * ε :=
          mul_le_mul_of_nonneg_right hcast hε.le
        linarith [(hτ j).2]
      omega
  have ht_lt : t < ((q + 1 : ℕ) : ℝ) * ε := by
    have hlt := (div_lt_iff₀ hε).mp (Nat.lt_floor_add_one (t / ε))
    push_cast
    exact hlt
  refine hdown ?_ hind
  apply traceSegment_subset_of_le le_rfl
  have hcast : ((q + 1 : ℕ) : ℝ) ≤ ((completedSteps ε τ t + m : ℕ) : ℝ) := by
    exact_mod_cast hqm
  have hmul : ((q + 1 : ℕ) : ℝ) * ε ≤ ((completedSteps ε τ t + m : ℕ) : ℝ) * ε :=
    mul_le_mul_of_nonneg_right hcast hε.le
  linarith

end ParallelMonitor

end Papers.arxiv_2507_11987
