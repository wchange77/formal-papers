module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Chernikov, Peter Trifonov,
   "Efficient LLR-Domain Decoding of ABS+ Polar Codes", arXiv:2601.10808 (v2),
   https://arxiv.org/abs/2601.10808. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Basic.Real.Sign
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.ZMod.Basic

/-!
# Core Specifications, LLR Primitives, and DBI Approximate Channel Transforms

This module defines the shared core structures and operators from Sections 2.2, 2.4, and 3.1 of
Mikhail Chernikov and Peter Trifonov, *"Efficient LLR-Domain Decoding of ABS+ Polar Codes"*
(`arXiv:2601.10808v2`):

1. **ABS+ code specifications**: `ABSLayerSpec` (enforcing $\mathcal{I}_S^{(m)} \cap
   \mathcal{I}_A^{(m)} = \emptyset$, $i_r + 4 \le i_{r+1}$, and evenness) and `ABSCodeSpec`.
2. **LLR primitives**: `llrMinSum` ($f_-(a, b) = \mathrm{sgn}(a)\mathrm{sgn}(b)\min\{|a|, |b|\}$)
   and `llrCheckNode` ($f_+(a, b, u) = (-1)^u a + b$).
3. **Nine DBI approximate channel transforms** (Definition 1):
   `dbiOriA`, `dbiOriB`, `dbiOriC`, `dbiSwpA`, `dbiSwpB`, `dbiSwpC`, `dbiAddA`, `dbiAddB`,
   `dbiAddC`, together with their max-reduction, symmetry, and positivity identities.

## Main declarations

* `Papers.arxiv_2601_10808.ABSLayerSpec`, `Papers.arxiv_2601_10808.ABSCodeSpec`
* `Papers.arxiv_2601_10808.llrMinSum`, `Papers.arxiv_2601_10808.llrCheckNode`
* `Papers.arxiv_2601_10808.dbiOriA`, `Papers.arxiv_2601_10808.dbiOriB`,
  `Papers.arxiv_2601_10808.dbiOriC`, `Papers.arxiv_2601_10808.dbiSwpA`,
  `Papers.arxiv_2601_10808.dbiSwpB`, `Papers.arxiv_2601_10808.dbiSwpC`,
  `Papers.arxiv_2601_10808.dbiAddA`, `Papers.arxiv_2601_10808.dbiAddB`,
  `Papers.arxiv_2601_10808.dbiAddC`

## Source correspondence

* Section 2.2 (min-sum / check-node LLR operations): `llrMinSum`, `llrCheckNode`.
* Section 2.4: `ABSLayerSpec`, `ABSCodeSpec`.
* Section 3.1, Definition 1: `dbiOriA`--`dbiAddC`.
-/

public section

namespace Papers.arxiv_2601_10808

/-! ### ABS+ layer and code specifications -/

/-- Valid index sets $(\mathcal{I}_S^{(m)}, \mathcal{I}_A^{(m)})$ defining an ABS+ layer transform
$Q_m^{\mathrm{ABS}+}$ at block length $2^m$ (1-based indices in $\{1, \dots, 2^m - 1\}$). -/
@[ext]
structure ABSLayerSpec (m : ℕ) where
  /-- Set $\mathcal{I}_S^{(m)}$ of adjacent swap indices. -/
  swapSet : Finset ℕ
  /-- Set $\mathcal{I}_A^{(m)}$ of adjacent addition indices. -/
  addSet : Finset ℕ
  /-- Every index in $\mathcal{I}_S^{(m)}$ lies in $\{1, \dots, 2^m - 1\}$. -/
  swap_mem_bounds : ∀ k ∈ swapSet, 1 ≤ k ∧ k < 2 ^ m
  /-- Every index in $\mathcal{I}_A^{(m)}$ lies in $\{1, \dots, 2^m - 1\}$. -/
  add_mem_bounds : ∀ k ∈ addSet, 1 ≤ k ∧ k < 2 ^ m
  /-- Every index in $\mathcal{I}_S^{(m)}$ is even (Section 2.4). -/
  swap_even : ∀ k ∈ swapSet, Even k
  /-- Every index in $\mathcal{I}_A^{(m)}$ is even (Section 2.4). -/
  add_even : ∀ k ∈ addSet, Even k
  /-- Disjointness $\mathcal{I}_S^{(m)} \cap \mathcal{I}_A^{(m)} = \emptyset$. -/
  disjoint_sets : Disjoint swapSet addSet
  /-- Spacing constraint $i_r + 4 \le i_{r+1}$ on
  $\mathcal{I}^{(m)} = \mathcal{I}_S^{(m)} \cup \mathcal{I}_A^{(m)}$. -/
  spacing : ∀ a ∈ swapSet ∪ addSet, ∀ b ∈ swapSet ∪ addSet, a ≠ b → a + 4 ≤ b ∨ b + 4 ≤ a

/-- The trivial (identity) ABS+ layer specification with empty swap and addition sets. -/
def ABSLayerSpec.empty (m : ℕ) : ABSLayerSpec m where
  swapSet := ∅
  addSet := ∅
  swap_mem_bounds k hk := False.elim (Finset.notMem_empty k hk)
  add_mem_bounds k hk := False.elim (Finset.notMem_empty k hk)
  swap_even k hk := False.elim (Finset.notMem_empty k hk)
  add_even k hk := False.elim (Finset.notMem_empty k hk)
  disjoint_sets := Finset.disjoint_empty_left ∅
  spacing a ha := False.elim (Finset.notMem_empty a ha)

/-- Default inhabited instance for `ABSLayerSpec m` given by the empty specification. -/
scoped instance instInhabitedABSLayerSpec (m : ℕ) : Inhabited (ABSLayerSpec m) :=
  ⟨ABSLayerSpec.empty m⟩

@[simp]
theorem ABSLayerSpec.swapSet_empty (m : ℕ) : (ABSLayerSpec.empty m).swapSet = ∅ := by rfl

@[simp]
theorem ABSLayerSpec.addSet_empty (m : ℕ) : (ABSLayerSpec.empty m).addSet = ∅ := by rfl

/-- Combined index set $\mathcal{I}^{(m)} = \mathcal{I}_S^{(m)} \cup \mathcal{I}_A^{(m)}$. -/
def ABSLayerSpec.allSet {m : ℕ} (L : ABSLayerSpec m) : Finset ℕ :=
  L.swapSet ∪ L.addSet

theorem ABSLayerSpec.allSet_def {m : ℕ} (L : ABSLayerSpec m) :
    L.allSet = L.swapSet ∪ L.addSet := by
  rfl

@[simp]
theorem ABSLayerSpec.allSet_empty (m : ℕ) : (ABSLayerSpec.empty m).allSet = ∅ := by
  simp [ABSLayerSpec.allSet_def]

@[simp]
theorem ABSLayerSpec.mem_allSet {m : ℕ} (L : ABSLayerSpec m) {k : ℕ} :
    k ∈ L.allSet ↔ k ∈ L.swapSet ∨ k ∈ L.addSet :=
  Finset.mem_union

/-- Every element of $\mathcal{I}^{(m)}$ lies in $\{1, \dots, 2^m - 1\}$ and is even. -/
theorem ABSLayerSpec.allSet_bounds_even {m : ℕ} (L : ABSLayerSpec m) {k : ℕ}
    (hk : k ∈ L.allSet) : 1 ≤ k ∧ k < 2 ^ m ∧ Even k := by
  rcases L.mem_allSet.mp hk with h | h
  · exact ⟨(L.swap_mem_bounds k h).1, (L.swap_mem_bounds k h).2, L.swap_even k h⟩
  · exact ⟨(L.add_mem_bounds k h).1, (L.add_mem_bounds k h).2, L.add_even k h⟩

/-- Distinct elements of $\mathcal{I}^{(m)}$ are separated by at least $4$. -/
theorem ABSLayerSpec.sep_four {m : ℕ} (L : ABSLayerSpec m) {a b : ℕ}
    (ha : a ∈ L.allSet) (hb : b ∈ L.allSet) (hab : a ≠ b) :
    a + 4 ≤ b ∨ b + 4 ≤ a :=
  L.spacing a ha b hb hab

/-- For $m \le 1$, any `ABSLayerSpec m` has empty swap and addition sets because no even integer
lies in $\{1, \dots, 2^m - 1\}$. -/
theorem ABSLayerSpec.eq_empty_of_le_one {m : ℕ} (hm : m ≤ 1) (L : ABSLayerSpec m) :
    L = ABSLayerSpec.empty m := by
  ext k
  · simp only [ABSLayerSpec.swapSet_empty, Finset.notMem_empty, iff_false]
    intro hk
    obtain ⟨hk1, hk2⟩ := L.swap_mem_bounds k hk
    obtain ⟨r, rfl⟩ := L.swap_even k hk
    have hpow : 2 ^ m ≤ 2 := Nat.pow_le_pow_right (by omega) hm
    omega
  · simp only [ABSLayerSpec.addSet_empty, Finset.notMem_empty, iff_false]
    intro hk
    obtain ⟨hk1, hk2⟩ := L.add_mem_bounds k hk
    obtain ⟨r, rfl⟩ := L.add_even k hk
    have hpow : 2 ^ m ≤ 2 := Nat.pow_le_pow_right (by omega) hm
    omega

/-- Specification of an $(n = 2^m, k)$ ABS+ polar code: a frozen coordinate set $\mathcal{F}$
together with valid ABS+ layer transforms $(\mathcal{I}_S^{(\lambda)}, \mathcal{I}_A^{(\lambda)})$
for each layer $\lambda$. -/
@[ext]
structure ABSCodeSpec (m : ℕ) where
  /-- Frozen bit indices in `Fin (2 ^ m)`. -/
  frozen : Finset (Fin (2 ^ m))
  /-- Layer transform specifications indexed by layer number $\lambda$. -/
  layer : (lam : ℕ) → ABSLayerSpec lam

/-- Predicate asserting that a message vector $u \in \mathbb{F}_2^{2^m}$ satisfies the frozen-bit
constraints $u_i = 0$ for all $i \in \mathcal{F}$. -/
def IsValidMessage {m : ℕ} (spec : ABSCodeSpec m) (u : Fin (2 ^ m) → ZMod 2) : Prop :=
  ∀ i ∈ spec.frozen, u i = 0

@[simp]
theorem isValidMessage_iff {m : ℕ} (spec : ABSCodeSpec m) (u : Fin (2 ^ m) → ZMod 2) :
    IsValidMessage spec u ↔ ∀ i ∈ spec.frozen, u i = 0 := by
  rfl

/-- Decidability of `IsValidMessage spec`. -/
scoped instance instDecidablePredIsValidMessage {m : ℕ} (spec : ABSCodeSpec m) :
    DecidablePred (IsValidMessage spec) :=
  fun u ↦ inferInstanceAs (Decidable (∀ i ∈ spec.frozen, u i = 0))

/-! ### Min-sum and check-node LLR operations -/

/-- The min-sum LLR box-plus operation
$f_-(a, b) = \mathrm{sgn}(a)\mathrm{sgn}(b)\min\{|a|, |b|\}$. -/
noncomputable def llrMinSum (a b : ℝ) : ℝ :=
  Real.sign a * Real.sign b * min |a| |b|

/-- The check-node LLR update $f_+(a, b, u) = (-1)^u a + b$ for $u \in \mathbb{F}_2$. -/
def llrCheckNode (a b : ℝ) (u : ZMod 2) : ℝ :=
  (if u = 0 then 1 else -1) * a + b

/-- Definitional unfolding of `llrMinSum`. -/
theorem llrMinSum_def (a b : ℝ) :
    llrMinSum a b = Real.sign a * Real.sign b * min |a| |b| := by
  rfl

/-- Definitional unfolding of `llrCheckNode`. -/
theorem llrCheckNode_def (a b : ℝ) (u : ZMod 2) :
    llrCheckNode a b u = (if u = 0 then 1 else -1) * a + b := by
  rfl

@[simp]
theorem llrCheckNode_zero (a b : ℝ) : llrCheckNode a b 0 = a + b := by
  simp [llrCheckNode_def]

@[simp]
theorem llrCheckNode_one (a b : ℝ) : llrCheckNode a b 1 = -a + b := by
  simp [llrCheckNode_def]

/-! ### Nine DBI approximate channel transforms (Definition 1) -/

/-- Original DBI transform $V^{\tilde{\triangledown}} : \mathbb{F}_2^2 \to \mathcal{Y}^2$:
$V^{\tilde{\triangledown}}(y_1, y_2 \mid u_1, u_2) =
\max_{u_3, u_4} V(y_1 \mid u_1 + u_2, u_3 + u_4) V(y_2 \mid u_2, u_4)$. -/
def dbiOriA {Y : Type*} (V : (ZMod 2 × ZMod 2) → Y → ℝ) :
    (ZMod 2 × ZMod 2) → (Y × Y) → ℝ
  | (u₁, u₂), (y₁, y₂) =>
      max (max (V (u₁ + u₂, 0) y₁ * V (u₂, 0) y₂) (V (u₁ + u₂, 1) y₁ * V (u₂, 1) y₂))
          (max (V (u₁ + u₂, 1) y₁ * V (u₂, 0) y₂) (V (u₁ + u₂, 0) y₁ * V (u₂, 1) y₂))

/-- Original DBI transform
$V^{\tilde{\lozenge}} : \mathbb{F}_2^2 \to \mathcal{Y}^2 \times \mathbb{F}_2$:
$V^{\tilde{\lozenge}}(y_1, y_2, u_1 \mid u_2, u_3) =
\max_{u_4} V(y_1 \mid u_1 + u_2, u_3 + u_4) V(y_2 \mid u_2, u_4)$. -/
def dbiOriB {Y : Type*} (V : (ZMod 2 × ZMod 2) → Y → ℝ) :
    (ZMod 2 × ZMod 2) → (Y × Y × ZMod 2) → ℝ
  | (u₂, u₃), (y₁, y₂, u₁) =>
      max (V (u₁ + u₂, u₃) y₁ * V (u₂, 0) y₂) (V (u₁ + u₂, u₃ + 1) y₁ * V (u₂, 1) y₂)

/-- Original DBI transform
$V^{\tilde{\vartriangle}} : \mathbb{F}_2^2 \to \mathcal{Y}^2 \times \mathbb{F}_2^2$:
$V^{\tilde{\vartriangle}}(y_1, y_2, u_1, u_2 \mid u_3, u_4) =
V(y_1 \mid u_1 + u_2, u_3 + u_4) V(y_2 \mid u_2, u_4)$. -/
def dbiOriC {Y : Type*} (V : (ZMod 2 × ZMod 2) → Y → ℝ) :
    (ZMod 2 × ZMod 2) → (Y × Y × ZMod 2 × ZMod 2) → ℝ
  | (u₃, u₄), (y₁, y₂, u₁, u₂) =>
      V (u₁ + u₂, u₃ + u₄) y₁ * V (u₂, u₄) y₂

/-- Swapped DBI transform $V^{\tilde{\blacktriangledown}} : \mathbb{F}_2^2 \to \mathcal{Y}^2$:
$V^{\tilde{\blacktriangledown}}(y_1, y_2 \mid u_1, u_2) =
\max_{u_3, u_4} V(y_1 \mid u_1 + u_3, u_2 + u_4) V(y_2 \mid u_3, u_4)$. -/
def dbiSwpA {Y : Type*} (V : (ZMod 2 × ZMod 2) → Y → ℝ) :
    (ZMod 2 × ZMod 2) → (Y × Y) → ℝ
  | (u₁, u₂), (y₁, y₂) =>
      max (max (V (u₁, u₂) y₁ * V (0, 0) y₂) (V (u₁, u₂ + 1) y₁ * V (0, 1) y₂))
          (max (V (u₁ + 1, u₂) y₁ * V (1, 0) y₂) (V (u₁ + 1, u₂ + 1) y₁ * V (1, 1) y₂))

/-- Swapped DBI transform
$V^{\tilde{\blacklozenge}} : \mathbb{F}_2^2 \to \mathcal{Y}^2 \times \mathbb{F}_2$:
$V^{\tilde{\blacklozenge}}(y_1, y_2, u_1 \mid u_2, u_3) =
\max_{u_4} V(y_1 \mid u_1 + u_3, u_2 + u_4) V(y_2 \mid u_3, u_4)$. -/
def dbiSwpB {Y : Type*} (V : (ZMod 2 × ZMod 2) → Y → ℝ) :
    (ZMod 2 × ZMod 2) → (Y × Y × ZMod 2) → ℝ
  | (u₂, u₃), (y₁, y₂, u₁) =>
      max (V (u₁ + u₃, u₂) y₁ * V (u₃, 0) y₂) (V (u₁ + u₃, u₂ + 1) y₁ * V (u₃, 1) y₂)

/-- Swapped DBI transform
$V^{\tilde{\blacktriangle}} : \mathbb{F}_2^2 \to \mathcal{Y}^2 \times \mathbb{F}_2^2$:
$V^{\tilde{\blacktriangle}}(y_1, y_2, u_1, u_2 \mid u_3, u_4) =
V(y_1 \mid u_1 + u_3, u_2 + u_4) V(y_2 \mid u_3, u_4)$. -/
def dbiSwpC {Y : Type*} (V : (ZMod 2 × ZMod 2) → Y → ℝ) :
    (ZMod 2 × ZMod 2) → (Y × Y × ZMod 2 × ZMod 2) → ℝ
  | (u₃, u₄), (y₁, y₂, u₁, u₂) =>
      V (u₁ + u₃, u₂ + u₄) y₁ * V (u₃, u₄) y₂

/-- Addition DBI transform $V^{\tilde{\dottriangledown}} : \mathbb{F}_2^2 \to \mathcal{Y}^2$:
$V^{\tilde{\dottriangledown}}(y_1, y_2 \mid u_1, u_2) =
\max_{u_3, u_4} V(y_1 \mid u_1 + u_2 + u_3, u_3 + u_4) V(y_2 \mid u_2 + u_3, u_4)$. -/
def dbiAddA {Y : Type*} (V : (ZMod 2 × ZMod 2) → Y → ℝ) :
    (ZMod 2 × ZMod 2) → (Y × Y) → ℝ
  | (u₁, u₂), (y₁, y₂) =>
      max (max (V (u₁ + u₂, 0) y₁ * V (u₂, 0) y₂) (V (u₁ + u₂, 1) y₁ * V (u₂, 1) y₂))
          (max (V (u₁ + u₂ + 1, 1) y₁ * V (u₂ + 1, 0) y₂)
               (V (u₁ + u₂ + 1, 0) y₁ * V (u₂ + 1, 1) y₂))

/-- Addition DBI transform
$V^{\tilde{\dotlozenge}} : \mathbb{F}_2^2 \to \mathcal{Y}^2 \times \mathbb{F}_2$:
$V^{\tilde{\dotlozenge}}(y_1, y_2, u_1 \mid u_2, u_3) =
\max_{u_4} V(y_1 \mid u_1 + u_2 + u_3, u_3 + u_4) V(y_2 \mid u_2 + u_3, u_4)$. -/
def dbiAddB {Y : Type*} (V : (ZMod 2 × ZMod 2) → Y → ℝ) :
    (ZMod 2 × ZMod 2) → (Y × Y × ZMod 2) → ℝ
  | (u₂, u₃), (y₁, y₂, u₁) =>
      max (V (u₁ + u₂ + u₃, u₃) y₁ * V (u₂ + u₃, 0) y₂)
          (V (u₁ + u₂ + u₃, u₃ + 1) y₁ * V (u₂ + u₃, 1) y₂)

/-- Addition DBI transform
$V^{\tilde{\vardottriangle}} : \mathbb{F}_2^2 \to \mathcal{Y}^2 \times \mathbb{F}_2^2$:
$V^{\tilde{\vardottriangle}}(y_1, y_2, u_1, u_2 \mid u_3, u_4) =
V(y_1 \mid u_1 + u_2 + u_3, u_3 + u_4) V(y_2 \mid u_2 + u_3, u_4)$. -/
def dbiAddC {Y : Type*} (V : (ZMod 2 × ZMod 2) → Y → ℝ) :
    (ZMod 2 × ZMod 2) → (Y × Y × ZMod 2 × ZMod 2) → ℝ
  | (u₃, u₄), (y₁, y₂, u₁, u₂) =>
      V (u₁ + u₂ + u₃, u₃ + u₄) y₁ * V (u₂ + u₃, u₄) y₂

@[simp]
theorem dbiOriA_apply {Y : Type*} (V : (ZMod 2 × ZMod 2) → Y → ℝ)
    (u₁ u₂ : ZMod 2) (y₁ y₂ : Y) :
    dbiOriA V (u₁, u₂) (y₁, y₂) =
      max (max (V (u₁ + u₂, 0) y₁ * V (u₂, 0) y₂) (V (u₁ + u₂, 1) y₁ * V (u₂, 1) y₂))
          (max (V (u₁ + u₂, 1) y₁ * V (u₂, 0) y₂) (V (u₁ + u₂, 0) y₁ * V (u₂, 1) y₂)) := by rfl

@[simp]
theorem dbiOriB_apply {Y : Type*} (V : (ZMod 2 × ZMod 2) → Y → ℝ)
    (u₁ u₂ u₃ : ZMod 2) (y₁ y₂ : Y) :
    dbiOriB V (u₂, u₃) (y₁, y₂, u₁) =
      max (V (u₁ + u₂, u₃) y₁ * V (u₂, 0) y₂) (V (u₁ + u₂, u₃ + 1) y₁ * V (u₂, 1) y₂) := by rfl

@[simp]
theorem dbiOriC_apply {Y : Type*} (V : (ZMod 2 × ZMod 2) → Y → ℝ)
    (u₁ u₂ u₃ u₄ : ZMod 2) (y₁ y₂ : Y) :
    dbiOriC V (u₃, u₄) (y₁, y₂, u₁, u₂) = V (u₁ + u₂, u₃ + u₄) y₁ * V (u₂, u₄) y₂ := by rfl

@[simp]
theorem dbiSwpA_apply {Y : Type*} (V : (ZMod 2 × ZMod 2) → Y → ℝ)
    (u₁ u₂ : ZMod 2) (y₁ y₂ : Y) :
    dbiSwpA V (u₁, u₂) (y₁, y₂) =
      max (max (V (u₁, u₂) y₁ * V (0, 0) y₂) (V (u₁, u₂ + 1) y₁ * V (0, 1) y₂))
          (max (V (u₁ + 1, u₂) y₁ * V (1, 0) y₂) (V (u₁ + 1, u₂ + 1) y₁ * V (1, 1) y₂)) := by rfl

@[simp]
theorem dbiSwpB_apply {Y : Type*} (V : (ZMod 2 × ZMod 2) → Y → ℝ)
    (u₁ u₂ u₃ : ZMod 2) (y₁ y₂ : Y) :
    dbiSwpB V (u₂, u₃) (y₁, y₂, u₁) =
      max (V (u₁ + u₃, u₂) y₁ * V (u₃, 0) y₂) (V (u₁ + u₃, u₂ + 1) y₁ * V (u₃, 1) y₂) := by rfl

@[simp]
theorem dbiSwpC_apply {Y : Type*} (V : (ZMod 2 × ZMod 2) → Y → ℝ)
    (u₁ u₂ u₃ u₄ : ZMod 2) (y₁ y₂ : Y) :
    dbiSwpC V (u₃, u₄) (y₁, y₂, u₁, u₂) = V (u₁ + u₃, u₂ + u₄) y₁ * V (u₃, u₄) y₂ := by rfl

@[simp]
theorem dbiAddA_apply {Y : Type*} (V : (ZMod 2 × ZMod 2) → Y → ℝ)
    (u₁ u₂ : ZMod 2) (y₁ y₂ : Y) :
    dbiAddA V (u₁, u₂) (y₁, y₂) =
      max (max (V (u₁ + u₂, 0) y₁ * V (u₂, 0) y₂) (V (u₁ + u₂, 1) y₁ * V (u₂, 1) y₂))
          (max (V (u₁ + u₂ + 1, 1) y₁ * V (u₂ + 1, 0) y₂)
               (V (u₁ + u₂ + 1, 0) y₁ * V (u₂ + 1, 1) y₂)) := by rfl

@[simp]
theorem dbiAddB_apply {Y : Type*} (V : (ZMod 2 × ZMod 2) → Y → ℝ)
    (u₁ u₂ u₃ : ZMod 2) (y₁ y₂ : Y) :
    dbiAddB V (u₂, u₃) (y₁, y₂, u₁) =
      max (V (u₁ + u₂ + u₃, u₃) y₁ * V (u₂ + u₃, 0) y₂)
          (V (u₁ + u₂ + u₃, u₃ + 1) y₁ * V (u₂ + u₃, 1) y₂) := by rfl

@[simp]
theorem dbiAddC_apply {Y : Type*} (V : (ZMod 2 × ZMod 2) → Y → ℝ)
    (u₁ u₂ u₃ u₄ : ZMod 2) (y₁ y₂ : Y) :
    dbiAddC V (u₃, u₄) (y₁, y₂, u₁, u₂) =
      V (u₁ + u₂ + u₃, u₃ + u₄) y₁ * V (u₂ + u₃, u₄) y₂ := by rfl

theorem dbiOriB_eq_max_dbiOriC {Y : Type*} (V : (ZMod 2 × ZMod 2) → Y → ℝ)
    (y₁ y₂ : Y) (u₁ u₂ u₃ : ZMod 2) :
    dbiOriB V (u₂, u₃) (y₁, y₂, u₁) =
      max (dbiOriC V (u₃, 0) (y₁, y₂, u₁, u₂)) (dbiOriC V (u₃, 1) (y₁, y₂, u₁, u₂)) := by
  simp

theorem dbiSwpB_eq_max_dbiSwpC {Y : Type*} (V : (ZMod 2 × ZMod 2) → Y → ℝ)
    (y₁ y₂ : Y) (u₁ u₂ u₃ : ZMod 2) :
    dbiSwpB V (u₂, u₃) (y₁, y₂, u₁) =
      max (dbiSwpC V (u₃, 0) (y₁, y₂, u₁, u₂)) (dbiSwpC V (u₃, 1) (y₁, y₂, u₁, u₂)) := by
  simp

theorem dbiAddB_eq_max_dbiAddC {Y : Type*} (V : (ZMod 2 × ZMod 2) → Y → ℝ)
    (y₁ y₂ : Y) (u₁ u₂ u₃ : ZMod 2) :
    dbiAddB V (u₂, u₃) (y₁, y₂, u₁) =
      max (dbiAddC V (u₃, 0) (y₁, y₂, u₁, u₂)) (dbiAddC V (u₃, 1) (y₁, y₂, u₁, u₂)) := by
  simp

theorem dbiOriA_eq_max_dbiOriB {Y : Type*} (V : (ZMod 2 × ZMod 2) → Y → ℝ)
    (y₁ y₂ : Y) (u₁ u₂ : ZMod 2) :
    dbiOriA V (u₁, u₂) (y₁, y₂) =
      max (dbiOriB V (u₂, 0) (y₁, y₂, u₁)) (dbiOriB V (u₂, 1) (y₁, y₂, u₁)) := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  simp [h11]

theorem dbiSwpA_eq_max_dbiSwpB {Y : Type*} (V : (ZMod 2 × ZMod 2) → Y → ℝ)
    (y₁ y₂ : Y) (u₁ u₂ : ZMod 2) :
    dbiSwpA V (u₁, u₂) (y₁, y₂) =
      max (dbiSwpB V (u₂, 0) (y₁, y₂, u₁)) (dbiSwpB V (u₂, 1) (y₁, y₂, u₁)) := by
  simp

theorem dbiAddA_eq_max_dbiAddB {Y : Type*} (V : (ZMod 2 × ZMod 2) → Y → ℝ)
    (y₁ y₂ : Y) (u₁ u₂ : ZMod 2) :
    dbiAddA V (u₁, u₂) (y₁, y₂) =
      max (dbiAddB V (u₂, 0) (y₁, y₂, u₁)) (dbiAddB V (u₂, 1) (y₁, y₂, u₁)) := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  simp [h11]

/-- Key symmetry \eqref{eq:lm2-proof-2}: $V^{\tilde{\blacklozenge}}(y_1, y_2, u_1 \mid u_2, u_3) =
V^{\tilde{\lozenge}}(y_1, y_2, u_1 \mid u_3, u_2)$. -/
theorem dbiSwpB_eq_dbiOriB_swap {Y : Type*} (V : (ZMod 2 × ZMod 2) → Y → ℝ)
    (y₁ y₂ : Y) (u₁ u₂ u₃ : ZMod 2) :
    dbiSwpB V (u₂, u₃) (y₁, y₂, u₁) = dbiOriB V (u₃, u₂) (y₁, y₂, u₁) := by
  simp

/-- Key symmetry for addition channels: $V^{\tilde{\dotlozenge}}(y_1, y_2, u_1 \mid u_2, u_3) =
V^{\tilde{\lozenge}}(y_1, y_2, u_1 \mid u_2 + u_3, u_3)$. -/
theorem dbiAddB_eq_dbiOriB_add {Y : Type*} (V : (ZMod 2 × ZMod 2) → Y → ℝ)
    (y₁ y₂ : Y) (u₁ u₂ u₃ : ZMod 2) :
    dbiAddB V (u₂, u₃) (y₁, y₂, u₁) = dbiOriB V (u₂ + u₃, u₃) (y₁, y₂, u₁) := by
  simp [add_assoc]

/-- Positivity preservation for all nine DBI channel transforms. -/
theorem pos_dbiTransforms {Y : Type*} {V : (ZMod 2 × ZMod 2) → Y → ℝ}
    (hV : ∀ u y, 0 < V u y) (y₁ y₂ : Y) (u₁ u₂ u₃ u₄ : ZMod 2) :
    0 < dbiOriA V (u₁, u₂) (y₁, y₂) ∧
    0 < dbiOriB V (u₂, u₃) (y₁, y₂, u₁) ∧
    0 < dbiOriC V (u₃, u₄) (y₁, y₂, u₁, u₂) ∧
    0 < dbiSwpA V (u₁, u₂) (y₁, y₂) ∧
    0 < dbiSwpB V (u₂, u₃) (y₁, y₂, u₁) ∧
    0 < dbiSwpC V (u₃, u₄) (y₁, y₂, u₁, u₂) ∧
    0 < dbiAddA V (u₁, u₂) (y₁, y₂) ∧
    0 < dbiAddB V (u₂, u₃) (y₁, y₂, u₁) ∧
    0 < dbiAddC V (u₃, u₄) (y₁, y₂, u₁, u₂) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact lt_max_of_lt_left (lt_max_of_lt_left (mul_pos (hV _ _) (hV _ _)))
  · exact lt_max_of_lt_left (mul_pos (hV _ _) (hV _ _))
  · exact mul_pos (hV _ _) (hV _ _)
  · exact lt_max_of_lt_left (lt_max_of_lt_left (mul_pos (hV _ _) (hV _ _)))
  · exact lt_max_of_lt_left (mul_pos (hV _ _) (hV _ _))
  · exact mul_pos (hV _ _) (hV _ _)
  · exact lt_max_of_lt_left (lt_max_of_lt_left (mul_pos (hV _ _) (hV _ _)))
  · exact lt_max_of_lt_left (mul_pos (hV _ _) (hV _ _))
  · exact mul_pos (hV _ _) (hV _ _)

end Papers.arxiv_2601_10808
