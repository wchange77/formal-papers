module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jort van Leenen, Tobias Kappé, "Octopus:
   Practical Equivalence Checking of P4 Packet Parsers", arXiv:2608.01982,
   https://arxiv.org/abs/2608.01982, DOI: https://doi.org/10.1007/978-3-032-32519-8_11. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Computability.DFA
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma

import Mathlib.Algebra.BigOperators.Fin

/-!
# P4 Packet Parser Automata Model and Leap Bisimulations

This module formalizes the syntax, operational semantics, finite-state automaton model, and
bisimulation theory of loop-free/positive-consumption P4 packet parsers in Lean with standard
axioms, following Jort van Leenen and Tobias Kappé, *Octopus: Practical Equivalence Checking of P4
Packet Parsers* (`arXiv:2608.01982`).

A P4 packet parser operates over a finite collection of fixed-width bit-vector header fields
(the *store*), transitioning between states by accumulating input bits in a bounded buffer until
the active state's *operation block* (`extract`, field assignment, and sequential composition) can
be executed, followed by a *transition block* (unconditional jump or ordered `select` pattern
matching) determining the successor state. Because P4 leaves header fields uninitialized at the
start of execution, a parser induces an unpointed deterministic finite automaton over
configurations $\langle q, s, w \rangle$ parameterized by the initial store $s$.

In addition to standard bit-by-bit bisimulations (`IsBisimulation`), we formalize *leap
bisimulations* (`IsLeapBisimulation` and `IsFilteredLeapBisimulation`), in which two configurations
advance simultaneously by $\ell = \min(|\mathrm{op}(q_1)| - |w_1|, |\mathrm{op}(q_2)| - |w_2|)$
bits until at least one parser fills its operation buffer, and prove their soundness and
completeness via the intermediate-prefix closure `leapClosure`.

## Main declarations

- `Papers.«arxiv-2608.01982».sliceBits`, `Papers.«arxiv-2608.01982».bitVecListEquiv`: big-endian
  network bit-slice `v[hi:lo]` on `w`-bit lists, 16-bit byte swap `sliceBits_swap_bytes`, and
  equivalence between length-`n` `Bool` lists and `Fin n → Bool` of cardinality $2^n$.
- `Papers.«arxiv-2608.01982».Store`: typed header stores mapping each `h : H` to a bit-vector of
  width `size h`, with `Store.update`, `storeEquivPi`, `Fintype`, and `card_store`.
- `Papers.«arxiv-2608.01982».Expr`: width-indexed bit-vector store expressions (`const`, `field`,
  `concat`, `slice`) and width-preserving evaluator `Expr.eval`.
- `Papers.«arxiv-2608.01982».OpBlock`: parser operation blocks (`extract`, `assign`, `seq`), total
  extracted width `OpBlock.bitSize`, step evaluator `OpBlock.evalStep`, and full-buffer store
  semantics `OpBlock.eval`.
- `Papers.«arxiv-2608.01982».TransBlock`: parser transition blocks (`goto`, `select`) and ordered
  pattern-matching semantics `evalSelectCases`, `TransBlock.eval`.
- `Papers.«arxiv-2608.01982».DetAutomaton`, `Papers.«arxiv-2608.01982».IsBisimulation`: unpointed
  deterministic automata $\langle C, \delta, F \rangle$, bridge to `DFA`, and characterization of
  language equivalence via bisimulations (`acceptsFrom_eq_iff_exists_bisimulation`).
- `Papers.«arxiv-2608.01982».P4Parser`: P4 packet parser specification, finite configuration space
  `P4Parser.Config` with exact cardinality `P4Parser.card_config`, transition function
  `P4Parser.step`, multi-bit evaluation lemmas, and language `P4Parser.acceptedByAnyStore`.
- `Papers.«arxiv-2608.01982».leapLen`, `Papers.«arxiv-2608.01982».IsLeapBisimulation`,
  `Papers.«arxiv-2608.01982».IsFilteredLeapBisimulation`,
  `Papers.«arxiv-2608.01982».leapClosure`, `Papers.«arxiv-2608.01982».isBisimulation_leapClosure`:
  soundness and completeness of multi-bit leap bisimulations and store-filtered equivalence.

## Source correspondence

- Bit-vector slicing, expressions, operation blocks, and transition blocks: Section 2 (pp. 3–5)
  and Figure 2 (Section 4, p. 8) of `arXiv:2608.01982`.
- Stores, configurations, transition function $\delta$, and uninitialized-store acceptance:
  Section 3 (pp. 5–6) of `arXiv:2608.01982`.
- Deterministic automaton bisimulation and language-equivalence characterization: Section 4,
  Definition 4.1 (p. 6) of `arXiv:2608.01982`.
- Leaps step size $\ell = \min(|\mathrm{op}(q_1)| - n_1, |\mathrm{op}(q_2)| - n_2)$, leap
  bisimulation soundness, and filtered acceptance coherence: Section 4, Algorithm 1 Line 7 and
  leaps discussion (pp. 7–9, citing Doenges et al., *Leapfrog*, Lemma 5.6), and Section 5 (p. 11)
  of `arXiv:2608.01982`.
-/

@[expose] public section

namespace Papers.arxiv_2608_01982

/-! ### 1. Bit-vector slicing and fixed-width bit lists -/

/-- Big-endian P4 bit-vector slice `v[hi:lo]` on a `w`-bit list `v : List Bool`, where bit index
`w - 1` is the most significant bit (head) and bit index `0` is the least significant bit. -/
def sliceBits (w hi lo : ℕ) (v : List Bool) : List Bool :=
  (v.drop (w - 1 - hi)).take (hi - lo + 1)

theorem sliceBits_def (w hi lo : ℕ) (v : List Bool) :
    sliceBits w hi lo v = (v.drop (w - 1 - hi)).take (hi - lo + 1) := rfl

/-- Slicing `[hi:lo]` from a `w`-bit list with `lo ≤ hi < w` produces `hi - lo + 1` bits. -/
@[simp, grind =]
theorem length_sliceBits {w hi lo : ℕ} {v : List Bool} (hv : v.length = w) (hlo : lo ≤ hi)
    (hhi : hi < w) : (sliceBits w hi lo v).length = hi - lo + 1 := by
  simp only [sliceBits, List.length_take, List.length_drop, hv]; omega

/-- Slicing the full range `[w - 1 : 0]` of a nonempty `w`-bit list returns the list unchanged. -/
theorem sliceBits_full {w : ℕ} {v : List Bool} (hv : v.length = w) (hw : 0 < w) :
    sliceBits w (w - 1) 0 v = v := by
  have hdrop : w - 1 - (w - 1) = 0 := by omega
  rw [sliceBits, hdrop, List.drop_zero]
  exact List.take_of_length_le (by omega)

/-- Extracting the high chunk `[m + k - 1 : k]` from `(u ++ v)` of width `m + k` recovers `u`. -/
theorem sliceBits_prefix {m k : ℕ} {u v : List Bool} (hu : u.length = m) (hm : 0 < m) :
    sliceBits (m + k) (m + k - 1) k (u ++ v) = u := by
  subst hu
  have hdrop : u.length + k - 1 - (u.length + k - 1) = 0 := by omega
  have htake : u.length + k - 1 - k + 1 = u.length := by omega
  rw [sliceBits, hdrop, htake, List.drop_zero, List.take_left]

/-- Extracting the low chunk `[k - 1 : 0]` from `(u ++ v)` of width `m + k` recovers `v`. -/
theorem sliceBits_suffix {m k : ℕ} {u v : List Bool} (hu : u.length = m) (hv : v.length = k)
    (hk : 0 < k) : sliceBits (m + k) (k - 1) 0 (u ++ v) = v := by
  subst hu hv
  have hdrop : u.length + v.length - 1 - (v.length - 1) = u.length := by omega
  have htake : v.length - 1 - 0 + 1 = v.length := by omega
  rw [sliceBits, hdrop, htake, List.drop_left, List.take_length]

/-- Concatenating `v[7:0]` with `v[15:8]` on a 16-bit two-byte field swaps its two 8-bit bytes. -/
theorem sliceBits_swap_bytes {hiByte loByte : List Bool} (hhi : hiByte.length = 8)
    (hlo : loByte.length = 8) :
    sliceBits 16 7 0 (hiByte ++ loByte) ++ sliceBits 16 15 8 (hiByte ++ loByte) =
      loByte ++ hiByte := by
  have hlow := sliceBits_suffix (k := 8) hhi hlo (by decide)
  have hhigh := sliceBits_prefix (k := 8) (v := loByte) hhi (by decide)
  simpa using congrArg₂ List.append hlow hhigh

/-- Equivalence between `Bool` lists of fixed length `n` and functions `Fin n → Bool`. -/
def bitVecListEquiv (n : ℕ) : { v : List Bool // v.length = n } ≃ (Fin n → Bool) where
  toFun v i := v.1[i.1]'(by rw [v.2]; exact i.2)
  invFun f := ⟨List.ofFn f, List.length_ofFn⟩
  left_inv v := Subtype.ext <| List.ext_getElem (by simp [v.2]) (fun _ _ _ ↦ by simp)
  right_inv f := funext fun _ ↦ by simp

@[simp, grind =]
theorem bitVecListEquiv_apply {n : ℕ} (v : { v : List Bool // v.length = n }) (i : Fin n) :
    bitVecListEquiv n v i = v.1[i.1]'(by rw [v.2]; exact i.2) := rfl

@[simp, grind =]
theorem bitVecListEquiv_symm_apply_coe {n : ℕ} (f : Fin n → Bool) :
    ((bitVecListEquiv n).symm f).1 = List.ofFn f := rfl

/-- Scoped `Fintype` instance on fixed-length `Bool` lists via `bitVecListEquiv`. -/
scoped instance instFintypeBitVecList (n : ℕ) : Fintype { v : List Bool // v.length = n } :=
  Fintype.ofEquiv (Fin n → Bool) (bitVecListEquiv n).symm

/-- There are $2^n$ bit lists of length `n`. -/
@[simp]
theorem card_bitVecList (n : ℕ) : Fintype.card { v : List Bool // v.length = n } = 2 ^ n := by
  rw [Fintype.card_congr (bitVecListEquiv n)]; simp

/-! ### 2. Header stores -/

/-- A parser store mapping each header identifier `h : H` to a bit-vector of length `size h`. -/
@[ext]
structure Store (H : Type*) (size : H → ℕ) where
  /-- Bit-vector value stored in each header field. -/
  val : H → List Bool
  /-- Width invariant ensuring `val h` has exact length `size h`. -/
  length_val : ∀ h : H, (val h).length = size h

attribute [simp, grind =] Store.length_val

namespace Store

variable {H : Type*} {size : H → ℕ}

/-- Zero-initialized store filling every header field `h` with `size h` `false` bits. -/
def default (H : Type*) (size : H → ℕ) : Store H size where
  val h := List.replicate (size h) false
  length_val h := by simp

@[simp, grind =]
theorem default_val (H : Type*) (size : H → ℕ) (h : H) :
    (Store.default H size).val h = List.replicate (size h) false := rfl

instance instInhabited (H : Type*) (size : H → ℕ) : Inhabited (Store H size) :=
  ⟨Store.default H size⟩

/-- Functional store update setting header field `h` to bit-vector `v` of width `size h`. -/
def update [DecidableEq H] (s : Store H size) (h : H) (v : List Bool)
    (hv : v.length = size h) : Store H size where
  val h' := if h' = h then v else s.val h'
  length_val h' := by
    split_ifs with heq
    · subst heq; exact hv
    · exact s.length_val h'

theorem update_val [DecidableEq H] (s : Store H size) (h : H) (v : List Bool)
    (hv : v.length = size h) (h' : H) :
    (s.update h v hv).val h' = if h' = h then v else s.val h' := rfl

@[simp, grind =]
theorem update_val_self [DecidableEq H] (s : Store H size) (h : H) (v : List Bool)
    (hv : v.length = size h) : (s.update h v hv).val h = v := by simp [update]

@[simp, grind =]
theorem update_val_of_ne [DecidableEq H] (s : Store H size) {h h' : H} (v : List Bool)
    (hv : v.length = size h) (hne : h' ≠ h) : (s.update h v hv).val h' = s.val h' := by
  simp [update, hne]

@[simp, grind =]
theorem update_self [DecidableEq H] (s : Store H size) (h : H)
    (hv : (s.val h).length = size h) : s.update h (s.val h) hv = s := by
  ext h' : 2; by_cases heq : h' = h <;> simp [heq]

@[simp, grind =]
theorem update_update_self [DecidableEq H] (s : Store H size) (h : H) (v₁ v₂ : List Bool)
    (hv₁ : v₁.length = size h) (hv₂ : v₂.length = size h) :
    (s.update h v₁ hv₁).update h v₂ hv₂ = s.update h v₂ hv₂ := by
  ext h' : 2; by_cases heq : h' = h <;> simp [heq]

theorem update_comm [DecidableEq H] (s : Store H size) {h₁ h₂ : H} (hne : h₁ ≠ h₂)
    (v₁ : List Bool) (hv₁ : v₁.length = size h₁) (v₂ : List Bool) (hv₂ : v₂.length = size h₂) :
    (s.update h₁ v₁ hv₁).update h₂ v₂ hv₂ = (s.update h₂ v₂ hv₂).update h₁ v₁ hv₁ := by
  ext h' : 2
  by_cases h'₁ : h' = h₁
  · subst h'₁; simp [hne]
  · by_cases h'₂ : h' = h₂
    · subst h'₂; simp [hne.symm]
    · simp [h'₁, h'₂]

end Store

/-- Equivalence between `Store H size` and `∀ h : H, Fin (size h) → Bool`. -/
def storeEquivPi (H : Type*) (size : H → ℕ) :
    Store H size ≃ (∀ h : H, Fin (size h) → Bool) where
  toFun s h := bitVecListEquiv (size h) ⟨s.val h, s.length_val h⟩
  invFun f := ⟨fun h ↦ ((bitVecListEquiv (size h)).symm (f h)).1,
    fun h ↦ ((bitVecListEquiv (size h)).symm (f h)).2⟩
  left_inv s := by
    ext h : 2
    exact congrArg Subtype.val ((bitVecListEquiv (size h)).symm_apply_apply ⟨s.val h, _⟩)
  right_inv f := funext fun h ↦ (bitVecListEquiv (size h)).apply_symm_apply (f h)

instance Store.instDecidableEq {H : Type*} {size : H → ℕ} [Fintype H] :
    DecidableEq (Store H size) := fun s₁ s₂ ↦
  decidable_of_iff (∀ h : H, s₁.val h = s₂.val h)
    ⟨fun h ↦ Store.ext (funext h), fun h h' ↦ congrFun (congrArg Store.val h) h'⟩

instance Store.instFintype {H : Type*} {size : H → ℕ} [Fintype H] [DecidableEq H] :
    Fintype (Store H size) :=
  Fintype.ofEquiv (∀ h : H, Fin (size h) → Bool) (storeEquivPi H size).symm

/-- The number of stores over a finite header set `H` equals $2^{\sum_{h \in H} |h|}$. -/
@[simp]
theorem card_store {H : Type*} [Fintype H] [DecidableEq H] (size : H → ℕ) :
    Fintype.card (Store H size) = 2 ^ (∑ h : H, size h) := by
  rw [Fintype.card_congr (storeEquivPi H size), Fintype.card_pi]
  simp [Finset.prod_pow_eq_pow_sum]

/-! ### 3. Width-indexed store expressions -/

/-- Width-indexed bit-vector expressions over a store with field widths `size : H → ℕ`. -/
inductive Expr {H : Type*} (size : H → ℕ) : ℕ → Type _ where
  /-- Literal bit-vector constant of width `v.length`. -/
  | const (v : List Bool) : Expr size v.length
  /-- Read header field `h` of width `size h`. -/
  | field (h : H) : Expr size (size h)
  /-- Bit-vector concatenation `e₁ ++ e₂` of widths `w₁` and `w₂`. -/
  | concat {w₁ w₂ : ℕ} (e₁ : Expr size w₁) (e₂ : Expr size w₂) : Expr size (w₁ + w₂)
  /-- Big-endian bit slice `e[hi:lo]` extracting `hi - lo + 1` bits from a `w`-bit expression. -/
  | slice {w : ℕ} (hi lo : ℕ) (hlo : lo ≤ hi) (hhi : hi < w) (e : Expr size w) :
      Expr size (hi - lo + 1)

namespace Expr

variable {H : Type*} {size : H → ℕ}

/-- Evaluates a width-`w` store expression in store `s` to a bit list of length `w`. -/
def eval : {w : ℕ} → Expr size w → Store H size → List Bool
  | _, .const v, _ => v
  | _, .field h, s => s.val h
  | _, .concat e₁ e₂, s => e₁.eval s ++ e₂.eval s
  | _, .slice (w := w') hi lo _ _ e, s => sliceBits w' hi lo (e.eval s)

@[simp, grind =]
theorem eval_const (v : List Bool) (s : Store H size) :
    (Expr.const (size := size) v).eval s = v := rfl

@[simp, grind =]
theorem eval_field (h : H) (s : Store H size) :
    (Expr.field (size := size) h).eval s = s.val h := rfl

@[simp, grind =]
theorem eval_concat {w₁ w₂ : ℕ} (e₁ : Expr size w₁) (e₂ : Expr size w₂) (s : Store H size) :
    (Expr.concat e₁ e₂).eval s = e₁.eval s ++ e₂.eval s := rfl

@[simp, grind =]
theorem eval_slice {w : ℕ} (hi lo : ℕ) (hlo : lo ≤ hi) (hhi : hi < w) (e : Expr size w)
    (s : Store H size) :
    (Expr.slice hi lo hlo hhi e).eval s = sliceBits w hi lo (e.eval s) := rfl

/-- Evaluating a width-`w` expression always yields a bit list of exact length `w`. -/
@[simp, grind =]
theorem length_eval {w : ℕ} (e : Expr size w) (s : Store H size) : (e.eval s).length = w := by
  induction e with
  | const _ => rfl
  | field h => exact s.length_val h
  | concat _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | slice _ _ hlo hhi _ ih => exact length_sliceBits ih hlo hhi

end Expr

/-! ### 4. Parser operation blocks -/

/-- Operation blocks inside a P4 parser state: packet bit extraction into a header field, store
assignment of a width-matched expression, and sequential composition. -/
inductive OpBlock (H : Type*) (size : H → ℕ) : Type _ where
  /-- Extract `size h` bits from the input buffer into header field `h`. -/
  | extract (h : H) : OpBlock H size
  /-- Assign the value of width-`size x` expression `e` to header field `x`. -/
  | assign (x : H) (e : Expr size (size x)) : OpBlock H size
  /-- Sequential composition `p₁; p₂` of two operation blocks. -/
  | seq (p₁ p₂ : OpBlock H size) : OpBlock H size

namespace OpBlock

variable {H : Type*} {size : H → ℕ}

/-- Total number of input bits consumed by an operation block. -/
def bitSize : OpBlock H size → ℕ
  | .extract h => size h
  | .assign _ _ => 0
  | .seq p₁ p₂ => p₁.bitSize + p₂.bitSize

@[simp, grind =]
theorem bitSize_extract (h : H) : (OpBlock.extract (size := size) h).bitSize = size h := rfl

@[simp, grind =]
theorem bitSize_assign (x : H) (e : Expr size (size x)) :
    (OpBlock.assign x e).bitSize = 0 := rfl

@[simp, grind =]
theorem bitSize_seq (p₁ p₂ : OpBlock H size) :
    (OpBlock.seq p₁ p₂).bitSize = p₁.bitSize + p₂.bitSize := rfl

/-- Structural step evaluator bundling the remaining-buffer length invariant. -/
def evalStepAux [DecidableEq H] (p : OpBlock H size) (s : Store H size) (buf : List Bool)
    (hbuf : p.bitSize ≤ buf.length) :
    { res : Store H size × List Bool // res.2.length = buf.length - p.bitSize } :=
  match p with
  | .extract h =>
    ⟨(s.update h (buf.take (size h)) (List.length_take.trans (Nat.min_eq_left hbuf)),
      buf.drop (size h)), List.length_drop⟩
  | .assign x e =>
    ⟨(s.update x (e.eval s) (e.length_eval s), buf), (Nat.sub_zero buf.length).symm⟩
  | .seq p₁ p₂ =>
    let r₁ := evalStepAux p₁ s buf (Nat.le_of_add_right_le hbuf)
    let r₂ := evalStepAux p₂ r₁.1.1 r₁.1.2
      (Nat.le_trans (Nat.le_sub_of_add_le' hbuf) (Nat.le_of_eq r₁.2.symm))
    ⟨r₂.1, r₂.2.trans ((congrArg (· - p₂.bitSize) r₁.2).trans (Nat.sub_sub _ _ _))⟩
termination_by structural p

/-- Executes operation block `p` starting from store `s` and input buffer `buf` containing at least
`p.bitSize` bits, returning the updated store and remaining unconsumed buffer suffix. -/
def evalStep [DecidableEq H] (p : OpBlock H size) (s : Store H size) (buf : List Bool)
    (hbuf : p.bitSize ≤ buf.length) : Store H size × List Bool :=
  (p.evalStepAux s buf hbuf).1

/-- Executing `p` on `buf` leaves `buf.length - p.bitSize` unconsumed bits in the buffer. -/
@[simp, grind =]
theorem length_snd_evalStep [DecidableEq H] (p : OpBlock H size) (s : Store H size)
    (buf : List Bool) (hbuf : p.bitSize ≤ buf.length) :
    (p.evalStep s buf hbuf).2.length = buf.length - p.bitSize :=
  (p.evalStepAux s buf hbuf).2

@[simp, grind =]
theorem evalStep_extract [DecidableEq H] (h : H) (s : Store H size) (buf : List Bool)
    (hbuf : (OpBlock.extract (size := size) h).bitSize ≤ buf.length) :
    (OpBlock.extract h).evalStep s buf hbuf =
      (s.update h (buf.take (size h)) (List.length_take.trans (Nat.min_eq_left hbuf)),
        buf.drop (size h)) := rfl

@[simp, grind =]
theorem evalStep_assign [DecidableEq H] (x : H) (e : Expr size (size x)) (s : Store H size)
    (buf : List Bool) (hbuf : (OpBlock.assign x e).bitSize ≤ buf.length) :
    (OpBlock.assign x e).evalStep s buf hbuf =
      (s.update x (e.eval s) (e.length_eval s), buf) := rfl

@[simp, grind =]
theorem evalStep_seq [DecidableEq H] (p₁ p₂ : OpBlock H size) (s : Store H size) (buf : List Bool)
    (hbuf : (OpBlock.seq p₁ p₂).bitSize ≤ buf.length) :
    (OpBlock.seq p₁ p₂).evalStep s buf hbuf =
      let r₁ := p₁.evalStep s buf (Nat.le_of_add_right_le hbuf)
      p₂.evalStep r₁.1 r₁.2 (by rw [p₁.length_snd_evalStep]; exact Nat.le_sub_of_add_le' hbuf) :=
  rfl

theorem evalStep_congr [DecidableEq H] (p : OpBlock H size) {s₁ s₂ : Store H size}
    {buf₁ buf₂ : List Bool} (hs : s₁ = s₂) (hb : buf₁ = buf₂)
    (h₁ : p.bitSize ≤ buf₁.length) (h₂ : p.bitSize ≤ buf₂.length) :
    p.evalStep s₁ buf₁ h₁ = p.evalStep s₂ buf₂ h₂ := by
  subst hs hb; rfl

/-- The remaining buffer after executing `p` on `buf` is `buf.drop p.bitSize`. -/
theorem snd_evalStep [DecidableEq H] (p : OpBlock H size) (s : Store H size) (buf : List Bool)
    (hbuf : p.bitSize ≤ buf.length) :
    (p.evalStep s buf hbuf).2 = buf.drop p.bitSize := by
  induction p generalizing s buf with
  | extract _ => rfl
  | assign _ _ => simp
  | seq _ _ ih₁ ih₂ => simp only [evalStep_seq, bitSize_seq]; rw [ih₂, ih₁, List.drop_drop]

/-- When `buf` has exact length `p.bitSize`, executing `p` consumes the entire buffer. -/
theorem snd_evalStep_of_length_eq [DecidableEq H] (p : OpBlock H size) (s : Store H size)
    (buf : List Bool) (hbuf : buf.length = p.bitSize) :
    (p.evalStep s buf hbuf.ge).2 = [] := by
  rw [← List.length_eq_zero_iff, length_snd_evalStep, hbuf, Nat.sub_self]

/-- Denotational semantics $\llbracket \mathrm{op}(q) \rrbracket(s, wb)$ of an operation block `p`
on a store `s` and an exact-width bit buffer `buf` of length `p.bitSize`. -/
def eval [DecidableEq H] (p : OpBlock H size) (s : Store H size) (buf : List Bool)
    (hbuf : buf.length = p.bitSize) : Store H size :=
  (p.evalStep s buf hbuf.ge).1

theorem eval_def [DecidableEq H] (p : OpBlock H size) (s : Store H size) (buf : List Bool)
    (hbuf : buf.length = p.bitSize) :
    p.eval s buf hbuf = (p.evalStep s buf hbuf.ge).1 := rfl

theorem eval_congr [DecidableEq H] (p : OpBlock H size) {s₁ s₂ : Store H size}
    {buf₁ buf₂ : List Bool} (hs : s₁ = s₂) (hb : buf₁ = buf₂)
    (h₁ : buf₁.length = p.bitSize) (h₂ : buf₂.length = p.bitSize) :
    p.eval s₁ buf₁ h₁ = p.eval s₂ buf₂ h₂ := by
  subst hs hb; rfl

@[simp, grind =]
theorem eval_extract [DecidableEq H] (h : H) (s : Store H size) (buf : List Bool)
    (hbuf : buf.length = (OpBlock.extract (size := size) h).bitSize) :
    (OpBlock.extract h).eval s buf hbuf = s.update h buf hbuf := by
  have hbuf' : buf.length ≤ size h := hbuf.le
  rw [eval_def, evalStep_extract]
  ext h' : 2
  dsimp only [Store.update]
  rw [List.take_of_length_le hbuf']

@[simp, grind =]
theorem eval_assign [DecidableEq H] (x : H) (e : Expr size (size x)) (s : Store H size)
    (buf : List Bool) (hbuf : buf.length = (OpBlock.assign x e).bitSize) :
    (OpBlock.assign x e).eval s buf hbuf = s.update x (e.eval s) (e.length_eval s) := rfl

/-- Executing `p` on `u ++ v` where `u.length = p.bitSize` produces `(p.eval s u hu, v)`. -/
theorem evalStep_append [DecidableEq H] (p : OpBlock H size) (s : Store H size)
    {u : List Bool} (hu : u.length = p.bitSize) (v : List Bool) :
    p.evalStep s (u ++ v) (by simp [hu]) = (p.eval s u hu, v) := by
  induction p generalizing s u v with
  | extract h =>
    have hu' : u.length = size h := hu
    have htake : (u ++ v).take (size h) = u := by simp [← hu']
    have hdrop : (u ++ v).drop (size h) = v := by simp [← hu']
    rw [evalStep_extract, eval_extract]
    ext : 1
    · ext h' : 2; dsimp only [Store.update]; rw [htake]
    · exact hdrop
  | assign _ _ =>
    rcases List.length_eq_zero_iff.mp hu with rfl; rfl
  | seq p₁ p₂ ih₁ ih₂ =>
    have hu' : u.length = p₁.bitSize + p₂.bitSize := hu
    have hlen₁ : (u.take p₁.bitSize).length = p₁.bitSize := by simp [hu']
    have hlen₂ : (u.drop p₁.bitSize).length = p₂.bitSize := by simp [hu']
    have hsplit : u ++ v = u.take p₁.bitSize ++ (u.drop p₁.bitSize ++ v) := by
      rw [← List.append_assoc, List.take_append_drop]
    have hbuflen : (p₁.seq p₂).bitSize ≤
        (u.take p₁.bitSize ++ (u.drop p₁.bitSize ++ v)).length := by
      rw [← hsplit]; simp [hu']
    rw [evalStep_congr (p₁.seq p₂) rfl hsplit _ hbuflen, evalStep_seq]
    dsimp only
    have hr₁ := ih₁ s hlen₁ (u.drop p₁.bitSize ++ v)
    rw [evalStep_congr p₂ (congrArg Prod.fst hr₁) (congrArg Prod.snd hr₁) _
      (by simp [hlen₂]), ih₂ _ hlen₂ v]
    ext : 1
    · dsimp only
      have husplit : u = u.take p₁.bitSize ++ u.drop p₁.bitSize := (List.take_append_drop _ _).symm
      have hul : (p₁.seq p₂).bitSize ≤ (u.take p₁.bitSize ++ u.drop p₁.bitSize).length := by
        rw [← husplit]; exact hu.ge
      rw [eval_def (p₁.seq p₂), evalStep_congr (p₁.seq p₂) rfl husplit _ hul, evalStep_seq]
      dsimp only
      have hr₁' := ih₁ s hlen₁ (u.drop p₁.bitSize)
      rw [evalStep_congr p₂ (congrArg Prod.fst hr₁') (congrArg Prod.snd hr₁') _ hlen₂.ge]
      rfl
    · rfl

/-- Sequential operation block evaluation splits a full buffer into its `p₁.bitSize` prefix and
`p₂.bitSize` suffix. -/
theorem eval_seq [DecidableEq H] (p₁ p₂ : OpBlock H size) (s : Store H size) (buf : List Bool)
    (hbuf : buf.length = (OpBlock.seq p₁ p₂).bitSize) :
    (OpBlock.seq p₁ p₂).eval s buf hbuf =
      p₂.eval (p₁.eval s (buf.take p₁.bitSize) (by simp [hbuf]))
        (buf.drop p₁.bitSize) (by simp [hbuf]) := by
  have hbuf' : buf.length = p₁.bitSize + p₂.bitSize := hbuf
  have hlen₁ : (buf.take p₁.bitSize).length = p₁.bitSize := by simp [hbuf']
  have hlen₂ : (buf.drop p₁.bitSize).length = p₂.bitSize := by simp [hbuf']
  have hsplit : buf = buf.take p₁.bitSize ++ buf.drop p₁.bitSize :=
    (List.take_append_drop _ _).symm
  have hbuflen : (p₁.seq p₂).bitSize ≤ (buf.take p₁.bitSize ++ buf.drop p₁.bitSize).length := by
    rw [← hsplit]; exact hbuf.ge
  rw [eval_def, evalStep_congr (p₁.seq p₂) rfl hsplit _ hbuflen, evalStep_seq]
  dsimp only
  have hr₁ := evalStep_append p₁ s hlen₁ (buf.drop p₁.bitSize)
  rw [evalStep_congr p₂ (congrArg Prod.fst hr₁) (congrArg Prod.snd hr₁) _ hlen₂.ge]
  rfl

/-- Evaluating `p₁.seq p₂` on `u₁ ++ u₂` with matched bit widths composes `p₁.eval` and
`p₂.eval`. -/
theorem eval_seq_append [DecidableEq H] (p₁ p₂ : OpBlock H size) (s : Store H size)
    {u₁ u₂ : List Bool} (hu₁ : u₁.length = p₁.bitSize) (hu₂ : u₂.length = p₂.bitSize) :
    (OpBlock.seq p₁ p₂).eval s (u₁ ++ u₂) (by simp [hu₁, hu₂]) =
      p₂.eval (p₁.eval s u₁ hu₁) u₂ hu₂ := by
  rw [eval_seq]
  have htake : (u₁ ++ u₂).take p₁.bitSize = u₁ := by simp [← hu₁]
  have hdrop : (u₁ ++ u₂).drop p₁.bitSize = u₂ := by simp [← hu₁]
  exact eval_congr p₂ (eval_congr p₁ rfl htake _ hu₁) hdrop _ hu₂

end OpBlock

/-! ### 5. Parser transition blocks -/

/-- Transition blocks ending a non-terminal P4 parser state: either an unconditional jump or an
ordered `select` switch over a store expression with a catch-all `_` default target. -/
inductive TransBlock (H : Type*) (size : H → ℕ) (Q : Type*) : Type _ where
  /-- Unconditional jump `transition target;`. -/
  | goto (target : Q) : TransBlock H size Q
  /-- Ordered pattern-match `transition select(scrutinee) { pat_i: q_i; _: defaultTarget; }`. -/
  | select {w : ℕ} (scrutinee : Expr size w)
      (cases : List ({ pat : List Bool // pat.length = w } × Q))
      (defaultTarget : Q) : TransBlock H size Q

/-- Evaluates an ordered list of exact-match bit-vector `select` cases against `val`, returning the
target state of the first matching pattern `pat.1 = val` or `defaultTarget` if none matches. -/
def evalSelectCases {w : ℕ} {Q : Type*} (val : List Bool) :
    List ({ pat : List Bool // pat.length = w } × Q) → Q → Q
  | [], defaultTarget => defaultTarget
  | (pat, q) :: rest, defaultTarget =>
      if pat.1 = val then q else evalSelectCases val rest defaultTarget

@[simp, grind =]
theorem evalSelectCases_nil {w : ℕ} {Q : Type*} (val : List Bool) (defaultTarget : Q) :
    evalSelectCases (w := w) val [] defaultTarget = defaultTarget := rfl

@[simp, grind =]
theorem evalSelectCases_cons {w : ℕ} {Q : Type*} (val : List Bool)
    (pat : { pat : List Bool // pat.length = w }) (q : Q)
    (rest : List ({ pat : List Bool // pat.length = w } × Q)) (defaultTarget : Q) :
    evalSelectCases val ((pat, q) :: rest) defaultTarget =
      if pat.1 = val then q else evalSelectCases val rest defaultTarget := rfl

namespace TransBlock

variable {H : Type*} {size : H → ℕ} {Q : Type*}

/-- Denotational semantics $\llbracket \mathrm{tz}(q) \rrbracket(s')$ determining the next parser
state from the updated store `s`. -/
def eval : TransBlock H size Q → Store H size → Q
  | .goto target, _ => target
  | .select scrutinee cases defaultTarget, s =>
      evalSelectCases (scrutinee.eval s) cases defaultTarget

@[simp, grind =]
theorem eval_goto (target : Q) (s : Store H size) :
    (TransBlock.goto (H := H) (size := size) target).eval s = target := rfl

@[simp, grind =]
theorem eval_select {w : ℕ} (scrutinee : Expr size w)
    (cases : List ({ pat : List Bool // pat.length = w } × Q)) (defaultTarget : Q)
    (s : Store H size) :
    (TransBlock.select scrutinee cases defaultTarget).eval s =
      evalSelectCases (scrutinee.eval s) cases defaultTarget := rfl

end TransBlock

/-! ### 6. Unpointed deterministic automata and bisimulations -/

/-- An unpointed deterministic automaton $\langle C, \delta, F \rangle$ over alphabet `α` and
configuration space `C`, without a distinguished initial state. -/
@[ext]
structure DetAutomaton (α C : Type*) where
  /-- Deterministic one-symbol transition function $\delta : C \times \alpha \to C$. -/
  step : C → α → C
  /-- Set of accepting configurations $F \subseteq C$. -/
  accept : Set C

namespace DetAutomaton

variable {α C : Type*}

/-- Evaluates `A` from starting configuration `c` along input word `w`. -/
def evalFrom (A : DetAutomaton α C) (c : C) (w : List α) : C := List.foldl A.step c w

/-- Language of words accepted by `A` when execution starts from configuration `c`. -/
def acceptsFrom (A : DetAutomaton α C) (c : C) : Language α := { w | A.evalFrom c w ∈ A.accept }

/-- Equips `A` with initial configuration `c₀` to form a pointed `DFA α C`. -/
def toDFA (A : DetAutomaton α C) (c₀ : C) : DFA α C := ⟨A.step, c₀, A.accept⟩

@[simp, grind =] theorem toDFA_step (A : DetAutomaton α C) (c₀ : C) :
    (A.toDFA c₀).step = A.step := rfl

@[simp, grind =] theorem toDFA_start (A : DetAutomaton α C) (c₀ : C) :
    (A.toDFA c₀).start = c₀ := rfl

@[simp, grind =] theorem toDFA_accept (A : DetAutomaton α C) (c₀ : C) :
    (A.toDFA c₀).accept = A.accept := rfl

@[simp, grind =] theorem toDFA_evalFrom (A : DetAutomaton α C) (c₀ c : C) (w : List α) :
    (A.toDFA c₀).evalFrom c w = A.evalFrom c w := rfl

@[simp, grind =] theorem toDFA_acceptsFrom (A : DetAutomaton α C) (c₀ c : C) :
    (A.toDFA c₀).acceptsFrom c = A.acceptsFrom c := rfl

@[simp, grind =] theorem toDFA_accepts (A : DetAutomaton α C) (c₀ : C) :
    (A.toDFA c₀).accepts = A.acceptsFrom c₀ := rfl

@[simp, grind =] theorem evalFrom_nil (A : DetAutomaton α C) (c : C) :
    A.evalFrom c [] = c := rfl

@[simp, grind =] theorem evalFrom_cons (A : DetAutomaton α C) (c : C) (a : α) (w : List α) :
    A.evalFrom c (a :: w) = A.evalFrom (A.step c a) w := rfl

theorem evalFrom_singleton (A : DetAutomaton α C) (c : C) (a : α) :
    A.evalFrom c [a] = A.step c a := rfl

@[simp, grind =] theorem evalFrom_append (A : DetAutomaton α C) (c : C) (u v : List α) :
    A.evalFrom c (u ++ v) = A.evalFrom (A.evalFrom c u) v := List.foldl_append

@[simp, grind =] theorem mem_acceptsFrom_iff (A : DetAutomaton α C) (c : C) (w : List α) :
    w ∈ A.acceptsFrom c ↔ A.evalFrom c w ∈ A.accept := Iff.rfl

end DetAutomaton

/-- A relation `R : C₁ → C₂ → Prop` is a bisimulation between unpointed deterministic automata
`A₁` and `A₂` if related configurations agree on membership in `accept` and remain related under
every single-symbol transition. -/
def IsBisimulation {α C₁ C₂ : Type*} (A₁ : DetAutomaton α C₁) (A₂ : DetAutomaton α C₂)
    (R : C₁ → C₂ → Prop) : Prop :=
  ∀ c₁ c₂, R c₁ c₂ →
    (c₁ ∈ A₁.accept ↔ c₂ ∈ A₂.accept) ∧ ∀ a : α, R (A₁.step c₁ a) (A₂.step c₂ a)

theorem isBisimulation_def {α C₁ C₂ : Type*} (A₁ : DetAutomaton α C₁) (A₂ : DetAutomaton α C₂)
    (R : C₁ → C₂ → Prop) :
    IsBisimulation A₁ A₂ R =
      (∀ c₁ c₂, R c₁ c₂ →
        (c₁ ∈ A₁.accept ↔ c₂ ∈ A₂.accept) ∧ ∀ a : α, R (A₁.step c₁ a) (A₂.step c₂ a)) := rfl

theorem isBisimulation_iff {α C₁ C₂ : Type*} {A₁ : DetAutomaton α C₁} {A₂ : DetAutomaton α C₂}
    {R : C₁ → C₂ → Prop} :
    IsBisimulation A₁ A₂ R ↔
      ∀ c₁ c₂, R c₁ c₂ →
        (c₁ ∈ A₁.accept ↔ c₂ ∈ A₂.accept) ∧ ∀ a : α, R (A₁.step c₁ a) (A₂.step c₂ a) := Iff.rfl

namespace IsBisimulation

variable {α C C₁ C₂ C₃ : Type*}
variable {A : DetAutomaton α C} {A₁ : DetAutomaton α C₁} {A₂ : DetAutomaton α C₂}
  {A₃ : DetAutomaton α C₃} {R : C₁ → C₂ → Prop}

theorem accept_iff (hR : IsBisimulation A₁ A₂ R) {c₁ : C₁} {c₂ : C₂} (hc : R c₁ c₂) :
    c₁ ∈ A₁.accept ↔ c₂ ∈ A₂.accept := (hR c₁ c₂ hc).1

theorem step (hR : IsBisimulation A₁ A₂ R) {c₁ : C₁} {c₂ : C₂} (hc : R c₁ c₂) (a : α) :
    R (A₁.step c₁ a) (A₂.step c₂ a) := (hR c₁ c₂ hc).2 a

theorem refl (A : DetAutomaton α C) : IsBisimulation A A Eq := by
  intro c₁ c₂ h; subst h; exact ⟨Iff.rfl, fun _ ↦ rfl⟩

theorem symm (hR : IsBisimulation A₁ A₂ R) : IsBisimulation A₂ A₁ (fun c₂ c₁ ↦ R c₁ c₂) :=
  fun c₂ c₁ hc ↦ ⟨(hR c₁ c₂ hc).1.symm, fun a ↦ (hR c₁ c₂ hc).2 a⟩

theorem comp {R₁₂ : C₁ → C₂ → Prop} {R₂₃ : C₂ → C₃ → Prop}
    (h₁₂ : IsBisimulation A₁ A₂ R₁₂) (h₂₃ : IsBisimulation A₂ A₃ R₂₃) :
    IsBisimulation A₁ A₃ (fun c₁ c₃ ↦ ∃ c₂, R₁₂ c₁ c₂ ∧ R₂₃ c₂ c₃) := by
  rintro c₁ c₃ ⟨c₂, h₁, h₂⟩
  exact ⟨(h₁₂.accept_iff h₁).trans (h₂₃.accept_iff h₂),
    fun a ↦ ⟨A₂.step c₂ a, h₁₂.step h₁ a, h₂₃.step h₂ a⟩⟩

/-- Bisimilarity is preserved along arbitrary finite input words. -/
theorem evalFrom_rel (hR : IsBisimulation A₁ A₂ R) {c₁ : C₁} {c₂ : C₂} (hc : R c₁ c₂)
    (w : List α) : R (A₁.evalFrom c₁ w) (A₂.evalFrom c₂ w) := by
  induction w generalizing c₁ c₂ with
  | nil => exact hc
  | cons a _ ih => exact ih (hR.step hc a)

/-- Configurations related by a bisimulation accept the exact same language. -/
theorem acceptsFrom_eq (hR : IsBisimulation A₁ A₂ R) {c₁ : C₁} {c₂ : C₂} (hc : R c₁ c₂) :
    A₁.acceptsFrom c₁ = A₂.acceptsFrom c₂ :=
  Language.ext fun w ↦ hR.accept_iff (hR.evalFrom_rel hc w)

end IsBisimulation

/-- Language equality `(fun c₁ c₂ ↦ A₁.acceptsFrom c₁ = A₂.acceptsFrom c₂)` is the largest
bisimulation between `A₁` and `A₂`. -/
theorem isBisimulation_acceptsFromEq {α C₁ C₂ : Type*} (A₁ : DetAutomaton α C₁)
    (A₂ : DetAutomaton α C₂) :
    IsBisimulation A₁ A₂ (fun c₁ c₂ ↦ A₁.acceptsFrom c₁ = A₂.acceptsFrom c₂) := by
  intro c₁ c₂ hlang
  refine ⟨?_, fun a ↦ Language.ext fun w ↦ ?_⟩
  · have hnil : ([] : List α) ∈ A₁.acceptsFrom c₁ ↔ ([] : List α) ∈ A₂.acceptsFrom c₂ := by
      rw [hlang]
    simpa using hnil
  · have hcons : (a :: w) ∈ A₁.acceptsFrom c₁ ↔ (a :: w) ∈ A₂.acceptsFrom c₂ := by rw [hlang]
    simpa using hcons

/-- Two configurations in deterministic automata accept the same language if and only if they are
related by some bisimulation. -/
theorem acceptsFrom_eq_iff_exists_bisimulation {α C₁ C₂ : Type*} (A₁ : DetAutomaton α C₁)
    (A₂ : DetAutomaton α C₂) (c₁ : C₁) (c₂ : C₂) :
    A₁.acceptsFrom c₁ = A₂.acceptsFrom c₂ ↔
      ∃ R : C₁ → C₂ → Prop, IsBisimulation A₁ A₂ R ∧ R c₁ c₂ :=
  ⟨fun h ↦ ⟨_, isBisimulation_acceptsFromEq A₁ A₂, h⟩, fun ⟨_, hR, hc⟩ ↦ hR.acceptsFrom_eq hc⟩

/-- Pointed `DFA` views of unpointed deterministic automata accept the same language if and only
if their initial configurations are related by a bisimulation. -/
theorem toDFA_accepts_eq_iff_exists_bisimulation {α C₁ C₂ : Type*} (A₁ : DetAutomaton α C₁)
    (A₂ : DetAutomaton α C₂) (c₁ : C₁) (c₂ : C₂) :
    (A₁.toDFA c₁).accepts = (A₂.toDFA c₂).accepts ↔
      ∃ R : C₁ → C₂ → Prop, IsBisimulation A₁ A₂ R ∧ R c₁ c₂ := by
  simp [acceptsFrom_eq_iff_exists_bisimulation]

/-! ### 7. P4 packet parser automata -/

/-- A finite-state P4 packet parser within the loop-free/positive-consumption fragment: finite sets
of header fields `Header` (with positive bit widths `headerSize`) and states `State` (with distinct
`start`, `accept`, and `reject` states), where every non-terminal state carries an operation block
`op` consuming at least one input bit and a transition block `tz`. -/
structure P4Parser where
  /-- Finite type of header field identifiers. -/
  Header : Type
  /-- Finite type of control states. -/
  State : Type
  [instFintypeHeader : Fintype Header]
  [instDecidableEqHeader : DecidableEq Header]
  [instFintypeState : Fintype State]
  [instDecidableEqState : DecidableEq State]
  /-- Bit width $|h| \in \mathbb{N}^+$ of each header field `h`. -/
  headerSize : Header → ℕ
  /-- Every header field has positive bit width. -/
  headerSize_pos : ∀ h : Header, 0 < headerSize h
  /-- Initial parser state $\mathsf{start}$. -/
  start : State
  /-- Accepting terminal state $\mathsf{accept}$. -/
  accept : State
  /-- Rejecting terminal state $\mathsf{reject}$. -/
  reject : State
  /-- $\mathsf{start} \neq \mathsf{accept}$. -/
  start_ne_accept : start ≠ accept
  /-- $\mathsf{start} \neq \mathsf{reject}$. -/
  start_ne_reject : start ≠ reject
  /-- $\mathsf{accept} \neq \mathsf{reject}$. -/
  accept_ne_reject : accept ≠ reject
  /-- Operation block $\mathrm{op}(q)$ attached to each non-terminal state `q`. -/
  op : (q : State) → q ≠ accept ∧ q ≠ reject → OpBlock Header headerSize
  /-- Every non-terminal operation block consumes at least one bit of input. -/
  op_bitSize_pos : ∀ (q : State) (hq : q ≠ accept ∧ q ≠ reject), 0 < (op q hq).bitSize
  /-- Transition block $\mathrm{tz}(q)$ attached to each non-terminal state `q`. -/
  tz : (q : State) → q ≠ accept ∧ q ≠ reject → TransBlock Header headerSize State

attribute [scoped instance]
  P4Parser.instFintypeHeader P4Parser.instDecidableEqHeader
  P4Parser.instFintypeState P4Parser.instDecidableEqState

private theorem sum_two_pow_fin (m : ℕ) : (∑ i : Fin m, 2 ^ (i : ℕ)) = 2 ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last, ih]
    have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
    omega

namespace P4Parser

/-- Predicate asserting that parser state `q` is neither `accept` nor `reject`. -/
def IsNonTerminal (P : P4Parser) (q : P.State) : Prop := q ≠ P.accept ∧ q ≠ P.reject

theorem isNonTerminal_def (P : P4Parser) (q : P.State) :
    P.IsNonTerminal q = (q ≠ P.accept ∧ q ≠ P.reject) := rfl

theorem isNonTerminal_iff (P : P4Parser) (q : P.State) :
    P.IsNonTerminal q ↔ q ≠ P.accept ∧ q ≠ P.reject := Iff.rfl

instance instDecidableIsNonTerminal (P : P4Parser) (q : P.State) : Decidable (P.IsNonTerminal q) :=
  inferInstanceAs (Decidable (q ≠ P.accept ∧ q ≠ P.reject))

theorem start_isNonTerminal (P : P4Parser) : P.IsNonTerminal P.start :=
  ⟨P.start_ne_accept, P.start_ne_reject⟩

@[simp] theorem not_isNonTerminal_accept (P : P4Parser) : ¬ P.IsNonTerminal P.accept :=
  fun h ↦ h.1 rfl

@[simp] theorem not_isNonTerminal_reject (P : P4Parser) : ¬ P.IsNonTerminal P.reject :=
  fun h ↦ h.2 rfl

theorem not_isNonTerminal_iff (P : P4Parser) (q : P.State) :
    ¬ P.IsNonTerminal q ↔ q = P.accept ∨ q = P.reject := by
  unfold IsNonTerminal
  by_cases ha : q = P.accept
  · simp [ha]
  · by_cases hr : q = P.reject <;> simp [ha, hr]

/-- Buffer capacity $|\mathrm{op}(q)|$ of state `q`: equals `(P.op q hq).bitSize` on non-terminal
states and `1` on terminal states `accept` and `reject`. -/
def bufCap (P : P4Parser) (q : P.State) : ℕ :=
  if hq : q ≠ P.accept ∧ q ≠ P.reject then (P.op q hq).bitSize else 1

theorem bufCap_pos (P : P4Parser) (q : P.State) : 0 < P.bufCap q := by
  unfold bufCap; split_ifs with hq
  · exact P.op_bitSize_pos q hq
  · exact Nat.zero_lt_one

@[simp, grind =] theorem bufCap_accept (P : P4Parser) : P.bufCap P.accept = 1 := by simp [bufCap]

@[simp, grind =] theorem bufCap_reject (P : P4Parser) : P.bufCap P.reject = 1 := by simp [bufCap]

theorem bufCap_of_nonTerminal (P : P4Parser) {q : P.State} (hq : q ≠ P.accept ∧ q ≠ P.reject) :
    P.bufCap q = (P.op q hq).bitSize := by simp [bufCap, hq]

theorem bufCap_of_terminal (P : P4Parser) {q : P.State} (hterm : q = P.accept ∨ q = P.reject) :
    P.bufCap q = 1 := by rcases hterm with rfl | rfl <;> simp

/-- A concrete configuration $\langle q, s, w \rangle$ of parser `P`, consisting of a state
`state`, a store `store`, and a buffered input bit-vector `buf` of length `< P.bufCap state`. -/
@[ext]
structure Config (P : P4Parser) where
  /-- Current control state $q \in Q$. -/
  state : P.State
  /-- Current header store $s \in St$. -/
  store : Store P.Header P.headerSize
  /-- Accumulated input bits $w \in \{0, 1\}^*$ awaiting execution of $\mathrm{op}(q)$. -/
  buf : List Bool
  /-- Strict buffer-length bound $|w| < |\mathrm{op}(q)|$. -/
  buf_lt : buf.length < P.bufCap state

/-- Terminal configurations (`accept` or `reject`) necessarily have an empty bit buffer. -/
theorem Config.buf_eq_nil_of_terminal {P : P4Parser} (c : P.Config)
    (hterm : c.state = P.accept ∨ c.state = P.reject) : c.buf = [] := by
  have hlt : c.buf.length < 1 := by simpa [P.bufCap_of_terminal hterm] using c.buf_lt
  exact List.length_eq_zero_iff.mp (Nat.lt_one_iff.mp hlt)

/-- Equivalence decomposing `P.Config` into state `q`, store `s`, buffer length
`i : Fin (P.bufCap q)`, and bit list of length `i`. -/
def configEquivSigma (P : P4Parser) :
    P.Config ≃
      ((q : P.State) × Store P.Header P.headerSize ×
        (i : Fin (P.bufCap q)) × { w : List Bool // w.length = i.1 }) where
  toFun c := ⟨c.state, (c.store, ⟨⟨c.buf.length, c.buf_lt⟩, ⟨c.buf, rfl⟩⟩)⟩
  invFun x := ⟨x.1, x.2.1, x.2.2.2.1, by rw [x.2.2.2.2]; exact x.2.2.1.2⟩
  left_inv c := by ext <;> rfl
  right_inv := by rintro ⟨q, s, ⟨i, hi⟩, ⟨w, hw⟩⟩; dsimp only at hw; subst hw; rfl

instance Config.instDecidableEq (P : P4Parser) : DecidableEq P.Config := fun c₁ c₂ ↦
  decidable_of_iff (c₁.state = c₂.state ∧ c₁.store = c₂.store ∧ c₁.buf = c₂.buf)
    ⟨fun ⟨h₁, h₂, h₃⟩ ↦ Config.ext h₁ h₂ h₃, fun h ↦ ⟨congrArg _ h, congrArg _ h, congrArg _ h⟩⟩

instance Config.instFintype (P : P4Parser) : Fintype P.Config :=
  Fintype.ofEquiv _ P.configEquivSigma.symm

/-- Exact cardinality of the finite configuration space of `P`:
$|C| = \bigl(\sum_{q \in Q} (2^{\mathrm{bufCap}(q)} - 1)\bigr) \cdot 2^{\sum_{h \in H} |h|}$. -/
theorem card_config (P : P4Parser) :
    Fintype.card P.Config =
      (∑ q : P.State, (2 ^ P.bufCap q - 1)) * 2 ^ (∑ h : P.Header, P.headerSize h) := by
  rw [Fintype.card_congr P.configEquivSigma, Fintype.card_sigma]
  simp only [Fintype.card_prod, Fintype.card_sigma, card_bitVecList, card_store, sum_two_pow_fin]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Nat.mul_comm _ _

/-- Single-bit transition function $\delta(\langle q, s, w \rangle, b)$ of a P4 parser. -/
def step (P : P4Parser) (c : P.Config) (b : Bool) : P.Config :=
  if hq : c.state ≠ P.accept ∧ c.state ≠ P.reject then
    if hlt : (c.buf ++ [b]).length < (P.op c.state hq).bitSize then
      ⟨c.state, c.store, c.buf ++ [b], by rwa [P.bufCap_of_nonTerminal hq]⟩
    else
      let s' := (P.op c.state hq).eval c.store (c.buf ++ [b]) (by
        have hcap := c.buf_lt; rw [P.bufCap_of_nonTerminal hq] at hcap
        simp only [List.length_append, List.length_singleton] at hlt ⊢; omega)
      ⟨(P.tz c.state hq).eval s', s', [], P.bufCap_pos _⟩
  else
    ⟨P.reject, c.store, [], by simp⟩

theorem step_of_terminal (P : P4Parser) (c : P.Config) (b : Bool)
    (hterm : c.state = P.accept ∨ c.state = P.reject) :
    P.step c b = ⟨P.reject, c.store, [], by simp⟩ := by
  have hnot : ¬ (c.state ≠ P.accept ∧ c.state ≠ P.reject) :=
    (P.not_isNonTerminal_iff c.state).mpr hterm
  rw [step, dite_eq_right_of_eq_false (eq_false hnot)]

@[simp, grind =] theorem step_of_accept (P : P4Parser) (c : P.Config) (b : Bool)
    (h : c.state = P.accept) : P.step c b = ⟨P.reject, c.store, [], by simp⟩ :=
  P.step_of_terminal c b (Or.inl h)

@[simp, grind =] theorem step_of_reject (P : P4Parser) (c : P.Config) (b : Bool)
    (h : c.state = P.reject) : P.step c b = ⟨P.reject, c.store, [], by simp⟩ :=
  P.step_of_terminal c b (Or.inr h)

theorem step_of_lt (P : P4Parser) (c : P.Config) (b : Bool)
    (hq : c.state ≠ P.accept ∧ c.state ≠ P.reject)
    (hlt : (c.buf ++ [b]).length < (P.op c.state hq).bitSize) :
    P.step c b = ⟨c.state, c.store, c.buf ++ [b], by rwa [P.bufCap_of_nonTerminal hq]⟩ := by
  rw [step, dite_eq_left_of_eq_true (eq_true hq), dite_eq_left_of_eq_true (eq_true hlt)]

theorem step_of_eq (P : P4Parser) (c : P.Config) (b : Bool)
    (hq : c.state ≠ P.accept ∧ c.state ≠ P.reject)
    (heq : (c.buf ++ [b]).length = (P.op c.state hq).bitSize) :
    P.step c b =
      let s' := (P.op c.state hq).eval c.store (c.buf ++ [b]) heq
      ⟨(P.tz c.state hq).eval s', s', [], P.bufCap_pos _⟩ := by
  have hnotlt : ¬ (c.buf ++ [b]).length < (P.op c.state hq).bitSize := by omega
  rw [step, dite_eq_left_of_eq_true (eq_true hq), dite_eq_right_of_eq_false (eq_false hnotlt)]

/-- Accepting configuration set $F = \{ \langle \mathsf{accept}, s, \epsilon \rangle \mid s \in St
\}$ of parser `P`. -/
def acceptConfigs (P : P4Parser) : Set P.Config := { c | c.state = P.accept ∧ c.buf = [] }

@[simp, grind =] theorem mem_acceptConfigs_iff (P : P4Parser) (c : P.Config) :
    c ∈ P.acceptConfigs ↔ c.state = P.accept :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, c.buf_eq_nil_of_terminal (Or.inl h)⟩⟩

/-- Store-filtered accepting configurations refining `acceptConfigs` by `filter` on the store. -/
def filteredAcceptConfigs (P : P4Parser) (filter : Store P.Header P.headerSize → Prop) :
    Set P.Config :=
  { c | c.state = P.accept ∧ c.buf = [] ∧ filter c.store }

@[simp, grind =] theorem mem_filteredAcceptConfigs_iff (P : P4Parser)
    (filter : Store P.Header P.headerSize → Prop) (c : P.Config) :
    c ∈ P.filteredAcceptConfigs filter ↔ c.state = P.accept ∧ filter c.store :=
  ⟨fun ⟨h₁, _, h₃⟩ ↦ ⟨h₁, h₃⟩, fun ⟨h₁, h₃⟩ ↦ ⟨h₁, c.buf_eq_nil_of_terminal (Or.inl h₁), h₃⟩⟩

theorem buf_eq_nil_of_mem_filteredAcceptConfigs (P : P4Parser)
    (filter : Store P.Header P.headerSize → Prop) {c : P.Config}
    (hc : c ∈ P.filteredAcceptConfigs filter) : c.buf = [] := hc.2.1

/-- Unpointed deterministic automaton $\langle C, \delta, F \rangle$ associated with `P`. -/
def toDetAutomaton (P : P4Parser) : DetAutomaton Bool P.Config := ⟨P.step, P.acceptConfigs⟩

/-- Unpointed deterministic automaton sharing `P.step` with a custom acceptance set `acc`. -/
def toDetAutomatonWith (P : P4Parser) (acc : Set P.Config) : DetAutomaton Bool P.Config :=
  ⟨P.step, acc⟩

@[simp, grind =] theorem toDetAutomaton_step (P : P4Parser) : P.toDetAutomaton.step = P.step := rfl

@[simp, grind =] theorem toDetAutomaton_accept (P : P4Parser) :
    P.toDetAutomaton.accept = P.acceptConfigs := rfl

@[simp, grind =] theorem toDetAutomatonWith_step (P : P4Parser) (acc : Set P.Config) :
    (P.toDetAutomatonWith acc).step = P.step := rfl

@[simp, grind =] theorem toDetAutomatonWith_accept (P : P4Parser) (acc : Set P.Config) :
    (P.toDetAutomatonWith acc).accept = acc := rfl

@[simp, grind =] theorem toDetAutomatonWith_evalFrom (P : P4Parser) (acc : Set P.Config)
    (c : P.Config) (w : List Bool) :
    (P.toDetAutomatonWith acc).evalFrom c w = P.toDetAutomaton.evalFrom c w := rfl

/-- Initial configuration $\langle \mathsf{start}, s, \epsilon \rangle$ for initial store `s`. -/
def initConfig (P : P4Parser) (s : Store P.Header P.headerSize) : P.Config :=
  ⟨P.start, s, [], P.bufCap_pos P.start⟩

@[simp, grind =] theorem initConfig_state (P : P4Parser) (s : Store P.Header P.headerSize) :
    (P.initConfig s).state = P.start := rfl

@[simp, grind =] theorem initConfig_store (P : P4Parser) (s : Store P.Header P.headerSize) :
    (P.initConfig s).store = s := rfl

@[simp, grind =] theorem initConfig_buf (P : P4Parser) (s : Store P.Header P.headerSize) :
    (P.initConfig s).buf = [] := rfl

/-- Pointed `DFA` obtained from `P` by fixing initial store `s`. -/
def toDFA (P : P4Parser) (s : Store P.Header P.headerSize) : DFA Bool P.Config :=
  P.toDetAutomaton.toDFA (P.initConfig s)

/-- Language of packets accepted by `P` from at least one initial uninitialized store. -/
def acceptedByAnyStore (P : P4Parser) : Language Bool :=
  ⨆ s : Store P.Header P.headerSize, (P.toDFA s).accepts

@[simp, grind =] theorem mem_acceptedByAnyStore_iff (P : P4Parser) (w : List Bool) :
    w ∈ P.acceptedByAnyStore ↔ ∃ s : Store P.Header P.headerSize, w ∈ (P.toDFA s).accepts :=
  Set.mem_iUnion

/-- Feeding any nonempty bit string `v` to a terminal configuration (`accept` or `reject`) yields
the rejecting sink configuration $\langle \mathsf{reject}, s, \epsilon \rangle$. -/
theorem evalFrom_terminal_of_nonempty (P : P4Parser) (c : P.Config) {v : List Bool}
    (hterm : c.state = P.accept ∨ c.state = P.reject) (hv : v ≠ []) :
    P.toDetAutomaton.evalFrom c v = ⟨P.reject, c.store, [], by simp⟩ := by
  induction v generalizing c with
  | nil => exact absurd rfl hv
  | cons b rest ih =>
    simp only [DetAutomaton.evalFrom_cons, toDetAutomaton_step, P.step_of_terminal c b hterm]
    rcases rest with _ | ⟨b', rest'⟩
    · rfl
    · exact ih ⟨P.reject, c.store, [], by simp⟩ (Or.inr rfl) (List.cons_ne_nil b' rest')

/-- Feeding `v` to a non-terminal configuration when `c.buf.length + v.length` remains strictly
below `(P.op c.state hq).bitSize` simply appends `v` to `c.buf`. -/
theorem evalFrom_lt_bufCap (P : P4Parser) (c : P.Config) (v : List Bool)
    (hq : c.state ≠ P.accept ∧ c.state ≠ P.reject)
    (hlt : c.buf.length + v.length < (P.op c.state hq).bitSize) :
    P.toDetAutomaton.evalFrom c v =
      ⟨c.state, c.store, c.buf ++ v, by
        rw [P.bufCap_of_nonTerminal hq, List.length_append]; exact hlt⟩ := by
  induction v generalizing c with
  | nil => ext <;> simp
  | cons b rest ih =>
    have hlt₁ : (c.buf ++ [b]).length < (P.op c.state hq).bitSize := by
      simp only [List.length_append, List.length_singleton]
      simp only [List.length_cons] at hlt; omega
    simp only [DetAutomaton.evalFrom_cons, toDetAutomaton_step, P.step_of_lt c b hq hlt₁]
    let c' : P.Config := ⟨c.state, c.store, c.buf ++ [b], by rwa [P.bufCap_of_nonTerminal hq]⟩
    have hlt' : c'.buf.length + rest.length < (P.op c'.state hq).bitSize := by
      change (c.buf ++ [b]).length + rest.length < (P.op c.state hq).bitSize
      simp only [List.length_append, List.length_singleton]
      simp only [List.length_cons] at hlt; omega
    rw [ih c' hq hlt']; ext <;> simp [c', List.append_assoc]

/-- Feeding `v` to a non-terminal configuration when `(c.buf ++ v).length` reaches
`(P.op c.state hq).bitSize` executes `P.op c.state hq` on `c.buf ++ v`, transitions via
`P.tz c.state hq`, and clears the buffer. -/
theorem evalFrom_eq_bufCap (P : P4Parser) (c : P.Config) (v : List Bool)
    (hq : c.state ≠ P.accept ∧ c.state ≠ P.reject)
    (heq : (c.buf ++ v).length = (P.op c.state hq).bitSize) :
    P.toDetAutomaton.evalFrom c v =
      let s' := (P.op c.state hq).eval c.store (c.buf ++ v) heq
      ⟨(P.tz c.state hq).eval s', s', [], P.bufCap_pos _⟩ := by
  have hv_ne : v ≠ [] := by
    rintro rfl
    have hcap := c.buf_lt; rw [P.bufCap_of_nonTerminal hq] at hcap
    simp only [List.append_nil] at heq; omega
  obtain ⟨u, b, hconcat⟩ := (List.eq_nil_or_concat v).resolve_left hv_ne
  have hv_eq : v = u ++ [b] := by rw [← List.concat_eq_append]; exact hconcat
  subst hv_eq
  have hlt_u : c.buf.length + u.length < (P.op c.state hq).bitSize := by
    simp only [List.length_append, List.length_singleton] at heq; omega
  rw [DetAutomaton.evalFrom_append, P.evalFrom_lt_bufCap c u hq hlt_u]
  simp only [DetAutomaton.evalFrom_cons, DetAutomaton.evalFrom_nil, toDetAutomaton_step]
  let c_mid : P.Config := ⟨c.state, c.store, c.buf ++ u, by
    rw [P.bufCap_of_nonTerminal hq, List.length_append]; exact hlt_u⟩
  have heq' : (c_mid.buf ++ [b]).length = (P.op c_mid.state hq).bitSize := by
    change ((c.buf ++ u) ++ [b]).length = (P.op c.state hq).bitSize
    rwa [List.append_assoc]
  rw [P.step_of_eq c_mid b hq heq']
  have hs_eq : (P.op c.state hq).eval c.store ((c.buf ++ u) ++ [b]) heq' =
      (P.op c.state hq).eval c.store (c.buf ++ (u ++ [b])) heq :=
    OpBlock.eval_congr _ rfl (List.append_assoc _ _ _) heq' heq
  simp only [c_mid, hs_eq]

/-- Whenever `0 < v.length` and `c.buf.length + v.length < P.bufCap c.state`, state `c.state` is
non-terminal and the resulting buffer after reading `v` is nonempty. -/
theorem evalFrom_buf_ne_nil_of_pos_lt_bufCap (P : P4Parser) (c : P.Config) {v : List Bool}
    (hv : 0 < v.length) (hlt : c.buf.length + v.length < P.bufCap c.state) :
    (P.toDetAutomaton.evalFrom c v).buf ≠ [] := by
  have hq : c.state ≠ P.accept ∧ c.state ≠ P.reject := by
    by_contra hnot
    rw [P.bufCap_of_terminal ((P.not_isNonTerminal_iff c.state).mp hnot)] at hlt; omega
  have hlt' : c.buf.length + v.length < (P.op c.state hq).bitSize := by
    rwa [P.bufCap_of_nonTerminal hq] at hlt
  rw [P.evalFrom_lt_bufCap c v hq hlt']
  intro hnil
  have hlen : (c.buf ++ v).length = 0 := congrArg List.length hnil
  simp only [List.length_append] at hlen; omega

end P4Parser

/-! ### 8. Leap bisimulations and soundness of leaps -/

/-- Leap step count $\ell = \min(\mathrm{bufCap}(q_1) - n_1,\; \mathrm{bufCap}(q_2) - n_2)$
advancing both parsers simultaneously until at least one parser fills its operation buffer. -/
def leapLen (P₁ P₂ : P4Parser) (q₁ : P₁.State) (n₁ : ℕ) (q₂ : P₂.State) (n₂ : ℕ) : ℕ :=
  min (P₁.bufCap q₁ - n₁) (P₂.bufCap q₂ - n₂)

theorem leapLen_def (P₁ P₂ : P4Parser) (q₁ : P₁.State) (n₁ : ℕ) (q₂ : P₂.State) (n₂ : ℕ) :
    leapLen P₁ P₂ q₁ n₁ q₂ n₂ = min (P₁.bufCap q₁ - n₁) (P₂.bufCap q₂ - n₂) := rfl

/-- Whenever both buffer lengths are strictly below their capacities, `leapLen` is positive. -/
theorem leapLen_pos {P₁ P₂ : P4Parser} {q₁ : P₁.State} {n₁ : ℕ} {q₂ : P₂.State} {n₂ : ℕ}
    (h₁ : n₁ < P₁.bufCap q₁) (h₂ : n₂ < P₂.bufCap q₂) :
    0 < leapLen P₁ P₂ q₁ n₁ q₂ n₂ := by simp only [leapLen, lt_min_iff]; omega

theorem leapLen_le_sub_left (P₁ P₂ : P4Parser) (q₁ : P₁.State) (n₁ : ℕ) (q₂ : P₂.State)
    (n₂ : ℕ) : leapLen P₁ P₂ q₁ n₁ q₂ n₂ ≤ P₁.bufCap q₁ - n₁ := Nat.min_le_left _ _

theorem leapLen_le_sub_right (P₁ P₂ : P4Parser) (q₁ : P₁.State) (n₁ : ℕ) (q₂ : P₂.State)
    (n₂ : ℕ) : leapLen P₁ P₂ q₁ n₁ q₂ n₂ ≤ P₂.bufCap q₂ - n₂ := Nat.min_le_right _ _

theorem add_leapLen_le_bufCap_left {P₁ P₂ : P4Parser} {q₁ : P₁.State} {n₁ : ℕ} {q₂ : P₂.State}
    {n₂ : ℕ} (h₁ : n₁ ≤ P₁.bufCap q₁) :
    n₁ + leapLen P₁ P₂ q₁ n₁ q₂ n₂ ≤ P₁.bufCap q₁ := by
  have hle := leapLen_le_sub_left P₁ P₂ q₁ n₁ q₂ n₂; omega

theorem add_leapLen_le_bufCap_right {P₁ P₂ : P4Parser} {q₁ : P₁.State} {n₁ : ℕ} {q₂ : P₂.State}
    {n₂ : ℕ} (h₂ : n₂ ≤ P₂.bufCap q₂) :
    n₂ + leapLen P₁ P₂ q₁ n₁ q₂ n₂ ≤ P₂.bufCap q₂ := by
  have hle := leapLen_le_sub_right P₁ P₂ q₁ n₁ q₂ n₂; omega

/-- Parameterized leap bisimulation between `P₁` and `P₂` with respect to custom acceptance sets
`acc₁` and `acc₂`. -/
def IsFilteredLeapBisimulation (P₁ P₂ : P4Parser) (acc₁ : Set P₁.Config) (acc₂ : Set P₂.Config)
    (R : P₁.Config → P₂.Config → Prop) : Prop :=
  ∀ c₁ c₂, R c₁ c₂ →
    (c₁ ∈ acc₁ ↔ c₂ ∈ acc₂) ∧
    ∀ u : List Bool,
      u.length = leapLen P₁ P₂ c₁.state c₁.buf.length c₂.state c₂.buf.length →
      R (P₁.toDetAutomaton.evalFrom c₁ u) (P₂.toDetAutomaton.evalFrom c₂ u)

theorem isFilteredLeapBisimulation_def (P₁ P₂ : P4Parser) (acc₁ : Set P₁.Config)
    (acc₂ : Set P₂.Config) (R : P₁.Config → P₂.Config → Prop) :
    IsFilteredLeapBisimulation P₁ P₂ acc₁ acc₂ R =
      (∀ c₁ c₂, R c₁ c₂ →
        (c₁ ∈ acc₁ ↔ c₂ ∈ acc₂) ∧
        ∀ u : List Bool,
          u.length = leapLen P₁ P₂ c₁.state c₁.buf.length c₂.state c₂.buf.length →
          R (P₁.toDetAutomaton.evalFrom c₁ u) (P₂.toDetAutomaton.evalFrom c₂ u)) := rfl

theorem isFilteredLeapBisimulation_iff {P₁ P₂ : P4Parser} {acc₁ : Set P₁.Config}
    {acc₂ : Set P₂.Config} {R : P₁.Config → P₂.Config → Prop} :
    IsFilteredLeapBisimulation P₁ P₂ acc₁ acc₂ R ↔
      ∀ c₁ c₂, R c₁ c₂ →
        (c₁ ∈ acc₁ ↔ c₂ ∈ acc₂) ∧
        ∀ u : List Bool,
          u.length = leapLen P₁ P₂ c₁.state c₁.buf.length c₂.state c₂.buf.length →
          R (P₁.toDetAutomaton.evalFrom c₁ u) (P₂.toDetAutomaton.evalFrom c₂ u) := Iff.rfl

/-- A leap bisimulation between P4 parsers `P₁` and `P₂`: related configurations agree on
`acceptConfigs` and remain related after simultaneously consuming `leapLen` input bits. -/
def IsLeapBisimulation (P₁ P₂ : P4Parser) (R : P₁.Config → P₂.Config → Prop) : Prop :=
  ∀ c₁ c₂, R c₁ c₂ →
    (c₁ ∈ P₁.acceptConfigs ↔ c₂ ∈ P₂.acceptConfigs) ∧
    ∀ u : List Bool,
      u.length = leapLen P₁ P₂ c₁.state c₁.buf.length c₂.state c₂.buf.length →
      R (P₁.toDetAutomaton.evalFrom c₁ u) (P₂.toDetAutomaton.evalFrom c₂ u)

theorem isLeapBisimulation_def (P₁ P₂ : P4Parser) (R : P₁.Config → P₂.Config → Prop) :
    IsLeapBisimulation P₁ P₂ R =
      (∀ c₁ c₂, R c₁ c₂ →
        (c₁ ∈ P₁.acceptConfigs ↔ c₂ ∈ P₂.acceptConfigs) ∧
        ∀ u : List Bool,
          u.length = leapLen P₁ P₂ c₁.state c₁.buf.length c₂.state c₂.buf.length →
          R (P₁.toDetAutomaton.evalFrom c₁ u) (P₂.toDetAutomaton.evalFrom c₂ u)) := rfl

theorem isLeapBisimulation_iff {P₁ P₂ : P4Parser} {R : P₁.Config → P₂.Config → Prop} :
    IsLeapBisimulation P₁ P₂ R ↔
      ∀ c₁ c₂, R c₁ c₂ →
        (c₁ ∈ P₁.acceptConfigs ↔ c₂ ∈ P₂.acceptConfigs) ∧
        ∀ u : List Bool,
          u.length = leapLen P₁ P₂ c₁.state c₁.buf.length c₂.state c₂.buf.length →
          R (P₁.toDetAutomaton.evalFrom c₁ u) (P₂.toDetAutomaton.evalFrom c₂ u) := Iff.rfl

theorem isLeapBisimulation_iff_filtered (P₁ P₂ : P4Parser) (R : P₁.Config → P₂.Config → Prop) :
    IsLeapBisimulation P₁ P₂ R ↔
      IsFilteredLeapBisimulation P₁ P₂ P₁.acceptConfigs P₂.acceptConfigs R := Iff.rfl

/-- Intermediate-step closure of `R`, closing `(c₁, c₂) ∈ R` under simultaneous evaluation along
strict sub-leap bit prefixes `v` of length `v.length < leapLen`. -/
def leapClosure (P₁ P₂ : P4Parser) (R : P₁.Config → P₂.Config → Prop)
    (d₁ : P₁.Config) (d₂ : P₂.Config) : Prop :=
  ∃ (c₁ : P₁.Config) (c₂ : P₂.Config) (v : List Bool),
    R c₁ c₂ ∧
    v.length < leapLen P₁ P₂ c₁.state c₁.buf.length c₂.state c₂.buf.length ∧
    d₁ = P₁.toDetAutomaton.evalFrom c₁ v ∧
    d₂ = P₂.toDetAutomaton.evalFrom c₂ v

theorem leapClosure_def (P₁ P₂ : P4Parser) (R : P₁.Config → P₂.Config → Prop)
    (d₁ : P₁.Config) (d₂ : P₂.Config) :
    leapClosure P₁ P₂ R d₁ d₂ =
      (∃ (c₁ : P₁.Config) (c₂ : P₂.Config) (v : List Bool),
        R c₁ c₂ ∧
        v.length < leapLen P₁ P₂ c₁.state c₁.buf.length c₂.state c₂.buf.length ∧
        d₁ = P₁.toDetAutomaton.evalFrom c₁ v ∧
        d₂ = P₂.toDetAutomaton.evalFrom c₂ v) := rfl

/-- Every pair in `R` belongs to `leapClosure P₁ P₂ R` via the empty prefix `[]`. -/
theorem sub_leapClosure {P₁ P₂ : P4Parser} {R : P₁.Config → P₂.Config → Prop}
    {c₁ : P₁.Config} {c₂ : P₂.Config} (h : R c₁ c₂) :
    leapClosure P₁ P₂ R c₁ c₂ :=
  ⟨c₁, c₂, [], h, leapLen_pos c₁.buf_lt c₂.buf_lt, rfl, rfl⟩

/-- Soundness of filtered leap bisimulations: for any acceptance sets `acc₁` and `acc₂` whose
members all have empty bit buffers, `leapClosure P₁ P₂ R` is a one-bit `IsBisimulation` whenever
`R` is an `IsFilteredLeapBisimulation`. -/
theorem isBisimulation_leapClosure_filtered {P₁ P₂ : P4Parser} {acc₁ : Set P₁.Config}
    {acc₂ : Set P₂.Config} (hacc₁ : ∀ c ∈ acc₁, c.buf = []) (hacc₂ : ∀ c ∈ acc₂, c.buf = [])
    {R : P₁.Config → P₂.Config → Prop} (hR : IsFilteredLeapBisimulation P₁ P₂ acc₁ acc₂ R) :
    IsBisimulation (P₁.toDetAutomatonWith acc₁) (P₂.toDetAutomatonWith acc₂)
      (leapClosure P₁ P₂ R) := by
  rintro d₁ d₂ ⟨c₁, c₂, v, hc, hv_lt, rfl, rfl⟩
  constructor
  · rcases v with _ | ⟨b, rest⟩
    · exact (hR c₁ c₂ hc).1
    · have hv_pos : 0 < (b :: rest).length := by simp
      have hlt₁ : c₁.buf.length + (b :: rest).length < P₁.bufCap c₁.state := by
        have hle := leapLen_le_sub_left P₁ P₂ c₁.state c₁.buf.length c₂.state c₂.buf.length
        have hc₁ := c₁.buf_lt; omega
      have hlt₂ : c₂.buf.length + (b :: rest).length < P₂.bufCap c₂.state := by
        have hle := leapLen_le_sub_right P₁ P₂ c₁.state c₁.buf.length c₂.state c₂.buf.length
        have hc₂ := c₂.buf_lt; omega
      exact iff_of_false
        (fun hm ↦ P₁.evalFrom_buf_ne_nil_of_pos_lt_bufCap c₁ hv_pos hlt₁ (hacc₁ _ hm))
        (fun hm ↦ P₂.evalFrom_buf_ne_nil_of_pos_lt_bufCap c₂ hv_pos hlt₂ (hacc₂ _ hm))
  · intro b
    have hstep₁ : P₁.step (P₁.toDetAutomaton.evalFrom c₁ v) b =
        P₁.toDetAutomaton.evalFrom c₁ (v ++ [b]) := by simp
    have hstep₂ : P₂.step (P₂.toDetAutomaton.evalFrom c₂ v) b =
        P₂.toDetAutomaton.evalFrom c₂ (v ++ [b]) := by simp
    simp only [P4Parser.toDetAutomatonWith_step, hstep₁, hstep₂]
    by_cases hlt' :
        (v ++ [b]).length < leapLen P₁ P₂ c₁.state c₁.buf.length c₂.state c₂.buf.length
    · exact ⟨c₁, c₂, v ++ [b], hc, hlt', rfl, rfl⟩
    · have heq' :
          (v ++ [b]).length = leapLen P₁ P₂ c₁.state c₁.buf.length c₂.state c₂.buf.length := by
        simp only [List.length_append, List.length_singleton] at hlt' ⊢; omega
      exact sub_leapClosure ((hR c₁ c₂ hc).2 (v ++ [b]) heq')

/-- Soundness of leap bisimulations: if `R` is a leap bisimulation between `P₁` and `P₂`, then
`leapClosure P₁ P₂ R` is a one-bit bisimulation between `P₁.toDetAutomaton` and
`P₂.toDetAutomaton`. -/
theorem isBisimulation_leapClosure {P₁ P₂ : P4Parser} {R : P₁.Config → P₂.Config → Prop}
    (hR : IsLeapBisimulation P₁ P₂ R) :
    IsBisimulation P₁.toDetAutomaton P₂.toDetAutomaton (leapClosure P₁ P₂ R) :=
  isBisimulation_leapClosure_filtered (acc₁ := P₁.acceptConfigs) (acc₂ := P₂.acceptConfigs)
    (fun _ hc ↦ hc.2) (fun _ hc ↦ hc.2) hR

/-- Configurations related by a filtered leap bisimulation accept the same filtered language. -/
theorem acceptsFrom_eq_of_isFilteredLeapBisimulation {P₁ P₂ : P4Parser} {acc₁ : Set P₁.Config}
    {acc₂ : Set P₂.Config} (hacc₁ : ∀ c ∈ acc₁, c.buf = []) (hacc₂ : ∀ c ∈ acc₂, c.buf = [])
    {R : P₁.Config → P₂.Config → Prop} (hR : IsFilteredLeapBisimulation P₁ P₂ acc₁ acc₂ R)
    {c₁ : P₁.Config} {c₂ : P₂.Config} (hc : R c₁ c₂) :
    (P₁.toDetAutomatonWith acc₁).acceptsFrom c₁ =
      (P₂.toDetAutomatonWith acc₂).acceptsFrom c₂ :=
  (isBisimulation_leapClosure_filtered hacc₁ hacc₂ hR).acceptsFrom_eq (sub_leapClosure hc)

/-- Configurations related by a leap bisimulation accept the same language. -/
theorem acceptsFrom_eq_of_isLeapBisimulation {P₁ P₂ : P4Parser}
    {R : P₁.Config → P₂.Config → Prop} (hR : IsLeapBisimulation P₁ P₂ R)
    {c₁ : P₁.Config} {c₂ : P₂.Config} (hc : R c₁ c₂) :
    P₁.toDetAutomaton.acceptsFrom c₁ = P₂.toDetAutomaton.acceptsFrom c₂ :=
  (isBisimulation_leapClosure hR).acceptsFrom_eq (sub_leapClosure hc)

/-- If a leap bisimulation relates `P₁.initConfig s₁` and `P₂.initConfig s₂`, then `(P₁.toDFA s₁)`
and `(P₂.toDFA s₂)` accept the exact same packet language. -/
theorem accepts_eq_of_isLeapBisimulation {P₁ P₂ : P4Parser} {R : P₁.Config → P₂.Config → Prop}
    (hR : IsLeapBisimulation P₁ P₂ R) {s₁ : Store P₁.Header P₁.headerSize}
    {s₂ : Store P₂.Header P₂.headerSize} (hinit : R (P₁.initConfig s₁) (P₂.initConfig s₂)) :
    (P₁.toDFA s₁).accepts = (P₂.toDFA s₂).accepts :=
  acceptsFrom_eq_of_isLeapBisimulation hR hinit

/-- If a leap bisimulation relates every pair of initial configurations across all stores, then
`P₁.acceptedByAnyStore = P₂.acceptedByAnyStore`. -/
theorem acceptedByAnyStore_eq_of_isLeapBisimulation {P₁ P₂ : P4Parser}
    {R : P₁.Config → P₂.Config → Prop} (hR : IsLeapBisimulation P₁ P₂ R)
    (hinit : ∀ (s₁ : Store P₁.Header P₁.headerSize) (s₂ : Store P₂.Header P₂.headerSize),
      R (P₁.initConfig s₁) (P₂.initConfig s₂)) :
    P₁.acceptedByAnyStore = P₂.acceptedByAnyStore := by
  ext w; simp only [P4Parser.mem_acceptedByAnyStore_iff]
  refine ⟨fun ⟨s₁, hw⟩ ↦ ⟨Store.default P₂.Header P₂.headerSize, ?_⟩,
    fun ⟨s₂, hw⟩ ↦ ⟨Store.default P₁.Header P₁.headerSize, ?_⟩⟩
  · rwa [← accepts_eq_of_isLeapBisimulation hR (hinit s₁ _)]
  · rwa [accepts_eq_of_isLeapBisimulation hR (hinit _ s₂)]

/-- Every one-bit bisimulation on custom acceptance sets is a filtered leap bisimulation. -/
theorem isFilteredLeapBisimulation_of_isBisimulation {P₁ P₂ : P4Parser} {acc₁ : Set P₁.Config}
    {acc₂ : Set P₂.Config} {R : P₁.Config → P₂.Config → Prop}
    (hR : IsBisimulation (P₁.toDetAutomatonWith acc₁) (P₂.toDetAutomatonWith acc₂) R) :
    IsFilteredLeapBisimulation P₁ P₂ acc₁ acc₂ R :=
  fun _ _ hc ↦ ⟨hR.accept_iff hc, fun u _ ↦ hR.evalFrom_rel hc u⟩

/-- Converse to `isBisimulation_leapClosure`: every one-bit bisimulation between P4 parser
automata is automatically a leap bisimulation. -/
theorem isLeapBisimulation_of_isBisimulation {P₁ P₂ : P4Parser}
    {R : P₁.Config → P₂.Config → Prop}
    (hR : IsBisimulation P₁.toDetAutomaton P₂.toDetAutomaton R) :
    IsLeapBisimulation P₁ P₂ R :=
  isFilteredLeapBisimulation_of_isBisimulation hR

/-- Two parser configurations accept the same language if and only if they are related by a leap
bisimulation. -/
theorem acceptsFrom_eq_iff_exists_leapBisimulation (P₁ P₂ : P4Parser) (c₁ : P₁.Config)
    (c₂ : P₂.Config) :
    P₁.toDetAutomaton.acceptsFrom c₁ = P₂.toDetAutomaton.acceptsFrom c₂ ↔
      ∃ R : P₁.Config → P₂.Config → Prop, IsLeapBisimulation P₁ P₂ R ∧ R c₁ c₂ := by
  rw [acceptsFrom_eq_iff_exists_bisimulation]
  exact ⟨fun ⟨R, hR, hc⟩ ↦ ⟨R, isLeapBisimulation_of_isBisimulation hR, hc⟩,
    fun ⟨R, hR, hc⟩ ↦ ⟨leapClosure P₁ P₂ R, isBisimulation_leapClosure hR, sub_leapClosure hc⟩⟩

/-- Universal initial-store equivalence holds if and only if there exists a leap bisimulation
relating all pairs of initial configurations. -/
theorem forall_init_accepts_eq_iff_exists_leapBisimulation (P₁ P₂ : P4Parser) :
    (∀ (s₁ : Store P₁.Header P₁.headerSize) (s₂ : Store P₂.Header P₂.headerSize),
      (P₁.toDFA s₁).accepts = (P₂.toDFA s₂).accepts) ↔
      ∃ R : P₁.Config → P₂.Config → Prop,
        IsLeapBisimulation P₁ P₂ R ∧
        ∀ (s₁ : Store P₁.Header P₁.headerSize) (s₂ : Store P₂.Header P₂.headerSize),
          R (P₁.initConfig s₁) (P₂.initConfig s₂) :=
  ⟨fun h ↦ ⟨_, isLeapBisimulation_of_isBisimulation (isBisimulation_acceptsFromEq _ _), h⟩,
    fun ⟨_, hR, hinit⟩ s₁ s₂ ↦ accepts_eq_of_isLeapBisimulation hR (hinit s₁ s₂)⟩

/-- Universal initial-store filtered equivalence holds if and only if there exists a filtered leap
bisimulation relating all pairs of initial configurations. -/
theorem forall_init_filtered_accepts_eq_iff_exists_filteredLeapBisimulation
    {P₁ P₂ : P4Parser} {acc₁ : Set P₁.Config} {acc₂ : Set P₂.Config}
    (hacc₁ : ∀ c ∈ acc₁, c.buf = []) (hacc₂ : ∀ c ∈ acc₂, c.buf = []) :
    (∀ (s₁ : Store P₁.Header P₁.headerSize) (s₂ : Store P₂.Header P₂.headerSize),
      (P₁.toDetAutomatonWith acc₁).acceptsFrom (P₁.initConfig s₁) =
        (P₂.toDetAutomatonWith acc₂).acceptsFrom (P₂.initConfig s₂)) ↔
      ∃ R : P₁.Config → P₂.Config → Prop,
        IsFilteredLeapBisimulation P₁ P₂ acc₁ acc₂ R ∧
        ∀ (s₁ : Store P₁.Header P₁.headerSize) (s₂ : Store P₂.Header P₂.headerSize),
          R (P₁.initConfig s₁) (P₂.initConfig s₂) :=
  ⟨fun h ↦
      ⟨_, isFilteredLeapBisimulation_of_isBisimulation (isBisimulation_acceptsFromEq _ _), h⟩,
    fun ⟨_, hR, hinit⟩ s₁ s₂ ↦
      acceptsFrom_eq_of_isFilteredLeapBisimulation hacc₁ hacc₂ hR (hinit s₁ s₂)⟩

/-! ### 9. Canonical non-degenerate parser witness -/

/-- Control states for the 16-bit byte-swapping protocol-tag parser witness. -/
inductive ByteSwapState : Type where
  | start | accept | reject
  deriving DecidableEq

instance ByteSwapState.instFintype : Fintype ByteSwapState where
  elems := {.start, .accept, .reject}
  complete q := by cases q <;> simp

/-- Concrete P4 parser witness extracting a 16-bit header field, swapping its two bytes using
`slice` and `concat`, and accepting packets whose byte-swapped value equals `0x0001`. -/
def byteSwapTagParser : P4Parser where
  Header := Unit
  State := ByteSwapState
  headerSize _ := 16
  headerSize_pos _ := by decide
  start := .start
  accept := .accept
  reject := .reject
  start_ne_accept := by decide
  start_ne_reject := by decide
  accept_ne_reject := by decide
  op _ _ :=
    OpBlock.seq (OpBlock.extract ())
      (OpBlock.assign ()
        (Expr.concat
          (Expr.slice 7 0 (by decide) (by decide) (Expr.field ()))
          (Expr.slice 15 8 (by decide) (by decide) (Expr.field ()))))
  op_bitSize_pos _ _ := by simp
  tz _ _ :=
    TransBlock.select (Expr.field ())
      [(⟨List.replicate 15 false ++ [true], by simp⟩, .accept)] .reject

/-- The 16-bit `byteSwapTagParser` has $(2^{16} + 1) \cdot 2^{16}$ configurations. -/
theorem card_byteSwapTagParser_config :
    Fintype.card byteSwapTagParser.Config = (2 ^ 16 + 1) * 2 ^ 16 := by
  rw [byteSwapTagParser.card_config]
  have hstart : byteSwapTagParser.bufCap byteSwapTagParser.start = 16 :=
    byteSwapTagParser.bufCap_of_nonTerminal byteSwapTagParser.start_isNonTerminal
  have hacc : byteSwapTagParser.bufCap byteSwapTagParser.accept = 1 :=
    byteSwapTagParser.bufCap_accept
  have hrej : byteSwapTagParser.bufCap byteSwapTagParser.reject = 1 :=
    byteSwapTagParser.bufCap_reject
  change (∑ q : ByteSwapState, (2 ^ byteSwapTagParser.bufCap q - 1)) *
      2 ^ (∑ _ : Unit, (16 : ℕ)) = (2 ^ 16 + 1) * 2 ^ 16
  have huniv : (Finset.univ : Finset ByteSwapState) = {.start, .accept, .reject} := rfl
  rw [huniv]
  change (∑ q ∈ ({ByteSwapState.start, .accept, .reject} : Finset ByteSwapState),
      (2 ^ byteSwapTagParser.bufCap q - 1)) * 2 ^ (∑ _ : Unit, (16 : ℕ)) = (2 ^ 16 + 1) * 2 ^ 16
  simp only [Finset.sum_insert (by decide : ByteSwapState.start ∉ ({.accept, .reject} : Finset _)),
    Finset.sum_insert (by decide : ByteSwapState.accept ∉ ({.reject} : Finset _)),
    Finset.sum_singleton, Fintype.sum_unique]
  change ((2 ^ byteSwapTagParser.bufCap byteSwapTagParser.start - 1) +
      ((2 ^ byteSwapTagParser.bufCap byteSwapTagParser.accept - 1) +
        (2 ^ byteSwapTagParser.bufCap byteSwapTagParser.reject - 1))) * 2 ^ 16 =
    (2 ^ 16 + 1) * 2 ^ 16
  rw [hstart, hacc, hrej]
  decide

/-- Little-endian encoding `replicate 7 false ++ [true] ++ replicate 8 false` of `0x0001` is
accepted by `byteSwapTagParser` from every initial store. -/
theorem mem_accepts_byteSwapTagParser
    (s : Store byteSwapTagParser.Header byteSwapTagParser.headerSize) :
    (List.replicate 7 false ++ [true] ++ List.replicate 8 false) ∈
      (byteSwapTagParser.toDFA s).accepts := by
  let pkt : List Bool := List.replicate 7 false ++ [true] ++ List.replicate 8 false
  change pkt ∈ byteSwapTagParser.toDetAutomaton.acceptsFrom (byteSwapTagParser.initConfig s)
  rw [DetAutomaton.mem_acceptsFrom_iff, P4Parser.toDetAutomaton_accept,
    P4Parser.mem_acceptConfigs_iff]
  have hq : (byteSwapTagParser.initConfig s).state ≠ byteSwapTagParser.accept ∧
      (byteSwapTagParser.initConfig s).state ≠ byteSwapTagParser.reject :=
    byteSwapTagParser.start_isNonTerminal
  have hlen : ((byteSwapTagParser.initConfig s).buf ++ pkt).length =
      (byteSwapTagParser.op (byteSwapTagParser.initConfig s).state hq).bitSize := by
    change ([] ++ pkt).length = 16; decide
  rw [byteSwapTagParser.evalFrom_eq_bufCap (byteSwapTagParser.initConfig s) pkt hq hlen]
  dsimp only [byteSwapTagParser, P4Parser.initConfig, OpBlock.eval, OpBlock.evalStep,
    OpBlock.evalStepAux, Expr.eval, TransBlock.eval, evalSelectCases, Store.update]
  simp only [↓reduceIte]
  decide

end Papers.arxiv_2608_01982
