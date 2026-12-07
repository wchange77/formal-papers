module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Seyyed Ali Hashemi, Marco Mondelli, Arman
Fazeli, Alexander Vardy, John Cioffi, and Andrea Goldsmith, "Parallelism versus Latency in
Simplified Successive-Cancellation Decoding of Polar Codes", arXiv:2012.13378 (v1),
https://arxiv.org/abs/2012.13378v1. Original paper copyright (c) 2020 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md.
-/

public import Papers.arxiv_2012_13378.ChannelExamples
public import Papers.arxiv_2012_13378.DecodingSchedule
public import Papers.arxiv_2012_13378.SyntheticChannels

/-!
# Polar Code Construction, Rate-0 / Rate-1 Thresholds, and Scaling Exponent Bounds

Formalization of the polar code construction (Definition 1), Kronecker butterfly encoding and
codebook (including exact correspondence with `scBitStages`), Rate-0 and Rate-1 subtree sufficient
conditions (Lemma 2), and scaling-exponent upper bounds (Definition 2) over arbitrary measurable
output alphabets `[MeasurableSpace Y]` via `ProbabilityTheory.Kernel Bool Y` from Sections II-A,
II-B, and III of Hashemi et al. (`arXiv:2012.13378v1`).

## Main declarations

- `Papers.arxiv_2012_13378.polarInfoSet`, `Papers.arxiv_2012_13378.polarFrozenSet`,
  `Papers.arxiv_2012_13378.appendBits_mem_polarInfoSet_iff`,
  `Papers.arxiv_2012_13378.polarCodeRate`, `Papers.arxiv_2012_13378.polarButterfly`,
  `Papers.arxiv_2012_13378.natOfBits`,
  `Papers.arxiv_2012_13378.scBitStages_eq_polarButterfly`,
  `Papers.arxiv_2012_13378.polarButterfly_involutive`, `Papers.arxiv_2012_13378.polarCodebook`,
  `Papers.arxiv_2012_13378.card_polarCodebook`,
  `Papers.arxiv_2012_13378.sum_polarBhattacharyya_polarInfoSet_le`,
  `Papers.arxiv_2012_13378.polarSyntheticPMF`,
  `Papers.arxiv_2012_13378.sum_pairwiseMLBound_polarInfoSet_le`.
- `Papers.arxiv_2012_13378.polarInfoSet_eq_univ_of_bhattacharyyaParam_le`,
  `Papers.arxiv_2012_13378.polarInfoSet_eq_empty_of_le_bhattacharyyaParam`,
  `Papers.arxiv_2012_13378.exists_nat_polarCodeRate_eq_one_and_eq_zero`,
  `Papers.arxiv_2012_13378.IsScalingExponentUpperBound`,
  `Papers.arxiv_2012_13378.IsScalingExponentUpperBound.two_lt`,
  `Papers.arxiv_2012_13378.exists_pos_le_of_scalingExponent_witness`,
  `Papers.arxiv_2012_13378.sum_scalingExponent_witness_le`,
  `Papers.arxiv_2012_13378.isScalingExponentUpperBound_of_ge`.

## Source correspondence

In `main.tex` ( and ):
- , `\eqref{eq:beta}`: `polarInfoSet`, `polarFrozenSet`, `polarCodeRate`,
  `polarButterfly`, `scBitStages_eq_polarButterfly`, `polarCodebook`,
  `sum_polarBhattacharyya_polarInfoSet_le`, `sum_pairwiseMLBound_polarInfoSet_le`.
- : `exists_nat_polarCodeRate_eq_one_and_eq_zero`.
- , `\eqref{eq:suph}`: `IsScalingExponentUpperBound`,
  `exists_pos_le_of_scalingExponent_witness`, `sum_scalingExponent_witness_le`.

## Formalization notes

See `Papers/arxiv_2012_13378/DecodingSchedule.lean` and `Papers/arxiv_2012_13378/README.md`
(`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2012_13378

open scoped BigOperators ENNReal NNReal
open Finset Set InformationTheory MeasureTheory ProbabilityTheory

universe u

/-! ### Kronecker butterfly encoding and equivalence with `scBitStages` -/

section PolarButterfly

/-- The $n$-fold Kronecker polar generator transform $G_2^{\otimes n}$ (`polarButterfly`) via the
1-bit butterfly $(u_0, u_1) \mapsto (u_0 \oplus u_1, u_1)$ of `\eqref{eq:beta}`. -/
def polarButterfly : ∀ {n : ℕ}, ((Fin n → Bool) → Bool) → ((Fin n → Bool) → Bool)
  | 0, u => u
  | n + 1, u => fun b ↦
      let u₀ : (Fin n → Bool) → Bool := fun t ↦ u (@Fin.cons n (fun _ ↦ Bool) false t)
      let u₁ : (Fin n → Bool) → Bool := fun t ↦ u (@Fin.cons n (fun _ ↦ Bool) true t)
      if b 0 then polarButterfly u₁ (Fin.tail b)
      else xor (polarButterfly u₀ (Fin.tail b)) (polarButterfly u₁ (Fin.tail b))

@[simp, grind =]
theorem polarButterfly_zero (u : (Fin 0 → Bool) → Bool) : polarButterfly u = u := by rfl

/-- Recursive step unfolding of `polarButterfly`. -/
theorem polarButterfly_succ {n : ℕ} (u : (Fin (n + 1) → Bool) → Bool) (b : Fin (n + 1) → Bool) :
    polarButterfly u b =
      if b 0 then polarButterfly (fun t ↦ u (@Fin.cons n (fun _ ↦ Bool) true t)) (Fin.tail b)
      else xor (polarButterfly (fun t ↦ u (@Fin.cons n (fun _ ↦ Bool) false t)) (Fin.tail b))
        (polarButterfly (fun t ↦ u (@Fin.cons n (fun _ ↦ Bool) true t)) (Fin.tail b)) := by rfl

/-- `polarButterfly` is $\mathbb{F}_2$-linear with respect to bitwise `xor`. -/
theorem polarButterfly_xor : ∀ {n : ℕ} (u v : (Fin n → Bool) → Bool) (b : Fin n → Bool),
    polarButterfly (fun x ↦ xor (u x) (v x)) b = xor (polarButterfly u b) (polarButterfly v b)
  | 0, _, _, _ => by rfl
  | n + 1, u, v, b => by
      rw [polarButterfly_succ, polarButterfly_succ, polarButterfly_succ,
        polarButterfly_xor (fun t ↦ u (@Fin.cons n (fun _ ↦ Bool) false t)),
        polarButterfly_xor (fun t ↦ u (@Fin.cons n (fun _ ↦ Bool) true t))]
      cases b 0
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases polarButterfly (fun t ↦ u (@Fin.cons n (fun _ ↦ Bool) false t)) (Fin.tail b) <;>
          cases polarButterfly (fun t ↦ v (@Fin.cons n (fun _ ↦ Bool) false t)) (Fin.tail b) <;>
          cases polarButterfly (fun t ↦ u (@Fin.cons n (fun _ ↦ Bool) true t)) (Fin.tail b) <;>
          cases polarButterfly (fun t ↦ v (@Fin.cons n (fun _ ↦ Bool) true t)) (Fin.tail b) <;> rfl
      · rfl

/-- `polarButterfly` is an involution ($G_2^{\otimes n}$ is self-inverse over $\mathbb{F}_2$). -/
theorem polarButterfly_involutive : ∀ {n : ℕ}, Function.Involutive (polarButterfly (n := n))
  | 0 => fun _ ↦ rfl
  | n + 1 => fun u ↦ by
      ext b
      set u₀ : (Fin n → Bool) → Bool := fun t ↦ u (@Fin.cons n (fun _ ↦ Bool) false t)
      set u₁ : (Fin n → Bool) → Bool := fun t ↦ u (@Fin.cons n (fun _ ↦ Bool) true t)
      have hv₀ : (fun t ↦ polarButterfly u (@Fin.cons n (fun _ ↦ Bool) false t)) =
          fun t ↦ xor (polarButterfly u₀ t) (polarButterfly u₁ t) := by
        ext t; rw [polarButterfly_succ]; simp [u₀, u₁]
      have hv₁ : (fun t ↦ polarButterfly u (@Fin.cons n (fun _ ↦ Bool) true t)) =
          polarButterfly u₁ := by ext t; rw [polarButterfly_succ]; simp [u₁]
      rw [polarButterfly_succ, hv₀, hv₁]
      cases hb : b 0
      · simp only [Bool.false_eq_true, ↓reduceIte, polarButterfly_xor,
          polarButterfly_involutive u₀, polarButterfly_involutive u₁]
        have hcancel : xor (xor (u₀ (Fin.tail b)) (u₁ (Fin.tail b))) (u₁ (Fin.tail b)) =
            u₀ (Fin.tail b) := by cases u₀ (Fin.tail b) <;> cases u₁ (Fin.tail b) <;> rfl
        rw [hcancel]; dsimp [u₀]; rw [← hb, Fin.cons_self_tail]
      · simp only [↓reduceIte, polarButterfly_involutive u₁]
        dsimp [u₁]; rw [← hb, Fin.cons_self_tail]

/-- `polarButterfly` is injective. -/
theorem polarButterfly_injective {n : ℕ} : Function.Injective (polarButterfly (n := n)) :=
  polarButterfly_involutive.injective

/-- Big-endian natural-number index in $\{0, \dots, 2^n - 1\}$ encoded by `b : Fin n → Bool`. -/
def natOfBits : ∀ {n : ℕ}, (Fin n → Bool) → ℕ
  | 0, _ => 0
  | n + 1, b => (if b 0 then 2 ^ n else 0) + natOfBits (Fin.tail b)

@[simp, grind =]
theorem natOfBits_zero (b : Fin 0 → Bool) : natOfBits b = 0 := by rfl

/-- Recursive step unfolding of `natOfBits`. -/
theorem natOfBits_succ {n : ℕ} (b : Fin (n + 1) → Bool) :
    natOfBits b = (if b 0 then 2 ^ n else 0) + natOfBits (Fin.tail b) := by rfl

/-- For every `b : Fin n → Bool`, `natOfBits b < 2 ^ n`. -/
theorem natOfBits_lt_two_pow : ∀ {n : ℕ} (b : Fin n → Bool), natOfBits b < 2 ^ n
  | 0, _ => by simp
  | n + 1, b => by
      have ht := natOfBits_lt_two_pow (Fin.tail b)
      rw [natOfBits_succ, pow_succ']
      cases b 0 <;> simp <;> omega

private lemma natOfBits_cons_false {n : ℕ} (t : Fin n → Bool) :
    natOfBits (@Fin.cons n (fun _ ↦ Bool) false t) = natOfBits t := by
  simp [natOfBits_succ]

private lemma natOfBits_cons_true {n : ℕ} (t : Fin n → Bool) :
    natOfBits (@Fin.cons n (fun _ ↦ Bool) true t) = natOfBits t + 2 ^ n := by
  simp [natOfBits_succ, add_comm]

private lemma scStageBitStep_add_two_pow {s n : ℕ} (hs : s < n) (βPrev : ℕ → Bool) (m : ℕ) :
    scStageBitStep s βPrev (m + 2 ^ n) =
      scStageBitStep s (fun k ↦ βPrev (k + 2 ^ n)) m := by
  have hpow : 2 ^ n = (2 * 2 ^ (n - s - 1)) * 2 ^ s := by
    calc 2 ^ n = 2 ^ (1 + (n - s - 1) + s) := by congr 1; omega
      _ = (2 * 2 ^ (n - s - 1)) * 2 ^ s := by rw [pow_add, pow_add, pow_one]
  have hdiv : (m + 2 ^ n) / 2 ^ s = m / 2 ^ s + 2 * 2 ^ (n - s - 1) := by
    rw [hpow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos s)]
  have hmod : ((m + 2 ^ n) / 2 ^ s) % 2 = (m / 2 ^ s) % 2 := by
    rw [hdiv, Nat.add_mul_mod_self_left]
  rw [scStageBitStep_def, scStageBitStep_def, hmod,
    show m + 2 ^ n + 2 ^ s = m + 2 ^ s + 2 ^ n by omega]

private lemma scBitStages_add_two_pow :
    ∀ {s n : ℕ}, s ≤ n → ∀ (β₀ : ℕ → Bool) (m : ℕ),
      scBitStages s β₀ (m + 2 ^ n) = scBitStages s (fun k ↦ β₀ (k + 2 ^ n)) m
  | 0, _, _, _, _ => by rw [scBitStages_zero, scBitStages_zero]
  | s + 1, n, hsn, β₀, m => by
      rw [scBitStages_succ, scBitStages_succ, scStageBitStep_add_two_pow (by omega)]
      have ih : (fun k ↦ scBitStages s β₀ (k + 2 ^ n)) =
          scBitStages s (fun k ↦ β₀ (k + 2 ^ n)) :=
        funext fun k ↦ scBitStages_add_two_pow (by omega) β₀ k
      rw [ih]

/-- **Exact equivalence between `scBitStages` and `polarButterfly` (`\eqref{eq:beta}`)**:
for any blocklength depth `n : ℕ`, level-0 bit decisions `β₀ : ℕ → Bool`, and index
`b : Fin n → Bool`, the repaired $n$-stage SC bit recursion `scBitStages n β₀ (natOfBits b)` equals
`polarButterfly (fun x ↦ β₀ (natOfBits x)) b`. -/
theorem scBitStages_eq_polarButterfly :
    ∀ (n : ℕ) (β₀ : ℕ → Bool) (b : Fin n → Bool),
      scBitStages n β₀ (natOfBits b) = polarButterfly (fun x ↦ β₀ (natOfBits x)) b
  | 0, _, _ => by rw [scBitStages_zero, polarButterfly_zero]
  | n + 1, β₀, b => by
      set t := Fin.tail b
      have ht_lt : natOfBits t < 2 ^ n := natOfBits_lt_two_pow t
      rw [scBitStages_succ, polarButterfly_succ]
      cases hb0 : b 0
      · have hidx : natOfBits b = natOfBits t := by simp [natOfBits_succ, hb0, t]
        have hmod : (natOfBits b / 2 ^ n) % 2 = 0 := by
          rw [hidx, Nat.div_eq_of_lt ht_lt, Nat.zero_mod]
        rw [scStageBitStep_of_mod_eq_zero _ hmod, hidx,
          scBitStages_add_two_pow le_rfl β₀ (natOfBits t),
          scBitStages_eq_polarButterfly n β₀ t,
          scBitStages_eq_polarButterfly n (fun k ↦ β₀ (k + 2 ^ n)) t]
        simp_rw [natOfBits_cons_false, natOfBits_cons_true]
        simp [t]
      · have hidx : natOfBits b = natOfBits t + 2 ^ n := by
          simp [natOfBits_succ, hb0, t, add_comm]
        have hdiv : natOfBits b / 2 ^ n = 1 := by
          calc natOfBits b / 2 ^ n
              = (natOfBits t + 1 * 2 ^ n) / 2 ^ n := by rw [hidx, one_mul]
            _ = natOfBits t / 2 ^ n + 1 := Nat.add_mul_div_right _ _ (Nat.two_pow_pos n)
            _ = 1 := by rw [Nat.div_eq_of_lt ht_lt, zero_add]
        have hmod : (natOfBits b / 2 ^ n) % 2 ≠ 0 := by rw [hdiv]; decide
        rw [scStageBitStep_of_mod_ne_zero _ hmod, hidx,
          scBitStages_add_two_pow le_rfl β₀ (natOfBits t),
          scBitStages_eq_polarButterfly n (fun k ↦ β₀ (k + 2 ^ n)) t]
        simp_rw [natOfBits_cons_true]
        simp [t]

end PolarButterfly

/-! ### Polar code construction and Rate-0 / Rate-1 node thresholds -/

section PolarCodeConstruction

variable {Y : Type u} [MeasurableSpace Y]

/-- The **polar code information bit set** $\mathcal{I}(p_e, W, 2^n)$ at blocklength $N = 2^n$
and target error probability $p_e$: bit-paths `b : Fin n → Bool` with $Z(W_n^{(b)}) < p_e / 2^n$. -/
def polarInfoSet (p_e : ℝ) (W : Kernel Bool Y) (n : ℕ) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun b ↦ polarBhattacharyya W b < p_e / (2 : ℝ) ^ n

/-- Definitional unfolding of `polarInfoSet`. -/
theorem polarInfoSet_def (p_e : ℝ) (W : Kernel Bool Y) (n : ℕ) :
    polarInfoSet p_e W n =
      Finset.univ.filter fun b ↦ polarBhattacharyya W b < p_e / (2 : ℝ) ^ n := by rfl

@[simp, grind =]
theorem mem_polarInfoSet_iff {p_e : ℝ} {W : Kernel Bool Y} {n : ℕ} {b : Fin n → Bool} :
    b ∈ polarInfoSet p_e W n ↔ polarBhattacharyya W b < p_e / (2 : ℝ) ^ n := by
  simp [polarInfoSet_def]

/-- The **polar code frozen bit set** $\mathcal{F}(p_e, W, 2^n) = \{0, 1\}^n \setminus
\mathcal{I}(p_e, W, 2^n)$ at blocklength $N = 2^n$ and target error probability $p_e$. -/
def polarFrozenSet (p_e : ℝ) (W : Kernel Bool Y) (n : ℕ) : Finset (Fin n → Bool) :=
  Finset.univ \ polarInfoSet p_e W n

/-- Definitional unfolding of `polarFrozenSet`. -/
theorem polarFrozenSet_def (p_e : ℝ) (W : Kernel Bool Y) (n : ℕ) :
    polarFrozenSet p_e W n = Finset.univ \ polarInfoSet p_e W n := by rfl

@[simp, grind =]
theorem mem_polarFrozenSet_iff {p_e : ℝ} {W : Kernel Bool Y} {n : ℕ} {b : Fin n → Bool} :
    b ∈ polarFrozenSet p_e W n ↔ p_e / (2 : ℝ) ^ n ≤ polarBhattacharyya W b := by
  simp [polarFrozenSet_def]

/-- **Subtree prefix restriction for `polarInfoSet`**: `appendBits hk v u ∈ polarInfoSet p_e W n`
iff `u ∈ polarInfoSet (p_e / 2^k) (polarSyntheticChannel W v) (n - k)`. -/
theorem appendBits_mem_polarInfoSet_iff {p_e : ℝ} {W : Kernel Bool Y} [IsMarkovKernel W]
    {n k : ℕ} (hk : k ≤ n) (v : Fin k → Bool) (u : Fin (n - k) → Bool) :
    appendBits hk v u ∈ polarInfoSet p_e W n ↔
      u ∈ polarInfoSet (p_e / (2 : ℝ) ^ k) (polarSyntheticChannel W v) (n - k) := by
  rw [mem_polarInfoSet_iff, mem_polarInfoSet_iff, polarBhattacharyya_appendBits, div_div,
    ← pow_add, Nat.add_sub_of_le hk]

/-- **Subtree prefix restriction for `polarFrozenSet`**:
`appendBits hk v u ∈ polarFrozenSet p_e W n` iff
`u ∈ polarFrozenSet (p_e / 2^k) (polarSyntheticChannel W v) (n - k)`. -/
theorem appendBits_mem_polarFrozenSet_iff {p_e : ℝ} {W : Kernel Bool Y} [IsMarkovKernel W]
    {n k : ℕ} (hk : k ≤ n) (v : Fin k → Bool) (u : Fin (n - k) → Bool) :
    appendBits hk v u ∈ polarFrozenSet p_e W n ↔
      u ∈ polarFrozenSet (p_e / (2 : ℝ) ^ k) (polarSyntheticChannel W v) (n - k) := by
  rw [mem_polarFrozenSet_iff, mem_polarFrozenSet_iff, polarBhattacharyya_appendBits, div_div,
    ← pow_add, Nat.add_sub_of_le hk]

/-- The **polar code rate** $R(p_e, W, 2^n) = |\mathcal{I}(p_e, W, 2^n)| / 2^n \in [0, 1]$. -/
def polarCodeRate (p_e : ℝ) (W : Kernel Bool Y) (n : ℕ) : ℝ :=
  ((polarInfoSet p_e W n).card : ℝ) / (2 : ℝ) ^ n

/-- Definitional unfolding of `polarCodeRate`. -/
theorem polarCodeRate_def (p_e : ℝ) (W : Kernel Bool Y) (n : ℕ) :
    polarCodeRate p_e W n = ((polarInfoSet p_e W n).card : ℝ) / (2 : ℝ) ^ n := by rfl

/-- The polar code rate `polarCodeRate p_e W n` is nonnegative. -/
theorem polarCodeRate_nonneg (p_e : ℝ) (W : Kernel Bool Y) (n : ℕ) :
    0 ≤ polarCodeRate p_e W n := by rw [polarCodeRate_def]; positivity

private lemma card_fin_to_bool (n : ℕ) : Fintype.card (Fin n → Bool) = 2 ^ n := by simp

/-- The polar code rate `polarCodeRate p_e W n` is at most `1`. -/
theorem polarCodeRate_le_one (p_e : ℝ) (W : Kernel Bool Y) (n : ℕ) :
    polarCodeRate p_e W n ≤ 1 := by
  rw [polarCodeRate_def, div_le_one (by positivity)]
  exact_mod_cast (Finset.card_le_univ _).trans_eq (card_fin_to_bool n)

/-- A polar code at depth `n` has rate `1` iff `polarInfoSet p_e W n = Finset.univ`. -/
theorem polarCodeRate_eq_one_iff (p_e : ℝ) (W : Kernel Bool Y) (n : ℕ) :
    polarCodeRate p_e W n = 1 ↔ polarInfoSet p_e W n = Finset.univ := by
  rw [polarCodeRate_def, div_eq_one_iff_eq (by positivity),
    show (2 : ℝ) ^ n = (((2 ^ n : ℕ) : ℝ)) by push_cast; rfl, Nat.cast_inj,
    ← card_fin_to_bool n, Finset.card_eq_iff_eq_univ]

/-- A polar code at depth `n` has rate `0` iff `polarInfoSet p_e W n = ∅`. -/
theorem polarCodeRate_eq_zero_iff (p_e : ℝ) (W : Kernel Bool Y) (n : ℕ) :
    polarCodeRate p_e W n = 0 ↔ polarInfoSet p_e W n = ∅ := by
  rw [polarCodeRate_def, div_eq_zero_iff]; simp [Finset.card_eq_zero]

/-- The **polar codebook** $\mathcal{C}_{\mathrm{polar}}(p_e, W, 2^n)$ (Definition 1, frozen bits
fixed to `false`): `polarButterfly`-image of words vanishing outside `polarInfoSet p_e W n`. -/
def polarCodebook (p_e : ℝ) (W : Kernel Bool Y) (n : ℕ) :
    Finset ((Fin n → Bool) → Bool) :=
  (Finset.univ.filter fun u : (Fin n → Bool) → Bool ↦
    ∀ b ∉ polarInfoSet p_e W n, u b = false).map ⟨polarButterfly, polarButterfly_injective⟩

/-- Definitional unfolding of `polarCodebook`. -/
theorem polarCodebook_def (p_e : ℝ) (W : Kernel Bool Y) (n : ℕ) :
    polarCodebook p_e W n =
      (Finset.univ.filter fun u : (Fin n → Bool) → Bool ↦
        ∀ b ∉ polarInfoSet p_e W n, u b = false).map
          ⟨polarButterfly, polarButterfly_injective⟩ := by rfl

/-- The cardinality of `polarCodebook p_e W n` is $2^{|\mathcal{I}(p_e, W, 2^n)|}$. -/
theorem card_polarCodebook (p_e : ℝ) (W : Kernel Bool Y) (n : ℕ) :
    (polarCodebook p_e W n).card = 2 ^ (polarInfoSet p_e W n).card := by
  set I := polarInfoSet p_e W n
  rw [polarCodebook_def, Finset.card_map]
  have hbij : (Finset.univ.filter fun u : (Fin n → Bool) → Bool ↦ ∀ b ∉ I, u b = false).card =
      (Finset.univ : Finset (↥I → Bool)).card :=
    (Finset.card_bij (fun (f : ↥I → Bool) _ b ↦ if hb : b ∈ I then f ⟨b, hb⟩ else false)
      (fun f _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun b hb ↦ by simp [hb]⟩)
      (fun f₁ _ f₂ _ h ↦ funext fun ⟨b, hb⟩ ↦ by simpa [hb] using congrFun h b)
      (fun u hu ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        refine ⟨fun b ↦ u b.1, Finset.mem_univ _, funext fun b ↦ ?_⟩
        by_cases hb : b ∈ I <;> simp [hb, hu])).symm
  rw [hbij]; simp

/-- **Successive-cancellation Bhattacharyya union bound**:
the sum of `polarBhattacharyya W b` over `polarInfoSet p_e W n` is at most `p_e` for `0 ≤ p_e`. -/
theorem sum_polarBhattacharyya_polarInfoSet_le {p_e : ℝ} (hp : 0 ≤ p_e)
    (W : Kernel Bool Y) (n : ℕ) :
    ∑ b ∈ polarInfoSet p_e W n, polarBhattacharyya W b ≤ p_e := by
  have hcard : ((polarInfoSet p_e W n).card : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast (Finset.card_le_univ _).trans_eq (card_fin_to_bool n)
  calc ∑ b ∈ polarInfoSet p_e W n, polarBhattacharyya W b
      ≤ ∑ _b ∈ polarInfoSet p_e W n, (p_e / (2 : ℝ) ^ n) :=
        Finset.sum_le_sum fun b hb ↦ (mem_polarInfoSet_iff.mp hb).le
    _ = ((polarInfoSet p_e W n).card : ℝ) * (p_e / (2 : ℝ) ^ n) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ n * (p_e / (2 : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_right hcard (div_nonneg hp (by positivity))
    _ = p_e := mul_div_cancel₀ p_e (by positivity)

/-- **Direct Rate-1 threshold condition**: if $1 / 2^n < p_e$, $m \le n$, and
$Z(W) \le 1 / (2^n)^3$, then `polarInfoSet (p_e / 2^m) W (n - m) = Finset.univ`. -/
theorem polarInfoSet_eq_univ_of_bhattacharyyaParam_le {p_e : ℝ} {n m : ℕ} (hm : m ≤ n)
    (hpe : 1 / (2 : ℝ) ^ n < p_e) (W : Kernel Bool Y) [IsMarkovKernel W]
    (hZ : bhattacharyyaParam W ≤ 1 / ((2 : ℝ) ^ n) ^ 3) :
    polarInfoSet (p_e / (2 : ℝ) ^ m) W (n - m) = Finset.univ := by
  ext b; simp only [mem_polarInfoSet_iff, Finset.mem_univ, iff_true]
  calc polarBhattacharyya W b
      ≤ (2 : ℝ) ^ (n - m) * bhattacharyyaParam W := polarBhattacharyya_le_two_pow_mul W b
    _ ≤ (2 : ℝ) ^ n * (1 / ((2 : ℝ) ^ n) ^ 3) :=
        mul_le_mul (pow_le_pow_right₀ (by norm_num) (Nat.sub_le n m)) hZ
          (bhattacharyyaParam_nonneg W) (by positivity)
    _ = (1 / (2 : ℝ) ^ n) / (2 : ℝ) ^ n := by field_simp
    _ < p_e / (2 : ℝ) ^ n := div_lt_div_of_pos_right hpe (by positivity)
    _ = (p_e / (2 : ℝ) ^ m) / (2 : ℝ) ^ (n - m) := by
        rw [div_div, ← pow_add, Nat.add_sub_of_le hm]

/-- Under `polarInfoSet_eq_univ_of_bhattacharyyaParam_le`, `polarCodeRate` equals `1`. -/
theorem polarCodeRate_eq_one_of_bhattacharyyaParam_le {p_e : ℝ} {n m : ℕ} (hm : m ≤ n)
    (hpe : 1 / (2 : ℝ) ^ n < p_e) (W : Kernel Bool Y) [IsMarkovKernel W]
    (hZ : bhattacharyyaParam W ≤ 1 / ((2 : ℝ) ^ n) ^ 3) :
    polarCodeRate (p_e / (2 : ℝ) ^ m) W (n - m) = 1 :=
  (polarCodeRate_eq_one_iff _ _ _).mpr (polarInfoSet_eq_univ_of_bhattacharyyaParam_le hm hpe W hZ)

/-- **Direct Rate-0 threshold condition**: if $n \ge 1$, $m \le n$, $p_e < 1$, and
$Z(W) \ge 1 - 1 / (2^n)^3$, then `polarInfoSet (p_e / 2^m) W (n - m) = ∅`. -/
theorem polarInfoSet_eq_empty_of_le_bhattacharyyaParam {p_e : ℝ} {n m : ℕ} (hn : 1 ≤ n)
    (hm : m ≤ n) (hpe1 : p_e < 1) (W : Kernel Bool Y) [IsMarkovKernel W]
    (hZ : 1 - 1 / ((2 : ℝ) ^ n) ^ 3 ≤ bhattacharyyaParam W) :
    polarInfoSet (p_e / (2 : ℝ) ^ m) W (n - m) = ∅ := by
  ext b; simp only [mem_polarInfoSet_iff, Finset.notMem_empty, iff_false, not_lt]
  have h2n_ge_two : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn
  have h1Zb : 1 - polarBhattacharyya W b ≤ 1 / ((2 : ℝ) ^ n) ^ 2 := by
    calc 1 - polarBhattacharyya W b
        ≤ (2 : ℝ) ^ (n - m) * (1 - bhattacharyyaParam W) :=
          one_sub_polarBhattacharyya_le_two_pow_mul W b
      _ ≤ (2 : ℝ) ^ n * (1 / ((2 : ℝ) ^ n) ^ 3) :=
          mul_le_mul (pow_le_pow_right₀ (by norm_num) (Nat.sub_le n m)) (by linarith)
            (sub_nonneg.mpr (bhattacharyyaParam_le_one W)) (by positivity)
      _ = 1 / ((2 : ℝ) ^ n) ^ 2 := by field_simp
  have h1Zb_quarter : 1 - polarBhattacharyya W b ≤ 1 / 4 :=
    h1Zb.trans (one_div_le_one_div_of_le (by norm_num)
      (by nlinarith : (4 : ℝ) ≤ ((2 : ℝ) ^ n) ^ 2))
  have hpe_le : (p_e / (2 : ℝ) ^ m) / (2 : ℝ) ^ (n - m) ≤ 1 / 2 := by
    rw [div_div, ← pow_add, Nat.add_sub_of_le hm]
    exact (div_le_div_of_nonneg_right hpe1.le (by positivity)).trans
      (one_div_le_one_div_of_le (by norm_num) h2n_ge_two)
  linarith

/-- Under `polarInfoSet_eq_empty_of_le_bhattacharyyaParam`, `polarCodeRate` equals `0`. -/
theorem polarCodeRate_eq_zero_of_le_bhattacharyyaParam {p_e : ℝ} {n m : ℕ} (hn : 1 ≤ n)
    (hm : m ≤ n) (hpe1 : p_e < 1) (W : Kernel Bool Y) [IsMarkovKernel W]
    (hZ : 1 - 1 / ((2 : ℝ) ^ n) ^ 3 ≤ bhattacharyyaParam W) :
    polarCodeRate (p_e / (2 : ℝ) ^ m) W (n - m) = 0 :=
  (polarCodeRate_eq_zero_iff _ _ _).mpr
    (polarInfoSet_eq_empty_of_le_bhattacharyyaParam hn hm hpe1 W hZ)

end PolarCodeConstruction

/-! ### Finite-alphabet ML error bound compatibility via `discreteChannelToKernel` -/

section DiscreteMLBound

private instance instFinitePolarStepOutput (Y : Type u) [Finite Y] (a : Bool) :
    Finite (PolarStepOutput Y a) :=
  match a with
  | false => inferInstanceAs (Finite (Y × Y))
  | true => inferInstanceAs (Finite (Y × Y × Bool))

private instance instFinitePolarOutput (Y : Type u) [Finite Y] :
    ∀ {n : ℕ} (b : Fin n → Bool), Finite (PolarOutput Y b)
  | 0, _ => inferInstanceAs (Finite Y)
  | n + 1, b =>
      @instFinitePolarStepOutput (PolarOutput Y (Fin.init b))
        (instFinitePolarOutput Y (Fin.init b)) (b (Fin.last n))

private instance instMeasurableSingletonClassPolarStepOutput (Y : Type u) [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (a : Bool) :
    MeasurableSingletonClass (PolarStepOutput Y a) :=
  match a with
  | false => inferInstanceAs (MeasurableSingletonClass (Y × Y))
  | true => inferInstanceAs (MeasurableSingletonClass (Y × Y × Bool))

private instance instMeasurableSingletonClassPolarOutput (Y : Type u) [MeasurableSpace Y]
    [MeasurableSingletonClass Y] :
    ∀ {n : ℕ} (b : Fin n → Bool), MeasurableSingletonClass (PolarOutput Y b)
  | 0, _ => inferInstanceAs (MeasurableSingletonClass Y)
  | n + 1, b =>
      @instMeasurableSingletonClassPolarStepOutput (PolarOutput Y (Fin.init b))
        (instMeasurableSpacePolarOutput Y (Fin.init b))
        (instMeasurableSingletonClassPolarOutput Y (Fin.init b)) (b (Fin.last n))

/-- Single-step "minus" PMF channel $W^0$ for a discrete channel `W : DiscreteChannel Bool Y`. -/
def polarChannelMinusPMF {Y : Type u} (W : DiscreteChannel Bool Y) :
    DiscreteChannel Bool (Y × Y) :=
  fun x₁ ↦ (PMF.uniformFintype Bool).bind fun x₂ ↦
    (W (xor x₁ x₂)).bind fun y₁ ↦ (W x₂).map fun y₂ ↦ (y₁, y₂)

/-- Single-step "plus" PMF channel $W^1$ for a discrete channel `W : DiscreteChannel Bool Y`. -/
def polarChannelPlusPMF {Y : Type u} (W : DiscreteChannel Bool Y) :
    DiscreteChannel Bool (Y × Y × Bool) :=
  fun x₂ ↦ (PMF.uniformFintype Bool).bind fun x₁ ↦
    (W (xor x₁ x₂)).bind fun y₁ ↦ (W x₂).map fun y₂ ↦ (y₁, y₂, x₁)

/-- Single-step PMF channel $W^a$ (`polarChannelMinusPMF` / `polarChannelPlusPMF`). -/
def polarChannelStepPMF {Y : Type u} (W : DiscreteChannel Bool Y) (a : Bool) :
    DiscreteChannel Bool (PolarStepOutput Y a) :=
  match a with | false => polarChannelMinusPMF W | true => polarChannelPlusPMF W

/-- Recursive $n$-step synthetic PMF channel $W_n^{(b)}$ for `W : DiscreteChannel Bool Y`. -/
def polarSyntheticPMF {Y : Type u} (W : DiscreteChannel Bool Y) :
    ∀ {n : ℕ} (b : Fin n → Bool), DiscreteChannel Bool (PolarOutput Y b)
  | 0, _ => W
  | n + 1, b => polarChannelStepPMF (polarSyntheticPMF W (Fin.init b)) (b (Fin.last n))

private lemma discreteChannelToKernel_polarChannelMinusPMF {Y : Type u} [Finite Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (W : DiscreteChannel Bool Y) :
    discreteChannelToKernel (polarChannelMinusPMF W) =
      polarChannelMinus (discreteChannelToKernel W) := by
  classical
  have := Fintype.ofFinite Y
  refine Kernel.ext fun x₁ ↦ ?_
  rw [Measure.ext_iff_singleton]
  rintro ⟨y₁, y₂⟩
  have hs : ({(y₁, y₂)} : Set (Y × Y)) = {y₁} ×ˢ {y₂} := by
    ext ⟨a, b⟩; simp [Prod.ext_iff]
  rw [discreteChannelToKernel_apply_singleton, polarChannelMinus_apply, add_apply, smul_apply,
    smul_apply, smul_eq_mul, smul_eq_mul, hs, Measure.prod_prod, Measure.prod_prod,
    discreteChannelToKernel_apply_singleton, discreteChannelToKernel_apply_singleton,
    discreteChannelToKernel_apply_singleton, discreteChannelToKernel_apply_singleton]
  unfold polarChannelMinusPMF
  simp only [PMF.bind_apply, PMF.map_apply, PMF.uniformFintype_apply, Fintype.card_bool,
    Nat.cast_ofNat, tsum_fintype, Fintype.sum_bool]
  have hsum : ∀ (a b : Bool),
      (∑ y : Y, W a y *
          ∑ z : Y, @ite ℝ≥0∞ ((y₁, y₂) = (y, z)) (Classical.propDecidable _) (W b z) 0) =
        W a y₁ * W b y₂ := fun a b ↦ by
    have hinner : ∀ y : Y,
        (∑ z : Y, @ite ℝ≥0∞ ((y₁, y₂) = (y, z)) (Classical.propDecidable _) (W b z) 0) =
          if y₁ = y then W b y₂ else 0 := fun y ↦ by
      by_cases hy : y₁ = y
      · subst hy
        rw [Finset.sum_eq_single y₂]
        · simp
        · intro z _ hz; simp [Prod.ext_iff, hz.symm]
        · intro hmem; exact absurd (Finset.mem_univ y₂) hmem
      · simp only [hy, ↓reduceIte]
        exact Finset.sum_eq_zero fun z _ ↦ by simp [Prod.ext_iff, hy]
    simp_rw [hinner]
    rw [Finset.sum_eq_single y₁]
    · simp
    · intro y _ hy; simp [hy.symm]
    · intro hmem; exact absurd (Finset.mem_univ y₁) hmem
  rw [hsum (xor x₁ true) true, hsum (xor x₁ false) false]
  exact add_comm _ _

private lemma discreteChannelToKernel_polarChannelPlusPMF {Y : Type u} [Finite Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (W : DiscreteChannel Bool Y) :
    discreteChannelToKernel (polarChannelPlusPMF W) =
      polarChannelPlus (discreteChannelToKernel W) := by
  classical
  have := Fintype.ofFinite Y
  refine Kernel.ext fun x₂ ↦ ?_
  rw [Measure.ext_iff_singleton]
  rintro ⟨y₁, y₂, x₁⟩
  rw [discreteChannelToKernel_apply_singleton, polarChannelPlus_apply, add_apply, smul_apply,
    smul_apply, smul_eq_mul, smul_eq_mul]
  have hm0 : Measurable (fun z : Y × Y ↦ (z.1, z.2, false)) :=
    measurable_fst.prodMk (measurable_snd.prodMk measurable_const)
  have hm1 : Measurable (fun z : Y × Y ↦ (z.1, z.2, true)) :=
    measurable_fst.prodMk (measurable_snd.prodMk measurable_const)
  rw [Measure.map_apply hm0 (measurableSet_singleton _),
    Measure.map_apply hm1 (measurableSet_singleton _)]
  have hpre0 : (fun z : Y × Y ↦ (z.1, z.2, false)) ⁻¹' {(y₁, y₂, x₁)} =
      if x₁ = false then {y₁} ×ˢ {y₂} else ∅ := by
    ext ⟨a, b⟩; cases x₁ <;> simp [Prod.ext_iff]
  have hpre1 : (fun z : Y × Y ↦ (z.1, z.2, true)) ⁻¹' {(y₁, y₂, x₁)} =
      if x₁ = true then {y₁} ×ˢ {y₂} else ∅ := by
    ext ⟨a, b⟩; cases x₁ <;> simp [Prod.ext_iff]
  rw [hpre0, hpre1]
  unfold polarChannelPlusPMF
  simp only [PMF.bind_apply, PMF.map_apply, PMF.uniformFintype_apply, Fintype.card_bool,
    Nat.cast_ofNat, tsum_fintype, Fintype.sum_bool]
  have hsum : ∀ (b a c : Bool),
      (∑ y : Y, W a y *
          ∑ z : Y, @ite ℝ≥0∞ ((y₁, y₂, x₁) = (y, z, b)) (Classical.propDecidable _) (W c z) 0) =
        if b = x₁ then W a y₁ * W c y₂ else 0 := fun b a c ↦ by
    by_cases hbx : b = x₁
    · subst hbx
      have hinner : ∀ y : Y,
          (∑ z : Y,
              @ite ℝ≥0∞ ((y₁, y₂, b) = (y, z, b)) (Classical.propDecidable _) (W c z) 0) =
            if y₁ = y then W c y₂ else 0 := fun y ↦ by
        by_cases hy : y₁ = y
        · subst hy
          rw [Finset.sum_eq_single y₂]
          · simp
          · intro z _ hz; simp [Prod.ext_iff, hz.symm]
          · intro hmem; exact absurd (Finset.mem_univ y₂) hmem
        · simp only [hy, ↓reduceIte]
          exact Finset.sum_eq_zero fun z _ ↦ by simp [Prod.ext_iff, hy]
      simp_rw [hinner]
      rw [Finset.sum_eq_single y₁]
      · simp
      · intro y _ hy; simp [hy.symm]
      · intro hmem; exact absurd (Finset.mem_univ y₁) hmem
    · simp only [hbx, ↓reduceIte]
      exact Finset.sum_eq_zero fun y _ ↦
        mul_eq_zero_of_right _ (Finset.sum_eq_zero fun z _ ↦ by simp [Prod.ext_iff, Ne.symm hbx])
  rw [hsum true (xor true x₂) x₂, hsum false (xor false x₂) x₂]
  cases x₁ <;>
    · simp only [↓reduceIte, Bool.true_eq_false, Bool.false_eq_true, mul_zero, zero_add, add_zero,
        measure_empty]
      rw [Measure.prod_prod, discreteChannelToKernel_apply_singleton,
        discreteChannelToKernel_apply_singleton]

private lemma discreteChannelToKernel_polarSyntheticPMF {Y : Type u} [Finite Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (W : DiscreteChannel Bool Y) :
    ∀ {n : ℕ} (b : Fin n → Bool),
      discreteChannelToKernel (polarSyntheticPMF W b) =
        polarSyntheticChannel (discreteChannelToKernel W) b
  | 0, _ => by rw [polarSyntheticChannel_zero]; rfl
  | n + 1, b => by
      have ih := discreteChannelToKernel_polarSyntheticPMF W (Fin.init b)
      have hstep : ∀ a : Bool,
          discreteChannelToKernel (polarChannelStepPMF (polarSyntheticPMF W (Fin.init b)) a) =
            polarChannelStep (discreteChannelToKernel (polarSyntheticPMF W (Fin.init b))) a := by
        rintro (_ | _)
        · rw [polarChannelStep_false]; exact discreteChannelToKernel_polarChannelMinusPMF _
        · rw [polarChannelStep_true]; exact discreteChannelToKernel_polarChannelPlusPMF _
      rw [polarSyntheticChannel_succ, ← ih]
      exact hstep (b (Fin.last n))

/-- Pointwise ML bit-error bound on the discrete synthetic channel `polarSyntheticPMF W b`
via `pairwiseMLBound`. -/
theorem pairwiseMLBound_polarSyntheticPMF_le {Y : Type u} [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (W : DiscreteChannel Bool Y) {n : ℕ} (b : Fin n → Bool) :
    pairwiseMLBound (polarSyntheticPMF W b) false true ≤
      polarBhattacharyya (discreteChannelToKernel W) b := by
  rw [polarBhattacharyya_def, ← discreteChannelToKernel_polarSyntheticPMF W b,
    bhattacharyyaParam_discreteChannelToKernel_eq_bhattacharyyaCoeff]
  exact pairwiseMLBound_le_bhattacharyyaCoeff (polarSyntheticPMF W b) false true

/-- **Synthetic-channel ML bit-error union bound across `polarInfoSet`** ($p_e \ge 0$) for any
discrete channel `W : DiscreteChannel Bool Y`. -/
theorem sum_pairwiseMLBound_polarInfoSet_le {p_e : ℝ} (hp : 0 ≤ p_e) {Y : Type u} [Fintype Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (W : DiscreteChannel Bool Y) (n : ℕ) :
    ∑ b ∈ polarInfoSet p_e (discreteChannelToKernel W) n,
      pairwiseMLBound (polarSyntheticPMF W b) false true ≤ p_e :=
  (Finset.sum_le_sum fun b _ ↦ pairwiseMLBound_polarSyntheticPMF_le W b).trans
    (sum_polarBhattacharyya_polarInfoSet_le hp (discreteChannelToKernel W) n)

end DiscreteMLBound

/-- **Lemma 2: Sufficient condition for Rate-0 and Rate-1 nodes**:
for $p_e \in (0, 1)$, there exists $n_0$ (depending only on $p_e$) such that for all measurable
output alphabets `Y`, all binary-input Markov kernels `W : Kernel Bool Y`, $n \ge n_0$, and
$m < n$, $Z(W) \le 2^{-3n}$ implies Rate-1 and $Z(W) \ge 1 - 2^{-3n}$ implies Rate-0 on
$\mathcal{C}_{\mathrm{polar}}$. -/
theorem exists_nat_polarCodeRate_eq_one_and_eq_zero {p_e : ℝ} (hpe0 : 0 < p_e) (hpe1 : p_e < 1) :
    ∃ n₀ : ℕ, ∀ {Y : Type u} [MeasurableSpace Y], ∀ ⦃n : ℕ⦄, n₀ ≤ n → ∀ ⦃m : ℕ⦄, m < n →
      ∀ (W : Kernel Bool Y) [IsMarkovKernel W],
        (bhattacharyyaParam W ≤ 1 / ((2 : ℝ) ^ n) ^ 3 →
          polarInfoSet (p_e / (2 : ℝ) ^ m) W (n - m) = Finset.univ ∧
          polarCodeRate (p_e / (2 : ℝ) ^ m) W (n - m) = 1) ∧
        (1 - 1 / ((2 : ℝ) ^ n) ^ 3 ≤ bhattacharyyaParam W →
          polarInfoSet (p_e / (2 : ℝ) ^ m) W (n - m) = ∅ ∧
          polarCodeRate (p_e / (2 : ℝ) ^ m) W (n - m) = 0) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / p_e)
  refine ⟨max k 1, fun {Y} _ n hn m hm W _ ↦ ?_⟩
  have hkn : k ≤ n := (le_max_left k 1).trans hn
  have h1n : 1 ≤ n := (le_max_right k 1).trans hn
  have hpe_lt : 1 / (2 : ℝ) ^ n < p_e := by
    have h1pe_lt : 1 / p_e < (2 : ℝ) ^ n :=
      hk.trans (by exact_mod_cast hkn.trans_lt Nat.lt_two_pow_self)
    rw [div_lt_iff₀ (by positivity)]; rwa [div_lt_iff₀ hpe0, mul_comm] at h1pe_lt
  exact ⟨fun hZ ↦ ⟨polarInfoSet_eq_univ_of_bhattacharyyaParam_le hm.le hpe_lt W hZ,
      polarCodeRate_eq_one_of_bhattacharyyaParam_le hm.le hpe_lt W hZ⟩,
    fun hZ ↦ ⟨polarInfoSet_eq_empty_of_le_bhattacharyyaParam h1n hm.le hpe1 W hZ,
      polarCodeRate_eq_zero_of_le_bhattacharyyaParam h1n hm.le hpe1 W hZ⟩⟩

/-- BMS-channel specialization of `exists_nat_polarCodeRate_eq_one_and_eq_zero`. -/
theorem IsBMSChannel.exists_nat_polarCodeRate_eq_one_and_eq_zero {p_e : ℝ}
    (hpe0 : 0 < p_e) (hpe1 : p_e < 1) :
    ∃ n₀ : ℕ, ∀ {Y : Type u} [MeasurableSpace Y], ∀ ⦃n : ℕ⦄, n₀ ≤ n → ∀ ⦃m : ℕ⦄, m < n →
      ∀ {W : Kernel Bool Y} [IsMarkovKernel W], IsBMSChannel W →
        (bhattacharyyaParam W ≤ 1 / ((2 : ℝ) ^ n) ^ 3 →
          polarInfoSet (p_e / (2 : ℝ) ^ m) W (n - m) = Finset.univ ∧
          polarCodeRate (p_e / (2 : ℝ) ^ m) W (n - m) = 1) ∧
        (1 - 1 / ((2 : ℝ) ^ n) ^ 3 ≤ bhattacharyyaParam W →
          polarInfoSet (p_e / (2 : ℝ) ^ m) W (n - m) = ∅ ∧
          polarCodeRate (p_e / (2 : ℝ) ^ m) W (n - m) = 0) := by
  obtain ⟨n₀, hn₀⟩ :=
    Papers.arxiv_2012_13378.exists_nat_polarCodeRate_eq_one_and_eq_zero hpe0 hpe1
  exact ⟨n₀, fun {Y} _ n hn m hm W _ _ ↦ hn₀ hn hm W⟩

/-! ### Upper bounds on the scaling exponent -/

section ScalingExponent

/-- For any $x \in [0, 2]$, $x \sqrt{2 - x^2} \le 2x - x^2$. -/
theorem mul_sqrt_two_sub_sq_le {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) :
    x * Real.sqrt (2 - x ^ 2) ≤ 2 * x - x ^ 2 := by
  have hsqrt : Real.sqrt (2 - x ^ 2) ≤ 2 - x := by
    rw [Real.sqrt_le_iff]; refine ⟨by linarith, ?_⟩
    linarith [sq_nonneg (1 - x), show (2 - x) ^ 2 - (2 - x ^ 2) = 2 * (1 - x) ^ 2 by ring]
  nlinarith

/-- One-step polarization ratios $(h(x^2) + h(y)) / (2 h(x))$ across $x \in (0, 1)$ and
$y \in [x\sqrt{2 - x^2}, 2x - x^2]$. -/
def scalingExponentStepSet (h : ℝ → ℝ) : Set ℝ :=
  {r : ℝ | ∃ x ∈ Set.Ioo (0 : ℝ) 1,
    ∃ y ∈ Set.Icc (x * Real.sqrt (2 - x ^ 2)) (2 * x - x ^ 2), r = (h (x ^ 2) + h y) / (2 * h x)}

/-- Definitional unfolding of `scalingExponentStepSet`. -/
theorem scalingExponentStepSet_def (h : ℝ → ℝ) :
    scalingExponentStepSet h = {r : ℝ | ∃ x ∈ Set.Ioo (0 : ℝ) 1,
      ∃ y ∈ Set.Icc (x * Real.sqrt (2 - x ^ 2)) (2 * x - x ^ 2),
        r = (h (x ^ 2) + h y) / (2 * h x)} := by rfl

/-- Membership characterization for `scalingExponentStepSet`. -/
@[grind =]
theorem mem_scalingExponentStepSet_iff (h : ℝ → ℝ) (r : ℝ) :
    r ∈ scalingExponentStepSet h ↔ ∃ x ∈ Set.Ioo (0 : ℝ) 1,
      ∃ y ∈ Set.Icc (x * Real.sqrt (2 - x ^ 2)) (2 * x - x ^ 2),
        r = (h (x ^ 2) + h y) / (2 * h x) := by rfl

/-- For every $h : \mathbb{R} \to \mathbb{R}$, `scalingExponentStepSet h` is nonempty. -/
theorem scalingExponentStepSet_nonempty (h : ℝ → ℝ) : (scalingExponentStepSet h).Nonempty :=
  ⟨(h ((1 / 2 : ℝ) ^ 2) + h (2 * (1 / 2 : ℝ) - (1 / 2 : ℝ) ^ 2)) / (2 * h (1 / 2)),
    1 / 2, ⟨by norm_num, by norm_num⟩, 2 * (1 / 2 : ℝ) - (1 / 2 : ℝ) ^ 2,
    ⟨mul_sqrt_two_sub_sq_le (by norm_num) (by norm_num), le_rfl⟩, rfl⟩

/-- **Definition 2: Upper bound on the scaling exponent**:
$\mu > 0$ witnessed by $h : [0, 1] \to [0, 1]$ with $h(0) = h(1) = 0$, $h > 0$ on $(0, 1)$, and
$\sup_{x \in (0, 1),\, y \in [x\sqrt{2 - x^2}, 2x - x^2]} (h(x^2) + h(y)) / (2 h(x)) < 2^{-1/\mu}$.
-/
def IsScalingExponentUpperBound (μ : ℝ) : Prop :=
  0 < μ ∧ ∃ h : ℝ → ℝ, h 0 = 0 ∧ h 1 = 0 ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x ∧ h x ≤ 1) ∧ (∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < h x) ∧
    BddAbove (scalingExponentStepSet h) ∧ sSup (scalingExponentStepSet h) < (2 : ℝ) ^ (-1 / μ)

/-- Definitional unfolding of `IsScalingExponentUpperBound`. -/
theorem isScalingExponentUpperBound_def (μ : ℝ) :
    IsScalingExponentUpperBound μ = (0 < μ ∧ ∃ h : ℝ → ℝ, h 0 = 0 ∧ h 1 = 0 ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x ∧ h x ≤ 1) ∧ (∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < h x) ∧
      BddAbove (scalingExponentStepSet h) ∧
      sSup (scalingExponentStepSet h) < (2 : ℝ) ^ (-1 / μ)) := by rfl

/-- Characterization of `IsScalingExponentUpperBound μ` in terms of the step set supremum. -/
@[grind =]
theorem isScalingExponentUpperBound_iff (μ : ℝ) :
    IsScalingExponentUpperBound μ ↔ 0 < μ ∧ ∃ h : ℝ → ℝ, h 0 = 0 ∧ h 1 = 0 ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x ∧ h x ≤ 1) ∧ (∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < h x) ∧
      BddAbove (scalingExponentStepSet h) ∧
      sSup (scalingExponentStepSet h) < (2 : ℝ) ^ (-1 / μ) := by rfl

/-- Every scaling exponent upper bound $\mu$ is strictly positive. -/
theorem IsScalingExponentUpperBound.pos {μ : ℝ} (hμ : IsScalingExponentUpperBound μ) :
    0 < μ := by rw [isScalingExponentUpperBound_iff] at hμ; exact hμ.1

/-- Equivalence between `IsScalingExponentUpperBound μ` and existence of a uniform contraction
factor $\rho < 2^{-1 / \mu}$. -/
theorem isScalingExponentUpperBound_iff_exists_lt (μ : ℝ) :
    IsScalingExponentUpperBound μ ↔
      0 < μ ∧ ∃ (h : ℝ → ℝ) (ρ : ℝ), h 0 = 0 ∧ h 1 = 0 ∧
        (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x ∧ h x ≤ 1) ∧ (∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < h x) ∧
        ρ < (2 : ℝ) ^ (-1 / μ) ∧ ∀ x ∈ Set.Ioo (0 : ℝ) 1,
          ∀ y ∈ Set.Icc (x * Real.sqrt (2 - x ^ 2)) (2 * x - x ^ 2),
            (h (x ^ 2) + h y) / (2 * h x) ≤ ρ := by
  rw [isScalingExponentUpperBound_iff]; constructor
  · rintro ⟨hμ, h, hh0, hh1, hIcc, hIoo, hbdd, hsup⟩
    exact ⟨hμ, h, sSup (scalingExponentStepSet h), hh0, hh1, hIcc, hIoo, hsup,
      fun x hx y hy ↦ le_csSup hbdd ⟨x, hx, y, hy, rfl⟩⟩
  · rintro ⟨hμ, h, ρ, hh0, hh1, hIcc, hIoo, hρ, hle⟩
    have hbdd : BddAbove (scalingExponentStepSet h) :=
      ⟨ρ, by rintro r ⟨x, hx, y, hy, rfl⟩; exact hle x hx y hy⟩
    refine ⟨hμ, h, hh0, hh1, hIcc, hIoo, hbdd,
      (csSup_le (scalingExponentStepSet_nonempty h) ?_).trans_lt hρ⟩
    rintro r ⟨x, hx, y, hy, rfl⟩; exact hle x hx y hy

/-- Upward monotonicity of `IsScalingExponentUpperBound`. -/
theorem IsScalingExponentUpperBound.mono {μ₁ μ₂ : ℝ} (h₁ : IsScalingExponentUpperBound μ₁)
    (h12 : μ₁ ≤ μ₂) : IsScalingExponentUpperBound μ₂ := by
  rw [isScalingExponentUpperBound_iff] at h₁ ⊢
  rcases h₁ with ⟨hμ₁, h, hh0, hh1, hIcc, hIoo, hbdd, hsup⟩
  have hexp : -1 / μ₁ ≤ -1 / μ₂ := by
    simpa [neg_div] using neg_le_neg (one_div_le_one_div_of_le hμ₁ h12)
  exact ⟨hμ₁.trans_le h12, h, hh0, hh1, hIcc, hIoo, hbdd,
    hsup.trans_le (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp)⟩

/-- One-step BEC polarization ratios $(h(x^2) + h(2x - x^2)) / (2 h(x))$ across $x \in (0, 1)$. -/
def becScalingExponentStepSet (h : ℝ → ℝ) : Set ℝ :=
  {r : ℝ | ∃ x ∈ Set.Ioo (0 : ℝ) 1, r = (h (x ^ 2) + h (2 * x - x ^ 2)) / (2 * h x)}

/-- Definitional unfolding of `becScalingExponentStepSet`. -/
theorem becScalingExponentStepSet_def (h : ℝ → ℝ) :
    becScalingExponentStepSet h =
      {r : ℝ | ∃ x ∈ Set.Ioo (0 : ℝ) 1, r = (h (x ^ 2) + h (2 * x - x ^ 2)) / (2 * h x)} := by rfl

/-- Membership characterization for `becScalingExponentStepSet`. -/
@[grind =]
theorem mem_becScalingExponentStepSet_iff (h : ℝ → ℝ) (r : ℝ) :
    r ∈ becScalingExponentStepSet h ↔
      ∃ x ∈ Set.Ioo (0 : ℝ) 1, r = (h (x ^ 2) + h (2 * x - x ^ 2)) / (2 * h x) := by rfl

/-- `becScalingExponentStepSet h` is a subset of `scalingExponentStepSet h`. -/
theorem becScalingExponentStepSet_subset (h : ℝ → ℝ) :
    becScalingExponentStepSet h ⊆ scalingExponentStepSet h := by
  rintro r ⟨x, hx, rfl⟩
  exact ⟨x, hx, 2 * x - x ^ 2,
    ⟨mul_sqrt_two_sub_sq_le hx.1.le (hx.2.le.trans (by norm_num)), le_rfl⟩, rfl⟩

/-- **BEC upper bound on the scaling exponent**:
$\mu > 0$ satisfies $\sup_{x \in (0, 1)} \frac{h(x^2) + h(2x - x^2)}{2 h(x)} < 2^{-1 / \mu}$. -/
def IsBECScalingExponentUpperBound (μ : ℝ) : Prop :=
  0 < μ ∧ ∃ h : ℝ → ℝ, h 0 = 0 ∧ h 1 = 0 ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x ∧ h x ≤ 1) ∧ (∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < h x) ∧
    BddAbove (becScalingExponentStepSet h) ∧ sSup (becScalingExponentStepSet h) < (2 : ℝ) ^ (-1 / μ)

/-- Definitional unfolding of `IsBECScalingExponentUpperBound`. -/
theorem isBECScalingExponentUpperBound_def (μ : ℝ) :
    IsBECScalingExponentUpperBound μ = (0 < μ ∧ ∃ h : ℝ → ℝ, h 0 = 0 ∧ h 1 = 0 ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x ∧ h x ≤ 1) ∧ (∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < h x) ∧
      BddAbove (becScalingExponentStepSet h) ∧
      sSup (becScalingExponentStepSet h) < (2 : ℝ) ^ (-1 / μ)) := by rfl

/-- Characterization of `IsBECScalingExponentUpperBound μ` in terms of the BEC step set supremum. -/
@[grind =]
theorem isBECScalingExponentUpperBound_iff (μ : ℝ) :
    IsBECScalingExponentUpperBound μ ↔ 0 < μ ∧ ∃ h : ℝ → ℝ, h 0 = 0 ∧ h 1 = 0 ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x ∧ h x ≤ 1) ∧ (∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < h x) ∧
      BddAbove (becScalingExponentStepSet h) ∧
      sSup (becScalingExponentStepSet h) < (2 : ℝ) ^ (-1 / μ) := by rfl

/-- Every BMS scaling exponent upper bound satisfies `IsBECScalingExponentUpperBound μ`. -/
theorem IsScalingExponentUpperBound.isBECScalingExponentUpperBound {μ : ℝ}
    (hμ : IsScalingExponentUpperBound μ) : IsBECScalingExponentUpperBound μ := by
  rw [isScalingExponentUpperBound_iff] at hμ; rw [isBECScalingExponentUpperBound_iff]
  rcases hμ with ⟨hμ0, h, hh0, hh1, hIcc, hIoo, hbdd, hsup⟩
  have hne : (becScalingExponentStepSet h).Nonempty := ⟨_, 1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hsub := becScalingExponentStepSet_subset h
  exact ⟨hμ0, h, hh0, hh1, hIcc, hIoo, hbdd.mono hsub,
    (csSup_le_csSup hbdd hne hsub).trans_lt hsup⟩

private lemma five_eighths_pow_mem_Ioo {k : ℕ} (hk : 1 ≤ k) :
    (5 / 8 : ℝ) ^ k ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨by positivity, (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk).trans_lt (by norm_num)⟩

private lemma five_eighths_pred_mem_Icc {k : ℕ} (hk : 2 ≤ k) :
    (5 / 8 : ℝ) ^ (k - 1) ∈
      Set.Icc ((5 / 8 : ℝ) ^ k * Real.sqrt (2 - ((5 / 8 : ℝ) ^ k) ^ 2))
        (2 * (5 / 8 : ℝ) ^ k - ((5 / 8 : ℝ) ^ k) ^ 2) := by
  set x := (5 / 8 : ℝ) ^ k
  have hx_pos : 0 < x := by positivity
  have hprev : (5 / 8 : ℝ) ^ (k - 1) = (8 / 5 : ℝ) * x := by
    calc (5 / 8 : ℝ) ^ (k - 1) = (8 / 5 : ℝ) * ((5 / 8 : ℝ) ^ (k - 1) * (5 / 8 : ℝ)) := by ring
      _ = (8 / 5 : ℝ) * (5 / 8 : ℝ) ^ ((k - 1) + 1) := by rw [pow_succ]
      _ = (8 / 5 : ℝ) * x := by rw [Nat.sub_add_cancel (by omega)]
  rw [hprev]; refine ⟨?_, ?_⟩
  · have hsqrt : Real.sqrt (2 - x ^ 2) ≤ 8 / 5 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith [sq_nonneg x]⟩
    nlinarith
  · nlinarith [(pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 5 / 8) (by norm_num) hk).trans
      (by norm_num : (5 / 8 : ℝ) ^ 2 ≤ 2 / 5)]

/-- **Universal lower bound $\mu > 2$ on any scaling exponent upper bound**. -/
theorem IsScalingExponentUpperBound.two_lt {μ : ℝ} (hμ : IsScalingExponentUpperBound μ) :
    2 < μ := by
  rcases (isScalingExponentUpperBound_iff_exists_lt μ).mp hμ with
    ⟨hμ0, h, ρ, _, _, hIcc, hIoo, hρ_lt, hstep⟩
  set x : ℕ → ℝ := fun k ↦ (5 / 8 : ℝ) ^ k
  set a : ℕ → ℝ := fun k ↦ h (x k)
  have hx_mem : ∀ (k : ℕ), 1 ≤ k → x k ∈ Set.Ioo (0 : ℝ) 1 := fun _ hk ↦ five_eighths_pow_mem_Ioo hk
  have ha_pos : ∀ (k : ℕ), 1 ≤ k → 0 < a k := fun k hk ↦ hIoo (x k) (hx_mem k hk)
  have hx_sq : ∀ k : ℕ, (x k) ^ 2 = x (2 * k) := fun k ↦ by dsimp [x]; rw [← pow_mul, mul_comm]
  have hrel : ∀ (k : ℕ), 1 ≤ k → ∀ {y : ℝ},
      y ∈ Set.Icc (x k * Real.sqrt (2 - (x k) ^ 2)) (2 * x k - (x k) ^ 2) →
      a (2 * k) + h y ≤ 2 * ρ * a k := fun k hk {y} hy ↦ by
    have hdiv := hstep (x k) (hx_mem k hk) y hy
    rw [div_le_iff₀ (mul_pos two_pos (ha_pos k hk)), hx_sq k] at hdiv; linarith
  have ha1 : a 2 ≤ 2 * ρ * a 1 := by
    have hx1 := hx_mem 1 (le_refl 1); set y₁ := 2 * x 1 - (x 1) ^ 2
    have hy1_mem : y₁ ∈ Set.Icc (x 1 * Real.sqrt (2 - (x 1) ^ 2)) (2 * x 1 - (x 1) ^ 2) :=
      ⟨mul_sqrt_two_sub_sq_le hx1.1.le (hx1.2.le.trans (by norm_num)), le_rfl⟩
    have hy1_Icc : y₁ ∈ Set.Icc (0 : ℝ) 1 := by dsimp [y₁, x]; constructor <;> norm_num
    linarith [(hIcc y₁ hy1_Icc).1, hrel 1 (le_refl 1) hy1_mem]
  have hrel_pred : ∀ (k : ℕ), 2 ≤ k → a (2 * k) + a (k - 1) ≤ 2 * ρ * a k := fun k hk ↦
    hrel k (by omega) (five_eighths_pred_mem_Icc hk)
  have ha5 : a 4 ≤ 2 * ρ * a 5 := by linarith [hrel_pred 5 (by decide), ha_pos 10 (by decide)]
  have ha6 : a 5 ≤ 2 * ρ * a 6 := by linarith [hrel_pred 6 (by decide), ha_pos 12 (by decide)]
  have ha7 : a 6 ≤ 2 * ρ * a 7 := by linarith [hrel_pred 7 (by decide), ha_pos 14 (by decide)]
  have ha8 : a 7 ≤ 2 * ρ * a 8 := by linarith [hrel_pred 8 (by decide), ha_pos 16 (by decide)]
  have hpos1 := ha_pos 1 (by decide); have hpos2 := ha_pos 2 (by decide)
  have hpos3 := ha_pos 3 (by decide); have hpos4 := ha_pos 4 (by decide)
  have hpos5 := ha_pos 5 (by decide); have hpos6 := ha_pos 6 (by decide)
  have hpos7 := ha_pos 7 (by decide); have hpos8 := ha_pos 8 (by decide)
  set S := 621 * a 1 + 901 * a 2 + 689 * a 3 + 1000 * a 4 +
    551 * a 5 + 800 * a 6 + 474 * a 7 + 689 * a 8
  have hS_pos : 0 < S := by positivity
  have hS_le : (29 / 20 : ℝ) * S ≤ (2 * ρ) * S := by
    dsimp [S]
    linarith [hrel_pred 2 (by decide), hrel_pred 3 (by decide), hrel_pred 4 (by decide)]
  have hρ_ge : (29 / 40 : ℝ) ≤ ρ := by linarith [le_of_mul_le_mul_right hS_le hS_pos]
  have hrpow_half : (2 : ℝ) ^ (-1 / 2 : ℝ) < 29 / 40 := by
    refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hexp_lt : (-1 / 2 : ℝ) < -1 / μ :=
    (Real.rpow_lt_rpow_left_iff one_lt_two).mp (hrpow_half.trans_le (hρ_ge.trans hρ_lt.le))
  rw [neg_div, neg_div, neg_lt_neg_iff] at hexp_lt
  rwa [one_div_lt_one_div hμ0 two_pos] at hexp_lt

/-- **Compactness uniform positive lower bound on $[\delta, 1 - \delta]$**:
any scaling-exponent witness $h$ with $h > 0$ on $(0, 1)$ and contraction factor $\rho > 0$ is
bounded below on $[\delta, 1 - \delta]$ by some $m > 0$ (without assuming continuity of $h$). -/
theorem exists_pos_le_of_scalingExponent_witness {h : ℝ → ℝ} {ρ : ℝ}
    (hIoo : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < h x) (hρ_pos : 0 < ρ)
    (hstep : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      ∀ y ∈ Set.Icc (x * Real.sqrt (2 - x ^ 2)) (2 * x - x ^ 2),
        (h (x ^ 2) + h y) / (2 * h x) ≤ ρ)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ∃ m > 0, ∀ x ∈ Set.Icc δ (1 - δ), m ≤ h x := by
  let U : ↥(Set.Ioo (0 : ℝ) 1) → Set ℝ := fun z ↦
    {x : ℝ | 0 < x ∧ x < 1 ∧ x * Real.sqrt (2 - x ^ 2) < z.1 ∧ z.1 < 2 * x - x ^ 2}
  have hU_open : ∀ z : ↥(Set.Ioo (0 : ℝ) 1), IsOpen (U z) := fun z ↦
    (isOpen_lt continuous_const continuous_id).inter <|
      (isOpen_lt continuous_id continuous_const).inter <|
        (isOpen_lt (continuous_id.mul (continuous_const.sub (continuous_id.pow 2)).sqrt)
          continuous_const).inter <| isOpen_lt continuous_const
          ((continuous_const.mul continuous_id).sub (continuous_id.pow 2))
  have hU_le : ∀ (z : ↥(Set.Ioo (0 : ℝ) 1)) {x : ℝ}, x ∈ U z → h z.1 / (2 * ρ) ≤ h x :=
    fun z {x} ⟨hx0, hx1, hlo, hhi⟩ ↦ by
      have hx2_pos : 0 < h (x ^ 2) :=
        hIoo (x ^ 2) ⟨pow_pos hx0 2, pow_lt_one₀ hx0.le hx1 (by norm_num)⟩
      have hdiv := hstep x ⟨hx0, hx1⟩ z.1 ⟨hlo.le, hhi.le⟩
      rw [div_le_iff₀ (mul_pos two_pos (hIoo x ⟨hx0, hx1⟩))] at hdiv
      rw [div_le_iff₀ (mul_pos two_pos hρ_pos)]; linarith
  have hcov : Set.Icc δ (1 - δ) ⊆ ⋃ z : ↥(Set.Ioo (0 : ℝ) 1), U z := fun x ⟨hx_lo, hx_hi⟩ ↦ by
    have hx0 : 0 < x := hδ0.trans_le hx_lo
    have hx1 : x < 1 := hx_hi.trans_lt (by linarith)
    have hstrict : x * Real.sqrt (2 - x ^ 2) < 2 * x - x ^ 2 := by
      have hsq : Real.sqrt (2 - x ^ 2) < 2 - x := by
        rw [Real.sqrt_lt' (by linarith)]
        linarith [sq_pos_of_pos (sub_pos.mpr hx1),
          show (2 - x) ^ 2 - (2 - x ^ 2) = 2 * (1 - x) ^ 2 by ring]
      nlinarith [mul_lt_mul_of_pos_left hsq hx0]
    set z₀ := (x * Real.sqrt (2 - x ^ 2) + (2 * x - x ^ 2)) / 2
    have hlo0 : 0 ≤ x * Real.sqrt (2 - x ^ 2) := mul_nonneg hx0.le (Real.sqrt_nonneg _)
    have hhi1 : 2 * x - x ^ 2 < 1 := by
      linarith [sq_pos_of_pos (sub_pos.mpr hx1), show 1 - (2 * x - x ^ 2) = (1 - x) ^ 2 by ring]
    have hz₀ : z₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [z₀]; linarith, by dsimp [z₀]; linarith⟩
    exact Set.mem_iUnion.mpr ⟨⟨z₀, hz₀⟩, hx0, hx1, by dsimp [z₀]; linarith, by dsimp [z₀]; linarith⟩
  obtain ⟨t, ht_cov⟩ := isCompact_Icc.elim_finite_subcover U hU_open hcov
  obtain ⟨z_δ, hz_δ_mem⟩ := Set.mem_iUnion.mp (ht_cov ⟨le_rfl, by linarith⟩)
  obtain ⟨hz_δ_t, _⟩ := Set.mem_iUnion.mp hz_δ_mem
  have ht_ne : t.Nonempty := ⟨z_δ, hz_δ_t⟩
  refine ⟨t.inf' ht_ne fun z ↦ h z.1 / (2 * ρ),
    (Finset.lt_inf'_iff ht_ne).mpr fun z _ ↦ div_pos (hIoo z.1 z.2) (mul_pos two_pos hρ_pos),
    fun x hx ↦ ?_⟩
  obtain ⟨z, hz_mem⟩ := Set.mem_iUnion.mp (ht_cov hx)
  obtain ⟨hz_t, hxU⟩ := Set.mem_iUnion.mp hz_mem
  exact (Finset.inf'_le (fun z ↦ h z.1 / (2 * ρ)) hz_t).trans (hU_le z hxU)

private def snocEquiv (n : ℕ) : (Fin n → Bool) × Bool ≃ (Fin (n + 1) → Bool) where
  toFun p := @Fin.snoc n (fun _ ↦ Bool) p.1 p.2
  invFun b := (Fin.init b, b (Fin.last n))
  left_inv := fun ⟨_, _⟩ ↦ by simp
  right_inv _ := by simp

/-- **$n$-step scaling-exponent witness contraction**:
$\sum_{b \in \{0, 1\}^n} h(Z(W_n^{(b)})) \le (2\rho)^n h(Z(W))$ for any scaling-exponent witness. -/
theorem sum_scalingExponent_witness_le {Y : Type u} [MeasurableSpace Y] (W : Kernel Bool Y)
    [IsMarkovKernel W] {h : ℝ → ℝ} {ρ : ℝ} (hh0 : h 0 = 0) (hh1 : h 1 = 0)
    (hIoo : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < h x) (hρ0 : 0 ≤ ρ)
    (hstep : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      ∀ y ∈ Set.Icc (x * Real.sqrt (2 - x ^ 2)) (2 * x - x ^ 2),
        (h (x ^ 2) + h y) / (2 * h x) ≤ ρ) :
    ∀ n : ℕ,
      (∑ b : Fin n → Bool, h (polarBhattacharyya W b)) ≤ (2 * ρ) ^ n * h (bhattacharyyaParam W)
  | 0 => by
      rw [Finset.univ_unique, Finset.sum_singleton, polarBhattacharyya_zero, pow_zero, one_mul]
  | n + 1 => by
      rw [← Equiv.sum_comp (snocEquiv n), Fintype.sum_prod_type]
      have hpair : ∀ b' : Fin n → Bool,
          (∑ a : Bool, h (polarBhattacharyya W (snocEquiv n (b', a)))) ≤
            (2 * ρ) * h (polarBhattacharyya W b') := fun b' ↦ by
        set x := polarBhattacharyya W b'
        have hx_nn : 0 ≤ x := polarBhattacharyya_nonneg W b'
        have hx_le1 : x ≤ 1 := polarBhattacharyya_le_one W b'
        let b₀ := @Fin.snoc n (fun _ ↦ Bool) b' false
        let b₁ := @Fin.snoc n (fun _ ↦ Bool) b' true
        have hb₁ : polarBhattacharyya W b₁ = x ^ 2 := by
          simpa [b₁, x, @Fin.init_snoc n (fun _ ↦ Bool) true b'] using
            polarBhattacharyya_succ_of_last_eq_true W b₁ (@Fin.snoc_last n (fun _ ↦ Bool) true b')
        have hb₀_lo : x * Real.sqrt (2 - x ^ 2) ≤ polarBhattacharyya W b₀ := by
          simpa [b₀, x, @Fin.init_snoc n (fun _ ↦ Bool) false b'] using
            le_polarBhattacharyya_succ_of_last_eq_false W b₀
              (@Fin.snoc_last n (fun _ ↦ Bool) false b')
        have hb₀_hi : polarBhattacharyya W b₀ ≤ 2 * x - x ^ 2 := by
          simpa [b₀, x, @Fin.init_snoc n (fun _ ↦ Bool) false b'] using
            polarBhattacharyya_succ_le_of_last_eq_false W b₀
              (@Fin.snoc_last n (fun _ ↦ Bool) false b')
        rw [Fintype.sum_bool]; dsimp [snocEquiv]
        change h (polarBhattacharyya W b₁) + h (polarBhattacharyya W b₀) ≤ 2 * ρ * h x
        rw [hb₁]
        rcases eq_or_lt_of_le hx_nn with hx0 | hx_pos
        · rw [← hx0] at hb₀_hi ⊢
          simp [le_antisymm (by linarith) (polarBhattacharyya_nonneg W b₀), hh0]
        · rcases eq_or_lt_of_le hx_le1 with hx_eq1 | hx_lt1
          · rw [hx_eq1] at hb₀_lo ⊢
            simp [le_antisymm (polarBhattacharyya_le_one W b₀)
              (by norm_num at hb₀_lo; exact hb₀_lo), hh1]
          · have hdiv := hstep x ⟨hx_pos, hx_lt1⟩ (polarBhattacharyya W b₀) ⟨hb₀_lo, hb₀_hi⟩
            rw [div_le_iff₀ (mul_pos two_pos (hIoo x ⟨hx_pos, hx_lt1⟩))] at hdiv; linarith
      calc (∑ b' : Fin n → Bool, ∑ a : Bool, h (polarBhattacharyya W (snocEquiv n (b', a))))
          ≤ ∑ b' : Fin n → Bool, (2 * ρ) * h (polarBhattacharyya W b') :=
            Finset.sum_le_sum fun b' _ ↦ hpair b'
        _ = (2 * ρ) * ∑ b' : Fin n → Bool, h (polarBhattacharyya W b') := by rw [← Finset.mul_sum]
        _ ≤ (2 * ρ) * ((2 * ρ) ^ n * h (bhattacharyyaParam W)) :=
            mul_le_mul_of_nonneg_left
              (sum_scalingExponent_witness_le W hh0 hh1 hIoo hρ0 hstep n) (by positivity)
        _ = (2 * ρ) ^ (n + 1) * h (bhattacharyyaParam W) := by rw [pow_succ']; ring

/-- The canonical polar scaling-exponent test function $h(x) = \sqrt{x (1 - x)}$. -/
def polarDefaultTestFn (x : ℝ) : ℝ := Real.sqrt (x * (1 - x))

/-- Definitional unfolding of `polarDefaultTestFn`. -/
theorem polarDefaultTestFn_def (x : ℝ) : polarDefaultTestFn x = Real.sqrt (x * (1 - x)) := by rfl

private lemma one_sub_mul_sqrt_two_sub_sq_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1 - x * Real.sqrt (2 - x ^ 2) ≤ (1 - x) * (1 - x ^ 2) := by
  have hsqrt : 1 + x - x ^ 2 ≤ Real.sqrt (2 - x ^ 2) := by
    rw [Real.le_sqrt (by nlinarith) (by nlinarith)]
    linarith [mul_nonneg (pow_nonneg (sub_nonneg.mpr hx1) 3) (by linarith : 0 ≤ 1 + x),
      show (2 - x ^ 2) - (1 + x - x ^ 2) ^ 2 = (1 - x) ^ 3 * (1 + x) by ring]
  linarith [mul_le_mul_of_nonneg_left hsqrt hx0]

private lemma polarDefaultTestFn_ratio_le {x y : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (x * Real.sqrt (2 - x ^ 2)) (2 * x - x ^ 2)) :
    (polarDefaultTestFn (x ^ 2) + polarDefaultTestFn y) / (2 * polarDefaultTestFn x) ≤
      Real.sqrt (63 / 64) := by
  rcases hx with ⟨hx0, hx1⟩; rcases hy with ⟨hy_lo, hy_hi⟩
  have hx1_sub : 0 < 1 - x := sub_pos.mpr hx1
  have hxx1_pos : 0 < x * (1 - x) := mul_pos hx0 hx1_sub
  have hhx_pos : 0 < polarDefaultTestFn x := Real.sqrt_pos.mpr hxx1_pos
  have hhx2 : polarDefaultTestFn (x ^ 2) = polarDefaultTestFn x * Real.sqrt (x * (1 + x)) := by
    dsimp [polarDefaultTestFn]; rw [← Real.sqrt_mul hxx1_pos.le]; congr 1; ring
  have h1y_nonneg : 0 ≤ 1 - y := by
    linarith [sq_nonneg (1 - x), show 1 - (2 * x - x ^ 2) = (1 - x) ^ 2 by ring]
  have h1y_le : 1 - y ≤ (1 - x) * (1 - x ^ 2) := by
    linarith [one_sub_mul_sqrt_two_sub_sq_le hx0.le hx1.le]
  have hy1y_le : y * (1 - y) ≤ (x * (1 - x)) * ((2 - x) * (1 - x ^ 2)) := by
    linarith [mul_le_mul hy_hi h1y_le h1y_nonneg (by nlinarith),
      show (2 * x - x ^ 2) * ((1 - x) * (1 - x ^ 2)) =
        (x * (1 - x)) * ((2 - x) * (1 - x ^ 2)) by ring]
  have hhy_le : polarDefaultTestFn y ≤
      polarDefaultTestFn x * Real.sqrt ((2 - x) * (1 - x ^ 2)) := by
    dsimp [polarDefaultTestFn]; rw [← Real.sqrt_mul hxx1_pos.le]; exact Real.sqrt_le_sqrt hy1y_le
  have hdiv_le :
      (polarDefaultTestFn (x ^ 2) + polarDefaultTestFn y) / (2 * polarDefaultTestFn x) ≤
        (Real.sqrt (x * (1 + x)) + Real.sqrt ((2 - x) * (1 - x ^ 2))) / 2 := by
    rw [div_le_iff₀ (mul_pos two_pos hhx_pos)]; nlinarith [hhx2, hhy_le]
  refine hdiv_le.trans ?_
  set u := Real.sqrt (x * (1 + x)); set v := Real.sqrt ((2 - x) * (1 - x ^ 2))
  have hu_sq : u ^ 2 = x * (1 + x) := Real.sq_sqrt (by positivity)
  have hv_sq : v ^ 2 = (2 - x) * (1 - x ^ 2) :=
    Real.sq_sqrt (mul_nonneg (by linarith) (by nlinarith))
  have huv_sq_le : (u + v) ^ 2 ≤ 63 / 16 := by
    rcases le_total x (3 / 4) with hx_lo | hx_hi
    · have hid : (63 / 16 : ℝ) - (u + v) ^ 2 =
          (1 / 20 : ℝ) * (5 * u - 4 * v) ^ 2 + (9 / 80 : ℝ) * (3 - 4 * x) * (1 + 4 * x ^ 2) -
            (9 / 4 : ℝ) * (u ^ 2 - x * (1 + x)) -
            (9 / 5 : ℝ) * (v ^ 2 - (2 - x) * (1 - x ^ 2)) := by ring
      rw [hu_sq, hv_sq, sub_self, sub_self] at hid
      linarith [show 0 ≤ (1 / 20 : ℝ) * (5 * u - 4 * v) ^ 2 by positivity,
        mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 80) (by linarith : 0 ≤ 3 - 4 * x))
          (by positivity : 0 ≤ 1 + 4 * x ^ 2)]
    · have hid : (63 / 16 : ℝ) - (u + v) ^ 2 =
          (1 / 2 : ℝ) * (u - 2 * v) ^ 2 + (15 / 16 : ℝ) * (4 * x - 3) +
            (3 / 2 : ℝ) * (1 - x) * (2 * (x - 1 / 4) ^ 2 + 3 / 8) -
            (3 / 2 : ℝ) * (u ^ 2 - x * (1 + x)) -
            3 * (v ^ 2 - (2 - x) * (1 - x ^ 2)) := by ring
      rw [hu_sq, hv_sq, sub_self, sub_self] at hid
      linarith [show 0 ≤ (1 / 2 : ℝ) * (u - 2 * v) ^ 2 by positivity,
        show 0 ≤ (15 / 16 : ℝ) * (4 * x - 3) by linarith,
        mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) hx1_sub.le)
          (by positivity : 0 ≤ 2 * (x - 1 / 4) ^ 2 + 3 / 8)]
  exact Real.le_sqrt_of_sq_le (by linarith : ((u + v) / 2) ^ 2 ≤ 63 / 64)

/-- **Concrete inhabitation of `IsScalingExponentUpperBound`**:
every $\mu \ge 90$ satisfies `IsScalingExponentUpperBound μ`, witnessed by $h(x) = \sqrt{x(1 - x)}$.
-/
theorem isScalingExponentUpperBound_of_ge {μ : ℝ} (hμ : 90 ≤ μ) :
    IsScalingExponentUpperBound μ := by
  rw [isScalingExponentUpperBound_iff_exists_lt]
  refine ⟨by linarith, polarDefaultTestFn, Real.sqrt (63 / 64), by simp [polarDefaultTestFn],
    by simp [polarDefaultTestFn], ?_, ?_, ?_, fun x hx y hy ↦ polarDefaultTestFn_ratio_le hx hy⟩
  · rintro x ⟨hx0, hx1⟩; refine ⟨Real.sqrt_nonneg _, ?_⟩
    rw [polarDefaultTestFn_def, Real.sqrt_le_one]; nlinarith [sq_nonneg (x - 1 / 2)]
  · rintro x ⟨hx0, hx1⟩; exact Real.sqrt_pos.mpr (mul_pos hx0 (sub_pos.mpr hx1))
  · have hpow90 : (Real.sqrt (63 / 64)) ^ (90 : ℕ) < ((2 : ℝ) ^ (-1 / 90 : ℝ)) ^ (90 : ℕ) := by
      rw [show (Real.sqrt (63 / 64)) ^ (90 : ℕ) = (63 / 64 : ℝ) ^ (45 : ℕ) by
          rw [show (90 : ℕ) = 2 * 45 by rfl, pow_mul, Real.sq_sqrt (by norm_num)],
        show ((2 : ℝ) ^ (-1 / 90 : ℝ)) ^ (90 : ℕ) = 1 / 2 by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num]
      norm_num
    have hexp : (-1 / 90 : ℝ) ≤ -1 / μ := by
      simpa [neg_div] using neg_le_neg (one_div_le_one_div_of_le (by norm_num) hμ)
    exact (lt_of_pow_lt_pow_left₀ 90 (by positivity) hpow90).trans_le
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp)

/-- Explicit concrete witness: $\mu = 90$ satisfies `IsScalingExponentUpperBound 90`. -/
theorem isScalingExponentUpperBound_ninety : IsScalingExponentUpperBound 90 :=
  isScalingExponentUpperBound_of_ge le_rfl

end ScalingExponent

end Papers.arxiv_2012_13378

end
