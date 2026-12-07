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

public import Papers.arxiv_2012_13378.PolarConstruction
public import Papers.arxiv_2012_13378.EntropyProcess
import Papers.arxiv_2012_13378.HauProcess
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# HAU Process Domination and Linear-Exponent Bound on Unpolarized Channels

Formalization of Hassani–Alishahi–Urbanke (HAU) process domination for $Z_n = Z(W_n)$ and
$2(1 - Z_n)$ and the linear-exponent unpolarized-channel cardinality and probability bounds
$O(2^{-k/\mu})$ (Lemma 1 of Mondelli et al. 2020, cited in Section III of Hashemi et al.,
`arXiv:2012.13378v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2012_13378.polarBhattacharyya_le_hauProcess`,
  `Papers.arxiv_2012_13378.flipBits`,
  `Papers.arxiv_2012_13378.flipBits_involutive`,
  `Papers.arxiv_2012_13378.two_mul_one_sub_polarBhattacharyya_le_hauProcess`.
- `Papers.arxiv_2012_13378.exists_card_unpolarized_linearExp_le`,
  `Papers.arxiv_2012_13378.exists_polarBhattacharyyaProb_linearExp_le`.

## Source correspondence

In `main.tex`:
- , Equations (26a) and (31)–(36): `polarBhattacharyya_le_hauProcess`,
  `flipBits`, `two_mul_one_sub_polarBhattacharyya_le_hauProcess`.
- `\eqref{eq:battaoldbd}`, `\eqref{eq:nummid1}` (Lemma 1 of Mondelli et al. 2020):
  `exists_card_unpolarized_linearExp_le`, `exists_polarBhattacharyyaProb_linearExp_le`.
-/

public section

namespace Papers.arxiv_2012_13378

open scoped BigOperators
open Finset Set InformationTheory MeasureTheory ProbabilityTheory

universe u

/-! ### Part 1: Domination of the Polarized Bhattacharyya Process by `hauProcess` -/

/-- Pointwise domination of $Z(W_n^{(b)})$ by the HAU bounding process starting at $Z(W)$. -/
theorem polarBhattacharyya_le_hauProcess {Y : Type u} [MeasurableSpace Y] (W : Kernel Bool Y)
    [IsMarkovKernel W] :
    ∀ {n : ℕ} (b : Fin n → Bool),
      polarBhattacharyya W b ≤ hauProcess (bhattacharyyaParam W) b
  | 0, b => by rw [polarBhattacharyya_zero, hauProcess_zero]
  | n + 1, b => by
      rw [hauProcess_succ]
      have ih := polarBhattacharyya_le_hauProcess W (Fin.init b)
      cases hb : b (Fin.last n)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        linarith [polarBhattacharyya_succ_le_of_last_eq_false W b hb,
          sq_nonneg (polarBhattacharyya W (Fin.init b))]
      · simp only [↓reduceIte]; rw [polarBhattacharyya_succ_of_last_eq_true W b hb]
        exact pow_le_pow_left₀ (polarBhattacharyya_nonneg W (Fin.init b)) ih 2

/-- Bitwise negation of a bit-path `b : Fin n → Bool`, sending each coordinate `i` to `!b i`. -/
def flipBits {n : ℕ} (b : Fin n → Bool) : Fin n → Bool := fun i ↦ !b i

/-- Definitional unfolding of `flipBits`. -/
theorem flipBits_def {n : ℕ} (b : Fin n → Bool) : flipBits b = fun i ↦ !b i := by rfl

/-- Pointwise evaluation of `flipBits` at coordinate `i`. -/
@[grind =]
theorem flipBits_apply {n : ℕ} (b : Fin n → Bool) (i : Fin n) : flipBits b i = !b i := by rfl

/-- `flipBits` is an involution on `Fin n → Bool`. -/
theorem flipBits_involutive {n : ℕ} : Function.Involutive (flipBits (n := n)) :=
  fun b ↦ funext fun i ↦ Bool.not_not (b i)

noncomputable section

/-- Pointwise domination of the reflected Bhattacharyya process $2(1 - Z(W_n^{(b)}))$ by the HAU
bounding process starting at $2(1 - Z(W))$ along `flipBits b`. -/
theorem two_mul_one_sub_polarBhattacharyya_le_hauProcess {Y : Type u} [MeasurableSpace Y]
    (W : Kernel Bool Y) [IsMarkovKernel W] :
    ∀ {n : ℕ} (b : Fin n → Bool),
      2 * (1 - polarBhattacharyya W b) ≤
        hauProcess (2 * (1 - bhattacharyyaParam W)) (flipBits b)
  | 0, b => by rw [polarBhattacharyya_zero, hauProcess_zero]
  | n + 1, b => by
      have hinit : Fin.init (flipBits b) = flipBits (Fin.init b) := funext fun _ ↦ rfl
      rw [hauProcess_succ, flipBits_apply, hinit]
      set Z' := polarBhattacharyya W (Fin.init b)
      have ih := two_mul_one_sub_polarBhattacharyya_le_hauProcess W (Fin.init b)
      cases hb : b (Fin.last n)
      · simp only [Bool.not_false, ↓reduceIte]
        have hlo := le_polarBhattacharyya_succ_of_last_eq_false W b hb
        have hquad := one_sub_mul_sqrt_two_sub_sq_le (polarBhattacharyya_nonneg W (Fin.init b))
          (polarBhattacharyya_le_one W (Fin.init b))
        exact (by linarith : 2 * (1 - polarBhattacharyya W b) ≤ (2 * (1 - Z')) ^ 2).trans
          (pow_le_pow_left₀ (by linarith [polarBhattacharyya_le_one W (Fin.init b)]) ih 2)
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [polarBhattacharyya_succ_of_last_eq_true W b hb]
        nlinarith [polarBhattacharyya_nonneg W (Fin.init b),
          polarBhattacharyya_le_one W (Fin.init b)]

/-! ### Part 2: Linear-Exponent Unpolarized-Channel Bound ($O(2^{-k/\mu})$) -/

private abbrev symIcc (x : ℝ) : Set ℝ := Set.Icc x (1 - x)

private def prefixBits {n k : ℕ} (hk : k ≤ n) (b : Fin n → Bool) : Fin k → Bool :=
  fun i ↦ b ⟨i, Nat.lt_of_lt_of_le i.isLt hk⟩

private def suffixBits {n k : ℕ} (_hk : k ≤ n) (b : Fin n → Bool) : Fin (n - k) → Bool :=
  fun i ↦ b ⟨k + i, by have := i.isLt; omega⟩

private def splitBitsEquiv {n k : ℕ} (hk : k ≤ n) :
    ((Fin k → Bool) × (Fin (n - k) → Bool)) ≃ (Fin n → Bool) where
  toFun p := appendBits hk p.1 p.2
  invFun b := (prefixBits hk b, suffixBits hk b)
  left_inv := fun ⟨v, u⟩ ↦ by
    ext i
    · dsimp [prefixBits]; rw [appendBits_apply]; simp [i.isLt]
    · dsimp [suffixBits]; rw [appendBits_apply]
      have hnot : ¬(k + (i : ℕ) < k) := by omega
      simp only [hnot, ↓reduceDIte]; exact congrArg u (Fin.ext (by simp))
  right_inv b := by
    funext i; dsimp only [prefixBits, suffixBits]; rw [appendBits_apply]
    split_ifs with h
    · rfl
    · exact congrArg b (Fin.ext (by have := i.isLt; dsimp; omega))

private lemma mem_filter_univ_intro {α : Type*} [Fintype α] {P : α → Prop} {inst : DecidablePred P}
    {a : α} (h : P a) : a ∈ @Finset.filter α P inst Finset.univ :=
  (@Finset.mem_filter α P inst Finset.univ a).mpr ⟨Finset.mem_univ a, h⟩

private lemma card_filter_splitBits {n r : ℕ} (hr : r ≤ n)
    (P : (Fin n → Bool) → Prop) {inst₁ : DecidablePred P}
    [inst₂ : ∀ v, DecidablePred fun u : Fin (n - r) → Bool ↦ P (appendBits hr v u)] :
    (@Finset.filter _ P inst₁ Finset.univ).card =
      ∑ v : Fin r → Bool,
        (@Finset.filter _ (fun u : Fin (n - r) → Bool ↦ P (appendBits hr v u))
          (inst₂ v) Finset.univ).card := by
  simp_rw [Finset.card_filter]
  rw [← Equiv.sum_comp (splitBitsEquiv hr), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases h : P (appendBits hr v u) <;> simp [splitBitsEquiv, h]

@[simp]
private lemma prefixBits_appendBits {n k : ℕ} (hk : k ≤ n) (v : Fin k → Bool)
    (u : Fin (n - k) → Bool) : prefixBits hk (appendBits hk v u) = v :=
  congrArg Prod.fst ((splitBitsEquiv hk).left_inv (v, u))

private lemma card_filter_prefixBits {n r : ℕ} (hr : r ≤ n)
    (P : (Fin r → Bool) → Prop)
    {inst₁ : DecidablePred fun b : Fin n → Bool ↦ P (prefixBits hr b)}
    {inst₂ : DecidablePred P} :
    (@Finset.filter _ (fun b : Fin n → Bool ↦ P (prefixBits hr b)) inst₁ Finset.univ).card =
      (@Finset.filter _ P inst₂ Finset.univ).card * 2 ^ (n - r) := by
  classical
  have h1 : @Finset.filter (Fin n → Bool) (fun b ↦ P (prefixBits hr b)) inst₁ Finset.univ =
      Finset.univ.filter (fun b : Fin n → Bool ↦ P (prefixBits hr b)) := by ext; simp
  have h2 : @Finset.filter (Fin r → Bool) P inst₂ Finset.univ =
      Finset.univ.filter P := by ext; simp
  rw [h1, h2, card_filter_splitBits hr (fun b ↦ P (prefixBits hr b))]
  have h : ∀ v : Fin r → Bool, (Finset.univ.filter fun u : Fin (n - r) → Bool ↦
      P (prefixBits hr (appendBits hr v u))).card = if P v then 2 ^ (n - r) else 0 :=
    fun v ↦ by by_cases hv : P v <;> simp [hv]
  simp_rw [h, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]

@[simp]
private lemma prefixBits_self {m : ℕ} (u : Fin m → Bool) : prefixBits le_rfl u = u := rfl

private lemma polarBhattacharyya_prefixBits_appendBits {Y : Type u} [MeasurableSpace Y]
    (W : Kernel Bool Y) [IsMarkovKernel W] {k r j : ℕ} (hr : r ≤ k) (hj : j ≤ k - r)
    (v : Fin r → Bool) (u : Fin (k - r) → Bool) :
    polarBhattacharyya (polarSyntheticChannel W v) (prefixBits hj u) =
      polarBhattacharyya W (prefixBits (by omega : r + j ≤ k) (appendBits hr v u)) := by
  have h_rj : r + j ≤ k := by omega
  let u₀ : Fin (r + j - r) → Bool := fun i ↦ u ⟨i, by omega⟩
  have h1 : prefixBits h_rj (appendBits hr v u) = appendBits (Nat.le_add_right r j) v u₀ := by
    funext i; dsimp [prefixBits, u₀]
    by_cases hi : (i : ℕ) < r <;> simp [appendBits_apply, hi]
  rw [h1, polarBhattacharyya_appendBits]
  have hcast : ∀ {m₁ m₂ : ℕ} (h : m₁ = m₂) (a : Fin m₁ → Bool) (b : Fin m₂ → Bool),
      (∀ i : Fin m₁, a i = b ⟨i, h ▸ i.isLt⟩) →
      polarBhattacharyya (polarSyntheticChannel W v) a =
        polarBhattacharyya (polarSyntheticChannel W v) b := by
    intro m₁ m₂ h a b hab; subst h; exact congrArg _ (funext hab)
  exact hcast (Nat.add_sub_cancel_left r j).symm (prefixBits hj u) u₀ fun _ ↦ rfl

private lemma two_mul_two_rpow (e : ℝ) : 2 * (2 : ℝ) ^ e = (2 : ℝ) ^ (1 + e) := by
  rw [Real.rpow_add two_pos, Real.rpow_one]

private lemma zerosCount_succ_back {n : ℕ} (b : Fin (n + 1) → Bool) :
    zerosCount b = zerosCount (Fin.init b) + (if b (Fin.last n) = false then 1 else 0) := by
  have h1 := onesCount_add_zerosCount b; have h2 := onesCount_add_zerosCount (Fin.init b)
  have h3 := onesCount_succ_back b; cases hb : b (Fin.last n) <;> simp [hb] at h3 ⊢ <;> omega

private lemma one_step_polarBhattacharyya_le {Y : Type u} [MeasurableSpace Y]
    (W : Kernel Bool Y) [IsMarkovKernel W] {n : ℕ} (b : Fin (n + 1) → Bool) :
    polarBhattacharyya W b ≤ 2 * polarBhattacharyya W (Fin.init b) := by
  cases hb : b (Fin.last n)
  · linarith [polarBhattacharyya_succ_le_of_last_eq_false W b hb,
      sq_nonneg (polarBhattacharyya W (Fin.init b))]
  · nlinarith [polarBhattacharyya_succ_of_last_eq_true W b hb,
      polarBhattacharyya_nonneg W (Fin.init b), polarBhattacharyya_le_one W (Fin.init b)]

private lemma one_step_one_sub_polarBhattacharyya_le {Y : Type u} [MeasurableSpace Y]
    (W : Kernel Bool Y) [IsMarkovKernel W] {n : ℕ} (b : Fin (n + 1) → Bool) :
    1 - polarBhattacharyya W b ≤ 2 * (1 - polarBhattacharyya W (Fin.init b)) := by
  have hZ0 := polarBhattacharyya_nonneg W (Fin.init b)
  have hZ1 := polarBhattacharyya_le_one W (Fin.init b)
  cases hb : b (Fin.last n)
  · have hsqrt : 1 ≤ Real.sqrt (2 - polarBhattacharyya W (Fin.init b) ^ 2) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith)
    linarith [le_polarBhattacharyya_succ_of_last_eq_false W b hb, le_mul_of_one_le_right hZ0 hsqrt]
  · rw [polarBhattacharyya_succ_of_last_eq_true W b hb]; nlinarith

private lemma small_drift_of_avoid {Y : Type u} [MeasurableSpace Y] (W : Kernel Bool Y)
    [IsMarkovKernel W] {M : ℕ} (hM : 4 ≤ M) :
    ∀ {m : ℕ} (u : Fin m → Bool), bhattacharyyaParam W < (2 : ℝ) ^ (-(M : ℝ)) →
      (∀ (j : ℕ) (hj : j ≤ m),
        polarBhattacharyya W (prefixBits hj u) ∉ symIcc ((2 : ℝ) ^ (-(M : ℝ)))) →
      polarBhattacharyya W u < (2 : ℝ) ^ (-(M : ℝ)) ∧
        polarBhattacharyya W u ≤ (2 : ℝ) ^ ((m : ℝ) - ((M : ℝ) + 1) * (onesCount u : ℝ))
  | 0, u, hW, _ => by
      simp only [polarBhattacharyya_zero, onesCount_zero, Nat.cast_zero, mul_zero, sub_zero,
        Real.rpow_zero]
      exact ⟨hW, bhattacharyyaParam_le_one W⟩
  | m + 1, u, hW, havoid => by
      rcases small_drift_of_avoid W hM (Fin.init u) hW
        (fun j hj ↦ havoid j (Nat.le_succ_of_le hj)) with ⟨hlt, hbd⟩
      have hδ_le : (2 : ℝ) ^ (-(M : ℝ)) ≤ 1 / 16 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (by linarith [show (4 : ℝ) ≤ M by exact_mod_cast hM] : -(M : ℝ) ≤ -4)).trans_eq
          (by norm_num)
      have hlt' : polarBhattacharyya W u < (2 : ℝ) ^ (-(M : ℝ)) := by
        by_contra! hge
        have hnot := havoid (m + 1) le_rfl
        rw [prefixBits_self] at hnot
        exact hnot ⟨hge, by linarith [one_step_polarBhattacharyya_le W u]⟩
      refine ⟨hlt', ?_⟩
      have hones := onesCount_succ_back u
      cases hb : u (Fin.last m)
      · simp only [hb, Bool.false_eq_true, ↓reduceIte, add_zero] at hones; rw [hones]
        refine ((one_step_polarBhattacharyya_le W u).trans
          (mul_le_mul_of_nonneg_left hbd two_pos.le)).trans_eq ?_
        rw [two_mul_two_rpow]; congr 1; push_cast; ring
      · simp only [hb, ↓reduceIte] at hones
        rw [polarBhattacharyya_succ_of_last_eq_true W u hb, sq, hones]
        refine (mul_le_mul hlt.le hbd (polarBhattacharyya_nonneg W _) (by positivity)).trans_eq ?_
        rw [← Real.rpow_add two_pos]; congr 1; push_cast; ring

private lemma large_drift_of_avoid {Y : Type u} [MeasurableSpace Y] (W : Kernel Bool Y)
    [IsMarkovKernel W] {M : ℕ} (hM : 4 ≤ M) :
    ∀ {m : ℕ} (u : Fin m → Bool), 1 - bhattacharyyaParam W < (2 : ℝ) ^ (-(M : ℝ)) →
      (∀ (j : ℕ) (hj : j ≤ m),
        polarBhattacharyya W (prefixBits hj u) ∉ symIcc ((2 : ℝ) ^ (-(M : ℝ)))) →
      1 - polarBhattacharyya W u < (2 : ℝ) ^ (-(M : ℝ)) ∧
        1 - polarBhattacharyya W u ≤ (2 : ℝ) ^ ((m : ℝ) - (M : ℝ) * (zerosCount u : ℝ))
  | 0, u, hW, _ => by
      simp only [polarBhattacharyya_zero, zerosCount_zero, Nat.cast_zero, mul_zero, sub_zero,
        Real.rpow_zero]
      exact ⟨hW, by linarith [bhattacharyyaParam_nonneg W]⟩
  | m + 1, u, hW, havoid => by
      rcases large_drift_of_avoid W hM (Fin.init u) hW
        (fun j hj ↦ havoid j (Nat.le_succ_of_le hj)) with ⟨hlt, hbd⟩
      have hδ_le : (2 : ℝ) ^ (-(M : ℝ)) ≤ 1 / 16 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (by linarith [show (4 : ℝ) ≤ M by exact_mod_cast hM] : -(M : ℝ) ≤ -4)).trans_eq
          (by norm_num)
      have hlt' : 1 - polarBhattacharyya W u < (2 : ℝ) ^ (-(M : ℝ)) := by
        by_contra! hge
        have hnot := havoid (m + 1) le_rfl
        rw [prefixBits_self] at hnot
        exact hnot ⟨by linarith [one_step_one_sub_polarBhattacharyya_le W u], by linarith⟩
      refine ⟨hlt', ?_⟩
      have hZ0 := polarBhattacharyya_nonneg W (Fin.init u)
      have hZ1 := polarBhattacharyya_le_one W (Fin.init u)
      have hzeros := zerosCount_succ_back u
      cases hb : u (Fin.last m)
      · simp only [hb, ↓reduceIte] at hzeros; rw [hzeros]
        have hstep : 1 - polarBhattacharyya W u ≤
            (2 * (1 - polarBhattacharyya W (Fin.init u))) *
              (1 - polarBhattacharyya W (Fin.init u)) := by
          nlinarith [le_polarBhattacharyya_succ_of_last_eq_false W u hb,
            one_sub_mul_sqrt_two_sub_sq_le hZ0 hZ1]
        have h2Y : 2 * (1 - polarBhattacharyya W (Fin.init u)) ≤ 2 * (2 : ℝ) ^ (-(M : ℝ)) := by
          linarith [hlt.le]
        refine (hstep.trans (mul_le_mul h2Y hbd (by linarith) (by positivity))).trans_eq ?_
        rw [two_mul_two_rpow, ← Real.rpow_add two_pos]; congr 1; push_cast; ring
      · simp only [hb, Bool.true_eq_false, ↓reduceIte, add_zero] at hzeros; rw [hzeros]
        refine ((one_step_one_sub_polarBhattacharyya_le W u).trans
          (mul_le_mul_of_nonneg_left hbd two_pos.le)).trans_eq ?_
        rw [two_mul_two_rpow]; congr 1; push_cast; ring

private lemma card_avoid_mid_and_mem_linearExp_le {Y' : Type u} [MeasurableSpace Y']
    (W' : Kernel Bool Y') [IsMarkovKernel W'] {M m k : ℕ} {ν : ℝ} (hM : 4 ≤ M)
    (hm_scale : (m : ℝ) + ν * (k : ℝ) ≤ ((M : ℝ) / 16) * (m : ℝ)) :
    ((Finset.univ.filter fun u : Fin m → Bool ↦
        (∀ (j : ℕ) (hj : j ≤ m),
          polarBhattacharyya W' (prefixBits hj u) ∉ symIcc ((2 : ℝ) ^ (-(M : ℝ)))) ∧
        polarBhattacharyya W' u ∈ symIcc ((2 : ℝ) ^ (-ν * (k : ℝ)))).card : ℝ) ≤
      2 * (2 : ℝ) ^ ((m : ℝ) * (2 / 5 : ℝ)) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hsub : (Finset.univ.filter fun u : Fin m → Bool ↦
        (∀ (j : ℕ) (hj : j ≤ m),
          polarBhattacharyya W' (prefixBits hj u) ∉ symIcc ((2 : ℝ) ^ (-(M : ℝ)))) ∧
        polarBhattacharyya W' u ∈ symIcc ((2 : ℝ) ^ (-ν * (k : ℝ)))) ⊆
      (Finset.univ.filter fun u : Fin m → Bool ↦ (onesCount u : ℝ) ≤ (1 / 16 : ℝ) * (m : ℝ)) ∪
        (Finset.univ.filter fun u : Fin m → Bool ↦
          (zerosCount u : ℝ) ≤ (1 / 16 : ℝ) * (m : ℝ)) := by
    intro u hu; rcases (Finset.mem_filter.mp hu).2 with ⟨havoid, hlo_end, hhi_end⟩
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    have h0 := havoid 0 (Nat.zero_le m); rw [polarBhattacharyya_zero] at h0
    by_cases hW_small : bhattacharyyaParam W' < (2 : ℝ) ^ (-(M : ℝ))
    · left; refine ⟨Finset.mem_univ u, ?_⟩
      have hexp := (Real.rpow_le_rpow_left_iff one_lt_two).mp
        (hlo_end.trans (small_drift_of_avoid W' hM u hW_small havoid).2)
      have hM_mul : (M : ℝ) * (onesCount u : ℝ) ≤ ((M : ℝ) / 16) * (m : ℝ) := by
        linarith [Nat.cast_nonneg (α := ℝ) (onesCount u)]
      exact le_of_mul_le_mul_left (hM_mul.trans_eq (by ring)) hM_pos
    · right; refine ⟨Finset.mem_univ u, ?_⟩
      have hW_large : 1 - bhattacharyyaParam W' < (2 : ℝ) ^ (-(M : ℝ)) := by
        by_contra! hge; exact h0 ⟨le_of_not_gt hW_small, by linarith⟩
      have hexp := (Real.rpow_le_rpow_left_iff one_lt_two).mp
        ((by linarith : (2 : ℝ) ^ (-ν * (k : ℝ)) ≤ 1 - polarBhattacharyya W' u).trans
          (large_drift_of_avoid W' hM u hW_large havoid).2)
      have hM_mul : (M : ℝ) * (zerosCount u : ℝ) ≤ ((M : ℝ) / 16) * (m : ℝ) := by linarith
      exact le_of_mul_le_mul_left (hM_mul.trans_eq (by ring)) hM_pos
  have hent : (2 : ℝ) ^ (-(m : ℝ) * (1 - binEntropyBaseTwo (1 / 16))) * (2 : ℝ) ^ m ≤
      (2 : ℝ) ^ ((m : ℝ) * (2 / 5 : ℝ)) := by
    rw [← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_add two_pos]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by nlinarith [binEntropyBaseTwo_one_sixteenth_lt, Nat.cast_nonneg (α := ℝ) m])
  have hones := ((div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)).mp
    (card_onesCount_le_floor_div_le (n₁ := m) (ε := 1 / 16) (by norm_num) (by norm_num))).trans
    hent
  have hzeros := ((div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)).mp
    (card_zerosCount_le_floor_div_le (n₁ := m) (ε := 1 / 16) (by norm_num) (by norm_num))).trans
    hent
  refine (?_ : _ ≤ ((Finset.univ.filter fun u : Fin m → Bool ↦
        (onesCount u : ℝ) ≤ (1 / 16 : ℝ) * (m : ℝ)).card : ℝ) +
      ((Finset.univ.filter fun u : Fin m → Bool ↦
        (zerosCount u : ℝ) ≤ (1 / 16 : ℝ) * (m : ℝ)).card : ℝ)).trans (by linarith)
  exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

private lemma sum_Icc_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (a b : ℕ) :
    (∑ t ∈ Finset.Icc a b, r ^ t) ≤ r ^ a / (1 - r) := by
  have hrange : ∀ m : ℕ, (∑ i ∈ Finset.range m, r ^ i) ≤ 1 / (1 - r) := fun m ↦ by
    rw [geom_sum_eq hr1.ne, show (r ^ m - 1) / (r - 1) = (1 - r ^ m) / (1 - r) by
      have : r - 1 ≠ 0 := sub_ne_zero.mpr hr1.ne; field_simp; ring]
    exact div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hr0 m)) (sub_pos.mpr hr1).le
  have hsub : Finset.Icc a b ⊆ (Finset.range (b + 1)).image (fun i ↦ a + i) := fun t ht ↦ by
    have ht' := Finset.mem_Icc.mp ht
    exact Finset.mem_image.mpr ⟨t - a, Finset.mem_range.mpr (by omega), by omega⟩
  calc (∑ t ∈ Finset.Icc a b, r ^ t)
    _ ≤ ∑ t ∈ (Finset.range (b + 1)).image (fun i ↦ a + i), r ^ t :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ pow_nonneg hr0 _
    _ = r ^ a * ∑ i ∈ Finset.range (b + 1), r ^ i := by
        rw [Finset.sum_image fun _ _ _ _ h ↦ Nat.add_left_cancel h, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ pow_add r a _
    _ ≤ r ^ a * (1 / (1 - r)) := mul_le_mul_of_nonneg_left (hrange _) (pow_nonneg hr0 a)
    _ = r ^ a / (1 - r) := mul_one_div _ _

private def prefixBhattacharyya {Y : Type u} [MeasurableSpace Y] (W : Kernel Bool Y)
    {k : ℕ} (b : Fin k → Bool) (t : ℕ) : ℝ :=
  if ht : t ≤ k then polarBhattacharyya W (prefixBits ht b) else 0

private lemma exists_beta_rpow_le {μ ρ : ℝ} (hμ_pos : 0 < μ) (hρ_pos : 0 < ρ)
    (hρ_lt : ρ < (2 : ℝ) ^ (-1 / μ)) :
    ∃ β ∈ Set.Ioo (0 : ℝ) (1 / 2), ρ ^ (1 - β) ≤ (2 : ℝ) ^ (-1 / μ) := by
  have hρ_lt_one : ρ < 1 := hρ_lt.trans <| by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (div_neg_of_neg_of_pos (by norm_num) hμ_pos)
  have hlogρ_lt : Real.log ρ < (-1 / μ) * Real.log 2 :=
    (Real.log_lt_log hρ_pos hρ_lt).trans_eq (Real.log_rpow two_pos (-1 / μ))
  have hlogρ_neg : Real.log ρ < 0 := hlogρ_lt.trans
    (mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by norm_num) hμ_pos)
      (Real.log_pos (by norm_num)))
  set α : ℝ := ((-1 / μ) * Real.log 2) / Real.log ρ
  set β : ℝ := min (1 / 4) (1 - α)
  refine ⟨β, ⟨lt_min (by norm_num) (sub_pos.mpr ((div_lt_one_of_neg hlogρ_neg).mpr hlogρ_lt)),
    (min_le_left _ _).trans_lt (by norm_num)⟩, ?_⟩
  refine (Real.rpow_le_rpow_of_exponent_ge hρ_pos hρ_lt_one.le
    (by linarith [min_le_right (1 / 4 : ℝ) (1 - α)] : α ≤ 1 - β)).trans_eq ?_
  rw [Real.rpow_def_of_pos hρ_pos, Real.rpow_def_of_pos two_pos]
  congr 1; dsimp [α]; have := hlogρ_neg.ne; field_simp

private noncomputable def earlyMidSet {Y : Type u} [MeasurableSpace Y]
    (W : Kernel Bool Y) (k : ℕ) (δ η : ℝ) (t : ℕ) : Finset (Fin k → Bool) :=
  @Finset.filter (Fin k → Bool) (fun b ↦
    prefixBhattacharyya W b t ∈ symIcc δ ∧
      (∀ s ∈ Finset.Icc (t + 1) k, prefixBhattacharyya W b s ∉ symIcc δ) ∧
      polarBhattacharyya W b ∈ symIcc η)
    (fun _ ↦ Classical.propDecidable _) Finset.univ

private lemma mem_earlyMidSet {Y : Type u} [MeasurableSpace Y] {W : Kernel Bool Y}
    {k : ℕ} {δ η : ℝ} {t : ℕ} {b : Fin k → Bool} :
    b ∈ earlyMidSet W k δ η t ↔
      prefixBhattacharyya W b t ∈ symIcc δ ∧
        (∀ s ∈ Finset.Icc (t + 1) k, prefixBhattacharyya W b s ∉ symIcc δ) ∧
        polarBhattacharyya W b ∈ symIcc η := by
  rw [earlyMidSet]
  exact (@Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _) Finset.univ b).trans
    (and_iff_right (Finset.mem_univ b))

private lemma card_early_last_mid_le {Y : Type u} [MeasurableSpace Y] (W : Kernel Bool Y)
    [IsMarkovKernel W] {μ ν ρ m_δ r₁₀ : ℝ} {M k k₀ : ℕ} (hμ2 : 2 < μ) (hρ_pos : 0 < ρ)
    (hρ_lt : ρ < (2 : ℝ) ^ (-1 / μ)) (hm_pos : 0 < m_δ) (hM4 : 4 ≤ M)
    (hk₀_lt : k₀ + 1 ≤ k) (hr₁₀_def : r₁₀ = (2 : ℝ) ^ (-1 / 10 : ℝ))
    (hm_scale_of : ∀ t ≤ k₀,
      ((k - (t + 1) : ℕ) : ℝ) + ν * (k : ℝ) ≤ ((M : ℝ) / 16) * ((k - (t + 1) : ℕ) : ℝ))
    (hcard_mid : ∀ t : ℕ, ((Finset.univ.filter fun v : Fin t → Bool ↦
      polarBhattacharyya W v ∈ symIcc ((2 : ℝ) ^ (-(M : ℝ)))).card : ℝ) ≤ (2 * ρ) ^ t / m_δ) :
    (((Finset.range (k₀ + 1)).biUnion
        (earlyMidSet W k ((2 : ℝ) ^ (-(M : ℝ))) ((2 : ℝ) ^ (-ν * (k : ℝ))))).card : ℝ) ≤
      ((4 / m_δ) / (1 - r₁₀)) * (2 : ℝ) ^ ((k : ℝ) * (1 - 1 / μ)) := by
  classical
  set δ : ℝ := (2 : ℝ) ^ (-(M : ℝ))
  set η : ℝ := (2 : ℝ) ^ (-ν * (k : ℝ))
  have hμ_pos : 0 < μ := by linarith
  have hterm : ∀ t ∈ Finset.range (k₀ + 1), ((earlyMidSet W k δ η t).card : ℝ) ≤
      (4 / m_δ) * (2 : ℝ) ^ ((k : ℝ) * (1 - 1 / μ)) * r₁₀ ^ (k - t) := fun t ht ↦ by
    have ht_le_k₀ : t ≤ k₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    have ht1 : t + 1 ≤ k := by omega
    have htk : t ≤ k := by omega
    set m := k - (t + 1)
    let V := Finset.univ.filter fun v : Fin (t + 1) → Bool ↦
      polarBhattacharyya W (prefixBits (Nat.le_succ t) v) ∈ symIcc δ
    let U_of : (Fin (t + 1) → Bool) → Finset (Fin m → Bool) := fun v ↦
      Finset.univ.filter fun u : Fin m → Bool ↦
        (∀ (j : ℕ) (hj : j ≤ m),
          polarBhattacharyya (polarSyntheticChannel W v) (prefixBits hj u) ∉ symIcc δ) ∧
        polarBhattacharyya (polarSyntheticChannel W v) u ∈ symIcc η
    have hV_card : (V.card : ℝ) ≤ ((2 * ρ) ^ t / m_δ) * 2 := by
      have hcard_eq : V.card = (Finset.univ.filter fun w : Fin t → Bool ↦
          polarBhattacharyya W w ∈ symIcc δ).card * 2 ^ (t + 1 - t) :=
        card_filter_prefixBits (Nat.le_succ t) (fun w ↦ polarBhattacharyya W w ∈ symIcc δ)
      rw [hcard_eq, Nat.add_sub_cancel_left, pow_one, Nat.cast_mul, Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_right (hcard_mid t) two_pos.le
    have hbi : ((earlyMidSet W k δ η t).card : ℝ) ≤ ∑ v ∈ V, ((U_of v).card : ℝ) := by
      have hsub : earlyMidSet W k δ η t ⊆
          V.biUnion fun v ↦ (U_of v).image (appendBits ht1 v) := by
        intro b hb
        rcases mem_earlyMidSet.mp hb with ⟨hb_t, hb_after, hb_end⟩
        let v : Fin (t + 1) → Bool := prefixBits ht1 b
        let u : Fin m → Bool := suffixBits ht1 b
        have hbu : appendBits ht1 v u = b := (splitBitsEquiv ht1).right_inv b
        have hv : v ∈ V := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩
          have hp : prefixBits (Nat.le_succ t) v = prefixBits htk b := rfl
          rw [hp]
          simpa [prefixBhattacharyya, htk] using hb_t
        have hu : u ∈ U_of v := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, fun j hj ↦ ?_, ?_⟩
          · rw [polarBhattacharyya_prefixBits_appendBits W ht1 hj v u, hbu]
            simpa [prefixBhattacharyya, show t + 1 + j ≤ k by omega] using
              hb_after (t + 1 + j) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          · rw [← polarBhattacharyya_appendBits W ht1 v u, hbu]
            exact hb_end
        exact Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_image.mpr ⟨u, hu, hbu⟩⟩
      have hcard_nat : (earlyMidSet W k δ η t).card ≤ ∑ v ∈ V, (U_of v).card := by
        refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
        exact Finset.sum_le_sum fun v _ ↦ Finset.card_image_le
      exact_mod_cast hcard_nat
    have hcount_t : ((earlyMidSet W k δ η t).card : ℝ) ≤
        (4 / m_δ) * ((2 * ρ) ^ t * (2 : ℝ) ^ ((m : ℝ) * (2 / 5 : ℝ))) := by
      calc ((earlyMidSet W k δ η t).card : ℝ)
        _ ≤ ∑ _v ∈ V, 2 * (2 : ℝ) ^ ((m : ℝ) * (2 / 5 : ℝ)) :=
            hbi.trans (Finset.sum_le_sum fun v _ ↦ card_avoid_mid_and_mem_linearExp_le
              (polarSyntheticChannel W v) hM4 (hm_scale_of t ht_le_k₀))
        _ = (V.card : ℝ) * (2 * (2 : ℝ) ^ ((m : ℝ) * (2 / 5 : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (((2 * ρ) ^ t / m_δ) * 2) * (2 * (2 : ℝ) ^ ((m : ℝ) * (2 / 5 : ℝ))) :=
            mul_le_mul_of_nonneg_right hV_card (by positivity)
        _ = (4 / m_δ) * ((2 * ρ) ^ t * (2 : ℝ) ^ ((m : ℝ) * (2 / 5 : ℝ))) := by ring
    have hprod_le : (2 * ρ) ^ t * (2 : ℝ) ^ ((m : ℝ) * (2 / 5 : ℝ)) ≤
        (2 : ℝ) ^ ((k : ℝ) * (1 - 1 / μ)) * r₁₀ ^ (k - t) := by
      have h2ρ : 2 * ρ ≤ (2 : ℝ) ^ (1 - 1 / μ) :=
        (mul_le_mul_of_nonneg_left hρ_lt.le two_pos.le).trans_eq
          (by rw [two_mul_two_rpow]; congr 1; ring)
      have ht_pow : (2 * ρ) ^ t ≤ (2 : ℝ) ^ ((t : ℝ) * (1 - 1 / μ)) :=
        (pow_le_pow_left₀ (by positivity) h2ρ t).trans_eq
          (by rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; congr 1; ring)
      have hm_le_kt : (m : ℝ) ≤ ((k - t : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ k - t)
      have hm_pow : (2 : ℝ) ^ ((m : ℝ) * (2 / 5 : ℝ)) ≤
          (2 : ℝ) ^ (((k - t : ℕ) : ℝ) * (2 / 5 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      refine (mul_le_mul ht_pow hm_pow (by positivity) (by positivity)).trans ?_
      rw [← Real.rpow_add two_pos]
      have hexp : (t : ℝ) * (1 - 1 / μ) + ((k - t : ℕ) : ℝ) * (2 / 5 : ℝ) ≤
          (k : ℝ) * (1 - 1 / μ) + (-1 / 10 : ℝ) * ((k - t : ℕ) : ℝ) := by
        have h1μ : 1 / μ < 1 / 2 := (one_div_lt_one_div hμ_pos two_pos).mpr hμ2
        rw [Nat.cast_sub htk]; nlinarith [sub_nonneg.mpr (Nat.cast_le.mpr htk : (t : ℝ) ≤ k)]
      refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp).trans_eq ?_
      rw [Real.rpow_add two_pos, hr₁₀_def, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
    exact (hcount_t.trans (mul_le_mul_of_nonneg_left hprod_le (by positivity))).trans_eq (by ring)
  have hr₁₀_pos : 0 < r₁₀ := by rw [hr₁₀_def]; positivity
  have hr₁₀_lt : r₁₀ < 1 := by
    rw [hr₁₀_def]
    exact (Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
      (by norm_num : (-1 / 10 : ℝ) < 0)).trans_eq (Real.rpow_zero 2)
  have hsum_r : (∑ t ∈ Finset.range (k₀ + 1), r₁₀ ^ (k - t)) ≤ 1 / (1 - r₁₀) := by
    have hinj : Set.InjOn (fun t ↦ k - t) ↑(Finset.range (k₀ + 1)) :=
      fun t₁ ht₁ t₂ ht₂ (heq : k - t₁ = k - t₂) ↦ by
        simp only [Finset.coe_range, Set.mem_Iio] at ht₁ ht₂; omega
    have himg_sub : (Finset.range (k₀ + 1)).image (fun t ↦ k - t) ⊆ Finset.Icc 0 k :=
      fun _ hj ↦ by
        rcases Finset.mem_image.mp hj with ⟨t, _, rfl⟩
        exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.sub_le k t⟩
    exact (Finset.sum_image hinj).symm.trans_le
      ((Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ ↦ by positivity).trans
        ((sum_Icc_pow_le hr₁₀_pos.le hr₁₀_lt 0 k).trans_eq (by simp)))
  have hbi : (((Finset.range (k₀ + 1)).biUnion (earlyMidSet W k δ η)).card : ℝ) ≤
      ((4 / m_δ) * (2 : ℝ) ^ ((k : ℝ) * (1 - 1 / μ))) *
        ∑ t ∈ Finset.range (k₀ + 1), r₁₀ ^ (k - t) := by
    refine (Nat.cast_le.mpr Finset.card_biUnion_le).trans ?_
    rw [Nat.cast_sum, Finset.mul_sum]
    exact Finset.sum_le_sum hterm
  calc (((Finset.range (k₀ + 1)).biUnion (earlyMidSet W k δ η)).card : ℝ)
    _ ≤ ((4 / m_δ) * (2 : ℝ) ^ ((k : ℝ) * (1 - 1 / μ))) * (1 / (1 - r₁₀)) :=
        hbi.trans (mul_le_mul_of_nonneg_left hsum_r (by positivity))
    _ = ((4 / m_δ) / (1 - r₁₀)) * (2 : ℝ) ^ ((k : ℝ) * (1 - 1 / μ)) := by
        ring

/-- **Linear-exponent cardinality bound on unpolarized synthetic channels**:
for any scaling-exponent upper bound $\mu$ and $\nu > 0$, there exists $c > 0$ depending only on
$(\mu, \nu)$ such that for every binary-input Markov channel `W : Kernel Bool Y` and depth
$k \in \mathbb{N}$, at most $c\,2^{k(1 - 1/\mu)}$ bit-paths $b \in \{0, 1\}^k$ satisfy
$Z(W_k^{(b)}) \in [2^{-\nu k}, 1 - 2^{-\nu k}]$. -/
theorem exists_card_unpolarized_linearExp_le {μ ν : ℝ}
    (hμ : IsScalingExponentUpperBound μ) (hν : 0 < ν) :
    ∃ c > 0, ∀ {Y : Type u} [MeasurableSpace Y] (W : Kernel Bool Y) [IsMarkovKernel W] (k : ℕ),
      ((Finset.univ.filter fun b : Fin k → Bool ↦
          polarBhattacharyya W b ∈
            Set.Icc ((2 : ℝ) ^ (-ν * (k : ℝ))) (1 - (2 : ℝ) ^ (-ν * (k : ℝ)))).card : ℝ) ≤
        c * (2 : ℝ) ^ ((k : ℝ) * (1 - 1 / μ)) := by
  have hμ2 : 2 < μ := hμ.two_lt; have hμ_pos : 0 < μ := hμ.pos
  rcases (isScalingExponentUpperBound_iff_exists_lt μ).mp hμ with
    ⟨_, h, ρ, hh0, hh1, hIcc, hIoo, hρ_lt, hstep⟩
  have hρ_pos : 0 < ρ := by
    have hx : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hy : (3 / 4 : ℝ) ∈ Set.Icc ((1 / 2 : ℝ) * Real.sqrt (2 - (1 / 2 : ℝ) ^ 2))
        (2 * (1 / 2 : ℝ) - (1 / 2 : ℝ) ^ 2) :=
      ⟨(mul_sqrt_two_sub_sq_le (by norm_num) (by norm_num)).trans_eq (by norm_num), by norm_num⟩
    exact (div_pos (add_pos (hIoo _ ⟨by norm_num, by norm_num⟩)
      (hIoo _ ⟨by norm_num, by norm_num⟩)) (mul_pos two_pos (hIoo _ hx))).trans_le
      (hstep _ hx _ hy)
  have hρ_lt_one : ρ < 1 := hρ_lt.trans <| by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (div_neg_of_neg_of_pos (by norm_num) hμ_pos)
  obtain ⟨β, ⟨hβ_pos, hβ_lt⟩, hρ_pow_le⟩ := exists_beta_rpow_le hμ_pos hρ_pos hρ_lt
  set M : ℕ := max 4 (⌈32 * (ν + 1) / β⌉₊ + 16)
  have hM4 : 4 ≤ M := le_max_left _ _
  set δ : ℝ := (2 : ℝ) ^ (-(M : ℝ))
  have hδ_lt_half : δ < 1 / 2 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by linarith [show (4 : ℝ) ≤ M by exact_mod_cast hM4] : -(M : ℝ) ≤ -4)).trans_lt (by norm_num)
  obtain ⟨m_δ, hm_pos, hm_le⟩ :=
    exists_pos_le_of_scalingExponent_witness hIoo hρ_pos hstep (by positivity) hδ_lt_half
  set K₀ : ℕ := ⌈4 / β⌉₊ + 2
  set r₁₀ : ℝ := (2 : ℝ) ^ (-1 / 10 : ℝ)
  set c_large : ℝ := 1 / (m_δ * (1 - ρ)) + 2 + (4 / m_δ) / (1 - r₁₀)
  set c : ℝ := max ((2 : ℝ) ^ ((K₀ : ℝ) / μ)) c_large
  refine ⟨c, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun {Y} _ W _ k ↦ ?_⟩
  by_cases hk_le : k ≤ K₀
  · have hcard : ((Finset.univ.filter fun b : Fin k → Bool ↦
        polarBhattacharyya W b ∈ symIcc ((2 : ℝ) ^ (-ν * (k : ℝ)))).card : ℝ) ≤
        (2 : ℝ) ^ k := by exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by simp)
    refine (by simpa using hcard : _ ≤ (2 : ℝ) ^ (k : ℝ)).trans ?_
    rw [show (2 : ℝ) ^ (k : ℝ) = (2 : ℝ) ^ ((k : ℝ) / μ) * (2 : ℝ) ^ ((k : ℝ) * (1 - 1 / μ)) by
      rw [← Real.rpow_add two_pos]; congr 1; ring]
    exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hk_le) hμ_pos.le)).trans (le_max_left _ _))
      (by positivity)
  · push Not at hk_le
    classical
    have hβk_gt : 4 < β * (k : ℝ) := by
      have hk_gt : 4 / β < (k : ℝ) :=
        (Nat.le_ceil (4 / β)).trans_lt (by exact_mod_cast (by omega : ⌈4 / β⌉₊ < k))
      rwa [div_lt_iff₀ hβ_pos, mul_comm] at hk_gt
    set k₀ : ℕ := ⌊(1 - β) * (k : ℝ)⌋₊
    have hk₀_le_real : (k₀ : ℝ) ≤ (1 - β) * (k : ℝ) :=
      Nat.floor_le (mul_nonneg (by linarith) (Nat.cast_nonneg k))
    have hk₀_lt_k : k₀ + 1 ≤ k := by
      have h1 : (k₀ : ℝ) < ((k - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith
      have := Nat.cast_lt.mp h1; omega
    have hM_ge_ceil : 32 * (ν + 1) / β ≤ (M : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_add_right _ 16).trans (le_max_right 4 _))
    have hcard_mid : ∀ t : ℕ, ((Finset.univ.filter fun v : Fin t → Bool ↦
        polarBhattacharyya W v ∈ symIcc δ).card : ℝ) ≤ (2 * ρ) ^ t / m_δ := fun t ↦ by
      set S := Finset.univ.filter fun v : Fin t → Bool ↦ polarBhattacharyya W v ∈ symIcc δ
      rw [le_div_iff₀ hm_pos]
      calc (S.card : ℝ) * m_δ = ∑ _v ∈ S, m_δ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ v ∈ S, h (polarBhattacharyya W v) :=
            Finset.sum_le_sum fun v hv ↦ hm_le _ (Finset.mem_filter.mp hv).2
        _ ≤ ∑ v : Fin t → Bool, h (polarBhattacharyya W v) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun v _ _ ↦
              (hIcc _ ⟨polarBhattacharyya_nonneg W v, polarBhattacharyya_le_one W v⟩).1
        _ ≤ (2 * ρ) ^ t * 1 := (sum_scalingExponent_witness_le W hh0 hh1 hIoo hρ_pos.le hstep
              t).trans (mul_le_mul_of_nonneg_left
                (hIcc _ ⟨bhattacharyyaParam_nonneg W, bhattacharyyaParam_le_one W⟩).2
                (by positivity))
        _ = (2 * ρ) ^ t := mul_one _
    set η : ℝ := (2 : ℝ) ^ (-ν * (k : ℝ))
    let A₁ := (Finset.Icc (k₀ + 1) k).biUnion fun t ↦
      Finset.univ.filter fun b : Fin k → Bool ↦ prefixBhattacharyya W b t ∈ symIcc δ
    let A₂ := Finset.univ.filter fun b : Fin k → Bool ↦
      (∀ (j : ℕ) (hj : j ≤ k), polarBhattacharyya W (prefixBits hj b) ∉ symIcc δ) ∧
        polarBhattacharyya W b ∈ symIcc η
    let A₃ := (Finset.range (k₀ + 1)).biUnion (earlyMidSet W k δ η)
    have hcov : (Finset.univ.filter fun b : Fin k → Bool ↦ polarBhattacharyya W b ∈ symIcc η) ⊆
        (A₁ ∪ A₂) ∪ A₃ := by
      intro b hb; rw [Finset.mem_filter] at hb
      let T := (Finset.range (k + 1)).filter fun t ↦ prefixBhattacharyya W b t ∈ symIcc δ
      by_cases hT : T.Nonempty
      · set t := T.max' hT
        have ht_mem := Finset.max'_mem T hT
        rw [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff] at ht_mem
        by_cases ht_hi : k₀ + 1 ≤ t
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨t, Finset.mem_Icc.mpr ⟨ht_hi, ht_mem.1⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ b, ht_mem.2⟩⟩))
        · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t,
            Finset.mem_range.mpr (by omega), mem_earlyMidSet.mpr ⟨ht_mem.2, fun s hs hmem ↦ ?_,
              hb.2⟩⟩)
          rw [Finset.mem_Icc] at hs
          linarith [Finset.le_max' T s
            (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hmem⟩), hs.1]
      · rw [Finset.not_nonempty_iff_eq_empty] at hT
        refine Finset.mem_union_left _ (Finset.mem_union_right _
          (mem_filter_univ_intro ⟨fun j hj hmem ↦ ?_, hb.2⟩))
        have hjT : j ∈ T := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), by simp [prefixBhattacharyya, hj, hmem]⟩
        rw [hT] at hjT; exact Finset.notMem_empty j hjT
    have hA₁_bd : (A₁.card : ℝ) ≤
        (1 / (m_δ * (1 - ρ))) * (2 : ℝ) ^ ((k : ℝ) * (1 - 1 / μ)) := by
      have hterm : ∀ t ∈ Finset.Icc (k₀ + 1) k,
          ((Finset.univ.filter fun b : Fin k → Bool ↦
              prefixBhattacharyya W b t ∈ symIcc δ).card : ℝ) ≤
            ((2 : ℝ) ^ k / m_δ) * ρ ^ t := fun t ht ↦ by
        have htk : t ≤ k := (Finset.mem_Icc.mp ht).2
        have hcard_eq : (Finset.univ.filter fun b : Fin k → Bool ↦
            prefixBhattacharyya W b t ∈ symIcc δ).card =
            (Finset.univ.filter fun w : Fin t → Bool ↦
              polarBhattacharyya W w ∈ symIcc δ).card * 2 ^ (k - t) := by
          have heq : (Finset.univ.filter fun b : Fin k → Bool ↦
              prefixBhattacharyya W b t ∈ symIcc δ) =
              Finset.univ.filter fun b : Fin k → Bool ↦
                polarBhattacharyya W (prefixBits htk b) ∈ symIcc δ := by
            ext b; simp [prefixBhattacharyya, htk]
          rw [heq]
          exact card_filter_prefixBits htk (fun w ↦ polarBhattacharyya W w ∈ symIcc δ)
        rw [hcard_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        calc _ ≤ ((2 * ρ) ^ t / m_δ) * (2 : ℝ) ^ (k - t) :=
              mul_le_mul_of_nonneg_right (hcard_mid t) (by positivity)
          _ = (((2 : ℝ) ^ t * (2 : ℝ) ^ (k - t)) / m_δ) * ρ ^ t := by rw [mul_pow]; ring
          _ = ((2 : ℝ) ^ k / m_δ) * ρ ^ t := by rw [← pow_add, Nat.add_sub_of_le htk]
      have hρ_k₀ : ρ ^ (k₀ + 1) ≤ (2 : ℝ) ^ (-(k : ℝ) / μ) := by
        have hgt : (1 - β) * (k : ℝ) < ((k₀ + 1 : ℕ) : ℝ) := by
          push_cast; exact Nat.lt_floor_add_one _
        calc ρ ^ (k₀ + 1) = ρ ^ ((k₀ + 1 : ℕ) : ℝ) := (Real.rpow_natCast ρ _).symm
          _ ≤ ρ ^ ((1 - β) * (k : ℝ)) := Real.rpow_le_rpow_of_exponent_ge hρ_pos hρ_lt_one.le hgt.le
          _ = (ρ ^ (1 - β)) ^ (k : ℝ) := Real.rpow_mul hρ_pos.le _ _
          _ ≤ ((2 : ℝ) ^ (-1 / μ)) ^ (k : ℝ) :=
              Real.rpow_le_rpow (by positivity) hρ_pow_le (Nat.cast_nonneg k)
          _ = (2 : ℝ) ^ (-(k : ℝ) / μ) := by rw [← Real.rpow_mul two_pos.le]; congr 1; ring
      have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ_lt_one
      have hbi : (A₁.card : ℝ) ≤ ((2 : ℝ) ^ k / m_δ) * ∑ t ∈ Finset.Icc (k₀ + 1) k, ρ ^ t := by
        refine (Nat.cast_le.mpr Finset.card_biUnion_le).trans ?_
        rw [Nat.cast_sum, Finset.mul_sum]; exact Finset.sum_le_sum hterm
      calc (A₁.card : ℝ) ≤ ((2 : ℝ) ^ k / m_δ) * (ρ ^ (k₀ + 1) / (1 - ρ)) :=
            hbi.trans (mul_le_mul_of_nonneg_left (sum_Icc_pow_le hρ_pos.le hρ_lt_one _ _)
              (by positivity))
        _ ≤ ((2 : ℝ) ^ k / m_δ) * ((2 : ℝ) ^ (-(k : ℝ) / μ) / (1 - ρ)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hρ_k₀ h1ρ.le) (by positivity)
        _ = (1 / (m_δ * (1 - ρ))) * ((2 : ℝ) ^ (k : ℝ) * (2 : ℝ) ^ (-(k : ℝ) / μ)) := by
            rw [Real.rpow_natCast]; have := hm_pos.ne'; have := h1ρ.ne'; field_simp
        _ = (1 / (m_δ * (1 - ρ))) * (2 : ℝ) ^ ((k : ℝ) * (1 - 1 / μ)) := by
            rw [← Real.rpow_add two_pos]; congr 2; ring
    have hA₂_bd : (A₂.card : ℝ) ≤ 2 * (2 : ℝ) ^ ((k : ℝ) * (1 - 1 / μ)) := by
      have hk_scale : (k : ℝ) + ν * (k : ℝ) ≤ ((M : ℝ) / 16) * (k : ℝ) := by
        have hdiv : 16 * (1 + ν) ≤ 32 * (ν + 1) / β := by
          rw [le_div_iff₀ hβ_pos]; nlinarith [show β < 1 by nlinarith]
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      refine (card_avoid_mid_and_mem_linearExp_le W hM4 hk_scale).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) two_pos.le)
      have h1μ : 1 / μ < 1 / 2 := (one_div_lt_one_div hμ_pos two_pos).mpr hμ2
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hA₃_bd : (A₃.card : ℝ) ≤
        ((4 / m_δ) / (1 - r₁₀)) * (2 : ℝ) ^ ((k : ℝ) * (1 - 1 / μ)) := by
      refine card_early_last_mid_le W hμ2 hρ_pos hρ_lt hm_pos hM4 hk₀_lt_k rfl (fun t ht ↦ ?_)
        hcard_mid
      have hm_real : ((k - (t + 1) : ℕ) : ℝ) = (k : ℝ) - ((t : ℝ) + 1) := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
      have ht_real : (t : ℝ) ≤ (1 - β) * (k : ℝ) := (Nat.cast_le.mpr ht).trans hk₀_le_real
      have hk_le_m : (k : ℝ) ≤ (2 / β) * ((k - (t + 1) : ℕ) : ℝ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hβ_pos]; linarith
      have hcoef : 2 * (1 + ν) / β ≤ (M : ℝ) / 16 := by
        linarith [show 2 * (1 + ν) / β = (32 * (ν + 1) / β) / 16 by ring]
      calc ((k - (t + 1) : ℕ) : ℝ) + ν * (k : ℝ) ≤ (1 + ν) * (k : ℝ) := by
            linarith [show ((k - (t + 1) : ℕ) : ℝ) ≤ (k : ℝ) by
              exact_mod_cast Nat.sub_le k (t + 1)]
        _ ≤ (1 + ν) * ((2 / β) * ((k - (t + 1) : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hk_le_m (by positivity)
        _ = (2 * (1 + ν) / β) * ((k - (t + 1) : ℕ) : ℝ) := by ring
        _ ≤ ((M : ℝ) / 16) * ((k - (t + 1) : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg _)
    have hcov_card : ((Finset.univ.filter fun b : Fin k → Bool ↦
        polarBhattacharyya W b ∈ symIcc η).card : ℝ) ≤
        (A₁.card : ℝ) + (A₂.card : ℝ) + (A₃.card : ℝ) := by
      have hsub := (Finset.card_le_card hcov).trans
        ((Finset.card_union_le (A₁ ∪ A₂) A₃).trans
          (Nat.add_le_add_right (Finset.card_union_le A₁ A₂) A₃.card))
      exact_mod_cast hsub
    have hsum_bd : (A₁.card : ℝ) + (A₂.card : ℝ) + (A₃.card : ℝ) ≤
        c_large * (2 : ℝ) ^ ((k : ℝ) * (1 - 1 / μ)) := by
      dsimp [c_large]; linarith [hA₁_bd, hA₂_bd, hA₃_bd]
    exact (hcov_card.trans hsum_bd).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

/-- **Linear-exponent probability bound on unpolarized synthetic channels**:
for any scaling-exponent upper bound $\mu$ and $\nu > 0$, there exists $c > 0$ depending only on
$(\mu, \nu)$ such that $\mathbb{P}(Z_k \in [2^{-\nu k}, 1 - 2^{-\nu k}]) \le c\,2^{-k/\mu}$. -/
theorem exists_polarBhattacharyyaProb_linearExp_le {μ ν : ℝ}
    (hμ : IsScalingExponentUpperBound μ) (hν : 0 < ν) :
    ∃ c > 0, ∀ {Y : Type u} [MeasurableSpace Y] (W : Kernel Bool Y) [IsMarkovKernel W] (k : ℕ),
      polarBhattacharyyaProb W k
          (Set.Icc ((2 : ℝ) ^ (-ν * (k : ℝ))) (1 - (2 : ℝ) ^ (-ν * (k : ℝ)))) ≤
        c * (2 : ℝ) ^ (-(k : ℝ) / μ) := by
  obtain ⟨c, hc_pos, hc⟩ := exists_card_unpolarized_linearExp_le hμ hν
  refine ⟨c, hc_pos, fun {Y} _ W _ k ↦ ?_⟩
  rw [polarBhattacharyyaProb_eq_card_div, div_le_iff₀ (by positivity)]
  refine (hc W k).trans_eq ?_
  rw [mul_assoc, ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_add two_pos]; congr 2; ring

end

end Papers.arxiv_2012_13378
