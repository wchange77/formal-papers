module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro Felzenszwalb, "Deconvolution with a
   Box", arXiv:2407.11685, https://arxiv.org/abs/2407.11685. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_11685.Kernel

/-!
# Tightness of the Sparsity Threshold and Information-Theoretic Limit

Formalizes Theorem 2 and Observation 4 of Felzenszwalb (2024): whenever $k > 1$ divides $n$
($n > 0$), there exist distinct $k$-periodic spike signals $x \neq z$ of support size $n/k$
sharing the same box convolution $Ax = Az = \mathbbm{1}$ ($Bx = Bz = \mathbbm{1}$) and minimal
$\ell_1$-norm $\|x\|_1 = \|z\|_1 = n/k$ as well as minimal $\ell_0$-norm
$\|x\|_0 = \|z\|_0 = n/k$.

## Main declarations

- `Papers.arxiv_2407_11685.periodicSpike`: $k$-periodic unit-spike signal supported on indices
  congruent to `offset` modulo $k$.
- `Papers.arxiv_2407_11685.not_unique_l1_minimizer_regular`: Theorem 2 for regular box
  convolution $Ax = y$.
- `Papers.arxiv_2407_11685.not_unique_l1_minimizer_circular`: Theorem 2 for circular box
  convolution $Bx = y$.
- `Papers.arxiv_2407_11685.not_unique_l0_minimizer_regular`: Observation 4 ($\ell_0$
  non-uniqueness) for regular box convolution $Ax = y$.
- `Papers.arxiv_2407_11685.not_unique_l0_minimizer_circular`: Observation 4 ($\ell_0$
  non-uniqueness) for circular box convolution $Bx = y$.

## Source correspondence

- `box2.tex` (`arXiv:2407.11685`), lines 76–94 and 196–213: worked
  $n = 6, k = 3$ matrices, Theorem 2 (`thm` at line 196) and its proof (`proof` at lines
  201–205), and Observation 4 (`obs` at line 207).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_11685

open scoped BigOperators Matrix

/-- Discrete signal of length $n$ equal to $1$ on indices $i \equiv \mathrm{offset} \pmod{k}$
and $0$ elsewhere. -/
def periodicSpike (n k offset : ℕ) : Fin n → ℝ :=
  fun i ↦ if i.val % k = offset then 1 else 0

/-- Evaluation of `periodicSpike`. -/
@[simp]
theorem periodicSpike_apply (n k offset : ℕ) (i : Fin n) :
    periodicSpike n k offset i = if i.val % k = offset then 1 else 0 := by
  rfl

/-- Block-coordinate bijection `Fin (n / k) × Fin k → Fin n` when $k \mid n$. -/
private def blockIndexMap {n k : ℕ} (hdvd : k ∣ n) (p : Fin (n / k) × Fin k) : Fin n :=
  ⟨p.1.val * k + p.2.val, by
    have hdiv : (n / k) * k = n := Nat.div_mul_cancel hdvd
    have hq : p.1.val * k + k ≤ (n / k) * k := by
      simpa [Nat.succ_mul] using Nat.mul_le_mul_right k p.1.isLt
    have hr : p.2.val < k := p.2.isLt
    omega⟩

private theorem blockIndexMap_injective {n k : ℕ} (hdvd : k ∣ n) :
    Function.Injective (blockIndexMap hdvd) := by
  intro p₁ p₂ hEq
  have hval := congrArg Fin.val hEq
  dsimp only [blockIndexMap] at hval
  have hr₁ : p₁.2.val < k := p₁.2.isLt
  have hr₂ : p₂.2.val < k := p₂.2.isLt
  have hqeq : p₁.1.val = p₂.1.val := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmul : p₁.1.val * k + k ≤ p₂.1.val * k := by
        simpa [Nat.succ_mul] using Nat.mul_le_mul_right k hlt
      omega
    · have hmul : p₂.1.val * k + k ≤ p₁.1.val * k := by
        simpa [Nat.succ_mul] using Nat.mul_le_mul_right k hgt
      omega
  have hreq : p₁.2.val = p₂.2.val := by
    rw [hqeq] at hval
    omega
  exact Prod.ext (Fin.ext hqeq) (Fin.ext hreq)

private theorem blockIndexMap_bijective {n k : ℕ} (hdvd : k ∣ n) :
    Function.Bijective (blockIndexMap hdvd) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨blockIndexMap_injective hdvd, ?_⟩
  simp [Fintype.card_prod, Nat.div_mul_cancel hdvd]

/-- When $1 \le k$, $k \mid n$, and $\mathrm{offset} < k$, `periodicSpike n k offset` has $\ell_0$
support size $n / k$. -/
theorem l0Norm_periodicSpike {n k offset : ℕ} (hk1 : 1 ≤ k) (hdvd : k ∣ n) (hoff : offset < k) :
    l0Norm (periodicSpike n k offset) = n / k := by
  classical
  rw [l0Norm_eq_card_filter]
  have hbij :
      Finset.card (Finset.univ : Finset (Fin (n / k))) =
        Finset.card (Finset.univ.filter fun i : Fin n ↦ periodicSpike n k offset i ≠ 0) := by
    refine Finset.card_bij
      (fun q _ ↦ (⟨q.val * k + offset, by
        have hdiv : (n / k) * k = n := Nat.div_mul_cancel hdvd
        have hq : q.val * k + k ≤ (n / k) * k := by
          simpa [Nat.succ_mul] using Nat.mul_le_mul_right k q.isLt
        omega⟩ : Fin n)) ?_ ?_ ?_
    · intro q _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, periodicSpike_apply]
      have hmod : (q.val * k + offset) % k = offset := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hoff]
      simp [hmod]
    · intro q₁ _ q₂ _ hEq
      have hval := congrArg Fin.val hEq
      dsimp only at hval
      ext
      have hkpos : 0 < k := by omega
      exact Nat.eq_of_mul_eq_mul_right hkpos (by omega)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, periodicSpike_apply, ne_eq,
        ite_eq_right_iff, one_ne_zero, imp_false, Decidable.not_not] at hi
      have hdiv : (n / k) * k = n := Nat.div_mul_cancel hdvd
      have hqlt : i.val / k < n / k := by
        by_contra hge
        have hle : n / k ≤ i.val / k := Nat.not_lt.mp hge
        have hmul : (n / k) * k ≤ (i.val / k) * k := Nat.mul_le_mul_right k hle
        have hdm : (i.val / k) * k + i.val % k = i.val := by
          simpa [Nat.mul_comm] using Nat.div_add_mod i.val k
        omega
      refine ⟨⟨i.val / k, hqlt⟩, Finset.mem_univ _, ?_⟩
      ext
      dsimp
      have hdm : (i.val / k) * k + i.val % k = i.val := by
        simpa [Nat.mul_comm] using Nat.div_add_mod i.val k
      omega
  simpa using hbij.symm

/-- When $1 \le k$, $k \mid n$, and $\mathrm{offset} < k$, `periodicSpike n k offset` has
$\ell_1$-norm $n / k$. -/
theorem l1Norm_periodicSpike {n k offset : ℕ} (hk1 : 1 ≤ k) (hdvd : k ∣ n) (hoff : offset < k) :
    l1Norm (periodicSpike n k offset) = ((n / k : ℕ) : ℝ) := by
  classical
  have hcard := l0Norm_periodicSpike hk1 hdvd hoff
  rw [l0Norm_eq_card_filter] at hcard
  rw [l1Norm_def]
  have hsum :
      (∑ i : Fin n, |periodicSpike n k offset i|) =
        ((Finset.univ.filter fun i : Fin n ↦ periodicSpike n k offset i ≠ 0).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [periodicSpike_apply]
    split_ifs <;> simp_all
  rw [hsum, hcard]

/-- When $1 \le k \le n$ and $\mathrm{offset} < k$, regular box convolution sends
`periodicSpike n k offset` to the all-ones vector $\mathbbm{1}$. -/
theorem regularBoxMatrix_mulVec_periodicSpike {n k offset : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hoff : offset < k) :
    regularBoxMatrix n k *ᵥ periodicSpike n k offset = fun _ ↦ 1 := by
  ext i
  rw [regularBoxMatrix_mulVec_eq_sum_fin hkn]
  let r₀ : Fin k := ⟨(offset + k - i.val % k) % k, Nat.mod_lt _ (by omega)⟩
  rw [Finset.sum_eq_single r₀]
  · simp only [periodicSpike_apply]
    have hmod : (i.val + r₀.val) % k = offset := by
      dsimp [r₀]
      have himod : i.val % k < k := Nat.mod_lt i.val (by omega)
      have h1 : (i.val + (offset + k - i.val % k) % k) % k =
          (i.val % k + (offset + k - i.val % k)) % k := by
        simp [Nat.add_mod]
      rw [h1]
      have h2 : i.val % k + (offset + k - i.val % k) = k + offset := by omega
      rw [h2, Nat.add_mod_left, Nat.mod_eq_of_lt hoff]
    simp [hmod]
  · intro r _ hr
    simp only [periodicSpike_apply, ite_eq_right_iff, one_ne_zero, imp_false]
    intro hmod
    apply hr
    ext
    dsimp [r₀]
    have himod : i.val % k < k := Nat.mod_lt i.val (by omega)
    have h1 : (i.val % k + r.val) % k = offset := by
      rw [← hmod]
      simp [Nat.add_mod]
    have hrlt : r.val < k := r.isLt
    by_cases hsum : i.val % k + r.val < k
    · rw [Nat.mod_eq_of_lt hsum] at h1
      have hsub : offset + k - i.val % k = k + r.val := by omega
      rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt hrlt]
    · have hsub1 : (i.val % k + r.val) % k = i.val % k + r.val - k := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hsub1] at h1
      have hsub2 : offset + k - i.val % k = r.val := by omega
      rw [hsub2, Nat.mod_eq_of_lt hrlt]
  · intro hmem
    exact absurd (Finset.mem_univ r₀) hmem

/-- When $1 \le k \le n$, $k \mid n$, and $\mathrm{offset} < k$, circular box convolution sends
`periodicSpike n k offset` to the all-ones vector $\mathbbm{1}$. -/
theorem circularBoxMatrix_mulVec_periodicSpike {n k offset : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hdvd : k ∣ n) (hoff : offset < k) :
    circularBoxMatrix n k *ᵥ periodicSpike n k offset = fun _ ↦ 1 := by
  ext i
  rw [circularBoxMatrix_mulVec_eq_sum_fin hk1 hkn]
  let r₀ : Fin k := ⟨(offset + k - i.val % k) % k, Nat.mod_lt _ (by omega)⟩
  rw [Finset.sum_eq_single r₀]
  · simp only [periodicSpike_apply]
    have hmod : ((i.val + r₀.val) % n) % k = offset := by
      rw [Nat.mod_mod_of_dvd (i.val + r₀.val) hdvd]
      dsimp [r₀]
      have himod : i.val % k < k := Nat.mod_lt i.val (by omega)
      have h1 : (i.val + (offset + k - i.val % k) % k) % k =
          (i.val % k + (offset + k - i.val % k)) % k := by
        simp [Nat.add_mod]
      rw [h1]
      have h2 : i.val % k + (offset + k - i.val % k) = k + offset := by omega
      rw [h2, Nat.add_mod_left, Nat.mod_eq_of_lt hoff]
    simp [hmod]
  · intro r _ hr
    simp only [periodicSpike_apply, ite_eq_right_iff, one_ne_zero, imp_false]
    intro hmod
    rw [Nat.mod_mod_of_dvd (i.val + r.val) hdvd] at hmod
    apply hr
    ext
    dsimp [r₀]
    have himod : i.val % k < k := Nat.mod_lt i.val (by omega)
    have h1 : (i.val % k + r.val) % k = offset := by
      rw [← hmod]
      simp [Nat.add_mod]
    have hrlt : r.val < k := r.isLt
    by_cases hsum : i.val % k + r.val < k
    · rw [Nat.mod_eq_of_lt hsum] at h1
      have hsub : offset + k - i.val % k = k + r.val := by omega
      rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt hrlt]
    · have hsub1 : (i.val % k + r.val) % k = i.val % k + r.val - k := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hsub1] at h1
      have hsub2 : offset + k - i.val % k = r.val := by omega
      rw [hsub2, Nat.mod_eq_of_lt hrlt]
  · intro hmem
    exact absurd (Finset.mem_univ r₀) hmem

/-- Block sum identity when $k \mid n$: for any $w$ with $Aw = \mathbbm{1}$, every $k$-block
$\{qk, \dots, qk + k - 1\}$ ($0 \le q < n/k$) sums to $1$. -/
private theorem block_sum_eq_one_of_regular {n k : ℕ} (hkn : k ≤ n) (hdvd : k ∣ n)
    {w : Fin n → ℝ} (hw : regularBoxMatrix n k *ᵥ w = fun _ ↦ 1) (q : Fin (n / k)) :
    ∑ r : Fin k, w (blockIndexMap hdvd (q, r)) = 1 := by
  have hdiv : (n / k) * k = n := Nat.div_mul_cancel hdvd
  have hq : q.val * k + k ≤ (n / k) * k := by
    simpa [Nat.succ_mul] using Nat.mul_le_mul_right k q.isLt
  have hrow : (regularBoxMatrix n k *ᵥ w) ⟨q.val * k, by omega⟩ = 1 := congrFun hw _
  rw [regularBoxMatrix_mulVec_eq_sum_fin hkn] at hrow
  simpa [blockIndexMap] using hrow

/-- Any solution $w$ to $Aw = \mathbbm{1}$ when $k \mid n$ ($1 \le k \le n$) has
$\|w\|_1 \ge n/k$. -/
private theorem l1Norm_ge_div_of_regular {n k : ℕ} (hkn : k ≤ n) (hdvd : k ∣ n)
    {w : Fin n → ℝ} (hw : regularBoxMatrix n k *ᵥ w = fun _ ↦ 1) :
    ((n / k : ℕ) : ℝ) ≤ l1Norm w := by
  rw [l1Norm_def, ← Equiv.sum_comp (Equiv.ofBijective _ (blockIndexMap_bijective hdvd)),
    Fintype.sum_prod_type]
  calc
    ((n / k : ℕ) : ℝ) = ∑ _q : Fin (n / k), (1 : ℝ) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    _ = ∑ q : Fin (n / k), |∑ r : Fin k, w (blockIndexMap hdvd (q, r))| := by
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [block_sum_eq_one_of_regular hkn hdvd hw q, abs_one]
    _ ≤ ∑ q : Fin (n / k), ∑ r : Fin k, |w (blockIndexMap hdvd (q, r))| := by
      refine Finset.sum_le_sum fun q _ ↦ ?_
      exact Finset.abs_sum_le_sum_abs _ _

/-- Any solution $w$ to $Aw = \mathbbm{1}$ when $k \mid n$ ($1 \le k \le n$) has
$\|w\|_0 \ge n/k$. -/
private theorem l0Norm_ge_div_of_regular {n k : ℕ} (hkn : k ≤ n) (hdvd : k ∣ n)
    {w : Fin n → ℝ} (hw : regularBoxMatrix n k *ᵥ w = fun _ ↦ 1) :
    n / k ≤ l0Norm w := by
  classical
  rw [l0Norm_eq_card_filter]
  have hex : ∀ q : Fin (n / k), ∃ r : Fin k, w (blockIndexMap hdvd (q, r)) ≠ 0 := by
    intro q
    have hsum : ∑ r : Fin k, w (blockIndexMap hdvd (q, r)) ≠ 0 := by
      rw [block_sum_eq_one_of_regular hkn hdvd hw q]
      exact one_ne_zero
    obtain ⟨r, _, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
    exact ⟨r, hr⟩
  choose rChoice hrChoice using hex
  have hcard :
      Finset.card (Finset.univ : Finset (Fin (n / k))) ≤
        Finset.card (Finset.univ.filter fun j : Fin n ↦ w j ≠ 0) := by
    refine Finset.card_le_card_of_injOn (fun q ↦ blockIndexMap hdvd (q, rChoice q)) ?_ ?_
    · intro q _
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hrChoice q
    · intro q₁ _ q₂ _ hEq
      have hp := blockIndexMap_injective hdvd hEq
      exact congrArg Prod.fst hp
  simpa using hcard

/-- **Theorem 2 (Regular Box Convolution)**: Whenever $0 < n$, $k > 1$, and $k \mid n$, there
exists $x \in \mathbb{R}^n$ with $|\mathrm{supp}(x)| = n/k$ which minimizes $\|x\|_1$ subject
to $Aw = Ax$, yet is not the unique $\ell_1$-norm minimizer. -/
theorem not_unique_l1_minimizer_regular {n k : ℕ} (hn0 : 0 < n) (hk : 1 < k) (hdvd : k ∣ n) :
    ∃ x : Fin n → ℝ,
      l0Norm x = n / k ∧
      (∀ w : Fin n → ℝ, regularBoxMatrix n k *ᵥ w = regularBoxMatrix n k *ᵥ x →
        l1Norm x ≤ l1Norm w) ∧
      ∃ z : Fin n → ℝ,
        z ≠ x ∧
        regularBoxMatrix n k *ᵥ z = regularBoxMatrix n k *ᵥ x ∧
        l1Norm z = l1Norm x := by
  have hk1 : 1 ≤ k := by omega
  have hkn : k ≤ n := Nat.le_of_dvd hn0 hdvd
  let x : Fin n → ℝ := periodicSpike n k 0
  let z : Fin n → ℝ := periodicSpike n k 1
  have hx_conv : regularBoxMatrix n k *ᵥ x = fun _ ↦ 1 :=
    regularBoxMatrix_mulVec_periodicSpike hk1 hkn (by omega)
  have hz_conv : regularBoxMatrix n k *ᵥ z = fun _ ↦ 1 :=
    regularBoxMatrix_mulVec_periodicSpike hk1 hkn hk
  refine ⟨x, l0Norm_periodicSpike hk1 hdvd (by omega), ?_, z, ?_, hz_conv.trans hx_conv.symm, ?_⟩
  · intro w hw
    rw [hx_conv] at hw
    rw [l1Norm_periodicSpike hk1 hdvd (by omega)]
    exact l1Norm_ge_div_of_regular hkn hdvd hw
  · intro hzx
    have h0 : z ⟨0, hn0⟩ = x ⟨0, hn0⟩ := congrFun hzx _
    simp [x, z, periodicSpike_apply] at h0
  · rw [l1Norm_periodicSpike hk1 hdvd hk, l1Norm_periodicSpike hk1 hdvd (by omega)]

/-- **Theorem 2 (Circular Box Convolution)**: Whenever $0 < n$, $k > 1$, and $k \mid n$, there
exists $x \in \mathbb{R}^n$ with $|\mathrm{supp}(x)| = n/k$ which minimizes $\|x\|_1$ subject
to $Bw = Bx$, yet is not the unique $\ell_1$-norm minimizer. -/
theorem not_unique_l1_minimizer_circular {n k : ℕ} (hn0 : 0 < n) (hk : 1 < k) (hdvd : k ∣ n) :
    ∃ x : Fin n → ℝ,
      l0Norm x = n / k ∧
      (∀ w : Fin n → ℝ, circularBoxMatrix n k *ᵥ w = circularBoxMatrix n k *ᵥ x →
        l1Norm x ≤ l1Norm w) ∧
      ∃ z : Fin n → ℝ,
        z ≠ x ∧
        circularBoxMatrix n k *ᵥ z = circularBoxMatrix n k *ᵥ x ∧
        l1Norm z = l1Norm x := by
  have hk1 : 1 ≤ k := by omega
  have hkn : k ≤ n := Nat.le_of_dvd hn0 hdvd
  let x : Fin n → ℝ := periodicSpike n k 0
  let z : Fin n → ℝ := periodicSpike n k 1
  have hx_conv : circularBoxMatrix n k *ᵥ x = fun _ ↦ 1 :=
    circularBoxMatrix_mulVec_periodicSpike hk1 hkn hdvd (by omega)
  have hz_conv : circularBoxMatrix n k *ᵥ z = fun _ ↦ 1 :=
    circularBoxMatrix_mulVec_periodicSpike hk1 hkn hdvd hk
  refine ⟨x, l0Norm_periodicSpike hk1 hdvd (by omega), ?_, z, ?_, hz_conv.trans hx_conv.symm, ?_⟩
  · intro w hw
    rw [hx_conv] at hw
    have hw_reg : regularBoxMatrix n k *ᵥ w = fun _ ↦ 1 := by
      ext i
      have hi : (circularBoxMatrix n k *ᵥ w) (Fin.castLE (by omega) i) = 1 := congrFun hw _
      rw [← hi]
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [regularBoxMatrix_eq_circularBoxMatrix_castLE hk1 hkn]
    rw [l1Norm_periodicSpike hk1 hdvd (by omega)]
    exact l1Norm_ge_div_of_regular hkn hdvd hw_reg
  · intro hzx
    have h0 : z ⟨0, hn0⟩ = x ⟨0, hn0⟩ := congrFun hzx _
    simp [x, z, periodicSpike_apply] at h0
  · rw [l1Norm_periodicSpike hk1 hdvd hk, l1Norm_periodicSpike hk1 hdvd (by omega)]

/-- **Observation 4 (Regular Box Convolution)**: Whenever $0 < n$, $k > 1$, and $k \mid n$,
Theorem 2 also holds with $\|x\|_0 = |\mathrm{supp}(x)|$ in place of $\|x\|_1$. -/
theorem not_unique_l0_minimizer_regular {n k : ℕ} (hn0 : 0 < n) (hk : 1 < k) (hdvd : k ∣ n) :
    ∃ x : Fin n → ℝ,
      l0Norm x = n / k ∧
      (∀ w : Fin n → ℝ, regularBoxMatrix n k *ᵥ w = regularBoxMatrix n k *ᵥ x →
        l0Norm x ≤ l0Norm w) ∧
      ∃ z : Fin n → ℝ,
        z ≠ x ∧
        regularBoxMatrix n k *ᵥ z = regularBoxMatrix n k *ᵥ x ∧
        l0Norm z = l0Norm x := by
  have hk1 : 1 ≤ k := by omega
  have hkn : k ≤ n := Nat.le_of_dvd hn0 hdvd
  let x : Fin n → ℝ := periodicSpike n k 0
  let z : Fin n → ℝ := periodicSpike n k 1
  have hx_conv : regularBoxMatrix n k *ᵥ x = fun _ ↦ 1 :=
    regularBoxMatrix_mulVec_periodicSpike hk1 hkn (by omega)
  have hz_conv : regularBoxMatrix n k *ᵥ z = fun _ ↦ 1 :=
    regularBoxMatrix_mulVec_periodicSpike hk1 hkn hk
  refine ⟨x, l0Norm_periodicSpike hk1 hdvd (by omega), ?_, z, ?_, hz_conv.trans hx_conv.symm, ?_⟩
  · intro w hw
    rw [hx_conv] at hw
    rw [l0Norm_periodicSpike hk1 hdvd (by omega)]
    exact l0Norm_ge_div_of_regular hkn hdvd hw
  · intro hzx
    have h0 : z ⟨0, hn0⟩ = x ⟨0, hn0⟩ := congrFun hzx _
    simp [x, z, periodicSpike_apply] at h0
  · rw [l0Norm_periodicSpike hk1 hdvd hk, l0Norm_periodicSpike hk1 hdvd (by omega)]

/-- **Observation 4 (Circular Box Convolution)**: Whenever $0 < n$, $k > 1$, and $k \mid n$,
Theorem 2 also holds for circular convolution with $\|x\|_0 = |\mathrm{supp}(x)|$ in place of
$\|x\|_1$. -/
theorem not_unique_l0_minimizer_circular {n k : ℕ} (hn0 : 0 < n) (hk : 1 < k) (hdvd : k ∣ n) :
    ∃ x : Fin n → ℝ,
      l0Norm x = n / k ∧
      (∀ w : Fin n → ℝ, circularBoxMatrix n k *ᵥ w = circularBoxMatrix n k *ᵥ x →
        l0Norm x ≤ l0Norm w) ∧
      ∃ z : Fin n → ℝ,
        z ≠ x ∧
        circularBoxMatrix n k *ᵥ z = circularBoxMatrix n k *ᵥ x ∧
        l0Norm z = l0Norm x := by
  have hk1 : 1 ≤ k := by omega
  have hkn : k ≤ n := Nat.le_of_dvd hn0 hdvd
  let x : Fin n → ℝ := periodicSpike n k 0
  let z : Fin n → ℝ := periodicSpike n k 1
  have hx_conv : circularBoxMatrix n k *ᵥ x = fun _ ↦ 1 :=
    circularBoxMatrix_mulVec_periodicSpike hk1 hkn hdvd (by omega)
  have hz_conv : circularBoxMatrix n k *ᵥ z = fun _ ↦ 1 :=
    circularBoxMatrix_mulVec_periodicSpike hk1 hkn hdvd hk
  refine ⟨x, l0Norm_periodicSpike hk1 hdvd (by omega), ?_, z, ?_, hz_conv.trans hx_conv.symm, ?_⟩
  · intro w hw
    rw [hx_conv] at hw
    have hw_reg : regularBoxMatrix n k *ᵥ w = fun _ ↦ 1 := by
      ext i
      have hi : (circularBoxMatrix n k *ᵥ w) (Fin.castLE (by omega) i) = 1 := congrFun hw _
      rw [← hi]
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [regularBoxMatrix_eq_circularBoxMatrix_castLE hk1 hkn]
    rw [l0Norm_periodicSpike hk1 hdvd (by omega)]
    exact l0Norm_ge_div_of_regular hkn hdvd hw_reg
  · intro hzx
    have h0 : z ⟨0, hn0⟩ = x ⟨0, hn0⟩ := congrFun hzx _
    simp [x, z, periodicSpike_apply] at h0
  · rw [l0Norm_periodicSpike hk1 hdvd hk, l0Norm_periodicSpike hk1 hdvd (by omega)]

/-- Concrete non-vacuity sanity check on the paper's worked example $n = 6, k = 3$:
$\dim(\ker(A)) = 2$, $\ker(B) = \ker(A)$, and the two periodic spike signals of support size $2$
produce identical regular and circular box convolutions. -/
theorem example_n6_k3_properties :
    Module.finrank ℝ (LinearMap.ker (regularBoxMatrix 6 3).mulVecLin) = 2 ∧
    LinearMap.ker (circularBoxMatrix 6 3).mulVecLin =
      LinearMap.ker (regularBoxMatrix 6 3).mulVecLin ∧
    periodicSpike 6 3 0 ≠ periodicSpike 6 3 1 ∧
    regularBoxMatrix 6 3 *ᵥ periodicSpike 6 3 0 =
      regularBoxMatrix 6 3 *ᵥ periodicSpike 6 3 1 ∧
    circularBoxMatrix 6 3 *ᵥ periodicSpike 6 3 0 =
      circularBoxMatrix 6 3 *ᵥ periodicSpike 6 3 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa using finrank_ker_regularBoxMatrix (n := 6) (k := 3) (by omega) (by omega)
  · exact ker_circularBoxMatrix_eq_regularBoxMatrix_of_dvd (by omega) (by omega) (by decide)
  · intro hEq
    have h0 := congrFun hEq ⟨0, by omega⟩
    simp [periodicSpike_apply] at h0
  · rw [regularBoxMatrix_mulVec_periodicSpike (by omega) (by omega) (by omega),
      regularBoxMatrix_mulVec_periodicSpike (by omega) (by omega) (by omega)]
  · rw [circularBoxMatrix_mulVec_periodicSpike (by omega) (by omega) (by decide) (by omega),
      circularBoxMatrix_mulVec_periodicSpike (by omega) (by omega) (by decide) (by omega)]

end Papers.arxiv_2407_11685
