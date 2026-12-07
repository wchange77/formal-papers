module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Simon Märtens, Uwe Naumann,
"Scheduled Jacobian Chaining", arXiv:2505.06056 (v1),
https://arxiv.org/abs/2505.06056v1. Original paper copyright (c) 2025 Simon Märtens,
Uwe Naumann, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md.
-/

public import Papers.arxiv_2505_06056.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Dynamic Programming Formulations for Scheduled Jacobian Chaining

Sequential and finite-thread scheduled dynamic programming (DP) recurrences, parallel persistent
memory limits, single-thread collapse, and thread-count monotonicity from Simon Märtens and Uwe
Naumann, *"Scheduled Jacobian Chaining"* (`arXiv:2505.06056v1`), inside
`namespace Papers.arxiv_2505_06056`:

1. **Induction & minimum helpers**: `subchain_induction`, `subchain_le_induction`,
   `inf'_attach_congr`, `exists_mem_eq_inf'`, `finsetMinIco`.
2. **Parallel memory limits (Section 2.2, p. 4)**: `distributedMemoryLimit`, `sharedMemoryLimit`,
   `distributedMemoryLimitNat`, `sharedMemoryLimitNat`.
3. **Sequential DPs (Figure 2 & App. A.2 Eqs. (A.6)–(A.8))**: `mfStep`, `lmStep`, `fmaDense`,
   `fmaMatrixFree`, `fmaLimitedMemory`, comparisons, and memory monotonicity.
4. **Scheduled DPs (Figure 3 & App. A.3 Eqs. (A.9)–(A.11))**: `schedMulSub`, `schedMfStep`,
   `schedLmStep`, `fmaScheduledDense`, `fmaScheduledMatrixFree`, `fmaScheduledLimitedMemory`.
5. **Single-thread collapse & Observation 1 (Section 2.3 & App. A.1 Eq. (A.1))**:
   `fmaScheduled*_one`, `fmaScheduled*_anti_threads`, `obs1_dp_step_anti`, `obs1_dp_le_serial`,
   `obs3_serial_dp_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_06056

/-! ### 1. Induction Helpers and Finite Interval Minimum -/

/-- Strong induction principle on the sub-chain length `j - i`. -/
theorem subchain_induction {P : ℕ → ℕ → Prop} (hbase : ∀ j i, j ≤ i → P j i)
    (hstep : ∀ j i, i < j → (∀ k, i ≤ k → k < j → P j (k + 1) ∧ P k i) → P j i)
    (j i : ℕ) : P j i := by
  suffices ∀ d j i, j - i = d → P j i from this (j - i) j i rfl
  intro d; induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro j i hd
    by_cases hij : i < j
    · exact hstep j i hij fun k _ _ ↦
        ⟨ih (j - (k + 1)) (by omega) j (k + 1) rfl, ih (k - i) (by omega) k i rfl⟩
    · exact hbase j i (not_lt.mp hij)

/-- Strong induction principle on the sub-chain length `j - i` for valid intervals `i ≤ j`. -/
theorem subchain_le_induction {P : ℕ → ℕ → Prop} (hbase : ∀ i, P i i)
    (hstep : ∀ i j, i < j → (∀ k, i ≤ k → k < j → P (k + 1) j ∧ P i k) → P i j)
    {i j : ℕ} (hij : i ≤ j) : P i j := by
  suffices ∀ d i j, i ≤ j → j - i = d → P i j from this (j - i) i j hij rfl
  intro d; induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro i j hij hd
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact hbase i
    · exact hstep i j hlt fun k hik _ ↦
        ⟨ih (j - (k + 1)) (by omega) (k + 1) j (by omega) rfl, ih (k - i) (by omega) i k hik rfl⟩

/-- Identifies the infimum over `s.attach` with the infimum over `s`. -/
theorem inf'_attach_congr {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (g : {x // x ∈ s} → ℕ) (f : α → ℕ) (h : ∀ x : {x // x ∈ s}, g x = f x.1) :
    s.attach.inf' hs.attach g = s.inf' hs f := by
  refine le_antisymm (Finset.le_inf' hs _ fun a ha ↦ ?_)
    (Finset.le_inf' hs.attach _ fun x _ ↦ h x ▸ Finset.inf'_le f x.2)
  have hle := Finset.inf'_le g (Finset.mem_attach s ⟨a, ha⟩)
  rwa [h ⟨a, ha⟩] at hle

/-- Every non-empty finset attains its infimum `s.inf' hs f` at some member `k ∈ s`. -/
theorem exists_mem_eq_inf' {α : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → ℕ) :
    ∃ k ∈ s, s.inf' hs f = f k :=
  Finset.exists_mem_eq_inf' hs f

private theorem matrixFree_step_le_limitedMemory_step
    {mul₁ adj₁ tan₁ mul₂ adj₂ tan₂ : ℕ} (p : Prop) [Decidable p]
    (hmul : mul₁ ≤ mul₂) (hadj : adj₁ ≤ adj₂) (htan : tan₁ ≤ tan₂) :
    min mul₁ (min adj₁ tan₁) ≤
      if p then min mul₂ (min adj₂ tan₂) else min mul₂ tan₂ := by
  by_cases hp : p <;> simp only [hp, ↓reduceIte] <;> omega

private theorem limitedMemory_step_mono
    {mul₁ adj₁ tan₁ mul₂ adj₂ tan₂ : ℕ} {p₁ p₂ : Prop} [Decidable p₁] [Decidable p₂]
    (hp : p₁ → p₂) (hmul : mul₂ ≤ mul₁) (hadj : adj₂ ≤ adj₁) (htan : tan₂ ≤ tan₁) :
    (if p₂ then min mul₂ (min adj₂ tan₂) else min mul₂ tan₂) ≤
      (if p₁ then min mul₁ (min adj₁ tan₁) else min mul₁ tan₁) := by
  by_cases h₁ : p₁ <;> by_cases h₂ : p₂ <;> simp only [h₁, h₂, ↓reduceIte]
  · omega
  · exact absurd (hp h₁) h₂
  · omega
  · omega

/-- Total helper computing the minimum of `f : ℕ → ℕ` over `[a, b)`, returning `0` when `b ≤ a`. -/
def finsetMinIco (a b : ℕ) (f : ℕ → ℕ) : ℕ :=
  if h : a < b then (Finset.Ico a b).inf' (Finset.nonempty_Ico.mpr h) f else 0

theorem finsetMinIco_def (a b : ℕ) (f : ℕ → ℕ) :
    finsetMinIco a b f =
      if h : a < b then (Finset.Ico a b).inf' (Finset.nonempty_Ico.mpr h) f else 0 := by rfl

@[simp, grind =]
theorem finsetMinIco_of_lt {a b : ℕ} (h : a < b) (f : ℕ → ℕ) :
    finsetMinIco a b f = (Finset.Ico a b).inf' (Finset.nonempty_Ico.mpr h) f := by
  rw [finsetMinIco_def, dite_eq_left_of_eq_true (eq_true h)]

@[simp]
theorem finsetMinIco_of_le {a b : ℕ} (h : b ≤ a) (f : ℕ → ℕ) :
    finsetMinIco a b f = 0 := by
  rw [finsetMinIco_def, dite_eq_right_of_eq_false (eq_false (not_lt.mpr h))]

theorem finsetMinIco_le {a b k : ℕ} (f : ℕ → ℕ) (hk : k ∈ Finset.Ico a b) :
    finsetMinIco a b f ≤ f k := by
  have hab : a < b := by have := Finset.mem_Ico.mp hk; omega
  rw [finsetMinIco_of_lt hab]; exact Finset.inf'_le f hk

theorem le_finsetMinIco {a b c : ℕ} (hab : a < b) (f : ℕ → ℕ)
    (hc : ∀ k ∈ Finset.Ico a b, c ≤ f k) : c ≤ finsetMinIco a b f := by
  rw [finsetMinIco_of_lt hab]; exact Finset.le_inf' (Finset.nonempty_Ico.mpr hab) f hc

/-! ### 2. Parallel Memory Limit Formulations (Section 2.2) -/

/-- Distributed-memory persistent tape limit per machine/thread:
$\overline{M}_{\mathrm{distributed}} = \overline{M}_{\mathrm{total}} / m$ (Section 2.2, p. 4). -/
noncomputable def distributedMemoryLimit (M_total : ℝ) (m : ℕ) : ℝ := M_total / (m : ℝ)

theorem distributedMemoryLimit_def (M_total : ℝ) (m : ℕ) :
    distributedMemoryLimit M_total m = M_total / (m : ℝ) := by rfl

theorem distributedMemoryLimit_mono {M₁ M₂ : ℝ} {m : ℕ} (hM : M₁ ≤ M₂) :
    distributedMemoryLimit M₁ m ≤ distributedMemoryLimit M₂ m := by
  rw [distributedMemoryLimit_def, distributedMemoryLimit_def]
  exact div_le_div_of_nonneg_right hM (Nat.cast_nonneg m)

/-- Shared-memory persistent tape limit for a sub-problem allocated `t` threads out of `m`:
$\overline{M}_{\mathrm{shared}} = t \cdot (\overline{M}_{\mathrm{total}} / m)$
(Section 2.2, p. 4). -/
noncomputable def sharedMemoryLimit (M_total : ℝ) (m t : ℕ) : ℝ :=
  (t : ℝ) * (M_total / (m : ℝ))

theorem sharedMemoryLimit_def (M_total : ℝ) (m t : ℕ) :
    sharedMemoryLimit M_total m t = (t : ℝ) * (M_total / (m : ℝ)) := by rfl

theorem sharedMemoryLimit_eq_mul_distributedMemoryLimit (M_total : ℝ) (m t : ℕ) :
    sharedMemoryLimit M_total m t = (t : ℝ) * distributedMemoryLimit M_total m := by rfl

@[simp, grind =]
theorem sharedMemoryLimit_zero (M_total : ℝ) (m : ℕ) : sharedMemoryLimit M_total m 0 = 0 := by
  simp [sharedMemoryLimit_def]

@[simp, grind =]
theorem sharedMemoryLimit_one (M_total : ℝ) (m : ℕ) :
    sharedMemoryLimit M_total m 1 = distributedMemoryLimit M_total m := by
  simp [sharedMemoryLimit_def, distributedMemoryLimit_def]

@[simp, grind =]
theorem sharedMemoryLimit_full {M_total : ℝ} {m : ℕ} (hm : m ≠ 0) :
    sharedMemoryLimit M_total m m = M_total := by
  rw [sharedMemoryLimit_def]; exact mul_div_cancel₀ M_total (Nat.cast_ne_zero.mpr hm)

theorem sharedMemoryLimit_mono {M_total : ℝ} {m : ℕ} (hM : 0 ≤ M_total)
    {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    sharedMemoryLimit M_total m t₁ ≤ sharedMemoryLimit M_total m t₂ := by
  rw [sharedMemoryLimit_def, sharedMemoryLimit_def]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) (div_nonneg hM (Nat.cast_nonneg m))

theorem sharedMemoryLimit_mono_total {M₁ M₂ : ℝ} {m t : ℕ} (hM : M₁ ≤ M₂) :
    sharedMemoryLimit M₁ m t ≤ sharedMemoryLimit M₂ m t := by
  rw [sharedMemoryLimit_eq_mul_distributedMemoryLimit,
    sharedMemoryLimit_eq_mul_distributedMemoryLimit]
  exact mul_le_mul_of_nonneg_left (distributedMemoryLimit_mono hM) (Nat.cast_nonneg t)

theorem distributedMemoryLimit_le_sharedMemoryLimit {M_total : ℝ} {m t : ℕ}
    (hM : 0 ≤ M_total) (ht : 1 ≤ t) :
    distributedMemoryLimit M_total m ≤ sharedMemoryLimit M_total m t := by
  rw [← sharedMemoryLimit_one]; exact sharedMemoryLimit_mono hM ht

/-- Natural-number floor-division variant of `distributedMemoryLimit`. -/
def distributedMemoryLimitNat (M_total m : ℕ) : ℕ := M_total / m

theorem distributedMemoryLimitNat_def (M_total m : ℕ) :
    distributedMemoryLimitNat M_total m = M_total / m := by rfl

theorem distributedMemoryLimitNat_mono {M₁ M₂ m : ℕ} (hM : M₁ ≤ M₂) :
    distributedMemoryLimitNat M₁ m ≤ distributedMemoryLimitNat M₂ m := by
  rw [distributedMemoryLimitNat_def, distributedMemoryLimitNat_def]
  exact Nat.div_le_div_right hM

/-- Natural-number floor-division variant of `sharedMemoryLimit`. -/
def sharedMemoryLimitNat (M_total m t : ℕ) : ℕ := t * (M_total / m)

theorem sharedMemoryLimitNat_def (M_total m t : ℕ) :
    sharedMemoryLimitNat M_total m t = t * (M_total / m) := by rfl

@[simp, grind =]
theorem sharedMemoryLimitNat_one (M_total m : ℕ) :
    sharedMemoryLimitNat M_total m 1 = distributedMemoryLimitNat M_total m := by
  rw [sharedMemoryLimitNat_def, distributedMemoryLimitNat_def, Nat.one_mul]

theorem sharedMemoryLimitNat_mono (M_total m : ℕ) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    sharedMemoryLimitNat M_total m t₁ ≤ sharedMemoryLimitNat M_total m t₂ := by
  rw [sharedMemoryLimitNat_def, sharedMemoryLimitNat_def]; exact Nat.mul_le_mul_right _ ht

theorem sharedMemoryLimitNat_mono_total {M₁ M₂ m t : ℕ} (hM : M₁ ≤ M₂) :
    sharedMemoryLimitNat M₁ m t ≤ sharedMemoryLimitNat M₂ m t := by
  rw [sharedMemoryLimitNat_def, sharedMemoryLimitNat_def]
  exact Nat.mul_le_mul_left t (Nat.div_le_div_right hM)

theorem distributedMemoryLimitNat_le_sharedMemoryLimitNat {M_total m t : ℕ} (ht : 1 ≤ t) :
    distributedMemoryLimitNat M_total m ≤ sharedMemoryLimitNat M_total m t := by
  rw [← sharedMemoryLimitNat_one]; exact sharedMemoryLimitNat_mono M_total m ht

/-! ### 3. Sequential DP Formulations (Figure 2 & Appendix A.2 Eqs. (A.6)–(A.8)) -/

/-- Non-recursive step combinator for sequential matrix-free bracketing at split `k`, taking the
minimum of `ELI MUL` (`fma_left + fma_right + m_j * m_k * n_i`), `ELI ADJ`
(`fma_left + m_j * edge_ik`), and `ELI TAN` (`fma_right + n_i * edge_k1j`). -/
def mfStep (m_j m_k n_i edge_ik edge_k1j fma_left fma_right : ℕ) : ℕ :=
  min (fma_left + fma_right + m_j * m_k * n_i)
    (min (fma_left + m_j * edge_ik) (fma_right + n_i * edge_k1j))

theorem mfStep_def (m_j m_k n_i edge_ik edge_k1j fma_left fma_right : ℕ) :
    mfStep m_j m_k n_i edge_ik edge_k1j fma_left fma_right =
      min (fma_left + fma_right + m_j * m_k * n_i)
        (min (fma_left + m_j * edge_ik) (fma_right + n_i * edge_k1j)) := by rfl

/-- Non-recursive step combinator for sequential limited-memory matrix-free bracketing at
split `k`, enabling the `ELI ADJ` branch only when `edge_ik ≤ Mbar`. -/
def lmStep (Mbar m_j m_k n_i edge_ik edge_k1j fma_left fma_right : ℕ) : ℕ :=
  let mulCost := fma_left + fma_right + m_j * m_k * n_i
  let tanCost := fma_right + n_i * edge_k1j
  if edge_ik ≤ Mbar then min mulCost (min (fma_left + m_j * edge_ik) tanCost)
  else min mulCost tanCost

theorem lmStep_def (Mbar m_j m_k n_i edge_ik edge_k1j fma_left fma_right : ℕ) :
    lmStep Mbar m_j m_k n_i edge_ik edge_k1j fma_left fma_right =
      if edge_ik ≤ Mbar then
        min (fma_left + fma_right + m_j * m_k * n_i)
          (min (fma_left + m_j * edge_ik) (fma_right + n_i * edge_k1j))
      else min (fma_left + fma_right + m_j * m_k * n_i) (fma_right + n_i * edge_k1j) := by rfl

/-- Dynamic programming cost $\mathrm{fma}_{j,i}$ for **Dense Jacobian Chain Product Bracketing**
(Figure 2 `\label{eqn:djcpb}` and Appendix A.2 Eq. (A.6) `\label{eqn:djcpb_2}`). -/
def fmaDense (n m E : ℕ → ℕ) (j i : ℕ) : ℕ :=
  if hij : i < j then
    (Finset.Ico i j).attach.inf' (Finset.nonempty_Ico.mpr hij).attach fun x ↦
      have : i ≤ x.1 ∧ x.1 < j := Finset.mem_Ico.mp x.2
      fmaDense n m E j (x.1 + 1) + fmaDense n m E x.1 i + m j * m x.1 * n i
  else E j * min (n j) (m j)
termination_by j - i

theorem fmaDense_of_le (n m E : ℕ → ℕ) {i j : ℕ} (hij : j ≤ i) :
    fmaDense n m E j i = E j * min (n j) (m j) := by
  rw [fmaDense, dite_eq_right_of_eq_false (eq_false (not_lt.mpr hij))]

@[simp, grind =]
theorem fmaDense_self (n m E : ℕ → ℕ) (i : ℕ) :
    fmaDense n m E i i = E i * min (n i) (m i) :=
  fmaDense_of_le n m E le_rfl

theorem fmaDense_of_gt (n m E : ℕ → ℕ) {i j : ℕ} (hij : i < j) :
    fmaDense n m E j i = (Finset.Ico i j).inf' (Finset.nonempty_Ico.mpr hij) fun k ↦
      fmaDense n m E j (k + 1) + fmaDense n m E k i + m j * m k * n i := by
  rw [fmaDense, dite_eq_left_of_eq_true (eq_true hij)]
  exact inf'_attach_congr (Finset.Ico i j) (Finset.nonempty_Ico.mpr hij) _ _ (fun _ ↦ rfl)

/-- Dynamic programming cost $\mathrm{fma}_{j,i}$ for **Matrix-Free Dense Jacobian Chain Product
Bracketing** (Appendix A.2 Eq. (A.7) `\label{eqn:mfdjcpb}`). -/
def fmaMatrixFree (n m E : ℕ → ℕ) (j i : ℕ) : ℕ :=
  if hij : i < j then
    (Finset.Ico i j).attach.inf' (Finset.nonempty_Ico.mpr hij).attach fun x ↦
      have : i ≤ x.1 ∧ x.1 < j := Finset.mem_Ico.mp x.2
      mfStep (m j) (m x.1) (n i) (subchainEdges E i x.1) (subchainEdges E (x.1 + 1) j)
        (fmaMatrixFree n m E j (x.1 + 1)) (fmaMatrixFree n m E x.1 i)
  else E j * min (n j) (m j)
termination_by j - i

theorem fmaMatrixFree_of_le (n m E : ℕ → ℕ) {i j : ℕ} (hij : j ≤ i) :
    fmaMatrixFree n m E j i = E j * min (n j) (m j) := by
  rw [fmaMatrixFree, dite_eq_right_of_eq_false (eq_false (not_lt.mpr hij))]

@[simp, grind =]
theorem fmaMatrixFree_self (n m E : ℕ → ℕ) (i : ℕ) :
    fmaMatrixFree n m E i i = E i * min (n i) (m i) :=
  fmaMatrixFree_of_le n m E le_rfl

theorem fmaMatrixFree_of_gt (n m E : ℕ → ℕ) {i j : ℕ} (hij : i < j) :
    fmaMatrixFree n m E j i =
      (Finset.Ico i j).inf' (Finset.nonempty_Ico.mpr hij) fun k ↦
        min (fmaMatrixFree n m E j (k + 1) + fmaMatrixFree n m E k i + m j * m k * n i)
          (min (fmaMatrixFree n m E j (k + 1) + m j * subchainEdges E i k)
            (fmaMatrixFree n m E k i + n i * subchainEdges E (k + 1) j)) := by
  rw [fmaMatrixFree, dite_eq_left_of_eq_true (eq_true hij)]
  exact inf'_attach_congr (Finset.Ico i j) (Finset.nonempty_Ico.mpr hij) _ _ (fun _ ↦ rfl)

/-- Dynamic programming cost $\mathrm{fma}_{j,i}$ for **Limited-Memory Matrix-Free Dense Jacobian
Chain Product Bracketing** with persistent memory limit `Mbar` ($\overline{M}$)
(Appendix A.2 Eq. (A.8) `\label{eqn:lmmfdjcpb}`). -/
def fmaLimitedMemory (n m E : ℕ → ℕ) (Mbar j i : ℕ) : ℕ :=
  if hij : i < j then
    (Finset.Ico i j).attach.inf' (Finset.nonempty_Ico.mpr hij).attach fun x ↦
      have : i ≤ x.1 ∧ x.1 < j := Finset.mem_Ico.mp x.2
      lmStep Mbar (m j) (m x.1) (n i) (subchainEdges E i x.1) (subchainEdges E (x.1 + 1) j)
        (fmaLimitedMemory n m E Mbar j (x.1 + 1)) (fmaLimitedMemory n m E Mbar x.1 i)
  else E j * (if Mbar < E j then n j else min (n j) (m j))
termination_by j - i

theorem fmaLimitedMemory_of_le (n m E : ℕ → ℕ) (Mbar : ℕ) {i j : ℕ} (hij : j ≤ i) :
    fmaLimitedMemory n m E Mbar j i =
      E j * (if Mbar < E j then n j else min (n j) (m j)) := by
  rw [fmaLimitedMemory, dite_eq_right_of_eq_false (eq_false (not_lt.mpr hij))]

@[simp, grind =]
theorem fmaLimitedMemory_self (n m E : ℕ → ℕ) (Mbar i : ℕ) :
    fmaLimitedMemory n m E Mbar i i = E i * (if Mbar < E i then n i else min (n i) (m i)) :=
  fmaLimitedMemory_of_le n m E Mbar le_rfl

theorem fmaLimitedMemory_of_gt (n m E : ℕ → ℕ) (Mbar : ℕ) {i j : ℕ} (hij : i < j) :
    fmaLimitedMemory n m E Mbar j i =
      (Finset.Ico i j).inf' (Finset.nonempty_Ico.mpr hij) fun k ↦
        let mulC :=
          fmaLimitedMemory n m E Mbar j (k + 1) + fmaLimitedMemory n m E Mbar k i +
            m j * m k * n i
        let tanC := fmaLimitedMemory n m E Mbar k i + n i * subchainEdges E (k + 1) j
        if subchainEdges E i k ≤ Mbar then
          min mulC
            (min (fmaLimitedMemory n m E Mbar j (k + 1) + m j * subchainEdges E i k) tanC)
        else min mulC tanC := by
  rw [fmaLimitedMemory, dite_eq_left_of_eq_true (eq_true hij)]
  exact inf'_attach_congr (Finset.Ico i j) (Finset.nonempty_Ico.mpr hij) _ _ (fun _ ↦ rfl)

/-- Allowing matrix-free tangent and adjoint eliminations never increases the DP cost compared to
pure dense Jacobian multiplication (`Eq. (A.7) ≤ Eq. (A.6)`). -/
theorem fmaMatrixFree_le_fmaDense (n m E : ℕ → ℕ) (j i : ℕ) :
    fmaMatrixFree n m E j i ≤ fmaDense n m E j i := by
  refine subchain_induction (P := fun j i ↦ fmaMatrixFree n m E j i ≤ fmaDense n m E j i)
    (fun j i hle ↦ ?_) (fun j i hij ih ↦ ?_) j i
  · rw [fmaMatrixFree_of_le n m E hle, fmaDense_of_le n m E hle]
  · rw [fmaMatrixFree_of_gt n m E hij, fmaDense_of_gt n m E hij]
    refine Finset.le_inf' (Finset.nonempty_Ico.mpr hij) _ fun k hk ↦ ?_
    obtain ⟨ih₁, ih₂⟩ := ih k (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2
    exact le_trans (Finset.inf'_le _ hk) (le_trans (Nat.min_le_left _ _) (by omega))

/-- Unconstrained matrix-free bracketing is a lower bound on limited-memory matrix-free bracketing
for any memory limit `Mbar` (`Eq. (A.7) ≤ Eq. (A.8)`). -/
theorem fmaMatrixFree_le_fmaLimitedMemory (n m E : ℕ → ℕ) (Mbar j i : ℕ) :
    fmaMatrixFree n m E j i ≤ fmaLimitedMemory n m E Mbar j i := by
  refine subchain_induction
    (P := fun j i ↦ fmaMatrixFree n m E j i ≤ fmaLimitedMemory n m E Mbar j i)
    (fun j i hle ↦ ?_) (fun j i hij ih ↦ ?_) j i
  · rw [fmaMatrixFree_of_le n m E hle, fmaLimitedMemory_of_le n m E Mbar hle]
    split_ifs
    · exact Nat.mul_le_mul_left (E j) (Nat.min_le_left (n j) (m j))
    · exact le_rfl
  · rw [fmaMatrixFree_of_gt n m E hij, fmaLimitedMemory_of_gt n m E Mbar hij]
    refine Finset.le_inf' (Finset.nonempty_Ico.mpr hij) _ fun k hk ↦ ?_
    obtain ⟨ih₁, ih₂⟩ := ih k (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2
    exact le_trans (Finset.inf'_le _ hk)
      (matrixFree_step_le_limitedMemory_step _ (by omega) (by omega) (by omega))

/-- Increasing the persistent memory limit `Mbar` can only decrease (or preserve) the limited-memory
matrix-free DP cost. -/
theorem fmaLimitedMemory_anti_memory (n m E : ℕ → ℕ) {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) (j i : ℕ) :
    fmaLimitedMemory n m E M₂ j i ≤ fmaLimitedMemory n m E M₁ j i := by
  refine subchain_induction
    (P := fun j i ↦ fmaLimitedMemory n m E M₂ j i ≤ fmaLimitedMemory n m E M₁ j i)
    (fun j i hle ↦ ?_) (fun j i hij ih ↦ ?_) j i
  · rw [fmaLimitedMemory_of_le n m E M₂ hle, fmaLimitedMemory_of_le n m E M₁ hle]
    split_ifs with h₂ h₁ h₁
    · exact le_rfl
    · exfalso; omega
    · exact Nat.mul_le_mul_left (E j) (Nat.min_le_left (n j) (m j))
    · exact le_rfl
  · rw [fmaLimitedMemory_of_gt n m E M₂ hij, fmaLimitedMemory_of_gt n m E M₁ hij]
    refine Finset.le_inf' (Finset.nonempty_Ico.mpr hij) _ fun k hk ↦ ?_
    obtain ⟨ih₁, ih₂⟩ := ih k (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2
    exact le_trans (Finset.inf'_le _ hk)
      (limitedMemory_step_mono (fun h ↦ le_trans h hM) (by omega) (by omega) (by omega))

/-- When `Mbar` is at least `E j` and `subchainEdges E i j`, `fmaLimitedMemory` coincides with
`fmaMatrixFree`. -/
theorem fmaLimitedMemory_eq_fmaMatrixFree_of_large_memory (n m E : ℕ → ℕ) {Mbar j i : ℕ}
    (hE : E j ≤ Mbar) (hsum : subchainEdges E i j ≤ Mbar) :
    fmaLimitedMemory n m E Mbar j i = fmaMatrixFree n m E j i := by
  revert hE hsum
  refine subchain_induction
    (P := fun j i ↦ E j ≤ Mbar → subchainEdges E i j ≤ Mbar →
      fmaLimitedMemory n m E Mbar j i = fmaMatrixFree n m E j i)
    (fun j i hle hE _ ↦ ?_) (fun j i hij ih hE hsum ↦ ?_) j i
  · rw [fmaLimitedMemory_of_le n m E Mbar hle, fmaMatrixFree_of_le n m E hle]
    simp only [not_lt.mpr hE, ↓reduceIte]
  · rw [fmaLimitedMemory_of_gt n m E Mbar hij, fmaMatrixFree_of_gt n m E hij]
    refine Finset.inf'_congr (Finset.nonempty_Ico.mpr hij) rfl fun k hk ↦ ?_
    have hk' := Finset.mem_Ico.mp hk
    obtain ⟨ih₁, ih₂⟩ := ih k hk'.1 hk'.2
    have hL : subchainEdges E (k + 1) j ≤ Mbar :=
      le_trans (subchainEdges_mono_left E (by omega)) hsum
    have hR : subchainEdges E i k ≤ Mbar :=
      le_trans (subchainEdges_mono_right E (by omega)) hsum
    have hEk : E k ≤ Mbar :=
      le_trans (le_subchainEdges_of_mem E (Finset.mem_Icc.mpr ⟨hk'.1, le_rfl⟩)) hR
    dsimp only; simp only [hR, ↓reduceIte, ih₁ hE hL, ih₂ hEk hR]

/-- Corollary of `fmaLimitedMemory_eq_fmaMatrixFree_of_large_memory` for valid intervals
`i ≤ j`, where `E j ≤ subchainEdges E i j ≤ Mbar` holds automatically. -/
theorem fmaLimitedMemory_eq_fmaMatrixFree_of_subchainEdges_le (n m E : ℕ → ℕ) {Mbar j i : ℕ}
    (hij : i ≤ j) (hsum : subchainEdges E i j ≤ Mbar) :
    fmaLimitedMemory n m E Mbar j i = fmaMatrixFree n m E j i :=
  fmaLimitedMemory_eq_fmaMatrixFree_of_large_memory n m E
    (le_trans (le_subchainEdges_of_mem E (Finset.mem_Icc.mpr ⟨hij, le_rfl⟩)) hsum) hsum

/-! ### 4. Scheduled DP Formulations (Figure 3 & Appendix A.3 Eqs. (A.9)–(A.11)) -/

/-- Non-recursive combinator for the scheduled multiplication sub-problem cost with `t` threads,
minimizing over serial execution (`fma_left + fma_right`) and thread splits `1 ≤ t* < t`. -/
def schedMulSub (t fma_left fma_right : ℕ) (par : ℕ → ℕ) : ℕ :=
  if ht : 1 < t then
    min (fma_left + fma_right) ((Finset.Ico 1 t).inf' (Finset.nonempty_Ico.mpr ht) par)
  else fma_left + fma_right

theorem schedMulSub_def (t fma_left fma_right : ℕ) (par : ℕ → ℕ) :
    schedMulSub t fma_left fma_right par =
      if ht : 1 < t then
        min (fma_left + fma_right) ((Finset.Ico 1 t).inf' (Finset.nonempty_Ico.mpr ht) par)
      else fma_left + fma_right := by rfl

theorem schedMulSub_of_lt {t : ℕ} (ht : 1 < t) (fma_left fma_right : ℕ) (par : ℕ → ℕ) :
    schedMulSub t fma_left fma_right par =
      min (fma_left + fma_right) ((Finset.Ico 1 t).inf' (Finset.nonempty_Ico.mpr ht) par) := by
  rw [schedMulSub_def, dite_eq_left_of_eq_true (eq_true ht)]

theorem schedMulSub_of_le {t : ℕ} (ht : t ≤ 1) (fma_left fma_right : ℕ) (par : ℕ → ℕ) :
    schedMulSub t fma_left fma_right par = fma_left + fma_right := by
  rw [schedMulSub_def, dite_eq_right_of_eq_false (eq_false (not_lt.mpr ht))]

@[simp]
theorem schedMulSub_one (fma_left fma_right : ℕ) (par : ℕ → ℕ) :
    schedMulSub 1 fma_left fma_right par = fma_left + fma_right :=
  schedMulSub_of_le le_rfl fma_left fma_right par

/-- Non-recursive step combinator for scheduled matrix-free bracketing at split `k` with `t`
threads, minimizing over `ELI MUL` (via `schedMulSub`), `ELI ADJ`, and `ELI TAN`. -/
def schedMfStep (m_j m_k n_i edge_ik edge_k1j t fma_left fma_right : ℕ)
    (par : ℕ → ℕ) : ℕ :=
  min (m_j * m_k * n_i + schedMulSub t fma_left fma_right par)
    (min (fma_left + m_j * edge_ik) (fma_right + n_i * edge_k1j))

theorem schedMfStep_def (m_j m_k n_i edge_ik edge_k1j t fma_left fma_right : ℕ)
    (par : ℕ → ℕ) :
    schedMfStep m_j m_k n_i edge_ik edge_k1j t fma_left fma_right par =
      min (m_j * m_k * n_i + schedMulSub t fma_left fma_right par)
        (min (fma_left + m_j * edge_ik) (fma_right + n_i * edge_k1j)) := by rfl

/-- Non-recursive step combinator for scheduled limited-memory matrix-free bracketing at
split `k` with `t` threads, gating `ELI ADJ` by `edge_ik ≤ Mbar`. -/
def schedLmStep (Mbar m_j m_k n_i edge_ik edge_k1j t fma_left fma_right : ℕ)
    (par : ℕ → ℕ) : ℕ :=
  let mulCost := m_j * m_k * n_i + schedMulSub t fma_left fma_right par
  let tanCost := fma_right + n_i * edge_k1j
  if edge_ik ≤ Mbar then min mulCost (min (fma_left + m_j * edge_ik) tanCost)
  else min mulCost tanCost

theorem schedLmStep_def (Mbar m_j m_k n_i edge_ik edge_k1j t fma_left fma_right : ℕ)
    (par : ℕ → ℕ) :
    schedLmStep Mbar m_j m_k n_i edge_ik edge_k1j t fma_left fma_right par =
      let mulCost := m_j * m_k * n_i + schedMulSub t fma_left fma_right par
      let tanCost := fma_right + n_i * edge_k1j
      if edge_ik ≤ Mbar then min mulCost (min (fma_left + m_j * edge_ik) tanCost)
      else min mulCost tanCost := by rfl

/-- Dynamic programming cost $\mathrm{fma}_{j,i}^{(t)}$ for **Scheduled Dense Jacobian Chain
Product Bracketing** with `t` available threads/machines
(Appendix A.3 Eq. (A.9) `\label{eqn:djcpb_scheduled}`). -/
def fmaScheduledDense (n m E : ℕ → ℕ) (t j i : ℕ) : ℕ :=
  if hij : i < j then
    (Finset.Ico i j).attach.inf' (Finset.nonempty_Ico.mpr hij).attach fun x ↦
      have : i ≤ x.1 ∧ x.1 < j := Finset.mem_Ico.mp x.2
      m j * m x.1 * n i + schedMulSub t
        (fmaScheduledDense n m E t j (x.1 + 1)) (fmaScheduledDense n m E t x.1 i)
        (fun tstar ↦ max (fmaScheduledDense n m E tstar j (x.1 + 1))
          (fmaScheduledDense n m E (t - tstar) x.1 i))
  else E j * min (n j) (m j)
termination_by j - i

theorem fmaScheduledDense_of_le (n m E : ℕ → ℕ) (t : ℕ) {i j : ℕ} (hij : j ≤ i) :
    fmaScheduledDense n m E t j i = E j * min (n j) (m j) := by
  rw [fmaScheduledDense, dite_eq_right_of_eq_false (eq_false (not_lt.mpr hij))]

@[simp, grind =]
theorem fmaScheduledDense_self (n m E : ℕ → ℕ) (t i : ℕ) :
    fmaScheduledDense n m E t i i = E i * min (n i) (m i) :=
  fmaScheduledDense_of_le n m E t le_rfl

theorem fmaScheduledDense_of_gt (n m E : ℕ → ℕ) (t : ℕ) {i j : ℕ} (hij : i < j) :
    fmaScheduledDense n m E t j i =
      (Finset.Ico i j).inf' (Finset.nonempty_Ico.mpr hij) fun k ↦
        m j * m k * n i +
          if ht : 1 < t then
            min (fmaScheduledDense n m E t j (k + 1) + fmaScheduledDense n m E t k i)
              ((Finset.Ico 1 t).inf' (Finset.nonempty_Ico.mpr ht) fun tstar ↦
                max (fmaScheduledDense n m E tstar j (k + 1))
                  (fmaScheduledDense n m E (t - tstar) k i))
          else fmaScheduledDense n m E t j (k + 1) + fmaScheduledDense n m E t k i := by
  rw [fmaScheduledDense, dite_eq_left_of_eq_true (eq_true hij)]
  exact inf'_attach_congr (Finset.Ico i j) (Finset.nonempty_Ico.mpr hij) _ _ (fun _ ↦ rfl)

/-- Dynamic programming cost $\mathrm{fma}_{j,i}^{(t)}$ for **Scheduled Matrix-Free Dense Jacobian
Chain Product Bracketing** with `t` available threads/machines
(Appendix A.3 Eq. (A.10) `\label{eqn:mfdjcpb_scheduled}`). -/
def fmaScheduledMatrixFree (n m E : ℕ → ℕ) (t j i : ℕ) : ℕ :=
  if hij : i < j then
    (Finset.Ico i j).attach.inf' (Finset.nonempty_Ico.mpr hij).attach fun x ↦
      have : i ≤ x.1 ∧ x.1 < j := Finset.mem_Ico.mp x.2
      schedMfStep (m j) (m x.1) (n i) (subchainEdges E i x.1) (subchainEdges E (x.1 + 1) j) t
        (fmaScheduledMatrixFree n m E t j (x.1 + 1)) (fmaScheduledMatrixFree n m E t x.1 i)
        (fun tstar ↦ max (fmaScheduledMatrixFree n m E tstar j (x.1 + 1))
          (fmaScheduledMatrixFree n m E (t - tstar) x.1 i))
  else E j * min (n j) (m j)
termination_by j - i

theorem fmaScheduledMatrixFree_of_le (n m E : ℕ → ℕ) (t : ℕ) {i j : ℕ} (hij : j ≤ i) :
    fmaScheduledMatrixFree n m E t j i = E j * min (n j) (m j) := by
  rw [fmaScheduledMatrixFree, dite_eq_right_of_eq_false (eq_false (not_lt.mpr hij))]

@[simp, grind =]
theorem fmaScheduledMatrixFree_self (n m E : ℕ → ℕ) (t i : ℕ) :
    fmaScheduledMatrixFree n m E t i i = E i * min (n i) (m i) :=
  fmaScheduledMatrixFree_of_le n m E t le_rfl

theorem fmaScheduledMatrixFree_of_gt (n m E : ℕ → ℕ) (t : ℕ) {i j : ℕ} (hij : i < j) :
    fmaScheduledMatrixFree n m E t j i =
      (Finset.Ico i j).inf' (Finset.nonempty_Ico.mpr hij) fun k ↦
        let mulSub :=
          if ht : 1 < t then
            min (fmaScheduledMatrixFree n m E t j (k + 1) + fmaScheduledMatrixFree n m E t k i)
              ((Finset.Ico 1 t).inf' (Finset.nonempty_Ico.mpr ht) fun tstar ↦
                max (fmaScheduledMatrixFree n m E tstar j (k + 1))
                  (fmaScheduledMatrixFree n m E (t - tstar) k i))
          else fmaScheduledMatrixFree n m E t j (k + 1) + fmaScheduledMatrixFree n m E t k i
        min (m j * m k * n i + mulSub)
          (min (fmaScheduledMatrixFree n m E t j (k + 1) + m j * subchainEdges E i k)
            (fmaScheduledMatrixFree n m E t k i + n i * subchainEdges E (k + 1) j)) := by
  rw [fmaScheduledMatrixFree, dite_eq_left_of_eq_true (eq_true hij)]
  exact inf'_attach_congr (Finset.Ico i j) (Finset.nonempty_Ico.mpr hij) _ _ (fun _ ↦ rfl)

/-- Dynamic programming cost $\mathrm{fma}_{j,i}^{(t)}$ for **Scheduled Limited-Memory Matrix-Free
Dense Jacobian Chain Product Bracketing** with persistent memory limit `Mbar` ($\overline{M}$) and
`t` available threads/machines (Figure 3 `\label{eqn:scheduled_chaining}` and Appendix A.3
Eq. (A.11) `\label{eqn:lmmfdjcpb_scheduled}`). -/
def fmaScheduledLimitedMemory (n m E : ℕ → ℕ) (Mbar t j i : ℕ) : ℕ :=
  if hij : i < j then
    (Finset.Ico i j).attach.inf' (Finset.nonempty_Ico.mpr hij).attach fun x ↦
      have : i ≤ x.1 ∧ x.1 < j := Finset.mem_Ico.mp x.2
      schedLmStep Mbar (m j) (m x.1) (n i)
        (subchainEdges E i x.1) (subchainEdges E (x.1 + 1) j) t
        (fmaScheduledLimitedMemory n m E Mbar t j (x.1 + 1))
        (fmaScheduledLimitedMemory n m E Mbar t x.1 i)
        (fun tstar ↦ max (fmaScheduledLimitedMemory n m E Mbar tstar j (x.1 + 1))
          (fmaScheduledLimitedMemory n m E Mbar (t - tstar) x.1 i))
  else E j * (if Mbar < E j then n j else min (n j) (m j))
termination_by j - i

theorem fmaScheduledLimitedMemory_of_le (n m E : ℕ → ℕ) (Mbar t : ℕ) {i j : ℕ} (hij : j ≤ i) :
    fmaScheduledLimitedMemory n m E Mbar t j i =
      E j * (if Mbar < E j then n j else min (n j) (m j)) := by
  rw [fmaScheduledLimitedMemory, dite_eq_right_of_eq_false (eq_false (not_lt.mpr hij))]

@[simp, grind =]
theorem fmaScheduledLimitedMemory_self (n m E : ℕ → ℕ) (Mbar t i : ℕ) :
    fmaScheduledLimitedMemory n m E Mbar t i i =
      E i * (if Mbar < E i then n i else min (n i) (m i)) :=
  fmaScheduledLimitedMemory_of_le n m E Mbar t le_rfl

theorem fmaScheduledLimitedMemory_of_gt (n m E : ℕ → ℕ) (Mbar t : ℕ) {i j : ℕ} (hij : i < j) :
    fmaScheduledLimitedMemory n m E Mbar t j i =
      (Finset.Ico i j).inf' (Finset.nonempty_Ico.mpr hij) fun k ↦
        let mulSub :=
          if ht : 1 < t then
            min
              (fmaScheduledLimitedMemory n m E Mbar t j (k + 1) +
                fmaScheduledLimitedMemory n m E Mbar t k i)
              ((Finset.Ico 1 t).inf' (Finset.nonempty_Ico.mpr ht) fun tstar ↦
                max (fmaScheduledLimitedMemory n m E Mbar tstar j (k + 1))
                  (fmaScheduledLimitedMemory n m E Mbar (t - tstar) k i))
          else
            fmaScheduledLimitedMemory n m E Mbar t j (k + 1) +
              fmaScheduledLimitedMemory n m E Mbar t k i
        let mulCost := m j * m k * n i + mulSub
        let tanCost :=
          fmaScheduledLimitedMemory n m E Mbar t k i + n i * subchainEdges E (k + 1) j
        if subchainEdges E i k ≤ Mbar then
          min mulCost
            (min (fmaScheduledLimitedMemory n m E Mbar t j (k + 1) + m j * subchainEdges E i k)
              tanCost)
        else min mulCost tanCost := by
  rw [fmaScheduledLimitedMemory, dite_eq_left_of_eq_true (eq_true hij)]
  exact inf'_attach_congr (Finset.Ico i j) (Finset.nonempty_Ico.mpr hij) _ _ (fun _ ↦ rfl)

private theorem scheduledMulInner_mono {L₁ R₁ L₂ R₂ : ℕ → ℕ} {t : ℕ}
    (hL : ∀ s, L₁ s ≤ L₂ s) (hR : ∀ s, R₁ s ≤ R₂ s) :
    (if ht : 1 < t then
      min (L₁ t + R₁ t)
        ((Finset.Ico 1 t).inf' (Finset.nonempty_Ico.mpr ht) fun s ↦ max (L₁ s) (R₁ (t - s)))
    else L₁ t + R₁ t) ≤
    (if ht : 1 < t then
      min (L₂ t + R₂ t)
        ((Finset.Ico 1 t).inf' (Finset.nonempty_Ico.mpr ht) fun s ↦ max (L₂ s) (R₂ (t - s)))
    else L₂ t + R₂ t) := by
  split_ifs with ht
  · refine min_le_min (Nat.add_le_add (hL t) (hR t)) ?_
    refine Finset.le_inf' (Finset.nonempty_Ico.mpr ht) _ fun s hs ↦ ?_
    exact le_trans (Finset.inf'_le _ hs) (max_le_max (hL s) (hR (t - s)))
  · exact Nat.add_le_add (hL t) (hR t)

/-- Scheduled matrix-free bracketing never exceeds scheduled dense bracketing
(`Eq. (A.10) ≤ Eq. (A.9)`). -/
theorem fmaScheduledMatrixFree_le_fmaScheduledDense (n m E : ℕ → ℕ) (t j i : ℕ) :
    fmaScheduledMatrixFree n m E t j i ≤ fmaScheduledDense n m E t j i := by
  revert t
  refine subchain_induction
    (P := fun j i ↦ ∀ t, fmaScheduledMatrixFree n m E t j i ≤ fmaScheduledDense n m E t j i)
    (fun j i hle t ↦ ?_) (fun j i hij ih t ↦ ?_) j i
  · rw [fmaScheduledMatrixFree_of_le n m E t hle, fmaScheduledDense_of_le n m E t hle]
  · rw [fmaScheduledMatrixFree_of_gt n m E t hij, fmaScheduledDense_of_gt n m E t hij]
    refine Finset.le_inf' (Finset.nonempty_Ico.mpr hij) _ fun k hk ↦ ?_
    obtain ⟨ih₁, ih₂⟩ := ih k (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2
    refine le_trans (Finset.inf'_le _ hk) (le_trans (Nat.min_le_left _ _) ?_)
    exact Nat.add_le_add_left (scheduledMulInner_mono ih₁ ih₂) _

/-- Scheduled unconstrained matrix-free bracketing is a lower bound on scheduled limited-memory
matrix-free bracketing (`Eq. (A.10) ≤ Eq. (A.11)`). -/
theorem fmaScheduledMatrixFree_le_fmaScheduledLimitedMemory (n m E : ℕ → ℕ) (Mbar t j i : ℕ) :
    fmaScheduledMatrixFree n m E t j i ≤ fmaScheduledLimitedMemory n m E Mbar t j i := by
  revert t
  refine subchain_induction
    (P := fun j i ↦ ∀ t,
      fmaScheduledMatrixFree n m E t j i ≤ fmaScheduledLimitedMemory n m E Mbar t j i)
    (fun j i hle t ↦ ?_) (fun j i hij ih t ↦ ?_) j i
  · rw [fmaScheduledMatrixFree_of_le n m E t hle,
      fmaScheduledLimitedMemory_of_le n m E Mbar t hle]
    split_ifs
    · exact Nat.mul_le_mul_left (E j) (Nat.min_le_left (n j) (m j))
    · exact le_rfl
  · rw [fmaScheduledMatrixFree_of_gt n m E t hij,
      fmaScheduledLimitedMemory_of_gt n m E Mbar t hij]
    refine Finset.le_inf' (Finset.nonempty_Ico.mpr hij) _ fun k hk ↦ ?_
    obtain ⟨ih₁, ih₂⟩ := ih k (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2
    refine le_trans (Finset.inf'_le _ hk) ?_
    exact matrixFree_step_le_limitedMemory_step _
      (Nat.add_le_add_left (scheduledMulInner_mono ih₁ ih₂) _)
      (Nat.add_le_add_right (ih₁ t) _) (Nat.add_le_add_right (ih₂ t) _)

/-- Increasing the persistent memory limit `Mbar` can only decrease (or preserve) the scheduled
limited-memory matrix-free DP cost. -/
theorem fmaScheduledLimitedMemory_anti_memory (n m E : ℕ → ℕ) {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂)
    (t j i : ℕ) :
    fmaScheduledLimitedMemory n m E M₂ t j i ≤ fmaScheduledLimitedMemory n m E M₁ t j i := by
  revert t
  refine subchain_induction
    (P := fun j i ↦ ∀ t,
      fmaScheduledLimitedMemory n m E M₂ t j i ≤ fmaScheduledLimitedMemory n m E M₁ t j i)
    (fun j i hle t ↦ ?_) (fun j i hij ih t ↦ ?_) j i
  · rw [fmaScheduledLimitedMemory_of_le n m E M₂ t hle,
      fmaScheduledLimitedMemory_of_le n m E M₁ t hle]
    split_ifs with h₂ h₁ h₁
    · exact le_rfl
    · exfalso; omega
    · exact Nat.mul_le_mul_left (E j) (Nat.min_le_left (n j) (m j))
    · exact le_rfl
  · rw [fmaScheduledLimitedMemory_of_gt n m E M₂ t hij,
      fmaScheduledLimitedMemory_of_gt n m E M₁ t hij]
    refine Finset.le_inf' (Finset.nonempty_Ico.mpr hij) _ fun k hk ↦ ?_
    obtain ⟨ih₁, ih₂⟩ := ih k (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2
    refine le_trans (Finset.inf'_le _ hk) ?_
    exact limitedMemory_step_mono (fun h ↦ le_trans h hM)
      (Nat.add_le_add_left (scheduledMulInner_mono ih₁ ih₂) _)
      (Nat.add_le_add_right (ih₁ t) _) (Nat.add_le_add_right (ih₂ t) _)

/-- With $t \ge 1$ threads allocated, the shared-memory persistent tape limit
`sharedMemoryLimitNat M_total numMachines t` is at least
`distributedMemoryLimitNat M_total numMachines`, so the scheduled DP cost under shared memory
never exceeds that under distributed memory. -/
theorem fmaScheduledLimitedMemory_shared_le_distributed (n m E : ℕ → ℕ)
    (M_total numMachines : ℕ) {t : ℕ} (ht : 1 ≤ t) (j i : ℕ) :
    fmaScheduledLimitedMemory n m E (sharedMemoryLimitNat M_total numMachines t) t j i ≤
      fmaScheduledLimitedMemory n m E (distributedMemoryLimitNat M_total numMachines) t j i :=
  fmaScheduledLimitedMemory_anti_memory n m E
    (distributedMemoryLimitNat_le_sharedMemoryLimitNat ht) t j i

/-! ### 5. Single-Thread Collapse ($t = 1$) and Observation 1 Monotonicity in $t$ -/

private theorem scheduledMulCost_one {c L₁ R₁ L R : ℕ} (par : ℕ → ℕ)
    (hL : L₁ = L) (hR : R₁ = R) :
    c + (if ht : 1 < 1 then
      min (L₁ + R₁) ((Finset.Ico 1 1).inf' (Finset.nonempty_Ico.mpr ht) par)
    else L₁ + R₁) = L + R + c := by
  have hnot : ¬ (1 < 1) := Nat.lt_irrefl 1
  simp only [hnot, ↓reduceDIte, hL, hR]; omega

/-- At $t = 1$, **Scheduled Dense Jacobian Chain Product Bracketing** collapses to sequential
**Dense Jacobian Chain Product Bracketing** (Section 2.3, p. 6). -/
@[simp, grind =]
theorem fmaScheduledDense_one (n m E : ℕ → ℕ) (j i : ℕ) :
    fmaScheduledDense n m E 1 j i = fmaDense n m E j i := by
  refine subchain_induction (P := fun j i ↦ fmaScheduledDense n m E 1 j i = fmaDense n m E j i)
    (fun j i hle ↦ ?_) (fun j i hij ih ↦ ?_) j i
  · rw [fmaScheduledDense_of_le n m E 1 hle, fmaDense_of_le n m E hle]
  · rw [fmaScheduledDense_of_gt n m E 1 hij, fmaDense_of_gt n m E hij]
    refine Finset.inf'_congr (Finset.nonempty_Ico.mpr hij) rfl fun k hk ↦ ?_
    obtain ⟨ih₁, ih₂⟩ := ih k (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2
    exact scheduledMulCost_one _ ih₁ ih₂

/-- At $t = 1$, **Scheduled Matrix-Free Dense Jacobian Chain Product Bracketing** collapses to
sequential **Matrix-Free Dense Jacobian Chain Product Bracketing** (Section 2.3, p. 6). -/
@[simp, grind =]
theorem fmaScheduledMatrixFree_one (n m E : ℕ → ℕ) (j i : ℕ) :
    fmaScheduledMatrixFree n m E 1 j i = fmaMatrixFree n m E j i := by
  refine subchain_induction
    (P := fun j i ↦ fmaScheduledMatrixFree n m E 1 j i = fmaMatrixFree n m E j i)
    (fun j i hle ↦ ?_) (fun j i hij ih ↦ ?_) j i
  · rw [fmaScheduledMatrixFree_of_le n m E 1 hle, fmaMatrixFree_of_le n m E hle]
  · rw [fmaScheduledMatrixFree_of_gt n m E 1 hij, fmaMatrixFree_of_gt n m E hij]
    refine Finset.inf'_congr (Finset.nonempty_Ico.mpr hij) rfl fun k hk ↦ ?_
    obtain ⟨ih₁, ih₂⟩ := ih k (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2
    dsimp only; rw [scheduledMulCost_one _ ih₁ ih₂, ih₁, ih₂]

/-- At $t = 1$, **Scheduled Limited-Memory Matrix-Free Dense Jacobian Chain Product Bracketing**
collapses to sequential **Limited-Memory Matrix-Free Dense Jacobian Chain Product Bracketing**
(Section 2.3, p. 6). -/
@[simp, grind =]
theorem fmaScheduledLimitedMemory_one (n m E : ℕ → ℕ) (Mbar j i : ℕ) :
    fmaScheduledLimitedMemory n m E Mbar 1 j i = fmaLimitedMemory n m E Mbar j i := by
  refine subchain_induction
    (P := fun j i ↦ fmaScheduledLimitedMemory n m E Mbar 1 j i = fmaLimitedMemory n m E Mbar j i)
    (fun j i hle ↦ ?_) (fun j i hij ih ↦ ?_) j i
  · rw [fmaScheduledLimitedMemory_of_le n m E Mbar 1 hle, fmaLimitedMemory_of_le n m E Mbar hle]
  · rw [fmaScheduledLimitedMemory_of_gt n m E Mbar 1 hij, fmaLimitedMemory_of_gt n m E Mbar hij]
    refine Finset.inf'_congr (Finset.nonempty_Ico.mpr hij) rfl fun k hk ↦ ?_
    obtain ⟨ih₁, ih₂⟩ := ih k (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2
    dsimp only; rw [scheduledMulCost_one _ ih₁ ih₂, ih₁, ih₂]

private theorem scheduledMulInner_anti
    {L R : ℕ → ℕ} {t₁ t₂ : ℕ} (ht₁ : 1 ≤ t₁) (htt : t₁ ≤ t₂)
    (hL : ∀ s₁ s₂, 1 ≤ s₁ → s₁ ≤ s₂ → L s₂ ≤ L s₁)
    (hR : ∀ s₁ s₂, 1 ≤ s₁ → s₁ ≤ s₂ → R s₂ ≤ R s₁) :
    (if ht₂ : 1 < t₂ then
      min (L t₂ + R t₂)
        ((Finset.Ico 1 t₂).inf' (Finset.nonempty_Ico.mpr ht₂) fun s ↦ max (L s) (R (t₂ - s)))
    else L t₂ + R t₂) ≤
    (if ht₁' : 1 < t₁ then
      min (L t₁ + R t₁)
        ((Finset.Ico 1 t₁).inf' (Finset.nonempty_Ico.mpr ht₁') fun s ↦ max (L s) (R (t₁ - s)))
    else L t₁ + R t₁) := by
  have hser : L t₂ + R t₂ ≤ L t₁ + R t₁ := Nat.add_le_add (hL t₁ t₂ ht₁ htt) (hR t₁ t₂ ht₁ htt)
  split_ifs with ht₂ ht₁' ht₁'
  · refine min_le_min hser ?_
    refine Finset.le_inf' (Finset.nonempty_Ico.mpr ht₁') _ fun s hs ↦ ?_
    have hs' := Finset.mem_Ico.mp hs
    refine le_trans (Finset.inf'_le _ (Finset.mem_Ico.mpr ⟨hs'.1, lt_of_lt_of_le hs'.2 htt⟩)) ?_
    exact max_le_max (hL s s hs'.1 le_rfl) (hR (t₁ - s) (t₂ - s) (by omega) (by omega))
  · exact le_trans (Nat.min_le_left _ _) hser
  · exfalso; omega
  · exact hser

/-- **Appendix A.1 Observation 1 (Eq. (A.1))** for `fmaScheduledDense`. -/
theorem fmaScheduledDense_anti_threads (n m E : ℕ → ℕ) {t₁ t₂ : ℕ}
    (ht₁ : 1 ≤ t₁) (htt : t₁ ≤ t₂) (j i : ℕ) :
    fmaScheduledDense n m E t₂ j i ≤ fmaScheduledDense n m E t₁ j i := by
  revert t₁ t₂ ht₁ htt
  refine subchain_induction
    (P := fun j i ↦ ∀ {t₁ t₂ : ℕ}, 1 ≤ t₁ → t₁ ≤ t₂ →
      fmaScheduledDense n m E t₂ j i ≤ fmaScheduledDense n m E t₁ j i)
    (fun j i hle _ _ _ _ ↦ by rw [fmaScheduledDense_of_le _ _ _ _ hle,
      fmaScheduledDense_of_le _ _ _ _ hle])
    (fun j i hij ih {t₁ t₂} ht₁ htt ↦ ?_) j i
  rw [fmaScheduledDense_of_gt n m E t₂ hij, fmaScheduledDense_of_gt n m E t₁ hij]
  refine Finset.le_inf' (Finset.nonempty_Ico.mpr hij) _ fun k hk ↦ ?_
  obtain ⟨ih₁, ih₂⟩ := ih k (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2
  exact le_trans (Finset.inf'_le _ hk)
    (Nat.add_le_add_left (scheduledMulInner_anti ht₁ htt (fun _ _ ↦ ih₁) (fun _ _ ↦ ih₂)) _)

/-- **Appendix A.1 Observation 1 (Eq. (A.1))** for `fmaScheduledMatrixFree`. -/
theorem fmaScheduledMatrixFree_anti_threads (n m E : ℕ → ℕ) {t₁ t₂ : ℕ}
    (ht₁ : 1 ≤ t₁) (htt : t₁ ≤ t₂) (j i : ℕ) :
    fmaScheduledMatrixFree n m E t₂ j i ≤ fmaScheduledMatrixFree n m E t₁ j i := by
  revert t₁ t₂ ht₁ htt
  refine subchain_induction
    (P := fun j i ↦ ∀ {t₁ t₂ : ℕ}, 1 ≤ t₁ → t₁ ≤ t₂ →
      fmaScheduledMatrixFree n m E t₂ j i ≤ fmaScheduledMatrixFree n m E t₁ j i)
    (fun j i hle _ _ _ _ ↦ by rw [fmaScheduledMatrixFree_of_le _ _ _ _ hle,
      fmaScheduledMatrixFree_of_le _ _ _ _ hle])
    (fun j i hij ih {t₁ t₂} ht₁ htt ↦ ?_) j i
  rw [fmaScheduledMatrixFree_of_gt n m E t₂ hij, fmaScheduledMatrixFree_of_gt n m E t₁ hij]
  refine Finset.le_inf' (Finset.nonempty_Ico.mpr hij) _ fun k hk ↦ ?_
  obtain ⟨ih₁, ih₂⟩ := ih k (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2
  have hmul := scheduledMulInner_anti ht₁ htt (fun _ _ ↦ ih₁) (fun _ _ ↦ ih₂)
  exact le_trans (Finset.inf'_le _ hk) (min_le_min (Nat.add_le_add_left hmul _)
    (min_le_min (Nat.add_le_add_right (ih₁ ht₁ htt) _) (Nat.add_le_add_right (ih₂ ht₁ htt) _)))

/-- **Appendix A.1 Observation 1 (Eq. (A.1))** for `fmaScheduledLimitedMemory`. -/
theorem fmaScheduledLimitedMemory_anti_threads (n m E : ℕ → ℕ) (Mbar : ℕ) {t₁ t₂ : ℕ}
    (ht₁ : 1 ≤ t₁) (htt : t₁ ≤ t₂) (j i : ℕ) :
    fmaScheduledLimitedMemory n m E Mbar t₂ j i ≤
      fmaScheduledLimitedMemory n m E Mbar t₁ j i := by
  revert t₁ t₂ ht₁ htt
  refine subchain_induction
    (P := fun j i ↦ ∀ {t₁ t₂ : ℕ}, 1 ≤ t₁ → t₁ ≤ t₂ →
      fmaScheduledLimitedMemory n m E Mbar t₂ j i ≤ fmaScheduledLimitedMemory n m E Mbar t₁ j i)
    (fun j i hle _ _ _ _ ↦ by rw [fmaScheduledLimitedMemory_of_le _ _ _ _ _ hle,
      fmaScheduledLimitedMemory_of_le _ _ _ _ _ hle])
    (fun j i hij ih {t₁ t₂} ht₁ htt ↦ ?_) j i
  rw [fmaScheduledLimitedMemory_of_gt n m E Mbar t₂ hij,
    fmaScheduledLimitedMemory_of_gt n m E Mbar t₁ hij]
  refine Finset.le_inf' (Finset.nonempty_Ico.mpr hij) _ fun k hk ↦ ?_
  obtain ⟨ih₁, ih₂⟩ := ih k (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2
  have hmul := scheduledMulInner_anti ht₁ htt (fun _ _ ↦ ih₁) (fun _ _ ↦ ih₂)
  exact le_trans (Finset.inf'_le _ hk) (limitedMemory_step_mono id (Nat.add_le_add_left hmul _)
    (Nat.add_le_add_right (ih₁ ht₁ htt) _) (Nat.add_le_add_right (ih₂ ht₁ htt) _))

/-- For $t \ge 1$, `fmaScheduledDense` is at most sequential `fmaDense`. -/
theorem fmaScheduledDense_le_fmaDense (n m E : ℕ → ℕ) {t : ℕ} (ht : 1 ≤ t) (j i : ℕ) :
    fmaScheduledDense n m E t j i ≤ fmaDense n m E j i := by
  rw [← fmaScheduledDense_one]; exact fmaScheduledDense_anti_threads n m E le_rfl ht j i

/-- For $t \ge 1$, `fmaScheduledMatrixFree` is at most sequential `fmaMatrixFree`. -/
theorem fmaScheduledMatrixFree_le_fmaMatrixFree (n m E : ℕ → ℕ) {t : ℕ} (ht : 1 ≤ t) (j i : ℕ) :
    fmaScheduledMatrixFree n m E t j i ≤ fmaMatrixFree n m E j i := by
  rw [← fmaScheduledMatrixFree_one]; exact fmaScheduledMatrixFree_anti_threads n m E le_rfl ht j i

/-- For $t \ge 1$, `fmaScheduledLimitedMemory` is at most sequential `fmaLimitedMemory`
(Appendix A.1 Eq. (A.1)). -/
theorem fmaScheduledLimitedMemory_le_fmaLimitedMemory (n m E : ℕ → ℕ) (Mbar : ℕ) {t : ℕ}
    (ht : 1 ≤ t) (j i : ℕ) :
    fmaScheduledLimitedMemory n m E Mbar t j i ≤ fmaLimitedMemory n m E Mbar j i := by
  rw [← fmaScheduledLimitedMemory_one]
  exact fmaScheduledLimitedMemory_anti_threads n m E Mbar le_rfl ht j i

/-- **Appendix A.1 Observation 1, adjacent step (Eq. (A.1))**:
$\mathrm{fma}_{\mathrm{DP}}^{(m)} \le \mathrm{fma}_{\mathrm{DP}}^{(m-1)}$ for $m \ge 2$. -/
theorem obs1_dp_step_anti (n m_dim E : ℕ → ℕ) (Mbar : ℕ) {m : ℕ} (hm : 2 ≤ m) (j i : ℕ) :
    fmaScheduledLimitedMemory n m_dim E Mbar m j i ≤
      fmaScheduledLimitedMemory n m_dim E Mbar (m - 1) j i :=
  fmaScheduledLimitedMemory_anti_threads n m_dim E Mbar (by omega) (by omega) j i

/-- **Appendix A.1 Observation 1, bound by serial DP (Eq. (A.1))**:
$\mathrm{fma}_{\mathrm{DP}}^{(m)} \le \mathrm{fma}_{\mathrm{DP}}^{(1)}$ for $m \ge 1$. -/
theorem obs1_dp_le_serial (n m_dim E : ℕ → ℕ) (Mbar : ℕ) {m : ℕ} (hm : 1 ≤ m) (j i : ℕ) :
    fmaScheduledLimitedMemory n m_dim E Mbar m j i ≤
      fmaScheduledLimitedMemory n m_dim E Mbar 1 j i :=
  fmaScheduledLimitedMemory_anti_threads n m_dim E Mbar le_rfl hm j i

/-- **Appendix A.1 Observation 3 (Eq. (A.3))**: the $m = 1$ scheduled DP solution coincides with
the sequential DP solution $\mathrm{fma}_{j,i}$. -/
theorem obs3_serial_dp_eq (n m_dim E : ℕ → ℕ) (Mbar j i : ℕ) :
    fmaScheduledLimitedMemory n m_dim E Mbar 1 j i = fmaLimitedMemory n m_dim E Mbar j i :=
  fmaScheduledLimitedMemory_one n m_dim E Mbar j i

end Papers.arxiv_2505_06056
