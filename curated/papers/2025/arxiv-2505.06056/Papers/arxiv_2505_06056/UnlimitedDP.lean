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

public import Papers.arxiv_2505_06056.DynamicProgramming

/-!
# Unlimited-Parallelism Dynamic Programming and Machine-Count Stabilization

Unlimited-parallelism ($t = \infty$) dynamic programming recurrences, finite-thread lower bounds,
machine-count stabilization for $t \ge j - i + 1$, and strict positivity under positive dimensions
and DAG edge counts from Simon Märtens and Uwe Naumann, *"Scheduled Jacobian Chaining"*
(`arXiv:2505.06056v1`), inside `namespace Papers.arxiv_2505_06056`:

1. **Unlimited-parallelism ($t = \infty$) DPs (Section 2.3 Eq. (2.1))**: `inftyMfStep`,
   `inftyLmStep`, `fmaInftyDense`, `fmaInftyMatrixFree`, `fmaInftyLimitedMemory`.
2. **Lower-bound & stabilization theorems ($t \ge j - i + 1$)**:
   `fmaInftyDense_le_fmaScheduledDense`, `fmaInftyMatrixFree_le_fmaScheduledMatrixFree`,
   `fmaInftyLimitedMemory_le_fmaScheduledLimitedMemory`, `fmaScheduledDense_eq_fmaInftyDense_of_ge`,
   `fmaScheduledMatrixFree_eq_fmaInftyMatrixFree_of_ge`,
   `fmaScheduledLimitedMemory_eq_fmaInftyLimitedMemory_of_ge`,
   `fmaScheduledLimitedMemory_stabilizes`.
3. **Strict positivity under positive dimensions and edge counts on $[i, j]$**:
   `fmaInftyMatrixFree_pos`, `fmaInftyLimitedMemory_pos`, `fmaScheduledLimitedMemory_pos`,
   `fmaLimitedMemory_pos`, `fmaInftyDense_pos`.

## Source correspondence

* Section 2.3 Eq. (2.1) & Theorem 2.1 (`content/02_scheduled_jacobian_chaining.tex` lines
  172–186): `fmaInftyDense`, `fmaInftyMatrixFree`, `fmaInftyLimitedMemory`,
  `fmaInfty*_le_fmaScheduled*`, `fmaScheduled*_eq_fmaInfty*_of_ge`,
  `fmaScheduledLimitedMemory_stabilizes`.
* Section 3 & Appendix A.1 denominator positivity (`content/03_results.tex`,
  `content/99_appendix.tex`): `fmaInftyMatrixFree_pos`, `fmaInftyLimitedMemory_pos`,
  `fmaScheduledLimitedMemory_pos`, `fmaLimitedMemory_pos`, `fmaInftyDense_pos`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_06056

/-! ### 1. Unlimited-Parallelism ($t = \infty$) DP Formulations (Section 2.3 Eq. (2.1)) -/

/-- Non-recursive step combinator for unlimited-parallelism ($t = \infty$) matrix-free bracketing
at split `k`, combining `ELI MUL` (`m_j * m_k * n_i + max fma_left fma_right`), `ELI ADJ`, and
`ELI TAN`. -/
def inftyMfStep (m_j m_k n_i edge_ik edge_k1j fma_left fma_right : ℕ) : ℕ :=
  min (m_j * m_k * n_i + max fma_left fma_right)
    (min (fma_left + m_j * edge_ik) (fma_right + n_i * edge_k1j))

theorem inftyMfStep_def (m_j m_k n_i edge_ik edge_k1j fma_left fma_right : ℕ) :
    inftyMfStep m_j m_k n_i edge_ik edge_k1j fma_left fma_right =
      min (m_j * m_k * n_i + max fma_left fma_right)
        (min (fma_left + m_j * edge_ik) (fma_right + n_i * edge_k1j)) := by rfl

/-- Non-recursive step combinator for unlimited-parallelism ($t = \infty$) limited-memory
matrix-free bracketing at split `k`, gating `ELI ADJ` by `edge_ik ≤ Mbar`. -/
def inftyLmStep (Mbar m_j m_k n_i edge_ik edge_k1j fma_left fma_right : ℕ) : ℕ :=
  let mulCost := m_j * m_k * n_i + max fma_left fma_right
  let tanCost := fma_right + n_i * edge_k1j
  if edge_ik ≤ Mbar then min mulCost (min (fma_left + m_j * edge_ik) tanCost)
  else min mulCost tanCost

theorem inftyLmStep_def (Mbar m_j m_k n_i edge_ik edge_k1j fma_left fma_right : ℕ) :
    inftyLmStep Mbar m_j m_k n_i edge_ik edge_k1j fma_left fma_right =
      let mulCost := m_j * m_k * n_i + max fma_left fma_right
      let tanCost := fma_right + n_i * edge_k1j
      if edge_ik ≤ Mbar then min mulCost (min (fma_left + m_j * edge_ik) tanCost)
      else min mulCost tanCost := by rfl

/-- Unlimited-parallelism ($t = \infty$) DP cost $\mathrm{fma}_{j,i}^{(\infty)}$ for
**Scheduled Dense Jacobian Chain Product Bracketing** (Section 2.3 Eq. (2.1)). -/
def fmaInftyDense (n m E : ℕ → ℕ) (j i : ℕ) : ℕ :=
  if hij : i < j then
    (Finset.Ico i j).attach.inf'
      (Finset.nonempty_Ico.mpr hij).attach fun x ↦
        have : i ≤ x.1 ∧ x.1 < j := Finset.mem_Ico.mp x.2
        m j * m x.1 * n i + max (fmaInftyDense n m E j (x.1 + 1)) (fmaInftyDense n m E x.1 i)
  else
    E j * min (n j) (m j)
termination_by j - i

theorem fmaInftyDense_of_le (n m E : ℕ → ℕ) {i j : ℕ} (hij : j ≤ i) :
    fmaInftyDense n m E j i = E j * min (n j) (m j) := by
  rw [fmaInftyDense, dite_eq_right_of_eq_false (eq_false (not_lt.mpr hij))]

@[simp, grind =]
theorem fmaInftyDense_self (n m E : ℕ → ℕ) (i : ℕ) :
    fmaInftyDense n m E i i = E i * min (n i) (m i) :=
  fmaInftyDense_of_le n m E le_rfl

theorem fmaInftyDense_of_gt (n m E : ℕ → ℕ) {i j : ℕ} (hij : i < j) :
    fmaInftyDense n m E j i =
      (Finset.Ico i j).inf' (Finset.nonempty_Ico.mpr hij) fun k ↦
        m j * m k * n i + max (fmaInftyDense n m E j (k + 1)) (fmaInftyDense n m E k i) := by
  rw [fmaInftyDense, dite_eq_left_of_eq_true (eq_true hij)]
  exact inf'_attach_congr (Finset.Ico i j) (Finset.nonempty_Ico.mpr hij) _ _ (fun _ ↦ rfl)

/-- Unlimited-parallelism ($t = \infty$) DP cost $\mathrm{fma}_{j,i}^{(\infty)}$ for
**Scheduled Matrix-Free Dense Jacobian Chain Product Bracketing** (Section 2.3 Eq. (2.1)). -/
def fmaInftyMatrixFree (n m E : ℕ → ℕ) (j i : ℕ) : ℕ :=
  if hij : i < j then
    (Finset.Ico i j).attach.inf'
      (Finset.nonempty_Ico.mpr hij).attach fun x ↦
        have : i ≤ x.1 ∧ x.1 < j := Finset.mem_Ico.mp x.2
        inftyMfStep (m j) (m x.1) (n i) (subchainEdges E i x.1) (subchainEdges E (x.1 + 1) j)
          (fmaInftyMatrixFree n m E j (x.1 + 1)) (fmaInftyMatrixFree n m E x.1 i)
  else
    E j * min (n j) (m j)
termination_by j - i

theorem fmaInftyMatrixFree_of_le (n m E : ℕ → ℕ) {i j : ℕ} (hij : j ≤ i) :
    fmaInftyMatrixFree n m E j i = E j * min (n j) (m j) := by
  rw [fmaInftyMatrixFree, dite_eq_right_of_eq_false (eq_false (not_lt.mpr hij))]

@[simp, grind =]
theorem fmaInftyMatrixFree_self (n m E : ℕ → ℕ) (i : ℕ) :
    fmaInftyMatrixFree n m E i i = E i * min (n i) (m i) :=
  fmaInftyMatrixFree_of_le n m E le_rfl

theorem fmaInftyMatrixFree_of_gt (n m E : ℕ → ℕ) {i j : ℕ} (hij : i < j) :
    fmaInftyMatrixFree n m E j i =
      (Finset.Ico i j).inf' (Finset.nonempty_Ico.mpr hij) fun k ↦
        min (m j * m k * n i +
            max (fmaInftyMatrixFree n m E j (k + 1)) (fmaInftyMatrixFree n m E k i))
          (min (fmaInftyMatrixFree n m E j (k + 1) + m j * subchainEdges E i k)
            (fmaInftyMatrixFree n m E k i + n i * subchainEdges E (k + 1) j)) := by
  rw [fmaInftyMatrixFree, dite_eq_left_of_eq_true (eq_true hij)]
  exact inf'_attach_congr (Finset.Ico i j) (Finset.nonempty_Ico.mpr hij) _ _ (fun _ ↦ rfl)

/-- Unlimited-parallelism ($t = \infty$) DP cost $\mathrm{fma}_{j,i}^{(\infty)}$ for
**Scheduled Limited-Memory Matrix-Free Dense Jacobian Chain Product Bracketing**
(Section 2.3 Eq. (2.1) and Theorem 2.1). -/
def fmaInftyLimitedMemory (n m E : ℕ → ℕ) (Mbar j i : ℕ) : ℕ :=
  if hij : i < j then
    (Finset.Ico i j).attach.inf'
      (Finset.nonempty_Ico.mpr hij).attach fun x ↦
        have : i ≤ x.1 ∧ x.1 < j := Finset.mem_Ico.mp x.2
        inftyLmStep Mbar (m j) (m x.1) (n i)
          (subchainEdges E i x.1) (subchainEdges E (x.1 + 1) j)
          (fmaInftyLimitedMemory n m E Mbar j (x.1 + 1))
          (fmaInftyLimitedMemory n m E Mbar x.1 i)
  else
    E j * (if Mbar < E j then n j else min (n j) (m j))
termination_by j - i

theorem fmaInftyLimitedMemory_of_le (n m E : ℕ → ℕ) (Mbar : ℕ) {i j : ℕ} (hij : j ≤ i) :
    fmaInftyLimitedMemory n m E Mbar j i =
      E j * (if Mbar < E j then n j else min (n j) (m j)) := by
  rw [fmaInftyLimitedMemory, dite_eq_right_of_eq_false (eq_false (not_lt.mpr hij))]

@[simp, grind =]
theorem fmaInftyLimitedMemory_self (n m E : ℕ → ℕ) (Mbar i : ℕ) :
    fmaInftyLimitedMemory n m E Mbar i i =
      E i * (if Mbar < E i then n i else min (n i) (m i)) :=
  fmaInftyLimitedMemory_of_le n m E Mbar le_rfl

theorem fmaInftyLimitedMemory_of_gt (n m E : ℕ → ℕ) (Mbar : ℕ) {i j : ℕ} (hij : i < j) :
    fmaInftyLimitedMemory n m E Mbar j i =
      (Finset.Ico i j).inf' (Finset.nonempty_Ico.mpr hij) fun k ↦
        let mulCost :=
          m j * m k * n i +
            max (fmaInftyLimitedMemory n m E Mbar j (k + 1))
              (fmaInftyLimitedMemory n m E Mbar k i)
        let tanCost :=
          fmaInftyLimitedMemory n m E Mbar k i + n i * subchainEdges E (k + 1) j
        if subchainEdges E i k ≤ Mbar then
          min mulCost
            (min (fmaInftyLimitedMemory n m E Mbar j (k + 1) + m j * subchainEdges E i k)
              tanCost)
        else min mulCost tanCost := by
  rw [fmaInftyLimitedMemory, dite_eq_left_of_eq_true (eq_true hij)]
  exact inf'_attach_congr (Finset.Ico i j) (Finset.nonempty_Ico.mpr hij) _ _ (fun _ ↦ rfl)

/-! ### 2. Lower Bounds and Machine-Count Stabilization ($t \ge j - i + 1$) -/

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

private theorem max_le_scheduledMulInner
    {L_inf R_inf : ℕ} {L R : ℕ → ℕ} (t : ℕ)
    (hL : ∀ s, L_inf ≤ L s) (hR : ∀ s, R_inf ≤ R s) :
    max L_inf R_inf ≤
      if ht : 1 < t then
        min (L t + R t)
          ((Finset.Ico 1 t).inf' (Finset.nonempty_Ico.mpr ht) fun tstar ↦
            max (L tstar) (R (t - tstar)))
      else L t + R t := by
  have hser : max L_inf R_inf ≤ L t + R t := by have := hL t; have := hR t; omega
  split_ifs with ht
  · refine le_min hser ?_
    refine Finset.le_inf' (Finset.nonempty_Ico.mpr ht) _ fun tstar _ ↦ ?_
    exact max_le_max (hL tstar) (hR (t - tstar))
  · exact hser

/-- For any number of available threads `t`, the unlimited-parallelism cost `fmaInftyDense` is a
lower bound on `fmaScheduledDense`. -/
theorem fmaInftyDense_le_fmaScheduledDense (n m E : ℕ → ℕ) (t j i : ℕ) :
    fmaInftyDense n m E j i ≤ fmaScheduledDense n m E t j i := by
  revert t
  refine subchain_induction
    (P := fun j i ↦ ∀ t, fmaInftyDense n m E j i ≤ fmaScheduledDense n m E t j i)
    (fun j i hle t ↦ ?_) (fun j i hij ih t ↦ ?_) j i
  · rw [fmaInftyDense_of_le n m E hle, fmaScheduledDense_of_le n m E t hle]
  · rw [fmaInftyDense_of_gt n m E hij, fmaScheduledDense_of_gt n m E t hij]
    refine Finset.le_inf' (Finset.nonempty_Ico.mpr hij) _ fun k hk ↦ ?_
    have hk' := Finset.mem_Ico.mp hk
    obtain ⟨ih₁, ih₂⟩ := ih k hk'.1 hk'.2
    refine le_trans (Finset.inf'_le _ hk) ?_
    exact Nat.add_le_add_left (max_le_scheduledMulInner t ih₁ ih₂) _

/-- For any number of available threads `t`, the unlimited-parallelism cost `fmaInftyMatrixFree` is
a lower bound on `fmaScheduledMatrixFree`. -/
theorem fmaInftyMatrixFree_le_fmaScheduledMatrixFree (n m E : ℕ → ℕ) (t j i : ℕ) :
    fmaInftyMatrixFree n m E j i ≤ fmaScheduledMatrixFree n m E t j i := by
  revert t
  refine subchain_induction
    (P := fun j i ↦ ∀ t, fmaInftyMatrixFree n m E j i ≤ fmaScheduledMatrixFree n m E t j i)
    (fun j i hle t ↦ ?_) (fun j i hij ih t ↦ ?_) j i
  · rw [fmaInftyMatrixFree_of_le n m E hle, fmaScheduledMatrixFree_of_le n m E t hle]
  · rw [fmaInftyMatrixFree_of_gt n m E hij, fmaScheduledMatrixFree_of_gt n m E t hij]
    refine Finset.le_inf' (Finset.nonempty_Ico.mpr hij) _ fun k hk ↦ ?_
    have hk' := Finset.mem_Ico.mp hk
    obtain ⟨ih₁, ih₂⟩ := ih k hk'.1 hk'.2
    have hmul := max_le_scheduledMulInner t ih₁ ih₂
    refine le_trans (Finset.inf'_le _ hk) ?_
    exact min_le_min (Nat.add_le_add_left hmul _)
      (min_le_min (Nat.add_le_add_right (ih₁ t) _) (Nat.add_le_add_right (ih₂ t) _))

/-- For any number of available threads `t`, the unlimited-parallelism cost `fmaInftyLimitedMemory`
is a lower bound on `fmaScheduledLimitedMemory`. -/
theorem fmaInftyLimitedMemory_le_fmaScheduledLimitedMemory (n m E : ℕ → ℕ) (Mbar t j i : ℕ) :
    fmaInftyLimitedMemory n m E Mbar j i ≤ fmaScheduledLimitedMemory n m E Mbar t j i := by
  revert t
  refine subchain_induction
    (P := fun j i ↦ ∀ t,
      fmaInftyLimitedMemory n m E Mbar j i ≤ fmaScheduledLimitedMemory n m E Mbar t j i)
    (fun j i hle t ↦ ?_) (fun j i hij ih t ↦ ?_) j i
  · rw [fmaInftyLimitedMemory_of_le n m E Mbar hle,
      fmaScheduledLimitedMemory_of_le n m E Mbar t hle]
  · rw [fmaInftyLimitedMemory_of_gt n m E Mbar hij,
      fmaScheduledLimitedMemory_of_gt n m E Mbar t hij]
    refine Finset.le_inf' (Finset.nonempty_Ico.mpr hij) _ fun k hk ↦ ?_
    have hk' := Finset.mem_Ico.mp hk
    obtain ⟨ih₁, ih₂⟩ := ih k hk'.1 hk'.2
    have hmul := max_le_scheduledMulInner t ih₁ ih₂
    refine le_trans (Finset.inf'_le _ hk) ?_
    exact limitedMemory_step_mono id (Nat.add_le_add_left hmul _)
      (Nat.add_le_add_right (ih₁ t) _) (Nat.add_le_add_right (ih₂ t) _)

private theorem scheduledMulInner_le_max_of_ge
    (L R : ℕ → ℕ) {L_inf R_inf t j k i : ℕ}
    (hik : i ≤ k) (hkj : k < j) (ht : j - i + 1 ≤ t)
    (hL_eq : L (j - k) = L_inf) (hR_eq : R (t - (j - k)) = R_inf) :
    (if ht' : 1 < t then
      min (L t + R t)
        ((Finset.Ico 1 t).inf' (Finset.nonempty_Ico.mpr ht') fun tstar ↦
          max (L tstar) (R (t - tstar)))
    else L t + R t) ≤ max L_inf R_inf := by
  have ht' : 1 < t := by omega
  rw [dite_eq_left_of_eq_true (eq_true ht')]
  refine le_trans (Nat.min_le_right _ _) ?_
  have hmem : j - k ∈ Finset.Ico 1 t := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  refine le_trans (Finset.inf'_le _ hmem) ?_
  rw [hL_eq, hR_eq]

/-- **Natural Machine-Count Stabilization Theorem** for `fmaScheduledDense` (Section 2.3, p. 6):
whenever $t \ge j - i + 1$, the scheduled dense DP cost achieves the unlimited-parallelism
($t = \infty$) cost `fmaInftyDense`. -/
theorem fmaScheduledDense_eq_fmaInftyDense_of_ge (n m E : ℕ → ℕ) {t j i : ℕ}
    (ht : j - i + 1 ≤ t) :
    fmaScheduledDense n m E t j i = fmaInftyDense n m E j i := by
  revert t ht
  refine subchain_induction
    (P := fun j i ↦ ∀ {t}, j - i + 1 ≤ t →
      fmaScheduledDense n m E t j i = fmaInftyDense n m E j i)
    (fun j i hle {t} _ ↦ ?_) (fun j i hij ih {t} ht ↦ ?_) j i
  · rw [fmaScheduledDense_of_le n m E t hle, fmaInftyDense_of_le n m E hle]
  · apply le_antisymm _ (fmaInftyDense_le_fmaScheduledDense n m E t j i)
    rw [fmaScheduledDense_of_gt n m E t hij, fmaInftyDense_of_gt n m E hij]
    refine Finset.le_inf' (Finset.nonempty_Ico.mpr hij) _ fun k hk ↦ ?_
    have hk' := Finset.mem_Ico.mp hk
    obtain ⟨ih₁, ih₂⟩ := ih k hk'.1 hk'.2
    have hmul := scheduledMulInner_le_max_of_ge
      (fun s ↦ fmaScheduledDense n m E s j (k + 1))
      (fun s ↦ fmaScheduledDense n m E s k i)
      hk'.1 hk'.2 ht (ih₁ (by omega)) (ih₂ (by omega))
    exact le_trans (Finset.inf'_le _ hk) (Nat.add_le_add_left hmul _)

/-- **Natural Machine-Count Stabilization Theorem** for `fmaScheduledMatrixFree`
(Section 2.3, p. 6): whenever $t \ge j - i + 1$, the scheduled matrix-free DP cost achieves the
unlimited-parallelism ($t = \infty$) cost `fmaInftyMatrixFree`. -/
theorem fmaScheduledMatrixFree_eq_fmaInftyMatrixFree_of_ge (n m E : ℕ → ℕ) {t j i : ℕ}
    (ht : j - i + 1 ≤ t) :
    fmaScheduledMatrixFree n m E t j i = fmaInftyMatrixFree n m E j i := by
  revert t ht
  refine subchain_induction
    (P := fun j i ↦ ∀ {t}, j - i + 1 ≤ t →
      fmaScheduledMatrixFree n m E t j i = fmaInftyMatrixFree n m E j i)
    (fun j i hle {t} _ ↦ ?_) (fun j i hij ih {t} ht ↦ ?_) j i
  · rw [fmaScheduledMatrixFree_of_le n m E t hle, fmaInftyMatrixFree_of_le n m E hle]
  · apply le_antisymm _ (fmaInftyMatrixFree_le_fmaScheduledMatrixFree n m E t j i)
    rw [fmaScheduledMatrixFree_of_gt n m E t hij, fmaInftyMatrixFree_of_gt n m E hij]
    refine Finset.le_inf' (Finset.nonempty_Ico.mpr hij) _ fun k hk ↦ ?_
    have hk' := Finset.mem_Ico.mp hk
    obtain ⟨ih₁, ih₂⟩ := ih k hk'.1 hk'.2
    have hmul := scheduledMulInner_le_max_of_ge
      (fun s ↦ fmaScheduledMatrixFree n m E s j (k + 1))
      (fun s ↦ fmaScheduledMatrixFree n m E s k i)
      hk'.1 hk'.2 ht (ih₁ (by omega)) (ih₂ (by omega))
    refine le_trans (Finset.inf'_le _ hk) ?_
    exact min_le_min (Nat.add_le_add_left hmul _)
      (min_le_min (by rw [ih₁ (by omega)]) (by rw [ih₂ (by omega)]))

/-- **Natural Machine-Count Stabilization Theorem** for `fmaScheduledLimitedMemory`
(Section 2.3, p. 6): whenever $t \ge j - i + 1$, the scheduled limited-memory matrix-free DP cost
achieves the unlimited-parallelism ($t = \infty$) cost `fmaInftyLimitedMemory`. -/
theorem fmaScheduledLimitedMemory_eq_fmaInftyLimitedMemory_of_ge (n m E : ℕ → ℕ) (Mbar : ℕ)
    {t j i : ℕ} (ht : j - i + 1 ≤ t) :
    fmaScheduledLimitedMemory n m E Mbar t j i = fmaInftyLimitedMemory n m E Mbar j i := by
  revert t ht
  refine subchain_induction
    (P := fun j i ↦ ∀ {t}, j - i + 1 ≤ t →
      fmaScheduledLimitedMemory n m E Mbar t j i = fmaInftyLimitedMemory n m E Mbar j i)
    (fun j i hle {t} _ ↦ ?_) (fun j i hij ih {t} ht ↦ ?_) j i
  · rw [fmaScheduledLimitedMemory_of_le n m E Mbar t hle,
      fmaInftyLimitedMemory_of_le n m E Mbar hle]
  · apply le_antisymm _ (fmaInftyLimitedMemory_le_fmaScheduledLimitedMemory n m E Mbar t j i)
    rw [fmaScheduledLimitedMemory_of_gt n m E Mbar t hij,
      fmaInftyLimitedMemory_of_gt n m E Mbar hij]
    refine Finset.le_inf' (Finset.nonempty_Ico.mpr hij) _ fun k hk ↦ ?_
    have hk' := Finset.mem_Ico.mp hk
    obtain ⟨ih₁, ih₂⟩ := ih k hk'.1 hk'.2
    have hmul := scheduledMulInner_le_max_of_ge
      (fun s ↦ fmaScheduledLimitedMemory n m E Mbar s j (k + 1))
      (fun s ↦ fmaScheduledLimitedMemory n m E Mbar s k i)
      hk'.1 hk'.2 ht (ih₁ (by omega)) (ih₂ (by omega))
    refine le_trans (Finset.inf'_le _ hk) ?_
    exact limitedMemory_step_mono id
      (Nat.add_le_add_left hmul _) (by rw [ih₁ (by omega)]) (by rw [ih₂ (by omega)])

/-- All thread budgets $t \ge j - i + 1$ yield the same scheduled limited-memory matrix-free DP
value as $t = j - i + 1$ (Section 2.3, p. 6). -/
theorem fmaScheduledLimitedMemory_stabilizes (n m E : ℕ → ℕ) (Mbar : ℕ) {t j i : ℕ}
    (ht : j - i + 1 ≤ t) :
    fmaScheduledLimitedMemory n m E Mbar t j i =
      fmaScheduledLimitedMemory n m E Mbar (j - i + 1) j i := by
  rw [fmaScheduledLimitedMemory_eq_fmaInftyLimitedMemory_of_ge n m E Mbar ht,
    fmaScheduledLimitedMemory_eq_fmaInftyLimitedMemory_of_ge n m E Mbar le_rfl]

/-! ### 3. Strict Positivity under Positive Dimensions and Edge Counts -/

/-- When all input dimensions $n_\nu$, output dimensions $m_\nu$, and DAG edge counts $|E_\nu|$
on $[i, j]$ ($i \le j$) are strictly positive, the unlimited-parallelism matrix-free DP cost
`fmaInftyMatrixFree n m_dim E j i` is strictly positive. -/
theorem fmaInftyMatrixFree_pos {n m_dim E : ℕ → ℕ} {i j : ℕ} (hij : i ≤ j)
    (hpos : ∀ ν ∈ Finset.Icc i j, 0 < n ν ∧ 0 < m_dim ν ∧ 0 < E ν) :
    0 < fmaInftyMatrixFree n m_dim E j i := by
  by_cases hlt : i < j
  · rw [fmaInftyMatrixFree_of_gt n m_dim E hlt, Finset.lt_inf'_iff (Finset.nonempty_Ico.mpr hlt)]
    intro k hk
    have hk' := Finset.mem_Ico.mp hk
    have hi := hpos i (Finset.mem_Icc.mpr ⟨le_refl i, hij⟩)
    have hk_pos := hpos k (Finset.mem_Icc.mpr ⟨hk'.1, le_of_lt hk'.2⟩)
    have hj := hpos j (Finset.mem_Icc.mpr ⟨hij, le_refl j⟩)
    have hmul : 0 < m_dim j * m_dim k * n i :=
      Nat.mul_pos (Nat.mul_pos hj.2.1 hk_pos.2.1) hi.1
    have hadj : 0 < m_dim j * subchainEdges E i k := by
      refine Nat.mul_pos hj.2.1 (subchainEdges_pos hk'.1 fun ν hν ↦ ?_)
      rw [Finset.mem_Icc] at hν
      exact (hpos ν (Finset.mem_Icc.mpr ⟨hν.1, le_trans hν.2 (le_of_lt hk'.2)⟩)).2.2
    have htan : 0 < n i * subchainEdges E (k + 1) j := by
      refine Nat.mul_pos hi.1 (subchainEdges_pos (Nat.succ_le_of_lt hk'.2) fun ν hν ↦ ?_)
      rw [Finset.mem_Icc] at hν
      exact (hpos ν (Finset.mem_Icc.mpr ⟨le_trans hk'.1 (by omega), hν.2⟩)).2.2
    refine lt_min (by omega) (lt_min (by omega) (by omega))
  · have heq : j = i := by omega
    subst heq
    rw [fmaInftyMatrixFree_self]
    have hi := hpos j (Finset.mem_Icc.mpr ⟨le_refl j, le_refl j⟩)
    exact Nat.mul_pos hi.2.2 (lt_min hi.1 hi.2.1)

/-- Under positive dimensions and DAG edge counts on $[i, j]$ ($i \le j$), the
unlimited-parallelism limited-memory DP cost `fmaInftyLimitedMemory n m_dim E Mbar j i` is
strictly positive. -/
theorem fmaInftyLimitedMemory_pos {n m_dim E : ℕ → ℕ} (Mbar : ℕ) {i j : ℕ} (hij : i ≤ j)
    (hpos : ∀ ν ∈ Finset.Icc i j, 0 < n ν ∧ 0 < m_dim ν ∧ 0 < E ν) :
    0 < fmaInftyLimitedMemory n m_dim E Mbar j i := by
  have h1 := fmaInftyMatrixFree_pos hij hpos
  have h2 := fmaInftyMatrixFree_le_fmaScheduledMatrixFree n m_dim E (j - i + 1) j i
  have h3 := fmaScheduledMatrixFree_le_fmaScheduledLimitedMemory n m_dim E Mbar (j - i + 1) j i
  rw [fmaScheduledLimitedMemory_eq_fmaInftyLimitedMemory_of_ge n m_dim E Mbar le_rfl] at h3
  exact lt_of_lt_of_le h1 (le_trans h2 h3)

/-- Under positive dimensions and DAG edge counts on $[i, j]$ ($i \le j$), the scheduled
limited-memory DP cost `fmaScheduledLimitedMemory n m_dim E Mbar t j i` is strictly positive for
every thread count `t`. -/
theorem fmaScheduledLimitedMemory_pos {n m_dim E : ℕ → ℕ} (Mbar t : ℕ) {i j : ℕ} (hij : i ≤ j)
    (hpos : ∀ ν ∈ Finset.Icc i j, 0 < n ν ∧ 0 < m_dim ν ∧ 0 < E ν) :
    0 < fmaScheduledLimitedMemory n m_dim E Mbar t j i :=
  lt_of_lt_of_le (fmaInftyLimitedMemory_pos Mbar hij hpos)
    (fmaInftyLimitedMemory_le_fmaScheduledLimitedMemory n m_dim E Mbar t j i)

/-- Under positive dimensions and DAG edge counts on $[i, j]$ ($i \le j$), the sequential
limited-memory DP cost `fmaLimitedMemory n m_dim E Mbar j i` is strictly positive. -/
theorem fmaLimitedMemory_pos {n m_dim E : ℕ → ℕ} (Mbar : ℕ) {i j : ℕ} (hij : i ≤ j)
    (hpos : ∀ ν ∈ Finset.Icc i j, 0 < n ν ∧ 0 < m_dim ν ∧ 0 < E ν) :
    0 < fmaLimitedMemory n m_dim E Mbar j i := by
  rw [← fmaScheduledLimitedMemory_one]
  exact fmaScheduledLimitedMemory_pos Mbar 1 hij hpos

/-- Under positive dimensions and DAG edge counts on $[i, j]$ ($i \le j$), the
unlimited-parallelism dense DP cost `fmaInftyDense n m_dim E j i` is strictly positive. -/
theorem fmaInftyDense_pos {n m_dim E : ℕ → ℕ} {i j : ℕ} (hij : i ≤ j)
    (hpos : ∀ ν ∈ Finset.Icc i j, 0 < n ν ∧ 0 < m_dim ν ∧ 0 < E ν) :
    0 < fmaInftyDense n m_dim E j i := by
  have h1 := fmaInftyMatrixFree_pos hij hpos
  have h2 := fmaInftyMatrixFree_le_fmaScheduledMatrixFree n m_dim E (j - i + 1) j i
  have h3 := fmaScheduledMatrixFree_le_fmaScheduledDense n m_dim E (j - i + 1) j i
  rw [fmaScheduledDense_eq_fmaInftyDense_of_ge n m_dim E le_rfl] at h3
  exact lt_of_lt_of_le h1 (le_trans h2 h3)

end Papers.arxiv_2505_06056
