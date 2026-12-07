module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Nikhil Krishnan, Myna Vajha, Vinayak
   Ramkumar, P. Vijay Kumar, "Explicit Information-Debt-Optimal Streaming Codes With Small
   Memory", arXiv:2305.06303 (v1), https://arxiv.org/abs/2305.06303. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_06303.Defs
public import Papers.arxiv_2305_06303.DominantPerm
public import Papers.arxiv_2305_06303.SubmatrixDecomp

/-!
# Construction A Matrices, Unit-Memory Window Structure, and Non-Collision Bounds

This module formalizes Section III.A–B (`constrAM0`, `constrAM1`, `constrACode`, and the
`n = 4, k = 2, m = 1, τ = 2` benchmark declarations `constrAM0_four_two`, `constrAM1_four_two`,
and `example_degree_bound`), the 1-shifted positive-row-exponent variant
(`constrAPosM0`, `constrAPosM1`, `constrAPosCode`), Appendix D Lemmas 3–5, the unit-memory
window decoding exponent matrix `unitMemMdec`, admissible row-subset families `unitMemAdmissible`,
and the sharp window non-collision criterion `unitMemWindowNonCollision_of_gt_delay_slack`.
-/

public section

namespace Papers.arxiv_2305_06303

open Matrix BigOperators

/-! ## Section III.B & III.A: Construction A and the $(n=4, k=2, m=1, \tau=2)$ Example -/

/-- The $n \times k$ exponent matrix $M^{(0)}$ of Construction A ($0$-indexed):
$M^{(0)}(i, j) = i \cdot (j + 1)$, corresponding to $1$-indexed $(i - 1) \cdot j$. -/
def constrAM0 (n k : ℕ) : Matrix (Fin n) (Fin k) (WithBot ℕ) :=
  fun i j ↦ ((i.val * (j.val + 1) : ℕ) : WithBot ℕ)

@[simp, grind =]
theorem constrAM0_apply (n k : ℕ) (i : Fin n) (j : Fin k) :
    constrAM0 n k i j = ((i.val * (j.val + 1) : ℕ) : WithBot ℕ) := by
  rfl

/-- The $n \times k$ exponent matrix $M^{(1)}$ of Construction A ($0$-indexed):
$M^{(1)}(i, j) = (n - 1 - i) \cdot (k - j)$, corresponding to $1$-indexed $(n - i) \cdot
(k + 1 - j)$. -/
def constrAM1 (n k : ℕ) : Matrix (Fin n) (Fin k) (WithBot ℕ) :=
  fun i j ↦ (((n - 1 - i.val) * (k - j.val) : ℕ) : WithBot ℕ)

@[simp, grind =]
theorem constrAM1_apply (n k : ℕ) (i : Fin n) (j : Fin k) :
    constrAM1 n k i j = (((n - 1 - i.val) * (k - j.val) : ℕ) : WithBot ℕ) := by
  rfl

/-- The time-invariant $(n, k, m = 1)$ convolutional code of Construction A with
$G^{(0)} = \alpha^{M^{(0)}}$ and $G^{(1)} = \alpha^{M^{(1)}}$. -/
def constrACode {F : Type*} [Semiring F] (α : F) (n k : ℕ) : ConvCode F n k 1 where
  G t := if t.val = 0 then expMatrix α (constrAM0 n k) else expMatrix α (constrAM1 n k)

@[simp, grind =]
theorem constrACode_G_zero {F : Type*} [Semiring F] (α : F) (n k : ℕ) :
    (constrACode α n k).G 0 = expMatrix α (constrAM0 n k) := by
  rfl

@[simp, grind =]
theorem constrACode_G_one {F : Type*} [Semiring F] (α : F) (n k : ℕ) :
    (constrACode α n k).G 1 = expMatrix α (constrAM1 n k) := by
  rfl

/-- The positive-row-exponent $n \times k$ matrix $M^{(0)}_{\mathrm{pos}}$ ($0$-indexed):
$M^{(0)}_{\mathrm{pos}}(i, j) = (i + 1) \cdot (j + 1)$, corresponding to $1$-indexed $i \cdot j$. -/
def constrAPosM0 (n k : ℕ) : Matrix (Fin n) (Fin k) (WithBot ℕ) :=
  fun i j ↦ (((i.val + 1) * (j.val + 1) : ℕ) : WithBot ℕ)

@[simp, grind =]
theorem constrAPosM0_apply (n k : ℕ) (i : Fin n) (j : Fin k) :
    constrAPosM0 n k i j = (((i.val + 1) * (j.val + 1) : ℕ) : WithBot ℕ) := by
  rfl

/-- The positive-row-exponent $n \times k$ matrix $M^{(1)}_{\mathrm{pos}}$ ($0$-indexed):
$M^{(1)}_{\mathrm{pos}}(i, j) = (n - i) \cdot (k - j)$, corresponding to $1$-indexed
$(n + 1 - i) \cdot (k + 1 - j)$. -/
def constrAPosM1 (n k : ℕ) : Matrix (Fin n) (Fin k) (WithBot ℕ) :=
  fun i j ↦ (((n - i.val) * (k - j.val) : ℕ) : WithBot ℕ)

@[simp, grind =]
theorem constrAPosM1_apply (n k : ℕ) (i : Fin n) (j : Fin k) :
    constrAPosM1 n k i j = (((n - i.val) * (k - j.val) : ℕ) : WithBot ℕ) := by
  rfl

/-- The positive-row-exponent $(n, k, m = 1)$ convolutional code of Construction A with
$G^{(0)} = \alpha^{M^{(0)}_{\mathrm{pos}}}$ and $G^{(1)} = \alpha^{M^{(1)}_{\mathrm{pos}}}$. -/
def constrAPosCode {F : Type*} [Semiring F] (α : F) (n k : ℕ) : ConvCode F n k 1 where
  G t := if t.val = 0 then expMatrix α (constrAPosM0 n k) else expMatrix α (constrAPosM1 n k)

@[simp, grind =]
theorem constrAPosCode_G_zero {F : Type*} [Semiring F] (α : F) (n k : ℕ) :
    (constrAPosCode α n k).G 0 = expMatrix α (constrAPosM0 n k) := by
  rfl

@[simp, grind =]
theorem constrAPosCode_G_one {F : Type*} [Semiring F] (α : F) (n k : ℕ) :
    (constrAPosCode α n k).G 1 = expMatrix α (constrAPosM1 n k) := by
  rfl

/-- For parameters $(n = 4, k = 2, m = 1, \tau = 2)$, `constrAM0 4 2` equals the
explicit $4 \times 2$ red exponent matrix $[[0, 0], [1, 2], [2, 4], [3, 6]]$. -/
theorem constrAM0_four_two :
    constrAM0 4 2 = Matrix.of ![![(0 : WithBot ℕ), 0], ![1, 2], ![2, 4], ![3, 6]] := by
  decide

/-- For parameters $(n = 4, k = 2, m = 1, \tau = 2)$, `constrAM1 4 2` equals the
explicit $4 \times 2$ blue exponent matrix $[[6, 3], [4, 2], [2, 1], [0, 0]]$. -/
theorem constrAM1_four_two :
    constrAM1 4 2 = Matrix.of ![![(6 : WithBot ℕ), 3], ![4, 2], ![2, 1], ![0, 0]] := by
  decide

/-- The unit-memory degree threshold $(4 - 1) \cdot 2^2 \cdot (2 + 1)$ equals $36$. -/
theorem example_degree_bound : (4 - 1) * 2 ^ 2 * (2 + 1) = 36 := by
  rfl

/-! ## Appendix D, Lemma 3: Properties of Worst-Case Window Symbol Counts -/

private theorem sum_fin_lt_add_ge {ℓ : ℕ} (f : Fin ℓ → ℕ) (m : ℕ) :
    (∑ t : Fin ℓ, if t.val < m then f t else 0) +
      (∑ t : Fin ℓ, if m ≤ t.val then f t else 0) = ∑ t : Fin ℓ, f t := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases h : t.val < m
  · have hge : ¬(m ≤ t.val) := by omega
    simp [h, hge]
  · have hge : m ≤ t.val := by omega
    simp [h, hge]

private theorem sum_fin_lt_succ {ℓ : ℕ} (f : Fin ℓ → ℕ) {m : ℕ} (hm : m < ℓ) :
    (∑ t : Fin ℓ, if t.val < m + 1 then f t else 0) =
      (∑ t : Fin ℓ, if t.val < m then f t else 0) + f ⟨m, hm⟩ := by
  have hsplit : ∀ t : Fin ℓ,
      (if t.val < m + 1 then f t else 0) =
        (if t.val < m then f t else 0) + (if t = ⟨m, hm⟩ then f ⟨m, hm⟩ else 0) := by
    intro t
    by_cases h1 : t.val < m
    · have h2 : t.val < m + 1 := by omega
      have h3 : t ≠ ⟨m, hm⟩ := by
        intro heq
        have : t.val = m := congrArg Fin.val heq
        omega
      simp [h1, h2, h3]
    · by_cases h2 : t.val < m + 1
      · have hval : t.val = m := by omega
        have h3 : t = ⟨m, hm⟩ := Fin.ext hval
        subst h3
        simp
      · have h3 : t ≠ ⟨m, hm⟩ := by
          intro heq
          have : t.val = m := congrArg Fin.val heq
          omega
        simp [h1, h2, h3]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  simp

private theorem sum_fin_ge_split {ℓ : ℕ} (f : Fin ℓ → ℕ) {m : ℕ} (hm : m < ℓ) :
    (∑ t : Fin ℓ, if m ≤ t.val then f t else 0) =
      f ⟨m, hm⟩ + (∑ t : Fin ℓ, if m + 1 ≤ t.val then f t else 0) := by
  have h1 := sum_fin_lt_add_ge f m
  have h2 := sum_fin_lt_add_ge f (m + 1)
  have h3 := sum_fin_lt_succ f hm
  omega

private theorem sum_fin_lt_self {ℓ : ℕ} (f : Fin ℓ → ℕ) :
    (∑ t : Fin ℓ, if t.val < ℓ then f t else 0) = ∑ t : Fin ℓ, f t := by
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp [t.isLt]

theorem IsUnitMemWorstCaseWindow.toIsWorstCaseWindow {n k τ ℓ : ℕ}
    {R : Fin ℓ → Finset (Fin n)} (hw : IsUnitMemWorstCaseWindow n k τ ℓ R) :
    IsWorstCaseWindow n k 1 τ ℓ R :=
  (isUnitMemWorstCaseWindow_iff n k τ ℓ R).mp hw

theorem IsUnitMemWorstCaseWindow.length_bounds {n k τ ℓ : ℕ}
    {R : Fin ℓ → Finset (Fin n)} (hw : IsUnitMemWorstCaseWindow n k τ ℓ R) :
    1 ≤ ℓ ∧ ℓ ≤ τ + 1 :=
  hw.toIsWorstCaseWindow.length_bounds

theorem IsUnitMemWorstCaseWindow.sum_card_eq {n k τ ℓ : ℕ}
    {R : Fin ℓ → Finset (Fin n)} (hw : IsUnitMemWorstCaseWindow n k τ ℓ R) :
    ∑ t : Fin ℓ, (R t).card = ℓ * k :=
  hw.toIsWorstCaseWindow.sum_card_eq

theorem IsUnitMemWorstCaseWindow.prefix_bounds {n k τ ℓ : ℕ}
    {R : Fin ℓ → Finset (Fin n)} (hw : IsUnitMemWorstCaseWindow n k τ ℓ R)
    (ℓ' : ℕ) (h1 : 1 ≤ ℓ') (h2 : ℓ' < ℓ) :
    (ℓ' - 1) * k ≤ (∑ t : Fin ℓ, if t.val < ℓ' then (R t).card else 0) ∧
      (∑ t : Fin ℓ, if t.val < ℓ' then (R t).card else 0) < ℓ' * k := by
  simpa [Nat.sub_one_mul] using hw.toIsWorstCaseWindow.prefix_bounds h1 h2

/-- Property (a) of unit-memory worst-case windows: $n_\ell \ge k$. -/
theorem IsUnitMemWorstCaseWindow.card_last_ge {n k τ ℓ : ℕ}
    {R : Fin ℓ → Finset (Fin n)} (hw : IsUnitMemWorstCaseWindow n k τ ℓ R) :
    k ≤ (R ⟨ℓ - 1, Nat.sub_lt hw.length_bounds.1 Nat.one_pos⟩).card := by
  have hℓ : 1 ≤ ℓ := hw.length_bounds.1
  have hlt : ℓ - 1 < ℓ := Nat.sub_lt hℓ Nat.one_pos
  have hsucc := sum_fin_lt_succ (fun t ↦ (R t).card) hlt
  have htop : ℓ - 1 + 1 = ℓ := by omega
  rw [htop, sum_fin_lt_self, hw.sum_card_eq] at hsucc
  have hmul : ℓ * k = (ℓ - 1) * k + k := by
    conv_lhs => rw [← htop, Nat.add_mul, Nat.one_mul]
  by_cases h1 : ℓ = 1
  · subst h1; simp at hsucc ⊢; omega
  · have hpref := (hw.prefix_bounds (ℓ - 1) (by omega) hlt).2
    omega

/-- Strict Property (a) of unit-memory worst-case windows: when $\ell \ge 2$ and $k > 0$,
$n_\ell > k$. -/
theorem IsUnitMemWorstCaseWindow.card_last_gt {n k τ ℓ : ℕ}
    {R : Fin ℓ → Finset (Fin n)} (hw : IsUnitMemWorstCaseWindow n k τ ℓ R)
    (hℓ : 2 ≤ ℓ) :
    k < (R ⟨ℓ - 1, Nat.sub_lt hw.length_bounds.1 Nat.one_pos⟩).card := by
  have hlt : ℓ - 1 < ℓ := Nat.sub_lt hw.length_bounds.1 Nat.one_pos
  have hsucc := sum_fin_lt_succ (fun t ↦ (R t).card) hlt
  have htop : ℓ - 1 + 1 = ℓ := by omega
  rw [htop, sum_fin_lt_self, hw.sum_card_eq] at hsucc
  have hmul : ℓ * k = (ℓ - 1) * k + k := by
    conv_lhs => rw [← htop, Nat.add_mul, Nat.one_mul]
  have hpref := (hw.prefix_bounds (ℓ - 1) (by omega) hlt).2
  omega

/-- Property (b) of unit-memory worst-case windows: for every time slot $t \in [2 : \ell]$
($0$-indexed $1 \le t < \ell$), $n_t > 0$. -/
theorem IsUnitMemWorstCaseWindow.card_pos_of_one_le {n k τ ℓ : ℕ}
    {R : Fin ℓ → Finset (Fin n)} (hw : IsUnitMemWorstCaseWindow n k τ ℓ R)
    (t : Fin ℓ) (ht : 1 ≤ t.val) :
    0 < (R t).card := by
  have hk_pref := (hw.prefix_bounds 1 le_rfl (by omega : 1 < ℓ)).2
  have hk : 0 < k := by omega
  have hsucc := sum_fin_lt_succ (fun s ↦ (R s).card) t.isLt
  have ht_eq : (⟨t.val, t.isLt⟩ : Fin ℓ) = t := Fin.ext rfl
  rw [ht_eq] at hsucc
  have hprev := (hw.prefix_bounds t.val ht t.isLt).2
  by_cases hlast : t.val + 1 = ℓ
  · rw [hlast, sum_fin_lt_self, hw.sum_card_eq] at hsucc
    have hmul : ℓ * k = t.val * k + k := by
      calc ℓ * k = (t.val + 1) * k := by rw [hlast]
      _ = t.val * k + k := by ring
    omega
  · have hnext := (hw.prefix_bounds (t.val + 1) (by omega) (by omega)).1
    simp only [Nat.add_sub_cancel] at hnext
    omega

/-- Non-zero form of Property (b): $(R\ t).\mathrm{card} \ne 0$ for $1 \le t < \ell$. -/
theorem IsUnitMemWorstCaseWindow.card_ne_zero_of_one_le {n k τ ℓ : ℕ}
    {R : Fin ℓ → Finset (Fin n)} (hw : IsUnitMemWorstCaseWindow n k τ ℓ R)
    (t : Fin ℓ) (ht : 1 ≤ t.val) :
    (R t).card ≠ 0 :=
  Nat.ne_of_gt (hw.card_pos_of_one_le t ht)

/-- Property (c) of unit-memory worst-case windows: for every $\mu \in [1 : \ell - 1]$,
$\sum_{i=\ell-\mu+2}^\ell n_i \le \mu k < \sum_{i=\ell-\mu+1}^\ell n_i$. -/
theorem IsUnitMemWorstCaseWindow.suffix_sum_bounds {n k τ ℓ : ℕ}
    {R : Fin ℓ → Finset (Fin n)} (hw : IsUnitMemWorstCaseWindow n k τ ℓ R)
    {μ : ℕ} (hμ1 : 1 ≤ μ) (hμ2 : μ < ℓ) :
    (∑ t : Fin ℓ, if ℓ - μ + 1 ≤ t.val then (R t).card else 0) ≤ μ * k ∧
      μ * k < (∑ t : Fin ℓ, if ℓ - μ ≤ t.val then (R t).card else 0) := by
  refine ⟨?_, ?_⟩
  · by_cases hμ_eq : μ = 1
    · subst hμ_eq
      have htop : ℓ - 1 + 1 = ℓ := by omega
      rw [htop]
      have hzero : (∑ t : Fin ℓ, if ℓ ≤ t.val then (R t).card else 0) = 0 := by
        refine Finset.sum_eq_zero fun t _ ↦ ?_
        have : ¬(ℓ ≤ t.val) := by omega
        simp [this]
      rw [hzero]
      exact Nat.zero_le _
    · have hpart := sum_fin_lt_add_ge (fun t ↦ (R t).card) (ℓ - μ + 1)
      rw [hw.sum_card_eq] at hpart
      have hpref := (hw.prefix_bounds (ℓ - μ + 1) (by omega) (by omega)).1
      simp only [Nat.add_sub_cancel] at hpref
      have hmul : ℓ * k = (ℓ - μ) * k + μ * k := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : μ ≤ ℓ), Nat.add_mul]
      omega
  · have hpart := sum_fin_lt_add_ge (fun t ↦ (R t).card) (ℓ - μ)
    rw [hw.sum_card_eq] at hpart
    have hpref := (hw.prefix_bounds (ℓ - μ) (by omega) (by omega)).2
    have hmul : ℓ * k = (ℓ - μ) * k + μ * k := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : μ ≤ ℓ), Nat.add_mul]
    omega

/-- Property (d) of unit-memory worst-case windows: for every $\ell' \in [1 : \ell - 1]$
($0$-indexed $t + 1 < \ell$), $n_{\ell'} + n_{\ell' + 1} \ge k$. -/
theorem IsUnitMemWorstCaseWindow.le_card_add_card_succ {n k τ ℓ : ℕ}
    {R : Fin ℓ → Finset (Fin n)} (hw : IsUnitMemWorstCaseWindow n k τ ℓ R)
    {t : ℕ} (ht : t + 1 < ℓ) :
    k ≤ (R ⟨t, by omega⟩).card + (R ⟨t + 1, ht⟩).card := by
  have h1 := sum_fin_lt_succ (fun s ↦ (R s).card) (by omega : t < ℓ)
  have h2 := sum_fin_lt_succ (fun s ↦ (R s).card) ht
  have hprev : (∑ s : Fin ℓ, if s.val < t then (R s).card else 0) ≤ t * k := by
    by_cases ht0 : t = 0
    · subst ht0; simp
    · exact le_of_lt (hw.prefix_bounds t (by omega) (by omega)).2
  have hnext : (t + 1) * k ≤ (∑ s : Fin ℓ, if s.val < t + 1 + 1 then (R s).card else 0) := by
    by_cases htop : t + 1 + 1 = ℓ
    · rw [htop, sum_fin_lt_self, hw.sum_card_eq]
      have hmul : ℓ * k = (t + 1) * k + k := by
        calc ℓ * k = (t + 1 + 1) * k := by rw [htop]
        _ = (t + 1) * k + k := by ring
      omega
    · have hle := (hw.prefix_bounds (t + 1 + 1) (by omega) (by omega)).1
      simpa using hle
  rw [Nat.add_mul, Nat.one_mul] at hnext
  omega

/-! ## Appendix D: Unit-Memory Window Decoding Exponent Matrix $M_{\mathrm{dec}}$ -/

/-- The full $(\ell n) \times (\ell k)$ unit-memory window exponent matrix $\check{M}$ with
entries $M^{(0)}$ on the block diagonal $c = r$, $M^{(1)}$ on the first subdiagonal $c + 1 = r$,
and $-\infty$ (`⊥`) elsewhere. -/
def unitMemCheckM {n k : ℕ} (M0 M1 : Matrix (Fin n) (Fin k) (WithBot ℕ)) (ℓ : ℕ) :
    Matrix (Fin ℓ × Fin n) (Fin ℓ × Fin k) (WithBot ℕ) :=
  fun (r, i) (c, j) ↦
    if c.val = r.val then M0 i j else if c.val + 1 = r.val then M1 i j else ⊥

@[grind =]
theorem unitMemCheckM_apply {n k : ℕ} (M0 M1 : Matrix (Fin n) (Fin k) (WithBot ℕ)) (ℓ : ℕ)
    (r : Fin ℓ) (i : Fin n) (c : Fin ℓ) (j : Fin k) :
    unitMemCheckM M0 M1 ℓ (r, i) (c, j) =
      if c.val = r.val then M0 i j else if c.val + 1 = r.val then M1 i j else ⊥ := by
  rfl

@[simp]
theorem unitMemCheckM_prod_apply {n k : ℕ} (M0 M1 : Matrix (Fin n) (Fin k) (WithBot ℕ)) (ℓ : ℕ)
    (r : Fin ℓ × Fin n) (c : Fin ℓ × Fin k) :
    unitMemCheckM M0 M1 ℓ r c =
      if c.1.val = r.1.val then M0 r.2 c.2
      else if c.1.val + 1 = r.1.val then M1 r.2 c.2 else ⊥ := by
  rfl

/-- The $(\ell k) \times (\ell k)$ unit-memory window decoding exponent matrix $M_{\mathrm{dec}}$
obtained by restricting `unitMemCheckM` to the received rows `windowRow R hsum` and columns
`windowCol`. -/
noncomputable def unitMemMdec {n k ℓ : ℕ} (M0 M1 : Matrix (Fin n) (Fin k) (WithBot ℕ))
    (R : Fin ℓ → Finset (Fin n)) (hsum : ∑ t : Fin ℓ, (R t).card = ℓ * k) :
    Matrix (Fin (ℓ * k)) (Fin (ℓ * k)) (WithBot ℕ) :=
  fun row col ↦ unitMemCheckM M0 M1 ℓ (windowRow R hsum row) (windowCol col)

@[simp, grind =]
theorem unitMemMdec_apply {n k ℓ : ℕ} (M0 M1 : Matrix (Fin n) (Fin k) (WithBot ℕ))
    (R : Fin ℓ → Finset (Fin n)) (hsum : ∑ t : Fin ℓ, (R t).card = ℓ * k)
    (row col : Fin (ℓ * k)) :
    unitMemMdec M0 M1 R hsum row col =
      unitMemCheckM M0 M1 ℓ (windowRow R hsum row) (windowCol col) := by
  rfl

/-- Evaluating `unitMemCheckM M0 M1 ℓ` at $\alpha$ yields `checkG C ℓ` for any unit-memory code
`C` with $G^{(0)} = \alpha^{M^{(0)}}$ and $G^{(1)} = \alpha^{M^{(1)}}$. -/
theorem expMatrix_unitMemCheckM {F : Type*} [Semiring F] (α : F) {n k : ℕ}
    (M0 M1 : Matrix (Fin n) (Fin k) (WithBot ℕ)) (C : ConvCode F n k 1)
    (hG0 : C.G 0 = expMatrix α M0) (hG1 : C.G 1 = expMatrix α M1) (ℓ : ℕ) :
    expMatrix α (unitMemCheckM M0 M1 ℓ) = checkG C ℓ := by
  ext ⟨r, i⟩ ⟨c, j⟩
  rw [expMatrix_apply, unitMemCheckM_apply, checkG_apply]
  split_ifs with h0 hcond h1 hcond2 hcond3
  · have hidx : (⟨r.val - c.val, Nat.lt_succ_of_le hcond.2⟩ : Fin 2) = 0 := by
      ext; dsimp; omega
    rw [hidx, hG0, expMatrix_apply]
  · omega
  · have hidx : (⟨r.val - c.val, Nat.lt_succ_of_le hcond2.2⟩ : Fin 2) = 1 := by
      ext; dsimp; omega
    rw [hidx, hG1, expMatrix_apply]
  · omega
  · omega
  · exact expEntry_bot α

/-- Evaluating `unitMemMdec M0 M1 R hsum` at $\alpha$ yields `Gdec C R hsum` for any unit-memory
code `C` with $G^{(0)} = \alpha^{M^{(0)}}$ and $G^{(1)} = \alpha^{M^{(1)}}$. -/
theorem expMatrix_unitMemMdec {F : Type*} [Semiring F] (α : F) {n k ℓ : ℕ}
    (M0 M1 : Matrix (Fin n) (Fin k) (WithBot ℕ)) (C : ConvCode F n k 1)
    (hG0 : C.G 0 = expMatrix α M0) (hG1 : C.G 1 = expMatrix α M1)
    (R : Fin ℓ → Finset (Fin n)) (hsum : ∑ t : Fin ℓ, (R t).card = ℓ * k) :
    expMatrix α (unitMemMdec M0 M1 R hsum) = Gdec C R hsum := by
  ext row col
  rw [Gdec_apply, expMatrix_apply, unitMemMdec_apply, ← expMatrix_apply,
    expMatrix_unitMemCheckM α M0 M1 C hG0 hG1 ℓ]

/-- For Construction A, $\alpha^{M_{\mathrm{dec}}} = G_{\mathrm{dec}}$. -/
@[simp]
theorem expMatrix_unitMemMdec_constrA {F : Type*} [Semiring F] (α : F) {n k ℓ : ℕ}
    (R : Fin ℓ → Finset (Fin n)) (hsum : ∑ t : Fin ℓ, (R t).card = ℓ * k) :
    expMatrix α (unitMemMdec (constrAM0 n k) (constrAM1 n k) R hsum) =
      Gdec (constrACode α n k) R hsum :=
  expMatrix_unitMemMdec α (constrAM0 n k) (constrAM1 n k) (constrACode α n k)
    (constrACode_G_zero α n k) (constrACode_G_one α n k) R hsum

/-- For the positive-row-exponent variant of Construction A,
$\alpha^{M_{\mathrm{dec}}} = G_{\mathrm{dec}}$. -/
@[simp]
theorem expMatrix_unitMemMdec_constrAPos {F : Type*} [Semiring F] (α : F) {n k ℓ : ℕ}
    (R : Fin ℓ → Finset (Fin n)) (hsum : ∑ t : Fin ℓ, (R t).card = ℓ * k) :
    expMatrix α (unitMemMdec (constrAPosM0 n k) (constrAPosM1 n k) R hsum) =
      Gdec (constrAPosCode α n k) R hsum :=
  expMatrix_unitMemMdec α (constrAPosM0 n k) (constrAPosM1 n k) (constrAPosCode α n k)
    (constrAPosCode_G_zero α n k) (constrAPosCode_G_one α n k) R hsum

/-! ## Appendix D, Lemmas 4 & 5: Row Blocks, Thick Columns, and $-\infty$ Counting Constraints -/

/-- Order embedding of `Fin len` into the contiguous interval `[a, a + len)` inside `Fin N`. -/
private def finIntervalEmb (N a len : ℕ) (h : a + len ≤ N) : Fin len ↪o Fin N where
  toFun i := ⟨a + i.val, by omega⟩
  inj' i₁ i₂ heq := Fin.ext (Nat.add_left_cancel (congrArg Fin.val heq))
  map_rel_iff' := by
    intro i₁ i₂
    change a + i₁.val ≤ a + i₂.val ↔ i₁.val ≤ i₂.val
    omega

/-- The contiguous interval `[a, a + len)` as a `Finset (Fin N)`. -/
private def finInterval (N a len : ℕ) (h : a + len ≤ N) : Finset (Fin N) :=
  Finset.univ.map (finIntervalEmb N a len h).toEmbedding

private theorem mem_finInterval_iff (N a len : ℕ) (h : a + len ≤ N) (x : Fin N) :
    x ∈ finInterval N a len h ↔ a ≤ x.val ∧ x.val < a + len := by
  simp only [finInterval, Finset.mem_map, Finset.mem_univ, true_and,
    RelEmbedding.coe_toEmbedding]
  constructor
  · rintro ⟨i, rfl⟩
    change a ≤ a + i.val ∧ a + i.val < a + len
    omega
  · rintro ⟨hlo, hhi⟩
    refine ⟨⟨x.val - a, by omega⟩, Fin.ext ?_⟩
    change a + (x.val - a) = x.val
    omega

private theorem card_finInterval (N a len : ℕ) (h : a + len ≤ N) :
    (finInterval N a len h).card = len := by
  simp [finInterval]

/-- The row block $\hat{\mathcal{B}}_t \subseteq \mathrm{Fin}(\ell k)$ consisting of all rows of
$M_{\mathrm{dec}}$ coming from time slot $t \in \mathrm{Fin}\ \ell$. -/
noncomputable def rowBlock {n k ℓ : ℕ} (R : Fin ℓ → Finset (Fin n))
    (hsum : ∑ t : Fin ℓ, (R t).card = ℓ * k) (t : Fin ℓ) : Finset (Fin (ℓ * k)) :=
  Finset.univ.filter (fun row ↦ (windowRow R hsum row).1 = t)

@[simp]
theorem mem_rowBlock_iff {n k ℓ : ℕ} (R : Fin ℓ → Finset (Fin n))
    (hsum : ∑ t : Fin ℓ, (R t).card = ℓ * k) (t : Fin ℓ) (row : Fin (ℓ * k)) :
    row ∈ rowBlock R hsum t ↔ (windowRow R hsum row).1 = t := by
  simp [rowBlock]

/-- The thick column $\mathcal{A}_t \subseteq \mathrm{Fin}(\ell k)$ consisting of all columns of
$M_{\mathrm{dec}}$ belonging to time slot $t \in \mathrm{Fin}\ \ell$. -/
def colBlock (ℓ k : ℕ) (t : Fin ℓ) : Finset (Fin (ℓ * k)) :=
  Finset.univ.filter (fun col ↦ (windowCol col).1 = t)

@[simp]
theorem mem_colBlock_iff (ℓ k : ℕ) (t : Fin ℓ) (col : Fin (ℓ * k)) :
    col ∈ colBlock ℓ k t ↔ (windowCol col).1 = t := by
  simp [colBlock]

theorem windowCol_fst_lt_iff {ℓ k : ℕ} (col : Fin (ℓ * k)) (m : ℕ) :
    (windowCol col).1.val < m ↔ col.val < m * k := by
  have hcol_eq : finProdFinEquiv (windowCol col) = col := finProdFinEquiv_windowCol col
  have hval : col.val = (windowCol col).2.val + k * (windowCol col).1.val := by
    conv_lhs => rw [← hcol_eq]
    exact finProdFinEquiv_apply_val (windowCol col)
  have hj : (windowCol col).2.val < k := (windowCol col).2.isLt
  constructor
  · intro hlt
    have hle : (windowCol col).1.val + 1 ≤ m := hlt
    have hmul : ((windowCol col).1.val + 1) * k ≤ m * k := Nat.mul_le_mul_right k hle
    nlinarith
  · intro hlt
    by_contra hge
    have hle : m ≤ (windowCol col).1.val := by omega
    have hmul : m * k ≤ (windowCol col).1.val * k := Nat.mul_le_mul_right k hle
    nlinarith

/-- `colBlock ℓ k t` coincides with `thickCol ℓ k t` (`[t * k, (t + 1) * k)`). -/
theorem colBlock_eq_thickCol (ℓ k : ℕ) (t : Fin ℓ) : colBlock ℓ k t = thickCol ℓ k t := by
  ext col
  rw [mem_colBlock_iff, mem_thickCol_iff]
  have h1 := windowCol_fst_lt_iff col t.val
  have h2 := windowCol_fst_lt_iff col (t.val + 1)
  rw [Fin.ext_iff]
  omega

@[simp]
theorem card_colBlock (ℓ k : ℕ) (t : Fin ℓ) : (colBlock ℓ k t).card = k := by
  rw [colBlock_eq_thickCol, card_thickCol]

theorem windowCol_thickColEmb (ℓ k : ℕ) (t : Fin ℓ) (j : Fin k) :
    windowCol (thickColEmb ℓ k t j) = (t, j) := by
  have heq : thickColEmb ℓ k t j = finProdFinEquiv (t, j) := by
    rw [Fin.ext_iff, thickColEmb_val, finProdFinEquiv_apply_val]
    ring
  rw [heq, windowCol_finProdFinEquiv]

/-- The cumulative row offset $\sum_{s < m} |\mathcal{R}_s|$ preceding time slot $m$. -/
def rowOffset {n ℓ : ℕ} (R : Fin ℓ → Finset (Fin n)) (m : ℕ) : ℕ :=
  ∑ s : Fin ℓ, if s.val < m then (R s).card else 0

theorem rowOffset_def {n ℓ : ℕ} (R : Fin ℓ → Finset (Fin n)) (m : ℕ) :
    rowOffset R m = ∑ s : Fin ℓ, if s.val < m then (R s).card else 0 := by
  rfl

@[simp]
theorem rowOffset_zero {n ℓ : ℕ} (R : Fin ℓ → Finset (Fin n)) : rowOffset R 0 = 0 := by
  simp [rowOffset]

theorem rowOffset_succ {n ℓ : ℕ} (R : Fin ℓ → Finset (Fin n)) {m : ℕ} (hm : m < ℓ) :
    rowOffset R (m + 1) = rowOffset R m + (R ⟨m, hm⟩).card :=
  sum_fin_lt_succ (fun s ↦ (R s).card) hm

theorem rowOffset_le_sum {n k ℓ : ℕ} (R : Fin ℓ → Finset (Fin n))
    (hsum : ∑ t : Fin ℓ, (R t).card = ℓ * k) (m : ℕ) :
    rowOffset R m ≤ ℓ * k := by
  have h := sum_fin_lt_add_ge (fun s ↦ (R s).card) m
  rw [hsum] at h
  unfold rowOffset
  omega

theorem rowOffset_add_card_le {n k ℓ : ℕ} (R : Fin ℓ → Finset (Fin n))
    (hsum : ∑ t : Fin ℓ, (R t).card = ℓ * k) (t : Fin ℓ) :
    rowOffset R t.val + (R t).card ≤ ℓ * k := by
  rw [← rowOffset_succ R t.isLt]
  exact rowOffset_le_sum R hsum (t.val + 1)

theorem mem_rowBlock_iff_val {n k ℓ : ℕ} (R : Fin ℓ → Finset (Fin n))
    (hsum : ∑ t : Fin ℓ, (R t).card = ℓ * k) (t : Fin ℓ) (row : Fin (ℓ * k)) :
    row ∈ rowBlock R hsum t ↔
      rowOffset R t.val ≤ row.val ∧ row.val < rowOffset R t.val + (R t).card := by
  rw [mem_rowBlock_iff, Fin.ext_iff]
  have h1 := windowRow_fst_lt_iff R hsum row t.val
  have h2 := windowRow_fst_lt_iff R hsum row (t.val + 1)
  have h3 := rowOffset_succ R t.isLt
  have ht_eq : (⟨t.val, t.isLt⟩ : Fin ℓ) = t := Fin.ext rfl
  rw [ht_eq] at h3
  unfold rowOffset at h3 ⊢
  omega

private theorem rowBlock_eq_finInterval {n k ℓ : ℕ} (R : Fin ℓ → Finset (Fin n))
    (hsum : ∑ t : Fin ℓ, (R t).card = ℓ * k) (t : Fin ℓ) :
    rowBlock R hsum t =
      finInterval (ℓ * k) (rowOffset R t.val) (R t).card (rowOffset_add_card_le R hsum t) := by
  ext row
  rw [mem_rowBlock_iff_val, mem_finInterval_iff]

@[simp]
theorem card_rowBlock {n k ℓ : ℕ} (R : Fin ℓ → Finset (Fin n))
    (hsum : ∑ t : Fin ℓ, (R t).card = ℓ * k) (t : Fin ℓ) :
    (rowBlock R hsum t).card = (R t).card := by
  rw [rowBlock_eq_finInterval, card_finInterval]

theorem rowBlock_disjoint {n k ℓ : ℕ} (R : Fin ℓ → Finset (Fin n))
    (hsum : ∑ t : Fin ℓ, (R t).card = ℓ * k) {t₁ t₂ : Fin ℓ} (hne : t₁ ≠ t₂) :
    Disjoint (rowBlock R hsum t₁) (rowBlock R hsum t₂) := by
  rw [Finset.disjoint_left]
  intro row h1 h2
  rw [mem_rowBlock_iff] at h1 h2
  exact hne (h1.symm.trans h2)

/-- The number $r_\mu = (\mu + 1) k - \sum_{i=\ell-\mu+1}^\ell n_i$ of red rows from
$\hat{\mathcal{B}}_{\ell - \mu}$ selected in thick column $\ell - \mu$. -/
def redCount {n ℓ : ℕ} (k : ℕ) (R : Fin ℓ → Finset (Fin n)) (μ : ℕ) : ℕ :=
  (μ + 1) * k - ∑ t : Fin ℓ, if ℓ - μ ≤ t.val then (R t).card else 0

theorem redCount_def {n ℓ : ℕ} (k : ℕ) (R : Fin ℓ → Finset (Fin n)) (μ : ℕ) :
    redCount k R μ = (μ + 1) * k - ∑ t : Fin ℓ, if ℓ - μ ≤ t.val then (R t).card else 0 := by
  rfl

theorem redCount_zero {n ℓ : ℕ} (k : ℕ) (R : Fin ℓ → Finset (Fin n)) : redCount k R 0 = k := by
  unfold redCount
  have h0 : (∑ t : Fin ℓ, if ℓ - 0 ≤ t.val then (R t).card else 0) = 0 := by
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    have : ¬(ℓ ≤ t.val) := by omega
    simp [this]
  rw [h0]
  omega

/-- Bounds on $r_\mu = \mathrm{redCount}\ k\ R\ \mu$ for $\mu \in [1 : \ell - 1]$ in a unit-memory
worst-case window: $r_\mu \le k$, $r_\mu \le |\mathcal{R}_{\ell - 1 - \mu}|$,
$k - r_\mu \le |\mathcal{R}_{\ell - \mu}|$, and
$(\ell - 1 - \mu) k + r_\mu = \mathrm{rowOffset}\ R\ (\ell - \mu)$. -/
theorem IsUnitMemWorstCaseWindow.redCount_bounds {n k τ ℓ : ℕ}
    {R : Fin ℓ → Finset (Fin n)} (hw : IsUnitMemWorstCaseWindow n k τ ℓ R)
    {μ : ℕ} (hμ1 : 1 ≤ μ) (hμ2 : μ < ℓ) :
    redCount k R μ ≤ k ∧
      redCount k R μ ≤ (R ⟨ℓ - 1 - μ, by omega⟩).card ∧
      k - redCount k R μ ≤ (R ⟨ℓ - μ, by omega⟩).card ∧
      (ℓ - 1 - μ) * k + redCount k R μ = rowOffset R (ℓ - μ) := by
  rcases hw.suffix_sum_bounds hμ1 hμ2 with ⟨hsuf1, hsuf2⟩
  have hpart := sum_fin_lt_add_ge (fun t ↦ (R t).card) (ℓ - μ)
  rw [hw.sum_card_eq] at hpart
  have hpref_lo := (hw.prefix_bounds (ℓ - μ) (by omega) (by omega)).1
  have hmul : ℓ * k = (ℓ - 1 - μ) * k + (μ + 1) * k := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : μ + 1 ≤ ℓ), Nat.add_mul]
    have hsub : ℓ - (μ + 1) = ℓ - 1 - μ := by omega
    rw [hsub]
  have hmul' : (ℓ - μ - 1) * k = (ℓ - 1 - μ) * k := by congr 1; omega
  rw [hmul'] at hpref_lo
  have hsplit1 := sum_fin_ge_split (fun t ↦ (R t).card) (by omega : ℓ - μ < ℓ)
  have hsplit2 := sum_fin_ge_split (fun t ↦ (R t).card) (by omega : ℓ - 1 - μ < ℓ)
  have hidx2 : ℓ - 1 - μ + 1 = ℓ - μ := by omega
  rw [hidx2] at hsplit2
  have hμk : (μ + 1) * k = μ * k + k := by ring
  have hge_prev : (μ + 1) * k ≤ ∑ t : Fin ℓ, if ℓ - 1 - μ ≤ t.val then (R t).card else 0 := by
    have hpart2 := sum_fin_lt_add_ge (fun t ↦ (R t).card) (ℓ - 1 - μ)
    rw [hw.sum_card_eq] at hpart2
    by_cases h0 : ℓ - 1 - μ = 0
    · rw [h0] at hpart2 hmul ⊢
      have hlt0 : (∑ t : Fin ℓ, if t.val < 0 then (R t).card else 0) = 0 := by simp
      rw [hlt0] at hpart2
      omega
    · have hpref2 := (hw.prefix_bounds (ℓ - 1 - μ) (by omega) (by omega)).2
      omega
  unfold redCount rowOffset
  refine ⟨by omega, by omega, by omega, by omega⟩

theorem IsUnitMemWorstCaseWindow.redCount_lt {n k τ ℓ : ℕ}
    {R : Fin ℓ → Finset (Fin n)} (hw : IsUnitMemWorstCaseWindow n k τ ℓ R)
    {μ : ℕ} (hμ1 : 1 ≤ μ) (hμ2 : μ < ℓ) :
    redCount k R μ < k := by
  have hk_pref := (hw.prefix_bounds 1 le_rfl (by omega : 1 < ℓ)).2
  have hk : 0 < k := by omega
  rcases hw.suffix_sum_bounds hμ1 hμ2 with ⟨_, hsuf2⟩
  have hμk : (μ + 1) * k = μ * k + k := by ring
  unfold redCount
  omega

theorem unitMemMdec_slot_step_of_permSum_ne_bot {n k ℓ : ℕ}
    {M0 M1 : Matrix (Fin n) (Fin k) (WithBot ℕ)} {R : Fin ℓ → Finset (Fin n)}
    {hsum : ∑ t : Fin ℓ, (R t).card = ℓ * k} {σ : Equiv.Perm (Fin (ℓ * k))}
    (hσ : permSum (unitMemMdec M0 M1 R hsum) σ ≠ ⊥) (col : Fin (ℓ * k)) :
    (windowCol col).1.val = (windowRow R hsum (σ col)).1.val ∨
      (windowCol col).1.val + 1 = (windowRow R hsum (σ col)).1.val := by
  rw [permSum_def, sum_withBot_ne_bot_iff] at hσ
  have hne := hσ col (Finset.mem_univ col)
  simp only [unitMemMdec_apply, unitMemCheckM_prod_apply] at hne
  by_cases h0 : (windowCol col).1.val = (windowRow R hsum (σ col)).1.val
  · exact Or.inl h0
  · by_cases h1 : (windowCol col).1.val + 1 = (windowRow R hsum (σ col)).1.val
    · exact Or.inr h1
    · simp [h0, h1] at hne

/-- For any permutation $\sigma$ of $M_{\mathrm{dec}}$ with finite permutation sum
(including any dominant permutation $\sigma^*$), $\sigma$ maps the final thick column
$\mathcal{A}_\ell$ into $\hat{\mathcal{B}}_\ell$, with $|\sigma(\mathcal{A}_\ell) \cap
\hat{\mathcal{B}}_\ell| = k$. -/
theorem unitMemMdec_last_thickCol_counts {n k ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (M0 M1 : Matrix (Fin n) (Fin k) (WithBot ℕ)) (R : Fin ℓ → Finset (Fin n))
    (hsum : ∑ t : Fin ℓ, (R t).card = ℓ * k) (σ : Equiv.Perm (Fin (ℓ * k)))
    (hσ : permSum (unitMemMdec M0 M1 R hsum) σ ≠ ⊥) :
    let t_last : Fin ℓ := ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩
    (colBlock ℓ k t_last).image σ ⊆ rowBlock R hsum t_last ∧
      ((colBlock ℓ k t_last).image σ ∩ rowBlock R hsum t_last).card = k := by
  intro t_last
  have hsub : (colBlock ℓ k t_last).image σ ⊆ rowBlock R hsum t_last := by
    intro row hrow
    rcases Finset.mem_image.mp hrow with ⟨col, hcol, rfl⟩
    rw [mem_colBlock_iff] at hcol
    rw [mem_rowBlock_iff]
    have hstep := unitMemMdec_slot_step_of_permSum_ne_bot hσ col
    have hr := (windowRow R hsum (σ col)).1.isLt
    have hc : (windowCol col).1.val = ℓ - 1 := congrArg Fin.val hcol
    ext; dsimp [t_last]; omega
  refine ⟨hsub, ?_⟩
  rw [Finset.inter_eq_left.mpr hsub, Finset.card_image_of_injective _ σ.injective, card_colBlock]

/-- For any permutation $\sigma$ of $M_{\mathrm{dec}}$ with finite permutation sum
(including any dominant permutation $\sigma^*$) and any $\mu \in [1 : \ell - 1]$, $\sigma$ maps
thick column $\mathcal{A}_{\ell - \mu}$ into $\hat{\mathcal{B}}_{\ell - \mu} \cup
\hat{\mathcal{B}}_{\ell - \mu + 1}$, with $|\sigma(\mathcal{A}_{\ell - \mu}) \cap
\hat{\mathcal{B}}_{\ell - \mu}| = r_\mu$ and $|\sigma(\mathcal{A}_{\ell - \mu}) \cap
\hat{\mathcal{B}}_{\ell - \mu + 1}| = k - r_\mu$. -/
theorem unitMemMdec_thickCol_counts {n k τ ℓ : ℕ}
    (M0 M1 : Matrix (Fin n) (Fin k) (WithBot ℕ)) {R : Fin ℓ → Finset (Fin n)}
    (hw : IsUnitMemWorstCaseWindow n k τ ℓ R) (σ : Equiv.Perm (Fin (ℓ * k)))
    (hσ : permSum (unitMemMdec M0 M1 R hw.sum_card_eq) σ ≠ ⊥)
    {μ : ℕ} (hμ1 : 1 ≤ μ) (hμ2 : μ < ℓ) :
    let t : Fin ℓ := ⟨ℓ - 1 - μ, by omega⟩
    let t' : Fin ℓ := ⟨ℓ - μ, by omega⟩
    (colBlock ℓ k t).image σ ⊆ rowBlock R hw.sum_card_eq t ∪ rowBlock R hw.sum_card_eq t' ∧
      ((colBlock ℓ k t).image σ ∩ rowBlock R hw.sum_card_eq t).card = redCount k R μ ∧
      ((colBlock ℓ k t).image σ ∩ rowBlock R hw.sum_card_eq t').card = k - redCount k R μ := by
  intro t t'
  have hsum := hw.sum_card_eq
  have hsub : (colBlock ℓ k t).image σ ⊆ rowBlock R hsum t ∪ rowBlock R hsum t' := by
    intro row hrow
    rcases Finset.mem_image.mp hrow with ⟨col, hcol, rfl⟩
    rw [mem_colBlock_iff] at hcol
    rw [Finset.mem_union, mem_rowBlock_iff, mem_rowBlock_iff]
    have hstep := unitMemMdec_slot_step_of_permSum_ne_bot hσ col
    have hc : (windowCol col).1.val = ℓ - 1 - μ := congrArg Fin.val hcol
    rcases hstep with h0 | h1
    · left; ext; dsimp [t]; omega
    · right; ext; dsimp [t']; omega
  let rowPref : Finset (Fin (ℓ * k)) := finInterval (ℓ * k) 0 (rowOffset R (ℓ - μ)) (by
    simpa using rowOffset_le_sum R hsum (ℓ - μ))
  have hmem_rowPref : ∀ row : Fin (ℓ * k),
      row ∈ rowPref ↔ (windowRow R hsum row).1.val < ℓ - μ := by
    intro row
    rw [mem_finInterval_iff, windowRow_fst_lt_iff]
    unfold rowOffset
    omega
  let colPrev : Finset (Fin (ℓ * k)) := finInterval (ℓ * k) 0 ((ℓ - 1 - μ) * k) (by
    simpa using Nat.mul_le_mul_right k (by omega : ℓ - 1 - μ ≤ ℓ))
  have hmem_colPrev : ∀ col : Fin (ℓ * k),
      col ∈ colPrev ↔ (windowCol col).1.val < ℓ - 1 - μ := by
    intro col
    rw [mem_finInterval_iff, windowCol_fst_lt_iff]
    omega
  have hrowPref_union :
      rowPref = colPrev.image σ ∪ ((colBlock ℓ k t).image σ ∩ rowBlock R hsum t) := by
    ext row
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_image, hmem_rowPref, hmem_colPrev,
      mem_colBlock_iff, mem_rowBlock_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hstep := unitMemMdec_slot_step_of_permSum_ne_bot hσ (σ.symm row)
      rw [σ.apply_symm_apply] at hstep
      by_cases hlt : (windowCol (σ.symm row)).1.val < ℓ - 1 - μ
      · exact Or.inl ⟨σ.symm row, hlt, σ.apply_symm_apply row⟩
      · refine Or.inr ⟨⟨σ.symm row, Fin.ext (by dsimp [t]; omega), σ.apply_symm_apply row⟩,
          Fin.ext (by dsimp [t]; omega)⟩
    · rcases h with ⟨col, hcol, rfl⟩ | ⟨_, hrow⟩
      · have hstep := unitMemMdec_slot_step_of_permSum_ne_bot hσ col
        omega
      · rw [Fin.ext_iff] at hrow; dsimp [t] at hrow; omega
  have himg_disj :
      Disjoint (colPrev.image σ) ((colBlock ℓ k t).image σ ∩ rowBlock R hsum t) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨c1, hc1, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_inter.mp hx2).1 with ⟨c2, hc2, heq⟩
    rcases σ.injective heq with rfl
    rw [hmem_colPrev] at hc1
    rw [mem_colBlock_iff, Fin.ext_iff] at hc2
    dsimp [t] at hc2
    omega
  have hcard_rowPref : rowPref.card =
      (colPrev.image σ).card + ((colBlock ℓ k t).image σ ∩ rowBlock R hsum t).card := by
    conv_lhs => rw [hrowPref_union]
    exact Finset.card_union_of_disjoint himg_disj
  rw [Finset.card_image_of_injective _ σ.injective, card_finInterval, card_finInterval]
    at hcard_rowPref
  have hred_eq := (hw.redCount_bounds hμ1 hμ2).2.2.2
  have hcard_t : ((colBlock ℓ k t).image σ ∩ rowBlock R hsum t).card = redCount k R μ := by omega
  have hpart_t : (colBlock ℓ k t).image σ =
      ((colBlock ℓ k t).image σ ∩ rowBlock R hsum t) ∪
        ((colBlock ℓ k t).image σ ∩ rowBlock R hsum t') := by
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hsub]
  have hdisj_tt' : Disjoint ((colBlock ℓ k t).image σ ∩ rowBlock R hsum t)
      ((colBlock ℓ k t).image σ ∩ rowBlock R hsum t') := by
    refine Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right ?_
    refine rowBlock_disjoint R hsum ?_
    intro heq
    have : t.val = t'.val := congrArg Fin.val heq
    dsimp [t, t'] at this
    omega
  have hcard_union : ((colBlock ℓ k t).image σ).card =
      ((colBlock ℓ k t).image σ ∩ rowBlock R hsum t).card +
        ((colBlock ℓ k t).image σ ∩ rowBlock R hsum t').card := by
    conv_lhs => rw [hpart_t]
    exact Finset.card_union_of_disjoint hdisj_tt'
  rw [Finset.card_image_of_injective _ σ.injective, card_colBlock, hcard_t] at hcard_union
  exact ⟨hsub, hcard_t, by omega⟩

/-! ## Row-Order Helpers, Admissible Families, and Window Non-Collision -/

theorem windowRow_snd_lt_of_lt {n k ℓ : ℕ} (R : Fin ℓ → Finset (Fin n))
    (hsum : ∑ t : Fin ℓ, (R t).card = ℓ * k) {row₁ row₂ : Fin (ℓ * k)}
    (hs : (windowRow R hsum row₁).1 = (windowRow R hsum row₂).1) (hlt : row₁ < row₂) :
    (windowRow R hsum row₁).2 < (windowRow R hsum row₂).2 := by
  have hemb : (windowRowEmb R hsum row₁).val < (windowRowEmb R hsum row₂).val :=
    (windowRowEmb R hsum).strictMono hlt
  rw [← finProdFinEquiv_windowRow, ← finProdFinEquiv_windowRow] at hemb
  simp only [finProdFinEquiv_apply_val, hs] at hemb
  exact Nat.lt_of_add_lt_add_right hemb

theorem windowRow_snd_le_of_le {n k ℓ : ℕ} (R : Fin ℓ → Finset (Fin n))
    (hsum : ∑ t : Fin ℓ, (R t).card = ℓ * k) {row₁ row₂ : Fin (ℓ * k)}
    (hs : (windowRow R hsum row₁).1 = (windowRow R hsum row₂).1) (hle : row₁ ≤ row₂) :
    (windowRow R hsum row₁).2 ≤ (windowRow R hsum row₂).2 := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (windowRow_snd_lt_of_lt R hsum hs hlt)

theorem windowRow_snd_ne_of_ne {n k ℓ : ℕ} (R : Fin ℓ → Finset (Fin n))
    (hsum : ∑ t : Fin ℓ, (R t).card = ℓ * k) {row₁ row₂ : Fin (ℓ * k)}
    (hs : (windowRow R hsum row₁).1 = (windowRow R hsum row₂).1) (hne : row₁ ≠ row₂) :
    (windowRow R hsum row₁).2 ≠ (windowRow R hsum row₂).2 := by
  intro heq
  exact hne (windowRow_injective R hsum (Prod.ext hs heq))

/-- Admissible row-subset family $F_t$ for thick column $\mathcal{A}_t$ of $M_{\mathrm{dec}}$,
unified across $t \in \mathrm{Fin}\ \ell$ via $r_\mu = \mathrm{redCount}\ k\ R\ (\ell - 1 - t)$
and the boundary threshold $\mathrm{rowOffset}\ R\ (t + 1) = t k + r_\mu$. -/
def unitMemAdmissible {n k ℓ : ℕ} (R : Fin ℓ → Finset (Fin n))
    (hsum : ∑ t : Fin ℓ, (R t).card = ℓ * k) (t : Fin ℓ) : Set (Finset (Fin (ℓ * k))) :=
  {B : Finset (Fin (ℓ * k)) | B.card = k ∧
    (∀ row ∈ B, (windowRow R hsum row).1.val = t.val ∨
      (windowRow R hsum row).1.val = t.val + 1) ∧
    (B.filter (fun row : Fin (ℓ * k) ↦ row.val < rowOffset R (t.val + 1))).card =
      redCount k R (ℓ - 1 - t.val)}

@[simp]
theorem mem_unitMemAdmissible_iff {n k ℓ : ℕ} (R : Fin ℓ → Finset (Fin n))
    (hsum : ∑ t : Fin ℓ, (R t).card = ℓ * k) (t : Fin ℓ) (B : Finset (Fin (ℓ * k))) :
    B ∈ unitMemAdmissible R hsum t ↔
      B.card = k ∧
      (∀ row ∈ B, (windowRow R hsum row).1.val = t.val ∨
        (windowRow R hsum row).1.val = t.val + 1) ∧
      (B.filter (fun row : Fin (ℓ * k) ↦ row.val < rowOffset R (t.val + 1))).card =
        redCount k R (ℓ - 1 - t.val) :=
  Iff.rfl

theorem rowOffset_succ_eq_add_redCount {n k τ ℓ : ℕ} {R : Fin ℓ → Finset (Fin n)}
    (hw : IsUnitMemWorstCaseWindow n k τ ℓ R) (t : Fin ℓ) :
    redCount k R (ℓ - 1 - t.val) ≤ k ∧
      t.val * k + redCount k R (ℓ - 1 - t.val) = rowOffset R (t.val + 1) := by
  by_cases ht : t.val + 1 < ℓ
  · have hb := hw.redCount_bounds (by omega : 1 ≤ ℓ - 1 - t.val) (by omega : ℓ - 1 - t.val < ℓ)
    have h1 : ℓ - 1 - (ℓ - 1 - t.val) = t.val := by omega
    have h2 : ℓ - (ℓ - 1 - t.val) = t.val + 1 := by omega
    have hb4 := hb.2.2.2
    rw [h1, h2] at hb4
    exact ⟨hb.1, hb4⟩
  · have hμ0 : ℓ - 1 - t.val = 0 := by omega
    have htop : t.val + 1 = ℓ := by omega
    rw [hμ0, redCount_zero, htop]
    have hfull : rowOffset R ℓ = ℓ * k := by
      unfold rowOffset
      rw [sum_fin_lt_self, hw.sum_card_eq]
    have hmul : t.val * k + k = ℓ * k := by
      calc t.val * k + k = (t.val + 1) * k := by ring
      _ = ℓ * k := by rw [htop]
    rw [hfull, hmul]
    exact ⟨le_rfl, rfl⟩

theorem thickCol_mem_unitMemAdmissible {n k τ ℓ : ℕ} {R : Fin ℓ → Finset (Fin n)}
    (hw : IsUnitMemWorstCaseWindow n k τ ℓ R) (t : Fin ℓ) :
    thickCol ℓ k t ∈ unitMemAdmissible R hw.sum_card_eq t := by
  have hr := rowOffset_succ_eq_add_redCount hw t
  rw [mem_unitMemAdmissible_iff]
  refine ⟨card_thickCol ℓ k t, ?_, ?_⟩
  · intro row hrow
    have hband := windowCol_le_windowRow_and_sub_le_of_isWorstCaseWindow
      ((isUnitMemWorstCaseWindow_iff n k τ ℓ R).mp hw) row
    rw [← colBlock_eq_thickCol, mem_colBlock_iff] at hrow
    rw [hrow] at hband
    omega
  · have heq : (thickCol ℓ k t).filter (fun row ↦ row.val < rowOffset R (t.val + 1)) =
        finInterval (ℓ * k) (t.val * k) (redCount k R (ℓ - 1 - t.val)) (by
          have : (t.val + 1) * k ≤ ℓ * k := Nat.mul_le_mul_right k t.isLt
          rw [Nat.add_mul, Nat.one_mul] at this
          omega) := by
      ext row
      rw [Finset.mem_filter, mem_thickCol_iff, mem_finInterval_iff]
      have hmul : (t.val + 1) * k = t.val * k + k := by ring
      omega
    rw [heq, card_finInterval]

theorem image_mem_unitMemAdmissible_of_permSum_ne_bot {n k τ ℓ : ℕ}
    (M0 M1 : Matrix (Fin n) (Fin k) (WithBot ℕ)) {R : Fin ℓ → Finset (Fin n)}
    (hw : IsUnitMemWorstCaseWindow n k τ ℓ R) (σ : Equiv.Perm (Fin (ℓ * k)))
    (hσ : permSum (unitMemMdec M0 M1 R hw.sum_card_eq) σ ≠ ⊥) (t : Fin ℓ) :
    (thickCol ℓ k t).image σ ∈ unitMemAdmissible R hw.sum_card_eq t := by
  have hsum := hw.sum_card_eq
  have hcard : ((thickCol ℓ k t).image σ).card = k := by
    rw [Finset.card_image_of_injective _ σ.injective, card_thickCol]
  have hslot : ∀ row ∈ (thickCol ℓ k t).image σ,
      (windowRow R hsum row).1.val = t.val ∨ (windowRow R hsum row).1.val = t.val + 1 := by
    intro row hrow
    rcases Finset.mem_image.mp hrow with ⟨col, hcol, rfl⟩
    rw [← colBlock_eq_thickCol, mem_colBlock_iff] at hcol
    have hstep := unitMemMdec_slot_step_of_permSum_ne_bot hσ col
    rw [hcol] at hstep
    omega
  rw [mem_unitMemAdmissible_iff]
  refine ⟨hcard, hslot, ?_⟩
  have hfilter_eq :
      ((thickCol ℓ k t).image σ).filter (fun row ↦ row.val < rowOffset R (t.val + 1)) =
        (colBlock ℓ k t).image σ ∩ rowBlock R hsum t := by
    rw [colBlock_eq_thickCol]
    ext row
    rw [Finset.mem_filter, Finset.mem_inter, mem_rowBlock_iff_val, ← rowOffset_succ R t.isLt]
    refine ⟨fun ⟨himg, hlt⟩ ↦ ⟨himg, ?_, hlt⟩, fun ⟨himg, _, hlt⟩ ↦ ⟨himg, hlt⟩⟩
    rcases hslot row himg with h0 | h1
    · have hrow_blk : row ∈ rowBlock R hsum t := by
        rw [mem_rowBlock_iff]
        exact Fin.ext h0
      rw [mem_rowBlock_iff_val] at hrow_blk
      exact hrow_blk.1
    · have hge : ¬((windowRow R hsum row).1.val < t.val + 1) := by omega
      rw [windowRow_fst_lt_iff] at hge
      unfold rowOffset at hlt
      omega
  rw [hfilter_eq]
  by_cases ht : t.val + 1 < ℓ
  · have hcounts := unitMemMdec_thickCol_counts M0 M1 hw σ hσ
      (by omega : 1 ≤ ℓ - 1 - t.val) (by omega : ℓ - 1 - t.val < ℓ)
    have ht_eq : (⟨ℓ - 1 - (ℓ - 1 - t.val), by omega⟩ : Fin ℓ) = t := by
      ext; dsimp; omega
    dsimp at hcounts
    rw [ht_eq] at hcounts
    exact hcounts.2.1
  · have ht_eq : t = ⟨ℓ - 1, Nat.sub_lt hw.length_bounds.1 Nat.one_pos⟩ := by
      ext; dsimp; omega
    have hμ0 : ℓ - 1 - t.val = 0 := by omega
    rw [hμ0, redCount_zero, ht_eq]
    exact (unitMemMdec_last_thickCol_counts hw.length_bounds.1 M0 M1 R hsum σ hσ).2

/-- Window non-collision condition for `constrAM0` and `constrAM1`: for each thick column $t$
with $0 < r_\mu < k$, the first row $t k$ of $\mathcal{A}_t$ is not symbol $0$ of $M^{(0)}$ while
the last row $t k + k - 1$ of $\mathcal{A}_t$ is symbol $n - 1$ of $M^{(1)}$. -/
def UnitMemWindowNonCollision {n k τ ℓ : ℕ} {R : Fin ℓ → Finset (Fin n)}
    (hw : IsUnitMemWorstCaseWindow n k τ ℓ R) : Prop :=
  ∀ t : Fin ℓ,
    ¬ ∃ (hr0 : 0 < redCount k R (ℓ - 1 - t.val))
        (hrk : redCount k R (ℓ - 1 - t.val) < k),
      (windowRow R hw.sum_card_eq
        (thickColEmb ℓ k t ⟨0, Nat.lt_trans hr0 hrk⟩)).2.val = 0 ∧
      (windowRow R hw.sum_card_eq
        (thickColEmb ℓ k t ⟨k - 1, Nat.sub_lt (Nat.lt_trans hr0 hrk) Nat.one_pos⟩)).2.val =
          n - 1

theorem unitMemWindowNonCollision_iff {n k τ ℓ : ℕ} {R : Fin ℓ → Finset (Fin n)}
    (hw : IsUnitMemWorstCaseWindow n k τ ℓ R) :
    UnitMemWindowNonCollision hw ↔
      ∀ t : Fin ℓ,
        ¬ ∃ (hr0 : 0 < redCount k R (ℓ - 1 - t.val))
            (hrk : redCount k R (ℓ - 1 - t.val) < k),
          (windowRow R hw.sum_card_eq
            (thickColEmb ℓ k t ⟨0, Nat.lt_trans hr0 hrk⟩)).2.val = 0 ∧
          (windowRow R hw.sum_card_eq
            (thickColEmb ℓ k t ⟨k - 1, Nat.sub_lt (Nat.lt_trans hr0 hrk) Nat.one_pos⟩)).2.val =
              n - 1 :=
  Iff.rfl

/-- Sharp threshold for unconditional non-collision in Construction A: whenever $k \le 1$ or
$(\tau - 1)(n - k) < k$ (in particular whenever $\tau \le 1$, or e.g. $n = 4, k = 3, \tau = 2$),
`UnitMemWindowNonCollision` holds automatically for every unit-memory worst-case window. -/
theorem unitMemWindowNonCollision_of_gt_delay_slack {n k τ ℓ : ℕ}
    (hk : k ≤ 1 ∨ (τ - 1) * (n - k) < k) {R : Fin ℓ → Finset (Fin n)}
    (hw : IsUnitMemWorstCaseWindow n k τ ℓ R) :
    UnitMemWindowNonCollision hw := by
  rw [unitMemWindowNonCollision_iff]
  rintro t ⟨hr0, hrk, hrow0, hrow1⟩
  have hk2 : 2 ≤ k := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt hr0 hrk)
  have hslack : (τ - 1) * (n - k) < k := by
    rcases hk with hk1 | hslack
    · omega
    · exact hslack
  have ht_lt : t.val + 1 < ℓ := by
    by_contra hge
    have hμ0 : ℓ - 1 - t.val = 0 := by omega
    have hrk' : redCount k R 0 < k := by rw [← hμ0]; exact hrk
    rw [redCount_zero] at hrk'
    exact Nat.lt_irrefl k hrk'
  have hoff_t := rowOffset_succ_eq_add_redCount hw t
  have hsum := hw.sum_card_eq
  let rowFirst : Fin (ℓ * k) := thickColEmb ℓ k t ⟨0, Nat.lt_trans hr0 hrk⟩
  let rowLast : Fin (ℓ * k) :=
    thickColEmb ℓ k t ⟨k - 1, Nat.sub_lt (Nat.lt_trans hr0 hrk) Nat.one_pos⟩
  have hrowFirst_val : rowFirst.val = t.val * k := by
    dsimp [rowFirst]
    rw [thickColEmb_val, Nat.add_zero]
  have hrowLast_val : rowLast.val = t.val * k + (k - 1) := by
    dsimp [rowLast]
    rw [thickColEmb_val]
  have ht0 : t.val = 0 := by
    by_contra hne0
    have ht1 : 1 ≤ t.val := by omega
    have hpref_lt : rowOffset R t.val < t.val * k := by
      rw [rowOffset_def]
      exact (hw.prefix_bounds t.val ht1 t.isLt).2
    let rowPrev : Fin (ℓ * k) := ⟨rowOffset R t.val, by
      have := rowFirst.isLt
      omega⟩
    have hslot_prev : (windowRow R hsum rowPrev).1 = t := by
      rw [← mem_rowBlock_iff, mem_rowBlock_iff_val]
      have hsucc := rowOffset_succ R t.isLt
      have ht_eq : (⟨t.val, t.isLt⟩ : Fin ℓ) = t := Fin.ext rfl
      rw [ht_eq] at hsucc
      change rowOffset R t.val ≤ rowOffset R t.val ∧
        rowOffset R t.val < rowOffset R t.val + (R t).card
      omega
    have hslot_first : (windowRow R hsum rowFirst).1 = t := by
      rw [← mem_rowBlock_iff, mem_rowBlock_iff_val]
      have hsucc := rowOffset_succ R t.isLt
      have ht_eq : (⟨t.val, t.isLt⟩ : Fin ℓ) = t := Fin.ext rfl
      rw [ht_eq] at hsucc
      omega
    have hlt_prev : rowPrev < rowFirst := by
      change rowOffset R t.val < rowFirst.val
      omega
    have hsnd_lt := windowRow_snd_lt_of_lt R hsum (hslot_prev.trans hslot_first.symm) hlt_prev
    have hpos_val : 0 < (windowRow R hsum rowFirst).2.val :=
      lt_of_le_of_lt (Nat.zero_le _) hsnd_lt
    change (windowRow R hsum rowFirst).2.val = 0 at hrow0
    omega
  have h1lt : 1 < ℓ := by omega
  have hr_eq_off1 : redCount k R (ℓ - 1 - t.val) = rowOffset R 1 := by
    have h2 := hoff_t.2
    rw [ht0, Nat.zero_mul, Nat.zero_add, Nat.zero_add] at h2
    rw [ht0]
    exact h2
  have hoff1 : rowOffset R 1 = (R ⟨0, hw.length_bounds.1⟩).card := by
    have h := rowOffset_succ R hw.length_bounds.1
    simpa [rowOffset_zero] using h
  have hoff2 : rowOffset R 2 =
      (R ⟨0, hw.length_bounds.1⟩).card + (R ⟨1, h1lt⟩).card := by
    have h := rowOffset_succ R h1lt
    rw [hoff1] at h
    exact h
  have hle_off2 : k ≤ rowOffset R 2 := by
    rw [hoff2]
    exact hw.le_card_add_card_succ h1lt
  have hrowLast_val0 : rowLast.val = k - 1 := by
    rw [hrowLast_val, ht0, Nat.zero_mul, Nat.zero_add]
  have hslot_last : (windowRow R hsum rowLast).1 = ⟨1, h1lt⟩ := by
    rw [← mem_rowBlock_iff, mem_rowBlock_iff_val]
    have h := rowOffset_succ R h1lt
    change rowOffset R 2 = rowOffset R 1 + (R ⟨1, h1lt⟩).card at h
    change rowOffset R 1 ≤ rowLast.val ∧ rowLast.val < rowOffset R 1 + (R ⟨1, h1lt⟩).card
    omega
  have hoff2_eq : rowOffset R 2 = k := by
    by_contra hne_off2
    have hlt_off2 : k < rowOffset R 2 := by omega
    have hk_lt_len : k < ℓ * k := by
      have : 2 * k ≤ ℓ * k := Nat.mul_le_mul_right k h1lt
      omega
    let rowNext : Fin (ℓ * k) := ⟨k, hk_lt_len⟩
    have hslot_next : (windowRow R hsum rowNext).1 = ⟨1, h1lt⟩ := by
      rw [← mem_rowBlock_iff, mem_rowBlock_iff_val]
      have h := rowOffset_succ R h1lt
      change rowOffset R 1 ≤ k ∧ k < rowOffset R 1 + (R ⟨1, h1lt⟩).card
      omega
    have hlt_next : rowLast < rowNext := by
      change rowLast.val < k
      omega
    have hsnd_lt := windowRow_snd_lt_of_lt R hsum (hslot_last.trans hslot_next.symm) hlt_next
    have hlt_n : (windowRow R hsum rowNext).2.val < n :=
      (windowRow R hsum rowNext).2.isLt
    change (windowRow R hsum rowLast).2.val < (windowRow R hsum rowNext).2.val at hsnd_lt
    change (windowRow R hsum rowLast).2.val = n - 1 at hrow1
    omega
  have h3ℓ : 3 ≤ ℓ := by
    by_contra hlt3
    have hℓ2 : ℓ = 2 := by omega
    have hfull2 : rowOffset R 2 = 2 * k := by
      unfold rowOffset
      rw [← hℓ2, sum_fin_lt_self, hsum, hℓ2]
    omega
  have hle_n : k ≤ n := by
    have hsum_le : ∑ s : Fin ℓ, (R s).card ≤ ∑ _s : Fin ℓ, n :=
      Finset.sum_le_sum fun s _ ↦ by
        simpa [Fintype.card_fin] using (R s).card_le_univ
    rw [hsum, Finset.sum_const, Finset.card_fin, smul_eq_mul] at hsum_le
    exact Nat.le_of_mul_le_mul_left hsum_le hw.length_bounds.1
  have hpart := sum_fin_lt_add_ge (fun s : Fin ℓ ↦ (R s).card) 2
  rw [hsum] at hpart
  have hsuf_le : (∑ s : Fin ℓ, if 2 ≤ s.val then (R s).card else 0) ≤ (ℓ - 2) * n := by
    have h1 : (∑ s : Fin ℓ, if 2 ≤ s.val then (R s).card else 0) ≤
        ∑ s : Fin ℓ, if 2 ≤ s.val then n else 0 := by
      refine Finset.sum_le_sum fun s _ ↦ ?_
      split_ifs
      · simpa [Fintype.card_fin] using (R s).card_le_univ
      · exact le_rfl
    have h2 : (∑ s : Fin ℓ, if 2 ≤ s.val then n else 0) = (ℓ - 2) * n := by
      have hp := sum_fin_lt_add_ge (fun _ : Fin ℓ ↦ n) 2
      have h01 : (∑ s : Fin ℓ, if s.val < 2 then n else 0) = 2 * n := by
        rw [sum_fin_lt_succ _ (by omega : 1 < ℓ), sum_fin_lt_succ _ (by omega : 0 < ℓ)]
        have hlt0 : (∑ s : Fin ℓ, if s.val < 0 then n else 0) = 0 := by simp
        rw [hlt0]
        ring
      have hall : (∑ _s : Fin ℓ, n) = ℓ * n := by simp
      rw [h01, hall] at hp
      have hmul_sub : ℓ * n = 2 * n + (ℓ - 2) * n := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 2 ≤ ℓ), Nat.add_mul, Nat.add_comm]
      omega
    exact le_trans h1 (le_of_eq h2)
  have hrowOff2 : (∑ s : Fin ℓ, if s.val < 2 then (R s).card else 0) = k := by
    simpa [rowOffset_def] using hoff2_eq
  rw [hrowOff2] at hpart
  have hmul_k : ℓ * k = (ℓ - 2) * k + 2 * k := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 2 ≤ ℓ), Nat.add_mul]
  have hmul_nk : (ℓ - 2) * (n - k) + (ℓ - 2) * k = (ℓ - 2) * n := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hle_n]
  have hk_le_slack : k ≤ (ℓ - 2) * (n - k) := by omega
  have hℓτ : ℓ - 2 ≤ τ - 1 := by
    have := hw.length_bounds.2
    omega
  have hmono : (ℓ - 2) * (n - k) ≤ (τ - 1) * (n - k) := Nat.mul_le_mul_right (n - k) hℓτ
  omega

/-- When $k \le 1$, `UnitMemWindowNonCollision` holds unconditionally for every unit-memory
worst-case window because $0 < r_\mu < k$ is impossible. -/
theorem unitMemWindowNonCollision_of_k_le_one {n k τ ℓ : ℕ} (hk : k ≤ 1)
    {R : Fin ℓ → Finset (Fin n)} (hw : IsUnitMemWorstCaseWindow n k τ ℓ R) :
    UnitMemWindowNonCollision hw :=
  unitMemWindowNonCollision_of_gt_delay_slack (Or.inl hk) hw

/-- When $\tau \le 1$, `UnitMemWindowNonCollision` holds unconditionally for every unit-memory
worst-case window because $(\tau - 1)(n - k) = 0$. -/
theorem unitMemWindowNonCollision_of_tau_le_one {n k τ ℓ : ℕ} (hτ : τ ≤ 1)
    {R : Fin ℓ → Finset (Fin n)} (hw : IsUnitMemWorstCaseWindow n k τ ℓ R) :
    UnitMemWindowNonCollision hw := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · exact unitMemWindowNonCollision_of_k_le_one (by omega) hw
  · refine unitMemWindowNonCollision_of_gt_delay_slack (Or.inr ?_) hw
    have hτ0 : τ - 1 = 0 := by omega
    rw [hτ0, Nat.zero_mul]
    exact hk0

/-- When $\tau = 0$, `UnitMemWindowNonCollision` holds unconditionally for every unit-memory
worst-case window. -/
theorem unitMemWindowNonCollision_of_tau_eq_zero {n k ℓ : ℕ} {R : Fin ℓ → Finset (Fin n)}
    (hw : IsUnitMemWorstCaseWindow n k 0 ℓ R) :
    UnitMemWindowNonCollision hw :=
  unitMemWindowNonCollision_of_tau_le_one (Nat.zero_le 1) hw

end Papers.arxiv_2305_06303
