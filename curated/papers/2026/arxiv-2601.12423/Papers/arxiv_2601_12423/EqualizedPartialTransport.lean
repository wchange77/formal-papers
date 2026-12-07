module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Antonin Clerc, Michael Quellmalz, Moritz Piening, Philipp Flotho, Gregor Kornhardt, and Gabriele
Steidl, "HOT-POT: Optimal Transport for Sparse Stereo Matching", arXiv:2601.12423 (v2),
https://arxiv.org/abs/2601.12423, published in Journal of Mathematical Imaging and Vision 68(6),
pages 951-976, 2026, https://doi.org/10.1007/s10851-026-01336-3. Original paper copyright (c) 2026
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2601_12423.Defs
public import Papers.arxiv_2601_12423.PointOptimalTransport

/-!
# Equalized-Marginal Partial Optimal Transport and Partial-Permutation Attainment

Equalized-marginal partial optimal transport (Bai et al., Theorem 4.1; Section 3.1, lines 854–855
of Clerc, Quellmalz, Piening, Flotho, Kornhardt, and Steidl, *HOT-POT: Optimal Transport for Sparse
Stereo Matching*, `arXiv:2601.12423v2`) in `namespace Papers.arxiv_2601_12423`:

- `IsEqPartialTransportPlan` and `eqPotCost`: equalized-marginal partial transport plans with row
  and column upper bounds $\frac{1}{\max\{N, M\}}$, polytope compactness and convexity
  (`convex_setOf_isEqPartialTransportPlan`), attainment for
  $0 \le m \le \frac{\min\{N, M\}}{\max\{N, M\}}$, cost bounds, and specialization to `otCost`
  when $N = M$ and $m = 1$.
- `IsPartialPermMatrix` and `exists_partialPerm_eqPotCost_eq`: binary partial-permutation matrices
  and partial-permutation attainment at $m = \frac{\min\{N, M\}}{\max\{N, M\}}$ via
  Birkhoff–von Neumann decomposition of a doubly stochastic extension.
-/

public section

noncomputable section

namespace Papers.arxiv_2601_12423

open Matrix

/-! ### 1. Equalized-Marginal Partial Transport Plans and Cost -/

/-- Equalized-marginal partial transport plan with row and column marginal upper bounds
$\frac{1}{\max\{N, M\}}$ (the formulation of Bai et al., Theorem 4.1). -/
def IsEqPartialTransportPlan (N M : ℕ) (m : ℝ) (P : Matrix (Fin N) (Fin M) ℝ) : Prop :=
  (∀ i j, 0 ≤ P i j) ∧ (∑ i : Fin N, ∑ j : Fin M, P i j = m) ∧
    (∀ i, ∑ j : Fin M, P i j ≤ ((max N M : ℕ) : ℝ)⁻¹) ∧
    (∀ j, ∑ i : Fin N, P i j ≤ ((max N M : ℕ) : ℝ)⁻¹)

/-- Characterization of `IsEqPartialTransportPlan` by entrywise nonnegativity, total mass `m`,
and equalized marginal upper bounds $\frac{1}{\max\{N, M\}}$. -/
theorem isEqPartialTransportPlan_iff (N M : ℕ) (m : ℝ) (P : Matrix (Fin N) (Fin M) ℝ) :
    IsEqPartialTransportPlan N M m P ↔
      (∀ i j, 0 ≤ P i j) ∧ (∑ i : Fin N, ∑ j : Fin M, P i j = m) ∧
        (∀ i, ∑ j : Fin M, P i j ≤ ((max N M : ℕ) : ℝ)⁻¹) ∧
        (∀ j, ∑ i : Fin N, P i j ≤ ((max N M : ℕ) : ℝ)⁻¹) :=
  Iff.rfl

/-- Equalized-marginal partial optimal transport cost `eqPotCost c m X Y`. -/
def eqPotCost {N M : ℕ} {α β : Type*} (c : α → β → ℝ) (m : ℝ)
    (X : Fin N → α) (Y : Fin M → β) : ℝ :=
  sInf (transportCost c X Y '' {P | IsEqPartialTransportPlan N M m P})

/-- Definitional unfolding of `eqPotCost`. -/
theorem eqPotCost_def {N M : ℕ} {α β : Type*} (c : α → β → ℝ) (m : ℝ)
    (X : Fin N → α) (Y : Fin M → β) :
    eqPotCost c m X Y = sInf (transportCost c X Y '' {P | IsEqPartialTransportPlan N M m P}) := by
  unfold eqPotCost; rfl

/-- Any equalized-marginal partial transport plan has nonnegative total mass `0 ≤ m`. -/
theorem IsEqPartialTransportPlan.nonneg_mass {N M : ℕ} {m : ℝ} {P : Matrix (Fin N) (Fin M) ℝ}
    (hP : IsEqPartialTransportPlan N M m P) : 0 ≤ m := by
  rw [← hP.2.1]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hP.1 i j

/-- Any equalized-marginal partial transport plan satisfies
$m \le \frac{\min\{N, M\}}{\max\{N, M\}}$. -/
theorem IsEqPartialTransportPlan.mass_le_min_div_max {N M : ℕ} {m : ℝ}
    {P : Matrix (Fin N) (Fin M) ℝ} (hP : IsEqPartialTransportPlan N M m P) :
    m ≤ ((min N M : ℕ) : ℝ) / ((max N M : ℕ) : ℝ) := by
  have hm_row : m ≤ (N : ℝ) / ((max N M : ℕ) : ℝ) := by
    calc m = ∑ i : Fin N, ∑ j : Fin M, P i j := hP.2.1.symm
      _ ≤ ∑ _ : Fin N, ((max N M : ℕ) : ℝ)⁻¹ := Finset.sum_le_sum fun i _ ↦ hP.2.2.1 i
      _ = (N : ℝ) / ((max N M : ℕ) : ℝ) := by
          simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  have hm_col : m ≤ (M : ℝ) / ((max N M : ℕ) : ℝ) := by
    calc m = ∑ j : Fin M, ∑ i : Fin N, P i j := by rw [Finset.sum_comm, hP.2.1]
      _ ≤ ∑ _ : Fin M, ((max N M : ℕ) : ℝ)⁻¹ := Finset.sum_le_sum fun j _ ↦ hP.2.2.2 j
      _ = (M : ℝ) / ((max N M : ℕ) : ℝ) := by
          simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  rcases le_total N M with hNM | hMN
  · simpa [Nat.min_eq_left hNM] using hm_row
  · simpa [Nat.min_eq_right hMN] using hm_col

/-- For $N, M \ge 1$, every equalized-marginal partial transport plan is also a feasible
partial transport plan (`IsPartialTransportPlan`). -/
theorem isPartialTransportPlan_of_isEqPartialTransportPlan {N M : ℕ} [NeZero N] [NeZero M]
    {m : ℝ} {P : Matrix (Fin N) (Fin M) ℝ} (hP : IsEqPartialTransportPlan N M m P) :
    IsPartialTransportPlan N M m P := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.2 (NeZero.pos M)
  rw [isPartialTransportPlan_iff]
  refine ⟨hP.1, hP.2.1, fun i ↦ (hP.2.2.1 i).trans ?_, fun j ↦ (hP.2.2.2 j).trans ?_⟩
  · exact inv_anti₀ hNpos (Nat.cast_le.2 (le_max_left N M))
  · exact inv_anti₀ hMpos (Nat.cast_le.2 (le_max_right N M))

/-- For $N, M \ge 1$ and $0 \le m \le \frac{\min\{N, M\}}{\max\{N, M\}}$, `scaledUniformPlan N M m`
is a feasible equalized-marginal partial transport plan. -/
theorem isEqPartialTransportPlan_scaledUniformPlan (N M : ℕ) [NeZero N] [NeZero M]
    {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ ((min N M : ℕ) : ℝ) / ((max N M : ℕ) : ℝ)) :
    IsEqPartialTransportPlan N M m (scaledUniformPlan N M m) := by
  have hKpos : (0 : ℝ) < ((max N M : ℕ) : ℝ) :=
    Nat.cast_pos.2 (lt_of_lt_of_le (NeZero.pos N) (le_max_left N M))
  have hm_le_one : m ≤ 1 := hm1.trans <| (div_le_one hKpos).2 <|
    Nat.cast_le.2 ((min_le_left N M).trans (le_max_left N M))
  have hpart := (isPartialTransportPlan_iff N M m (scaledUniformPlan N M m)).1
    (isPartialTransportPlan_scaledUniformPlan N M hm0 hm_le_one)
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  refine ⟨hpart.1, hpart.2.1, fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [scaledUniformPlan_row_sum]
    calc m * (N : ℝ)⁻¹
        ≤ (((min N M : ℕ) : ℝ) / ((max N M : ℕ) : ℝ)) * (N : ℝ)⁻¹ := by gcongr
      _ ≤ ((N : ℝ) / ((max N M : ℕ) : ℝ)) * (N : ℝ)⁻¹ := by
          gcongr; exact Nat.cast_le.2 (min_le_left N M)
      _ = ((max N M : ℕ) : ℝ)⁻¹ := by
          rw [div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hN, one_mul]
  · rw [scaledUniformPlan_col_sum]
    calc m * (M : ℝ)⁻¹
        ≤ (((min N M : ℕ) : ℝ) / ((max N M : ℕ) : ℝ)) * (M : ℝ)⁻¹ := by gcongr
      _ ≤ ((M : ℝ) / ((max N M : ℕ) : ℝ)) * (M : ℝ)⁻¹ := by
          gcongr; exact Nat.cast_le.2 (min_le_right N M)
      _ = ((max N M : ℕ) : ℝ)⁻¹ := by
          rw [div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hM, one_mul]

/-- Compactness of the equalized-marginal transportation polytope
`{W | IsEqPartialTransportPlan N M m (Matrix.of W)}`. -/
theorem isCompact_setOf_isEqPartialTransportPlan (N M : ℕ) (m : ℝ) :
    IsCompact {W : Fin N → Fin M → ℝ | IsEqPartialTransportPlan N M m (Matrix.of W)} := by
  have hentry : ∀ i j, Continuous fun W : Fin N → Fin M → ℝ ↦ W i j :=
    fun i j ↦ (continuous_apply j).comp (continuous_apply i)
  have hclosed :
      IsClosed {W : Fin N → Fin M → ℝ | IsEqPartialTransportPlan N M m (Matrix.of W)} := by
    rw [show {W : Fin N → Fin M → ℝ | IsEqPartialTransportPlan N M m (Matrix.of W)} =
        (⋂ i, ⋂ j, {W | 0 ≤ W i j}) ∩ ({W | ∑ i, ∑ j, W i j = m} ∩
          ((⋂ i, {W | ∑ j, W i j ≤ ((max N M : ℕ) : ℝ)⁻¹}) ∩
            (⋂ j, {W | ∑ i, W i j ≤ ((max N M : ℕ) : ℝ)⁻¹}))) by
      ext; simp [IsEqPartialTransportPlan]]
    exact (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
        isClosed_le continuous_const (hentry i j)).inter
      ((isClosed_eq (continuous_finsetSum Finset.univ fun i _ ↦
          continuous_finsetSum Finset.univ fun j _ ↦ hentry i j) continuous_const).inter
        ((isClosed_iInter fun i ↦ isClosed_le (continuous_finsetSum Finset.univ fun j _ ↦
            hentry i j) continuous_const).inter
          (isClosed_iInter fun j ↦ isClosed_le (continuous_finsetSum Finset.univ fun i _ ↦
            hentry i j) continuous_const)))
  exact (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦
      isCompact_Icc (a := (0 : ℝ)) (b := ((max N M : ℕ) : ℝ)⁻¹)).of_isClosed_subset hclosed
    fun W hW i _ j _ ↦ ⟨hW.1 i j,
      (Finset.single_le_sum (fun j' _ ↦ hW.1 i j') (Finset.mem_univ j)).trans (hW.2.2.1 i)⟩

/-- Convexity of the equalized-marginal partial transportation polytope. -/
theorem convex_setOf_isEqPartialTransportPlan (N M : ℕ) (m : ℝ) :
    Convex ℝ {P : Matrix (Fin N) (Fin M) ℝ | IsEqPartialTransportPlan N M m P} := by
  refine convex_iff_forall_pos.2 fun P hP Q hQ a b ha hb hab ↦ ?_
  rw [Set.mem_ofPred_eq, isEqPartialTransportPlan_iff] at hP hQ ⊢
  refine ⟨fun i j ↦ ?_, ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha.le (hP.1 i j)) (mul_nonneg hb.le (hQ.1 i j))
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hP.2.1, hQ.2.1, ← add_mul, hab, one_mul]
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    calc a * ∑ j : Fin M, P i j + b * ∑ j : Fin M, Q i j
        ≤ a * ((max N M : ℕ) : ℝ)⁻¹ + b * ((max N M : ℕ) : ℝ)⁻¹ :=
          add_le_add (mul_le_mul_of_nonneg_left (hP.2.2.1 i) ha.le)
            (mul_le_mul_of_nonneg_left (hQ.2.2.1 i) hb.le)
      _ = ((max N M : ℕ) : ℝ)⁻¹ := by rw [← add_mul, hab, one_mul]
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    calc a * ∑ i : Fin N, P i j + b * ∑ i : Fin N, Q i j
        ≤ a * ((max N M : ℕ) : ℝ)⁻¹ + b * ((max N M : ℕ) : ℝ)⁻¹ :=
          add_le_add (mul_le_mul_of_nonneg_left (hP.2.2.2 j) ha.le)
            (mul_le_mul_of_nonneg_left (hQ.2.2.2 j) hb.le)
      _ = ((max N M : ℕ) : ℝ)⁻¹ := by rw [← add_mul, hab, one_mul]

private theorem exists_isMin_transportCost_of_compact {N M : ℕ} {α β : Type*}
    {Q : Matrix (Fin N) (Fin M) ℝ → Prop}
    (hS : IsCompact {W : Fin N → Fin M → ℝ | Q (Matrix.of W)})
    (hne : ∃ P, Q P) (c : α → β → ℝ) (X : Fin N → α) (Y : Fin M → β) :
    ∃ P₀, Q P₀ ∧ sInf (transportCost c X Y '' {P | Q P}) = transportCost c X Y P₀ ∧
      ∀ P, Q P → sInf (transportCost c X Y '' {P | Q P}) ≤ transportCost c X Y P := by
  obtain ⟨P₁, hP₁⟩ := hne
  have hf : Continuous fun W : Fin N → Fin M → ℝ ↦ transportCost c X Y (Matrix.of W) := by
    simp_rw [transportCost_def]
    exact continuous_finsetSum Finset.univ fun _ _ ↦ continuous_finsetSum Finset.univ fun _ _ ↦
      continuous_const.mul ((continuous_apply _).comp (continuous_apply _))
  obtain ⟨W₀, hW₀, hmin⟩ := hS.exists_isMinOn ⟨fun i j ↦ P₁ i j, hP₁⟩ hf.continuousOn
  have himg : transportCost c X Y '' {P | Q P} =
      (fun W : Fin N → Fin M → ℝ ↦ transportCost c X Y (Matrix.of W)) '' {W | Q (Matrix.of W)} :=
    Set.ext fun _ ↦ ⟨by rintro ⟨P, hP, rfl⟩; exact ⟨fun i j ↦ P i j, hP, rfl⟩,
      by rintro ⟨W, hW, rfl⟩; exact ⟨Matrix.of W, hW, rfl⟩⟩
  have hle : ∀ W, Q (Matrix.of W) →
      transportCost c X Y (Matrix.of W₀) ≤ transportCost c X Y (Matrix.of W) :=
    fun _ hW ↦ isMinOn_iff.1 hmin _ hW
  have heq : sInf (transportCost c X Y '' {P | Q P}) = transportCost c X Y (Matrix.of W₀) := by
    rw [himg]
    exact le_antisymm (csInf_le ⟨_, by rintro _ ⟨W, hW, rfl⟩; exact hle W hW⟩ ⟨W₀, hW₀, rfl⟩)
      (le_csInf ⟨_, W₀, hW₀, rfl⟩ (by rintro _ ⟨W, hW, rfl⟩; exact hle W hW))
  exact ⟨Matrix.of W₀, hW₀, heq, fun P hP ↦ heq ▸ hle (fun i j ↦ P i j) hP⟩

/-- Attainment of `eqPotCost`: for $N, M \ge 1$ and $0 \le m \le \frac{\min\{N, M\}}{\max\{N, M\}}$,
there exists a feasible equalized-marginal partial transport plan attaining `eqPotCost c m X Y`. -/
theorem exists_isEqPartialTransportPlan_eqPotCost_eq {N M : ℕ} [NeZero N] [NeZero M]
    {α β : Type*} (c : α → β → ℝ) {m : ℝ} (hm0 : 0 ≤ m)
    (hm1 : m ≤ ((min N M : ℕ) : ℝ) / ((max N M : ℕ) : ℝ))
    (X : Fin N → α) (Y : Fin M → β) :
    ∃ P : Matrix (Fin N) (Fin M) ℝ,
      IsEqPartialTransportPlan N M m P ∧ eqPotCost c m X Y = transportCost c X Y P :=
  let ⟨P, hP, heq, _⟩ := exists_isMin_transportCost_of_compact
    (isCompact_setOf_isEqPartialTransportPlan N M m)
    ⟨scaledUniformPlan N M m, isEqPartialTransportPlan_scaledUniformPlan N M hm0 hm1⟩ c X Y
  ⟨P, hP, heq⟩

/-- Any feasible equalized-marginal partial transport plan bounds `eqPotCost c m X Y` from above. -/
theorem eqPotCost_le_of_isEqPartialTransportPlan {N M : ℕ} {α β : Type*}
    (c : α → β → ℝ) {m : ℝ} (X : Fin N → α) (Y : Fin M → β)
    {P : Matrix (Fin N) (Fin M) ℝ} (hP : IsEqPartialTransportPlan N M m P) :
    eqPotCost c m X Y ≤ transportCost c X Y P :=
  (exists_isMin_transportCost_of_compact (isCompact_setOf_isEqPartialTransportPlan N M m)
    ⟨P, hP⟩ c X Y).choose_spec.2.2 P hP

/-- Lower bound on `eqPotCost c m X Y` from a uniform lower bound over all equalized-marginal
partial transport plans. -/
theorem le_eqPotCost {N M : ℕ} [NeZero N] [NeZero M] {α β : Type*}
    {c : α → β → ℝ} {m : ℝ} (hm0 : 0 ≤ m)
    (hm1 : m ≤ ((min N M : ℕ) : ℝ) / ((max N M : ℕ) : ℝ))
    {X : Fin N → α} {Y : Fin M → β} {r : ℝ}
    (hr : ∀ P : Matrix (Fin N) (Fin M) ℝ, IsEqPartialTransportPlan N M m P →
      r ≤ transportCost c X Y P) :
    r ≤ eqPotCost c m X Y :=
  le_csInf ⟨_, scaledUniformPlan N M m, isEqPartialTransportPlan_scaledUniformPlan N M hm0 hm1, rfl⟩
    (by rintro _ ⟨P, hP, rfl⟩; exact hr P hP)

/-- Nonnegativity of `eqPotCost c m X Y` for nonnegative costs. -/
theorem eqPotCost_nonneg {N M : ℕ} [NeZero N] [NeZero M] {α β : Type*}
    {c : α → β → ℝ} (hc : ∀ a b, 0 ≤ c a b) {m : ℝ} (hm0 : 0 ≤ m)
    (hm1 : m ≤ ((min N M : ℕ) : ℝ) / ((max N M : ℕ) : ℝ))
    (X : Fin N → α) (Y : Fin M → β) :
    0 ≤ eqPotCost c m X Y :=
  le_eqPotCost hm0 hm1 fun P hP ↦ by
    rw [transportCost_def]
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hc (X i) (Y j)) (hP.1 i j)

/-- Specialization of equalized-marginal POT to balanced OT when $N = M$ and $m = 1$. -/
theorem isEqPartialTransportPlan_one_iff_isTransportPlan {N : ℕ} [NeZero N]
    (P : Matrix (Fin N) (Fin N) ℝ) :
    IsEqPartialTransportPlan N N 1 P ↔ IsTransportPlan N N P := by
  rw [← isPartialTransportPlan_one_iff_isTransportPlan]
  simp only [isEqPartialTransportPlan_iff, isPartialTransportPlan_iff, max_self]

/-- When $N = M$ and $m = 1$, `eqPotCost c 1 X Y = otCost c X Y`. -/
theorem eqPotCost_one_eq_otCost {N : ℕ} [NeZero N] {α β : Type*} (c : α → β → ℝ)
    (X : Fin N → α) (Y : Fin N → β) :
    eqPotCost c 1 X Y = otCost c X Y := by
  simp only [eqPotCost_def, otCost_def, isEqPartialTransportPlan_one_iff_isTransportPlan]

/-- For $N, M \ge 1$ and $0 \le m \le \frac{\min\{N, M\}}{\max\{N, M\}}$, the equalized-marginal
POT cost bounds the asymmetric-marginal POT cost from above: `potCost c m X Y ≤ eqPotCost c m X Y`.
-/
theorem potCost_le_eqPotCost {N M : ℕ} [NeZero N] [NeZero M] {α β : Type*}
    (c : α → β → ℝ) {m : ℝ} (hm0 : 0 ≤ m)
    (hm1 : m ≤ ((min N M : ℕ) : ℝ) / ((max N M : ℕ) : ℝ))
    (X : Fin N → α) (Y : Fin M → β) :
    potCost c m X Y ≤ eqPotCost c m X Y := by
  obtain ⟨P, hP, hcost⟩ := exists_isEqPartialTransportPlan_eqPotCost_eq c hm0 hm1 X Y
  rw [hcost]
  exact potCost_le_of_isPartialTransportPlan c X Y
    (isPartialTransportPlan_of_isEqPartialTransportPlan hP)

/-! ### 2. Binary Partial-Permutation Matrices and Attainment -/

/-- A binary partial-permutation matrix of rank `k`: entries in `{0, 1}`, at most one `1` per
row and column, and total sum `k`. -/
def IsPartialPermMatrix (N M k : ℕ) (Q : Matrix (Fin N) (Fin M) ℝ) : Prop :=
  (∀ i j, Q i j = 0 ∨ Q i j = 1) ∧ (∀ i, ∑ j : Fin M, Q i j ≤ 1) ∧
    (∀ j, ∑ i : Fin N, Q i j ≤ 1) ∧ (∑ i : Fin N, ∑ j : Fin M, Q i j = k)

/-- Characterization of `IsPartialPermMatrix` by `{0, 1}` entries, sub-stochastic row and column
sums, and total sum `k`. -/
theorem isPartialPermMatrix_iff (N M k : ℕ) (Q : Matrix (Fin N) (Fin M) ℝ) :
    IsPartialPermMatrix N M k Q ↔
      (∀ i j, Q i j = 0 ∨ Q i j = 1) ∧ (∀ i, ∑ j : Fin M, Q i j ≤ 1) ∧
        (∀ j, ∑ i : Fin N, Q i j ≤ 1) ∧ (∑ i : Fin N, ∑ j : Fin M, Q i j = k) :=
  Iff.rfl

/-- Every entry of a binary partial-permutation matrix is nonnegative. -/
theorem IsPartialPermMatrix.nonneg {N M k : ℕ} {Q : Matrix (Fin N) (Fin M) ℝ}
    (hQ : IsPartialPermMatrix N M k Q) (i : Fin N) (j : Fin M) : 0 ≤ Q i j := by
  rcases hQ.1 i j with h | h <;> linarith

/-- Every entry of a binary partial-permutation matrix is at most `1`. -/
theorem IsPartialPermMatrix.le_one {N M k : ℕ} {Q : Matrix (Fin N) (Fin M) ℝ}
    (hQ : IsPartialPermMatrix N M k Q) (i : Fin N) (j : Fin M) : Q i j ≤ 1 := by
  rcases hQ.1 i j with h | h <;> linarith

/-- Transposition preserves binary partial-permutation matrices. -/
theorem IsPartialPermMatrix.transpose {N M k : ℕ} {Q : Matrix (Fin N) (Fin M) ℝ}
    (hQ : IsPartialPermMatrix N M k Q) : IsPartialPermMatrix M N k Qᵀ :=
  ⟨fun j i ↦ hQ.1 i j, hQ.2.2.1, hQ.2.1,
    by simp_rw [Matrix.transpose_apply]; rw [Finset.sum_comm]; exact hQ.2.2.2⟩

private theorem eq_of_le_of_sum_eq {ι : Type*} [Fintype ι] {f : ι → ℝ} {c : ℝ}
    (hle : ∀ i, f i ≤ c) (hsum : ∑ i : ι, f i = (Fintype.card ι : ℝ) * c) (i : ι) :
    f i = c := by
  by_contra hne
  have hlt : ∑ i' : ι, f i' < ∑ _ : ι, c :=
    Finset.sum_lt_sum (fun i' _ ↦ hle i') ⟨i, Finset.mem_univ i, lt_of_le_of_ne (hle i) hne⟩
  simp [Finset.sum_const, nsmul_eq_mul, hsum] at hlt

private theorem exists_min_of_convex_comb {N M : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (C : Fin N → Fin M → ℝ) (Q : ι → Matrix (Fin N) (Fin M) ℝ) (A : Matrix (Fin N) (Fin M) ℝ)
    (w : ι → ℝ) (hw_nonneg : ∀ σ, 0 ≤ w σ) (hw_sum : ∑ σ, w σ = 1)
    (hA_eq : ∀ i j, A i j = ∑ σ, w σ * Q σ i j) :
    ∃ σ₀ : ι, (∑ i, ∑ j, C i j * Q σ₀ i j) ≤ ∑ i, ∑ j, C i j * A i j := by
  classical
  obtain ⟨σ₀, _, hσ₀min⟩ := Finset.exists_min_image Finset.univ
    (fun σ : ι ↦ ∑ i : Fin N, ∑ j : Fin M, C i j * Q σ i j) Finset.univ_nonempty
  refine ⟨σ₀, ?_⟩
  have hconv : (∑ i : Fin N, ∑ j : Fin M, C i j * A i j) =
      ∑ σ : ι, w σ * (∑ i : Fin N, ∑ j : Fin M, C i j * Q σ i j) := by
    simp_rw [hA_eq, Finset.mul_sum]
    rw [Finset.sum_congr rfl (fun (_ : Fin N) _ ↦ Finset.sum_comm), Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hconv]
  calc ∑ i, ∑ j, C i j * Q σ₀ i j
      = ∑ σ, w σ * (∑ i, ∑ j, C i j * Q σ₀ i j) := by rw [← Finset.sum_mul, hw_sum, one_mul]
    _ ≤ ∑ σ, w σ * (∑ i, ∑ j, C i j * Q σ i j) := Finset.sum_le_sum fun σ _ ↦
        mul_le_mul_of_nonneg_left (hσ₀min σ (Finset.mem_univ _)) (hw_nonneg σ)

private theorem isPartialPermMatrix_permMatrix {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    IsPartialPermMatrix N N N (σ.permMatrix ℝ) := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_, ?_⟩
  · simp only [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
    split_ifs <;> simp
  · simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  · simp only [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
    rw [Finset.sum_eq_single (σ.symm j)
      (fun i _ hi ↦ by
        simp [show σ i ≠ j from fun h ↦ hi ((Equiv.symm_apply_eq σ).2 h.symm).symm])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp
  · simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]

private theorem exists_partialPerm_le_of_le {N M : ℕ} [NeZero M] (hNM : N ≤ M)
    (C : Fin N → Fin M → ℝ) {A : Matrix (Fin N) (Fin M) ℝ}
    (hnonneg : ∀ i j, 0 ≤ A i j) (hrow : ∀ i, ∑ j, A i j ≤ 1)
    (hcol : ∀ j, ∑ i, A i j ≤ 1) (hsum : ∑ i, ∑ j, A i j = N) :
    ∃ Q : Matrix (Fin N) (Fin M) ℝ,
      IsPartialPermMatrix N M N Q ∧
        (∑ i, ∑ j, C i j * Q i j) ≤ ∑ i, ∑ j, C i j * A i j := by
  classical
  have hrow_eq : ∀ i, ∑ j : Fin M, A i j = 1 :=
    eq_of_le_of_sum_eq hrow (by simpa using hsum)
  by_cases heq : N = M
  · subst heq
    have hA : A ∈ doublyStochastic ℝ (Fin N) :=
      (mem_doublyStochastic_iff_sum).2 ⟨hnonneg, hrow_eq,
        eq_of_le_of_sum_eq hcol (by rw [Finset.sum_comm]; simpa using hsum)⟩
    obtain ⟨w, hw_nonneg, hw_sum, hw_eq⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hA
    have hA_eq : ∀ i j, A i j = ∑ σ : Equiv.Perm (Fin N), w σ * σ.permMatrix ℝ i j := fun i j ↦ by
      have hij := congrArg (fun X : Matrix (Fin N) (Fin N) ℝ ↦ X i j) hw_eq.symm
      simpa [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using hij
    obtain ⟨σ₀, hσ₀⟩ := exists_min_of_convex_comb
      C (fun σ ↦ σ.permMatrix ℝ) A w hw_nonneg hw_sum hA_eq
    exact ⟨σ₀.permMatrix ℝ, isPartialPermMatrix_permMatrix σ₀, hσ₀⟩
  · have hlt : N < M := lt_of_le_of_ne hNM heq
    have hMNpos : (0 : ℝ) < (M - N : ℕ) := Nat.cast_pos.2 (Nat.sub_pos_of_lt hlt)
    let B : Matrix (Fin M) (Fin M) ℝ := Matrix.of fun i j ↦
      if hi : (i : ℕ) < N then A ⟨i, hi⟩ j else (1 - ∑ i' : Fin N, A i' j) / ((M - N : ℕ) : ℝ)
    have hfilter_eq : Finset.univ.filter (fun i : Fin M ↦ (i : ℕ) < N) =
        Finset.univ.image (Fin.castLE hNM) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hi ↦ ⟨⟨i, hi⟩, rfl⟩, by rintro ⟨i', rfl⟩; exact i'.2⟩
    have hcard_lt : (Finset.univ.filter (fun i : Fin M ↦ (i : ℕ) < N)).card = N := by
      rw [hfilter_eq, Finset.card_image_of_injective _ (Fin.castLE_injective hNM), Finset.card_fin]
    have hcard_ge : (Finset.univ.filter (fun i : Fin M ↦ ¬ (i : ℕ) < N)).card = M - N := by
      have hdisj : Disjoint (Finset.univ.filter (fun i : Fin M ↦ (i : ℕ) < N))
          (Finset.univ.filter (fun i : Fin M ↦ ¬ (i : ℕ) < N)) :=
        Finset.disjoint_filter.2 fun _ _ h1 h2 ↦ h2 h1
      have hunion : Finset.univ.filter (fun i : Fin M ↦ (i : ℕ) < N) ∪
          Finset.univ.filter (fun i : Fin M ↦ ¬ (i : ℕ) < N) = Finset.univ := by
        ext i
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact (lt_or_ge (i : ℕ) N).imp_right not_lt.2
      have hsum_card := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, Fintype.card_fin, hcard_lt] at hsum_card
      omega
    have hB : B ∈ doublyStochastic ℝ (Fin M) := by
      rw [mem_doublyStochastic_iff_sum]
      refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
      · dsimp [B]
        split_ifs with hi
        · exact hnonneg ⟨i, hi⟩ j
        · exact div_nonneg (sub_nonneg.2 (hcol j)) hMNpos.le
      · dsimp [B]
        split_ifs with hi
        · exact hrow_eq ⟨i, hi⟩
        · simp_rw [div_eq_mul_inv]
          rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_one, Finset.sum_comm, hsum,
            ← Nat.cast_sub hNM, mul_inv_cancel₀ hMNpos.ne']
      · rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
          (p := fun i : Fin M ↦ (i : ℕ) < N)]
        have h1 : (∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ (i : ℕ) < N), B i j) =
            ∑ i' : Fin N, A i' j := by
          rw [hfilter_eq, Finset.sum_image (fun _ _ _ _ h ↦ Fin.castLE_injective hNM h)]
          exact Finset.sum_congr rfl fun i' _ ↦ by simp [B, i'.2]
        have h2 : (∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ ¬ (i : ℕ) < N), B i j) =
            1 - ∑ i' : Fin N, A i' j := by
          have hcongr : ∀ i ∈ Finset.univ.filter (fun i : Fin M ↦ ¬ (i : ℕ) < N),
              B i j = (1 - ∑ i' : Fin N, A i' j) / ((M - N : ℕ) : ℝ) := by
            intro i hi
            have hni : ¬ (i : ℕ) < N := (Finset.mem_filter.1 hi).2
            simp [B, hni]
          rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hcard_ge, nsmul_eq_mul,
            mul_div_cancel₀ _ hMNpos.ne']
        rw [h1, h2, add_sub_cancel]
    obtain ⟨w, hw_nonneg, hw_sum, hw_eq⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hB
    let Q : Equiv.Perm (Fin M) → Matrix (Fin N) (Fin M) ℝ := fun σ ↦
      Matrix.of fun i j ↦ σ.permMatrix ℝ (Fin.castLE hNM i) j
    have hA_eq : ∀ i j, A i j = ∑ σ : Equiv.Perm (Fin M), w σ * Q σ i j := fun i j ↦ by
      have hij := congrArg (fun X : Matrix (Fin M) (Fin M) ℝ ↦ X (Fin.castLE hNM i) j) hw_eq.symm
      simpa [B, i.2, Q, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using hij
    obtain ⟨σ₀, hσ₀⟩ := exists_min_of_convex_comb C Q A w hw_nonneg hw_sum hA_eq
    refine ⟨Q σ₀, ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_, ?_⟩, hσ₀⟩
    · simp only [Q, Matrix.of_apply, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def,
        Option.some.injEq]
      split_ifs <;> simp
    · simp [Q, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
    · by_cases hj : ∃ i₀ : Fin N, σ₀ (Fin.castLE hNM i₀) = j
      · obtain ⟨i₀, hi₀⟩ := hj
        have huniq : ∀ i : Fin N, i ≠ i₀ → Q σ₀ i j = 0 := fun i hne ↦ by
          simp only [Q, Matrix.of_apply, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
            Option.mem_def, Option.some.injEq, ite_eq_right_iff, one_ne_zero, imp_false]
          exact fun h ↦ hne (Fin.castLE_injective hNM (σ₀.injective (h.trans hi₀.symm)))
        rw [Finset.sum_eq_single i₀ (fun i _ hne ↦ huniq i hne)
          (fun h ↦ (h (Finset.mem_univ _)).elim)]
        simp [Q, hi₀, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
      · push Not at hj
        have hzero : ∀ i : Fin N, Q σ₀ i j = 0 := fun i ↦ by
          simp [Q, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, hj i]
        simp [hzero]
    · have hrowQ : ∀ i : Fin N, ∑ j : Fin M, Q σ₀ i j = 1 := fun i ↦ by
        simp [Q, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
      simp [hrowQ]

/-- **Equalized-marginal POT partial-permutation theorem** (Bai et al., Theorem 4.1; Section 3.1,
lines 854–855 of `arXiv:2601.12423v2`): for $N, M \ge 1$ and
$m = \frac{\min\{N, M\}}{\max\{N, M\}}$, there exists an optimal equalized-marginal partial
transport plan `P` attaining `eqPotCost c m X Y` such that `((max N M : ℕ) : ℝ) • P` is a binary
partial-permutation matrix of rank `min N M`. -/
theorem exists_partialPerm_eqPotCost_eq {N M : ℕ} [NeZero N] [NeZero M] {α β : Type*}
    (c : α → β → ℝ) (X : Fin N → α) (Y : Fin M → β) :
    let m : ℝ := ((min N M : ℕ) : ℝ) / ((max N M : ℕ) : ℝ)
    ∃ P : Matrix (Fin N) (Fin M) ℝ,
      IsEqPartialTransportPlan N M m P ∧
      eqPotCost c m X Y = transportCost c X Y P ∧
      IsPartialPermMatrix N M (min N M) (((max N M : ℕ) : ℝ) • P) := by
  intro m
  have hKpos : (0 : ℝ) < ((max N M : ℕ) : ℝ) :=
    Nat.cast_pos.2 (lt_of_lt_of_le (NeZero.pos N) (le_max_left N M))
  have hm0 : 0 ≤ m := div_nonneg (Nat.cast_nonneg _) hKpos.le
  obtain ⟨P₁, hP₁, hcost₁⟩ := exists_isEqPartialTransportPlan_eqPotCost_eq c hm0 le_rfl X Y
  let A : Matrix (Fin N) (Fin M) ℝ := ((max N M : ℕ) : ℝ) • P₁
  have hA_nonneg : ∀ i j, 0 ≤ A i j := fun i j ↦ mul_nonneg hKpos.le (hP₁.1 i j)
  have hA_row : ∀ i, ∑ j : Fin M, A i j ≤ 1 := fun i ↦ by
    simp only [A, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (hP₁.2.2.1 i) hKpos.le).trans_eq (mul_inv_cancel₀ hKpos.ne')
  have hA_col : ∀ j, ∑ i : Fin N, A i j ≤ 1 := fun j ↦ by
    simp only [A, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (hP₁.2.2.2 j) hKpos.le).trans_eq (mul_inv_cancel₀ hKpos.ne')
  have hA_sum : ∑ i : Fin N, ∑ j : Fin M, A i j = ((min N M : ℕ) : ℝ) := by
    simp only [A, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, hP₁.2.1]
    exact mul_div_cancel₀ _ hKpos.ne'
  have hex : ∃ Q : Matrix (Fin N) (Fin M) ℝ,
      IsPartialPermMatrix N M (min N M) Q ∧
        (∑ i, ∑ j, c (X i) (Y j) * Q i j) ≤ ∑ i, ∑ j, c (X i) (Y j) * A i j := by
    rcases le_total N M with hNM | hMN
    · rw [Nat.min_eq_left hNM]
      exact exists_partialPerm_le_of_le hNM (fun i j ↦ c (X i) (Y j)) hA_nonneg hA_row hA_col
        (by simpa [Nat.min_eq_left hNM] using hA_sum)
    · rw [Nat.min_eq_right hMN]
      obtain ⟨Q', hQ', hQcost⟩ := exists_partialPerm_le_of_le hMN (fun j i ↦ c (X i) (Y j))
        (fun j i ↦ hA_nonneg i j) hA_col hA_row
        (by rw [Finset.sum_comm, hA_sum, Nat.min_eq_right hMN])
      have hcostT : ∑ i, ∑ j, c (X i) (Y j) * Q'ᵀ i j ≤ ∑ i, ∑ j, c (X i) (Y j) * A i j := by
        simp_rw [Matrix.transpose_apply]
        rw [Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]
        exact hQcost
      exact ⟨Q'ᵀ, hQ'.transpose, hcostT⟩
  obtain ⟨Q, hQ, hQcost⟩ := hex
  let P : Matrix (Fin N) (Fin M) ℝ := ((max N M : ℕ) : ℝ)⁻¹ • Q
  have hP : IsEqPartialTransportPlan N M m P := by
    refine ⟨fun i j ↦ mul_nonneg (inv_nonneg.2 hKpos.le) (hQ.nonneg i j), ?_, fun i ↦ ?_,
      fun j ↦ ?_⟩
    · simp only [P, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, hQ.2.2.2]
      dsimp [m]; ring
    · simp only [P, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      exact mul_le_of_le_one_right (inv_nonneg.2 hKpos.le) (hQ.2.1 i)
    · simp only [P, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      exact mul_le_of_le_one_right (inv_nonneg.2 hKpos.le) (hQ.2.2.1 j)
  have hscale : ((max N M : ℕ) : ℝ) • P = Q := by
    ext i j
    simp only [P, Matrix.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hKpos.ne']
  have hcost_le : transportCost c X Y P ≤ transportCost c X Y P₁ := by
    have h1 : transportCost c X Y P =
        ((max N M : ℕ) : ℝ)⁻¹ * ∑ i, ∑ j, c (X i) (Y j) * Q i j := by
      simp only [transportCost_def, P, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
        mul_left_comm]
    have h2 : transportCost c X Y P₁ =
        ((max N M : ℕ) : ℝ)⁻¹ * ∑ i, ∑ j, c (X i) (Y j) * A i j := by
      simp only [transportCost_def, A, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
        mul_left_comm, mul_inv_cancel_left₀ hKpos.ne']
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_left hQcost (inv_nonneg.2 hKpos.le)
  have hP_eq : eqPotCost c m X Y = transportCost c X Y P :=
    le_antisymm (eqPotCost_le_of_isEqPartialTransportPlan c X Y hP) (hcost₁ ▸ hcost_le)
  exact ⟨P, hP, hP_eq, hscale ▸ hQ⟩

/-- **Literal $\Pi / m \in \{0, 1\}^{N \times M}$ counterexample** (Section 3.1, lines 854–855):
for $N = M = 2$ and $m = \frac{\min\{2, 2\}}{\max\{2, 2\}} = 1$, no feasible partial transport plan
`P` satisfies `m⁻¹ * P i j ∈ {0, 1}` because the marginal constraint forces row sums equal to
`1 / 2`. -/
theorem not_exists_div_mass_binary_of_isPartialTransportPlan :
    let m : ℝ := ((min 2 2 : ℕ) : ℝ) / ((max 2 2 : ℕ) : ℝ)
    ¬ ∃ P : Matrix (Fin 2) (Fin 2) ℝ,
      IsPartialTransportPlan 2 2 m P ∧
      ∀ i j, m⁻¹ * P i j = 0 ∨ m⁻¹ * P i j = 1 := by
  intro m ⟨P, hP, hbin⟩
  rw [isPartialTransportPlan_iff] at hP
  have hm1 : m = 1 := by norm_num [m]
  have hrow0 : P 0 0 + P 0 1 ≤ 1 / 2 := by
    have hr := hP.2.2.1 0
    simpa [Fin.sum_univ_two] using hr
  have hrow1 : P 1 0 + P 1 1 ≤ 1 / 2 := by
    have hr := hP.2.2.1 1
    simpa [Fin.sum_univ_two] using hr
  have hmass : P 0 0 + P 0 1 + (P 1 0 + P 1 1) = 1 := by
    have hs := hP.2.1
    rw [hm1] at hs
    simpa [Fin.sum_univ_two, add_assoc] using hs
  have hsum0 : P 0 0 + P 0 1 = 1 / 2 := by linarith
  rcases hbin 0 0 with h00 | h00 <;> rcases hbin 0 1 with h01 | h01 <;>
    rw [hm1, inv_one, one_mul] at h00 h01 <;> linarith

/-- **Asymmetric-marginal POT counterexample** (Section 3.1, lines 854–855):
for $N = 2, M = 3$, $m = \frac{\min\{2, 3\}}{\max\{2, 3\}} = \frac{2}{3}$, and cost matrix
$C = \bigl(\begin{smallmatrix} 0 & 0 & 1 \\ 1 & 1 & 1 \end{smallmatrix}\bigr)$, the
unequal-marginal partial OT cost satisfies $\mathrm{POT}_c(X, Y) \le \frac{1}{6} < \frac{1}{3} =
\mathrm{eqPOT}_c(X, Y)$, and no partial-permutation plan $\max\{N, M\} \cdot \Pi \in \{0, 1\}^{2
\times 3}$ attains $\mathrm{POT}_c(X, Y)$. -/
theorem potCost_lt_eqPotCost_and_no_partialPerm_witness :
    let X : Fin 2 → ImagePlane := fun i ↦ ImagePlane.mkXY (i : ℝ) 0
    let Y : Fin 3 → ImagePlane := fun j ↦ ImagePlane.mkXY (j : ℝ) 0
    let c : ImagePlane → ImagePlane → ℝ := fun x y ↦
      if (x : EuclideanSpace ℝ (Fin 3)) 0 = 0 ∧ (y : EuclideanSpace ℝ (Fin 3)) 0 ≠ 2 then 0 else 1
    let m : ℝ := ((min 2 3 : ℕ) : ℝ) / ((max 2 3 : ℕ) : ℝ)
    (∀ x y : ImagePlane, 0 ≤ c x y) ∧
      potCost c m X Y ≤ 1 / 6 ∧
      eqPotCost c m X Y = 1 / 3 ∧
      potCost c m X Y < eqPotCost c m X Y ∧
      ∀ P : Matrix (Fin 2) (Fin 3) ℝ,
        IsPartialTransportPlan 2 3 m P →
        IsPartialPermMatrix 2 3 (min 2 3) (((max 2 3 : ℕ) : ℝ) • P) →
        1 / 3 ≤ transportCost c X Y P := by
  intro X Y c m
  have hm : m = 2 / 3 := by norm_num [m]
  have hc_nonneg : ∀ x y : ImagePlane, 0 ≤ c x y := fun x y ↦ by
    dsimp [c]; split_ifs <;> norm_num
  have hc_eval : ∀ (i : Fin 2) (j : Fin 3),
      c (X i) (Y j) = if i = 0 ∧ j ≠ 2 then 0 else 1 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [X, Y, c]
  let P₀ : Matrix (Fin 2) (Fin 3) ℝ :=
    Matrix.of fun (i : Fin 2) (j : Fin 3) ↦
      match i, j with
      | 0, 0 => 1 / 4
      | 0, 1 => 1 / 4
      | 1, 0 => 1 / 12
      | 1, 1 => 1 / 12
      | _, _ => 0
  have hP₀ : IsPartialTransportPlan 2 3 m P₀ := by
    rw [isPartialTransportPlan_iff, hm]
    refine ⟨fun i j ↦ ?_, ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [P₀]
    · simp [Fin.sum_univ_two, Fin.sum_univ_three, P₀]; norm_num
    · fin_cases i <;> simp [Fin.sum_univ_three, P₀] <;> norm_num
    · fin_cases j <;> simp [Fin.sum_univ_two, P₀] <;> norm_num
  have hpot_le : potCost c m X Y ≤ 1 / 6 := by
    refine (potCost_le_of_isPartialTransportPlan c X Y hP₀).trans_eq ?_
    rw [transportCost_def]
    simp [Fin.sum_univ_two, Fin.sum_univ_three, P₀, hc_eval]; norm_num
  let P₁ : Matrix (Fin 2) (Fin 3) ℝ :=
    Matrix.of fun (i : Fin 2) (j : Fin 3) ↦
      match i, j with
      | 0, 0 => 1 / 3
      | 1, 1 => 1 / 3
      | _, _ => 0
  have hP₁ : IsEqPartialTransportPlan 2 3 m P₁ := by
    rw [isEqPartialTransportPlan_iff, hm]
    refine ⟨fun i j ↦ ?_, ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [P₁]
    · simp [Fin.sum_univ_two, Fin.sum_univ_three, P₁]; norm_num
    · fin_cases i <;> simp [Fin.sum_univ_three, P₁]
    · fin_cases j <;> simp [Fin.sum_univ_two, P₁]
  have heq_pot : eqPotCost c m X Y = 1 / 3 := by
    refine le_antisymm ?_ ?_
    · refine (eqPotCost_le_of_isEqPartialTransportPlan c X Y hP₁).trans_eq ?_
      rw [transportCost_def]
      simp [Fin.sum_univ_two, Fin.sum_univ_three, P₁, hc_eval]
    · refine le_eqPotCost (by norm_num [m]) (by norm_num [m]) fun P hP ↦ ?_
      rw [isEqPartialTransportPlan_iff, hm] at hP
      have hrow0 : P 0 0 + P 0 1 + P 0 2 ≤ 1 / 3 := by
        have hr := hP.2.2.1 0
        simpa [Fin.sum_univ_three, add_assoc] using hr
      have hmass : (P 0 0 + P 0 1 + P 0 2) + (P 1 0 + P 1 1 + P 1 2) = 2 / 3 := by
        have hs := hP.2.1
        simpa [Fin.sum_univ_two, Fin.sum_univ_three, add_assoc] using hs
      have hrow1 : 1 / 3 ≤ P 1 0 + P 1 1 + P 1 2 := by linarith
      rw [transportCost_def]
      simp [Fin.sum_univ_two, Fin.sum_univ_three, hc_eval]
      have h00 : 0 ≤ P 0 0 := hP.1 0 0
      have h01 : 0 ≤ P 0 1 := hP.1 0 1
      have h02 : 0 ≤ P 0 2 := hP.1 0 2
      linarith
  refine ⟨hc_nonneg, hpot_le, heq_pot, by linarith, fun P hP hQ ↦ ?_⟩
  rw [isPartialTransportPlan_iff] at hP
  rw [isPartialPermMatrix_iff] at hQ
  have hQrow0 : 3 * P 0 0 + 3 * P 0 1 + 3 * P 0 2 ≤ 1 := by
    have hr := hQ.2.1 0
    simpa [Fin.sum_univ_three, Matrix.smul_apply, smul_eq_mul, add_assoc] using hr
  have hQmass : (3 * P 0 0 + 3 * P 0 1 + 3 * P 0 2) + (3 * P 1 0 + 3 * P 1 1 + 3 * P 1 2) = 2 := by
    have hs := hQ.2.2.2
    simpa [Fin.sum_univ_two, Fin.sum_univ_three, Matrix.smul_apply, smul_eq_mul, add_assoc] using hs
  have hrow1 : 1 / 3 ≤ P 1 0 + P 1 1 + P 1 2 := by linarith
  rw [transportCost_def]
  simp [Fin.sum_univ_two, Fin.sum_univ_three, hc_eval]
  have h00 : 0 ≤ P 0 0 := hP.1 0 0
  have h01 : 0 ≤ P 0 1 := hP.1 0 1
  have h02 : 0 ≤ P 0 2 := hP.1 0 2
  linarith

end Papers.arxiv_2601_12423
