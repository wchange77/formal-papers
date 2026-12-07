module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jerry Liu, Jessica Grogan, Owen Dugan,
   Ashish Rao, Simran Arora, Atri Rudra, Christopher Ré, "Towards Learning High-Precision Least
   Squares Algorithms with Sequence Models", arXiv:2503.12295 (v1),
   https://arxiv.org/abs/2503.12295. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_12295.ZeroGradientBasics

/-!
# Zero-Gradient Recovery Theorems for Linear, Multiply, and Square

Formalizes the target-dependent expected-gradient identities, exact recovery theorems for
`linearPrim`, `multiplyPrim`, and `squarePrim`, and the non-recovery stationary-point theorem on
the complement of the non-degeneracy assumption from `arXiv:2503.12295v1`, proved under standard
Lean axioms.

## Main declarations

* `expectedGrad_eq_zero_of_bcTruncZ_eq`, `expectedGrad{W,K,B₁,B₂}_colShift_eq`: column gradients.
* `expected_linearPrim_mul_deriv_{B₂,K,W}`, `exactly_linear_params`, `exactly_linear_recovery`,
  `exactly_linear_witness`: `linearPrim` expectations, exact recovery, and joint witness.
* `expected_multiplyPrim_mul_deriv_{B₂,K_of_pos,K_zero_*,W_*}`, `exactly_multiply_params_left`,
  `exactly_multiply_recovery`, `exactly_multiply_recovery_right`, `exactly_multiply_witness`,
  `exactly_square_recovery`: `multiplyPrim` and `squarePrim` expectations, recovery, and witness.
* `SatisfiesNotAssumption`, `satisfiesNotAssumption_expectedGrad_eq_zero`,
  `expectedSqLoss_eq_of_satisfiesNotAssumption`, `notAssumption{Kernel,Weight}Family`:
  `(assumption)^c` stationary points and constant expected loss.

## Source correspondence

* `appendix/theorems/dervis/statements.tex` (lines 25–38, 333–944).

## Mathematical notes

* `thm: exactly-linear` (`statements.tex:35-38, 394-516`) omits `IsRowIsotropicSecondMoment μU`
  when canceling `E[u_{i, ℓ}^2]`; formalized here with the repair (counterexample in `Errata.lean`).
* `statements.tex:944` claims in prose that the expected loss diverges on `(assumption)^c`; in fact
  `bcTruncZ θ u = 0` and expected loss is constant (`expectedSqLoss_eq_of_satisfiesNotAssumption`).
-/

public section

namespace Papers.arxiv_2503_12295

open MeasureTheory Matrix
open scoped ENNReal

private theorem colShift_zero {d : ℕ} (hc : 0 + d ≤ d) (j : Fin d) : colShift 0 hc j = j :=
  Fin.ext (Nat.add_zero j.1)

private theorem colShift_injective {d c dOut : ℕ} (hc : c + dOut ≤ d) :
    Function.Injective (colShift c hc) := fun _ _ h ↦
  Fin.ext (Nat.add_right_cancel (congrArg Fin.val h))

private theorem colShift_fin {d c dOut : ℕ} (hc : c + dOut ≤ d) (j : Fin dOut) :
    colShift c hc j = ⟨j.1 + c, Nat.lt_of_lt_of_le (by omega) hc⟩ := by rfl

private theorem colShift_eq_iff {d c₁ c₂ dOut : ℕ} (hc₁ : c₁ + dOut ≤ d)
    (hc₂ : c₂ + dOut ≤ d) (j : Fin dOut) :
    colShift c₁ hc₁ j = colShift c₂ hc₂ j ↔ c₁ = c₂ :=
  ⟨fun h ↦ by
      have hv := congrArg Fin.val h; rw [colShift_fin, colShift_fin] at hv; dsimp at hv; omega,
    fun h ↦ by subst h; rfl⟩

private theorem multiplyPrim_apply_colShift {N d a b dOut : ℕ} (ha : a + dOut ≤ d)
    (hb : b + dOut ≤ d) (u : Matrix (Fin N) (Fin d) ℝ) (i : Fin N) (j : Fin dOut) :
    multiplyPrim a b dOut ha hb u i j = u i (colShift a ha j) * u i (colShift b hb j) := by
  rw [multiplyPrim_apply]; congr 2 <;> exact Fin.ext (Nat.add_comm _ _)

private theorem integrable_sum_fun {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have hadd : Integrable (fun x ↦ f a x + ∑ i ∈ s, f i x) μ :=
        (hf a (Finset.mem_insert_self a s)).add
          (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      simpa [Finset.sum_insert ha] using hadd

private theorem integral_sum_fun {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_sum_fun s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private theorem integral_sum_eq_zero_fun {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ)
    (hz : ∀ i ∈ s, (∫ x, f i x ∂μ) = 0) : (∫ x, ∑ i ∈ s, f i x ∂μ) = 0 := by
  rw [integral_sum_fun s hf]; exact Finset.sum_eq_zero hz

private theorem integral_sum_eq_single_fun {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    {μ : Measure α} (i₀ : ι) {f : ι → α → ℝ} (hf : ∀ i, Integrable (f i) μ)
    (hz : ∀ i, i ≠ i₀ → (∫ x, f i x ∂μ) = 0) :
    (∫ x, ∑ i : ι, f i x ∂μ) = ∫ x, f i₀ x ∂μ := by
  rw [integral_sum_fun Finset.univ fun i _ ↦ hf i]
  exact Finset.sum_eq_single i₀ (fun i _ hi ↦ hz i hi) (fun h ↦ False.elim (h (Finset.mem_univ _)))

/-! ### 1. Active-Column Expected Gradients and Exact-Match Vanishing -/

/-- If `bcTruncZ θ u c dOut hc = f u` for all inputs `u`, then all expected partial gradients of
`expectedSqLoss` vanish identically. -/
theorem expectedGrad_eq_zero_of_bcTruncZ_eq {N d dOut : ℕ}
    {μU : Measure (Matrix (Fin N) (Fin d) ℝ)} {μE : Measure (Matrix (Fin N) (Fin dOut) ℝ)}
    (hU : IsMomentSymmetricPos μU) (hE : IsZeroMeanNoise μE) {θ : BaseConvLayer N d}
    {f : Matrix (Fin N) (Fin d) ℝ → Matrix (Fin N) (Fin dOut) ℝ}
    (hf : ∀ i j, MemLp (fun u ↦ f u i j) 2 μU) {c : ℕ} (hc : c + dOut ≤ d)
    (heq : ∀ u, bcTruncZ θ u c dOut hc = f u) :
    (∀ ℓ j', expectedGradW μU μE θ f c hc ℓ j' = 0) ∧
      (∀ k j', expectedGradK μU μE θ f c hc k j' = 0) ∧
      (∀ i' j', expectedGradB₁ μU μE θ f c hc i' j' = 0) ∧
      (∀ i' j', expectedGradB₂ μU μE θ f c hc i' j' = 0) := by
  have hzero (x : LayerCoord N d) : (∫ p, deriv (fun t ↦
      sampleSqLoss (x.update θ t) f c hc p.1 p.2) (x.get θ) ∂(μU.prod μE)) = 0 := by
    rw [expectedGrad_coord_eq_sum hU hE x θ f hf c hc]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    have hT : (fun u ↦ T1 x θ u c dOut hc i j) = fun u ↦ T2 x θ f c hc u i j :=
      funext fun u ↦ by rw [T1_def, T2_def, heq u]
    rw [hT, sub_self, mul_zero]
  exact ⟨fun ℓ j' ↦ by simpa [expectedGradW_def] using hzero (.weight ℓ j'),
    fun k j' ↦ by simpa [expectedGradK_def] using hzero (.kernel k j'),
    fun i' j' ↦ by simpa [expectedGradB₁_def] using hzero (.bias₁ i' j'),
    fun i' j' ↦ by simpa [expectedGradB₂_def] using hzero (.bias₂ i' j')⟩

private theorem expectedGrad_entry_of_zero {N d dOut : ℕ}
    {μU : Measure (Matrix (Fin N) (Fin d) ℝ)} {μE : Measure (Matrix (Fin N) (Fin dOut) ℝ)}
    (hU : IsMomentSymmetricPos μU) (hE : IsZeroMeanNoise μE) (x : LayerCoord N d)
    (θ : BaseConvLayer N d) (f : Matrix (Fin N) (Fin d) ℝ → Matrix (Fin N) (Fin dOut) ℝ)
    (hf : ∀ i j, MemLp (fun u ↦ f u i j) 2 μU) (c : ℕ) (hc : c + dOut ≤ d)
    (i : Fin N) (j : Fin dOut) (hz : ∀ i' j', (i', j') ≠ (i, j) →
      ∀ u, deriv (fun t ↦ bcTruncZ (x.update θ t) u c dOut hc i' j') (x.get θ) = 0) :
    (∫ p, deriv (fun t ↦ sampleSqLoss (x.update θ t) f c hc p.1 p.2)
        (x.get θ) ∂(μU.prod μE)) = 2 * ((∫ u, bcTruncZ θ u c dOut hc i j *
        deriv (fun t ↦ bcTruncZ (x.update θ t) u c dOut hc i j) (x.get θ) ∂μU) -
      (∫ u, f u i j *
        deriv (fun t ↦ bcTruncZ (x.update θ t) u c dOut hc i j) (x.get θ) ∂μU)) := by
  rw [expectedGrad_coord_eq_sum hU hE x θ f hf c hc, Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp only [T1_def, T2_def, partialZ_def]
    · exact fun j' _ hj' ↦ by simp only [T1_def, T2_def, partialZ_def,
        hz i j' (fun h ↦ hj' (Prod.mk.inj h).2), mul_zero, integral_zero, sub_self]
    · exact fun h ↦ False.elim (h (Finset.mem_univ _))
  · exact fun i' _ hi' ↦ Finset.sum_eq_zero fun j' _ ↦ by simp only [T1_def, T2_def, partialZ_def,
      hz i' j' (fun h ↦ hi' (Prod.mk.inj h).1), mul_zero, integral_zero, sub_self]
  · exact fun h ↦ False.elim (h (Finset.mem_univ _))

private theorem expectedGrad_col_of_zero {N d dOut : ℕ}
    {μU : Measure (Matrix (Fin N) (Fin d) ℝ)} {μE : Measure (Matrix (Fin N) (Fin dOut) ℝ)}
    (hU : IsMomentSymmetricPos μU) (hE : IsZeroMeanNoise μE) (x : LayerCoord N d)
    (θ : BaseConvLayer N d) (f : Matrix (Fin N) (Fin d) ℝ → Matrix (Fin N) (Fin dOut) ℝ)
    (hf : ∀ i j, MemLp (fun u ↦ f u i j) 2 μU) (c : ℕ) (hc : c + dOut ≤ d) (j : Fin dOut)
    (hz : ∀ i j', j' ≠ j →
      ∀ u, deriv (fun t ↦ bcTruncZ (x.update θ t) u c dOut hc i j') (x.get θ) = 0) :
    (∫ p, deriv (fun t ↦ sampleSqLoss (x.update θ t) f c hc p.1 p.2)
        (x.get θ) ∂(μU.prod μE)) = ∑ i : Fin N, 2 * ((∫ u, bcTruncZ θ u c dOut hc i j *
          deriv (fun t ↦ bcTruncZ (x.update θ t) u c dOut hc i j) (x.get θ) ∂μU) -
        (∫ u, f u i j *
          deriv (fun t ↦ bcTruncZ (x.update θ t) u c dOut hc i j) (x.get θ) ∂μU)) := by
  rw [expectedGrad_coord_eq_sum hU hE x θ f hf c hc]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single j]
  · simp only [T1_def, T2_def, partialZ_def]
  · exact fun j' _ hj' ↦ by
      simp only [T1_def, T2_def, partialZ_def, hz i j' hj', mul_zero, integral_zero, sub_self]
  · exact fun h ↦ False.elim (h (Finset.mem_univ _))

/-- Single-entry reduction of `expectedGradB₂` on an active output column `colShift c hc j`. -/
theorem expectedGradB₂_colShift_eq {N d dOut : ℕ}
    {μU : Measure (Matrix (Fin N) (Fin d) ℝ)} {μE : Measure (Matrix (Fin N) (Fin dOut) ℝ)}
    (hU : IsMomentSymmetricPos μU) (hE : IsZeroMeanNoise μE) (θ : BaseConvLayer N d)
    (f : Matrix (Fin N) (Fin d) ℝ → Matrix (Fin N) (Fin dOut) ℝ)
    (hf : ∀ i j, MemLp (fun u ↦ f u i j) 2 μU) (c : ℕ) (hc : c + dOut ≤ d)
    (i : Fin N) (j : Fin dOut) :
    expectedGradB₂ μU μE θ f c hc i (colShift c hc j) =
      2 * ((∫ u, bcTruncZ θ u c dOut hc i j *
          deriv (fun t ↦ bcTruncZ (updateB₂ θ i (colShift c hc j) t) u c dOut hc i j)
            (θ.B₂ i (colShift c hc j)) ∂μU) -
        (∫ u, f u i j *
          deriv (fun t ↦ bcTruncZ (updateB₂ θ i (colShift c hc j) t) u c dOut hc i j)
            (θ.B₂ i (colShift c hc j)) ∂μU)) := by
  simp_rw [expectedGradB₂_def, ← LayerCoord.update_bias₂, ← LayerCoord.get_bias₂]
  refine expectedGrad_entry_of_zero hU hE (.bias₂ i (colShift c hc j)) θ f hf c hc i j
    fun i' j' h u ↦ ?_
  simp only [LayerCoord.update_bias₂, LayerCoord.get_bias₂]
  exact deriv_bcTruncZ_B₂_of_ne θ u c dOut hc i' i j' (colShift c hc j)
    fun eq ↦ h (Prod.ext (Prod.mk.inj eq).1 (colShift_injective hc (Prod.mk.inj eq).2))

/-- Column-isolated row sum for `expectedGradK` on an active output column `colShift c hc j`. -/
theorem expectedGradK_colShift_eq {N d dOut : ℕ}
    {μU : Measure (Matrix (Fin N) (Fin d) ℝ)} {μE : Measure (Matrix (Fin N) (Fin dOut) ℝ)}
    (hU : IsMomentSymmetricPos μU) (hE : IsZeroMeanNoise μE) (θ : BaseConvLayer N d)
    (f : Matrix (Fin N) (Fin d) ℝ → Matrix (Fin N) (Fin dOut) ℝ)
    (hf : ∀ i j, MemLp (fun u ↦ f u i j) 2 μU) (c : ℕ) (hc : c + dOut ≤ d)
    (k : Fin N) (j : Fin dOut) :
    expectedGradK μU μE θ f c hc k (colShift c hc j) =
      ∑ i : Fin N, 2 * ((∫ u, bcTruncZ θ u c dOut hc i j *
          deriv (fun t ↦ bcTruncZ (updateK θ k (colShift c hc j) t) u c dOut hc i j)
            (θ.H k (colShift c hc j)) ∂μU) -
        (∫ u, f u i j *
          deriv (fun t ↦ bcTruncZ (updateK θ k (colShift c hc j) t) u c dOut hc i j)
            (θ.H k (colShift c hc j)) ∂μU)) := by
  simp_rw [expectedGradK_def, ← LayerCoord.update_kernel, ← LayerCoord.get_kernel]
  refine expectedGrad_col_of_zero hU hE (.kernel k (colShift c hc j)) θ f hf c hc j
    fun i j' h u ↦ ?_
  simp only [LayerCoord.update_kernel, LayerCoord.get_kernel]
  exact deriv_bcTruncZ_K_of_ne θ u c dOut hc i k j' (colShift c hc j)
    fun eq ↦ h (colShift_injective hc eq.symm)

/-- Column-isolated row sum for `expectedGradW` on an active output column `colShift c hc j`. -/
theorem expectedGradW_colShift_eq {N d dOut : ℕ}
    {μU : Measure (Matrix (Fin N) (Fin d) ℝ)} {μE : Measure (Matrix (Fin N) (Fin dOut) ℝ)}
    (hU : IsMomentSymmetricPos μU) (hE : IsZeroMeanNoise μE) (θ : BaseConvLayer N d)
    (f : Matrix (Fin N) (Fin d) ℝ → Matrix (Fin N) (Fin dOut) ℝ)
    (hf : ∀ i j, MemLp (fun u ↦ f u i j) 2 μU) (c : ℕ) (hc : c + dOut ≤ d)
    (ℓ : Fin d) (j : Fin dOut) :
    expectedGradW μU μE θ f c hc ℓ (colShift c hc j) =
      ∑ i : Fin N, 2 * ((∫ u, bcTruncZ θ u c dOut hc i j *
          deriv (fun t ↦ bcTruncZ (updateW θ ℓ (colShift c hc j) t) u c dOut hc i j)
            (θ.W ℓ (colShift c hc j)) ∂μU) -
        (∫ u, f u i j *
          deriv (fun t ↦ bcTruncZ (updateW θ ℓ (colShift c hc j) t) u c dOut hc i j)
            (θ.W ℓ (colShift c hc j)) ∂μU)) := by
  simp_rw [expectedGradW_def, ← LayerCoord.update_weight, ← LayerCoord.get_weight]
  refine expectedGrad_col_of_zero hU hE (.weight ℓ (colShift c hc j)) θ f hf c hc j
    fun i j' h u ↦ ?_
  simp only [LayerCoord.update_weight, LayerCoord.get_weight]
  exact deriv_bcTruncZ_W_of_ne θ u c dOut hc i j' ℓ (colShift c hc j)
    fun eq ↦ h (colShift_injective hc eq.symm)

/-- Single-entry reduction of `expectedGradB₁` on an active output column `colShift c hc j`. -/
theorem expectedGradB₁_colShift_eq {N d dOut : ℕ}
    {μU : Measure (Matrix (Fin N) (Fin d) ℝ)} {μE : Measure (Matrix (Fin N) (Fin dOut) ℝ)}
    (hU : IsMomentSymmetricPos μU) (hE : IsZeroMeanNoise μE) (θ : BaseConvLayer N d)
    (f : Matrix (Fin N) (Fin d) ℝ → Matrix (Fin N) (Fin dOut) ℝ)
    (hf : ∀ i j, MemLp (fun u ↦ f u i j) 2 μU) (c : ℕ) (hc : c + dOut ≤ d)
    (i : Fin N) (j : Fin dOut) :
    expectedGradB₁ μU μE θ f c hc i (colShift c hc j) =
      2 * ((∫ u, bcTruncZ θ u c dOut hc i j *
          deriv (fun t ↦ bcTruncZ (updateB₁ θ i (colShift c hc j) t) u c dOut hc i j)
            (θ.B₁ i (colShift c hc j)) ∂μU) -
        (∫ u, f u i j *
          deriv (fun t ↦ bcTruncZ (updateB₁ θ i (colShift c hc j) t) u c dOut hc i j)
            (θ.B₁ i (colShift c hc j)) ∂μU)) := by
  simp_rw [expectedGradB₁_def, ← LayerCoord.update_bias₁, ← LayerCoord.get_bias₁]
  refine expectedGrad_entry_of_zero hU hE (.bias₁ i (colShift c hc j)) θ f hf c hc i j
    fun i' j' h u ↦ ?_
  simp only [LayerCoord.update_bias₁, LayerCoord.get_bias₁]
  exact deriv_bcTruncZ_B₁_of_ne θ u c dOut hc i' i j' (colShift c hc j)
    fun eq ↦ h (Prod.ext (Prod.mk.inj eq).1 (colShift_injective hc (Prod.mk.inj eq).2))

/-! ### 2. Linear Target Expectations (`lem: exp-val-of-linear-times-partialdiv`) -/

/-- Expectation `E[(u * WBar)_{i, j} (∂Z_{i, j} / ∂B₂_{i, j})]` for `c = 0, dOut = d` and
`B₁ = 0`. -/
theorem expected_linearPrim_mul_deriv_B₂ {N d : ℕ} {μU : Measure (Matrix (Fin N) (Fin d) ℝ)}
    (hU : IsMomentSymmetricPos μU) {θ : BaseConvLayer N d} (hB₁ : θ.B₁ = 0)
    (hc : 0 + d ≤ d) (WBar : Matrix (Fin d) (Fin d) ℝ) (i : Fin N) (j : Fin d) :
    (∫ u, (u * WBar) i j *
        deriv (fun t ↦ bcTruncZ (updateB₂ θ i j t) u 0 d hc i j) (θ.B₂ i j) ∂μU) =
      ∑ ℓ : Fin d, θ.W ℓ j * WBar ℓ j * ∫ u, (u i ℓ) ^ 2 ∂μU := by
  have hj : colShift 0 hc j = j := colShift_zero hc j
  have hexp : (fun u ↦ (u * WBar) i j *
      deriv (fun t ↦ bcTruncZ (updateB₂ θ i j t) u 0 d hc i j) (θ.B₂ i j)) = fun u ↦
        ∑ ℓ : Fin d, ∑ ℓ' : Fin d, (θ.W ℓ j * WBar ℓ' j) * (u i ℓ * u i ℓ') := by
    funext u
    have hd : deriv (fun t ↦ bcTruncZ (updateB₂ θ i j t) u 0 d hc i j) (θ.B₂ i j) =
        gateBranch θ u i j :=
      (deriv_bcTruncZ_B₂_eq θ u 0 d hc i j).trans (by rw [hj, deriv_convBranch_B₂, mul_one])
    rw [hd, gateBranch_def, hB₁, Matrix.zero_apply, add_zero, Matrix.mul_apply]
    simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hexp, integral_sum_fun _ fun _ _ ↦ integrable_sum_fun _ fun _ _ ↦
    (hU.integrable_mul₂ i i _ _).const_mul _]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [integral_sum_eq_single_fun ℓ (fun _ ↦ (hU.integrable_mul₂ i i ℓ _).const_mul _)
    fun ℓ' hne ↦ by rw [integral_const_mul, hU.integral_mul₂_same_row,
      ite_eq_right_iff.mpr fun h ↦ False.elim (hne h.symm), mul_zero]]
  rw [integral_const_mul, hU.integral_mul₂_same_row, ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)]

/-- Expectation `E[(u * WBar)_{i, j} (∂Z_{i, j} / ∂K_{k, j})] = 0` for all `k` when `c = 0`,
`dOut = d`, and `B₁ = 0`. -/
theorem expected_linearPrim_mul_deriv_K {N d : ℕ} {μU : Measure (Matrix (Fin N) (Fin d) ℝ)}
    (hU : IsMomentSymmetricPos μU) {θ : BaseConvLayer N d} (hB₁ : θ.B₁ = 0)
    (hc : 0 + d ≤ d) (WBar : Matrix (Fin d) (Fin d) ℝ) (i k : Fin N) (j : Fin d) :
    (∫ u, (u * WBar) i j *
        deriv (fun t ↦ bcTruncZ (updateK θ k j t) u 0 d hc i j) (θ.H k j) ∂μU) = 0 := by
  have hj : colShift 0 hc j = j := colShift_zero hc j
  by_cases hk : k.1 ≤ i.1
  · let ik : Fin N := ⟨i.1 - k.1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
    have hexp : (fun u ↦ (u * WBar) i j *
        deriv (fun t ↦ bcTruncZ (updateK θ k j t) u 0 d hc i j) (θ.H k j)) = fun u ↦
          ∑ ℓ : Fin d, ∑ ℓ' : Fin d, (θ.W ℓ j * WBar ℓ' j) * (u i ℓ * u i ℓ' * u ik j) := by
      funext u
      have hd : deriv (fun t ↦ bcTruncZ (updateK θ k j t) u 0 d hc i j) (θ.H k j) =
          gateBranch θ u i j * u ik j :=
        (deriv_bcTruncZ_K_eq θ u 0 d hc i k j).trans
          (by rw [hj, deriv_convBranch_K_of_le _ _ _ _ _ hk])
      rw [hd, gateBranch_def, hB₁, Matrix.zero_apply, add_zero, Matrix.mul_apply]
      simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hexp]
    exact integral_sum_eq_zero_fun _ (fun _ _ ↦ integrable_sum_fun _ fun _ _ ↦
      (hU.integrable_mul₃ i i ik _ _ j).const_mul _) fun _ _ ↦
      integral_sum_eq_zero_fun _ (fun _ _ ↦ (hU.integrable_mul₃ i i ik _ _ j).const_mul _)
        fun _ _ ↦ by rw [integral_const_mul, hU.integral_mul₃_eq_zero, mul_zero]
  · have hz : (fun u ↦ (u * WBar) i j *
        deriv (fun t ↦ bcTruncZ (updateK θ k j t) u 0 d hc i j) (θ.H k j)) = fun _ ↦ 0 := by
      funext u
      have h1 := deriv_bcTruncZ_K_eq θ u 0 d hc i k j
      rw [hj, deriv_convBranch_K_of_gt _ _ _ _ _ (Nat.lt_of_not_ge hk), mul_zero] at h1
      rw [h1, mul_zero]
    rw [hz, integral_zero]

/-- Expectation `E[(u * WBar)_{i, j} (∂Z_{i, j} / ∂W_{ℓ, j})]` for `c = 0, dOut = d` and
`B₁ = 0`. -/
theorem expected_linearPrim_mul_deriv_W {N d : ℕ} {μU : Measure (Matrix (Fin N) (Fin d) ℝ)}
    (hU : IsMomentSymmetricPos μU) (θ : BaseConvLayer N d) (hc : 0 + d ≤ d)
    (WBar : Matrix (Fin d) (Fin d) ℝ) (i : Fin N) (j ℓ : Fin d) :
    (∫ u, (u * WBar) i j *
        deriv (fun t ↦ bcTruncZ (updateW θ ℓ j t) u 0 d hc i j) (θ.W ℓ j) ∂μU) =
      θ.B₂ i j * WBar ℓ j * ∫ u, (u i ℓ) ^ 2 ∂μU := by
  have hj : colShift 0 hc j = j := colShift_zero hc j
  let kf (r : Fin (i.1 + 1)) : Fin N :=
    ⟨r.1, Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp r.isLt) i.isLt⟩
  let ik (r : Fin (i.1 + 1)) : Fin N := ⟨i.1 - r.1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
  have hexp : (fun u ↦ (u * WBar) i j *
      deriv (fun t ↦ bcTruncZ (updateW θ ℓ j t) u 0 d hc i j) (θ.W ℓ j)) = fun u ↦
        (∑ k' : Fin (i.1 + 1), ∑ ℓ' : Fin d,
          (θ.H (kf k') j * WBar ℓ' j) * (u (ik k') j * u i ℓ' * u i ℓ)) +
          θ.B₂ i j * ∑ ℓ' : Fin d, WBar ℓ' j * (u i ℓ' * u i ℓ) := by
    funext u
    have hd : deriv (fun t ↦ bcTruncZ (updateW θ ℓ j t) u 0 d hc i j) (θ.W ℓ j) =
        convBranch θ u i j * u i ℓ :=
      (deriv_bcTruncZ_W_eq θ u 0 d hc i j ℓ).trans (by rw [hj, deriv_gateBranch_W])
    rw [hd, convBranch_eq_sum, Matrix.mul_apply, add_mul, mul_add]
    congr 1
    · simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    · simp_rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hexp, integral_add
    (integrable_sum_fun _ fun _ _ ↦ integrable_sum_fun _ fun _ _ ↦
      (hU.integrable_mul₃ _ i i j _ ℓ).const_mul _)
    ((integrable_sum_fun _ fun _ _ ↦ (hU.integrable_mul₂ i i _ ℓ).const_mul _).const_mul _)]
  have hz1 : (∫ u, ∑ k' : Fin (i.1 + 1), ∑ ℓ' : Fin d,
      (θ.H (kf k') j * WBar ℓ' j) * (u (ik k') j * u i ℓ' * u i ℓ) ∂μU) = 0 :=
    integral_sum_eq_zero_fun _ (fun _ _ ↦ integrable_sum_fun _ fun _ _ ↦
      (hU.integrable_mul₃ _ i i j _ ℓ).const_mul _) fun _ _ ↦
      integral_sum_eq_zero_fun _ (fun _ _ ↦ (hU.integrable_mul₃ _ i i j _ ℓ).const_mul _)
        fun _ _ ↦ by rw [integral_const_mul, hU.integral_mul₃_eq_zero, mul_zero]
  rw [hz1, zero_add, integral_const_mul,
    integral_sum_eq_single_fun ℓ (fun _ ↦ (hU.integrable_mul₂ i i _ ℓ).const_mul _)
      fun ℓ' hne ↦ by rw [integral_const_mul, hU.integral_mul₂_same_row,
        ite_eq_right_iff.mpr fun h ↦ False.elim (hne h), mul_zero]]
  rw [integral_const_mul, hU.integral_mul₂_same_row, ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)]
  ring

/-! ### 3. Exact Linear Recovery (`thm: exactly-linear`) and Joint Non-Vacuity -/

private theorem sum_ite_sq_mul_sq_pos {N d : ℕ} {μU : Measure (Matrix (Fin N) (Fin d) ℝ)}
    (hU : IsMomentSymmetricPos μU) (w : Fin d → ℝ) (hw : ∃ ℓ₀, w ℓ₀ ≠ 0) (k : Fin N) (jc : Fin d) :
    0 < ∑ i : Fin N, (if k.1 ≤ i.1 then 2 * ∑ ℓ : Fin d, (w ℓ) ^ 2 *
      ∫ u, (u i ℓ) ^ 2 * (u ⟨i.1 - k.1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ jc) ^ 2 ∂μU
      else 0) := by
  obtain ⟨ℓ₀, hℓ₀⟩ := hw
  refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨k, Finset.mem_univ _, ?_⟩
  · split_ifs
    · exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (sq_nonneg _) (hU.integral_sq_mul_sq_pos _ _ _ _).le)
    · exact le_rfl
  · simp only [le_refl, ↓reduceIte]
    exact mul_pos (by norm_num) (Finset.sum_pos' (fun _ _ ↦ mul_nonneg (sq_nonneg _)
      (hU.integral_sq_mul_sq_pos _ _ _ _).le) ⟨ℓ₀, Finset.mem_univ _,
        mul_pos (sq_pos_of_ne_zero hℓ₀) (hU.integral_sq_mul_sq_pos _ _ _ _)⟩)

private theorem sum_integral_sq_mul_sq_pos {N d : ℕ} {μU : Measure (Matrix (Fin N) (Fin d) ℝ)}
    (hN : 1 ≤ N) (hU : IsMomentSymmetricPos μU) (j₁ j₂ : Fin d) :
    0 < ∑ i : Fin N, ∫ u, (u i j₁) ^ 2 * (u i j₂) ^ 2 ∂μU :=
  Finset.sum_pos' (fun i _ ↦ (hU.integral_sq_mul_sq_pos i i _ _).le)
    ⟨⟨0, hN⟩, Finset.mem_univ _, hU.integral_sq_mul_sq_pos ⟨0, hN⟩ ⟨0, hN⟩ _ _⟩

/-- Exact structural parameter characterization at a stationary point of `expectedSqLoss` for
`linearPrim WBar` under `IsMomentSymmetricPos`, `IsRowIsotropicSecondMoment`, `IsZeroMeanNoise`,
`IsNondegColumnWeights`, and `IsLinearColAligned`. -/
theorem exactly_linear_params {N d : ℕ} {μU : Measure (Matrix (Fin N) (Fin d) ℝ)}
    {μE : Measure (Matrix (Fin N) (Fin d) ℝ)} (hN : 1 ≤ N) (hU : IsMomentSymmetricPos μU)
    (hIso : IsRowIsotropicSecondMoment μU) (hE : IsZeroMeanNoise μE) {θ : BaseConvLayer N d}
    (hc : 0 + d ≤ d) (hθ : IsNondegColumnWeights 0 d hc θ) {WBar : Matrix (Fin d) (Fin d) ℝ}
    (hAlign : IsLinearColAligned 0 d hc θ.W WBar)
    (hgW : ∀ ℓ j, expectedGradW μU μE θ (linearPrim WBar) 0 hc ℓ j = 0)
    (hgK : ∀ k j, expectedGradK μU μE θ (linearPrim WBar) 0 hc k j = 0)
    (hgB₂ : ∀ i j, expectedGradB₂ μU μE θ (linearPrim WBar) 0 hc i j = 0) :
    let b : Fin d → ℝ := fun j ↦
      (∑ ℓ : Fin d, θ.W ℓ j * WBar ℓ j) / (∑ ℓ : Fin d, (θ.W ℓ j) ^ 2)
    θ.H = 0 ∧ (∀ j, b j ≠ 0) ∧ (∀ i j, θ.B₂ i j = b j) ∧
      (∀ ℓ j, θ.W ℓ j = WBar ℓ j / b j) := by
  intro b
  obtain ⟨hB₁, hθcol⟩ := isNondegColumnWeights_iff.mp hθ
  have hAl := isLinearColAligned_iff.mp hAlign; have hIso' := isRowIsotropicSecondMoment_iff.mp hIso
  have hMem := hU.memLp_linearPrim WBar
  have hWsum_pos : ∀ j : Fin d, 0 < ∑ ℓ : Fin d, (θ.W ℓ j) ^ 2 := fun j ↦ by
    obtain ⟨ℓ₀, hℓ₀⟩ := (hθcol j).2; rw [colShift_zero] at hℓ₀
    exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨ℓ₀, Finset.mem_univ _, sq_pos_of_ne_zero hℓ₀⟩
  have hb_ne : ∀ j : Fin d, b j ≠ 0 := fun j ↦ by
    have ha := (hAl j).1; rw [colShift_zero] at ha; exact div_ne_zero ha (hWsum_pos j).ne'
  have hB₂_eq : ∀ i j, θ.B₂ i j = b j := fun i j ↦ by
    have hj := colShift_zero hc j; have hg := hgB₂ i j
    rw [← hj, expectedGradB₂_colShift_eq hU hE θ (linearPrim WBar) hMem 0 hc i j] at hg
    simp_rw [hj, linearPrim_apply] at hg
    have hZ := expected_Z_mul_deriv_B₂ hU hB₁ 0 d hc i j; rw [hj] at hZ
    rw [hZ, expected_linearPrim_mul_deriv_B₂ hU hB₁ hc WBar i j] at hg
    have hv_pos : 0 < ∫ u, (u i j) ^ 2 ∂μU := hU.integral_sq_pos i j
    have hiso1 : (∑ ℓ : Fin d, (∫ u, (u i ℓ) ^ 2 ∂μU) * (θ.W ℓ j) ^ 2) =
        (∫ u, (u i j) ^ 2 ∂μU) * ∑ ℓ : Fin d, (θ.W ℓ j) ^ 2 :=
      by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [hIso' i ℓ j]
    have hiso2 : (∑ ℓ : Fin d, θ.W ℓ j * WBar ℓ j * ∫ u, (u i ℓ) ^ 2 ∂μU) =
        (∫ u, (u i j) ^ 2 ∂μU) * ∑ ℓ : Fin d, θ.W ℓ j * WBar ℓ j :=
      by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [hIso' i ℓ j]; ring
    rw [hiso1, hiso2] at hg
    have hzero : 2 * (∫ u, (u i j) ^ 2 ∂μU) *
        (θ.B₂ i j * ∑ ℓ : Fin d, (θ.W ℓ j) ^ 2 - ∑ ℓ : Fin d, θ.W ℓ j * WBar ℓ j) = 0 := by
      linarith
    exact eq_div_of_mul_eq (hWsum_pos j).ne'
      (sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left (by positivity)))
  have hH_eq : θ.H = 0 := by
    ext k j; have hj := colShift_zero hc j; have hg := hgK k j
    rw [← hj, expectedGradK_colShift_eq hU hE θ (linearPrim WBar) hMem 0 hc k j] at hg
    simp_rw [hj, linearPrim_apply] at hg
    have hterm (i : Fin N) :
        2 * ((∫ u, bcTruncZ θ u 0 d hc i j *
            deriv (fun t ↦ bcTruncZ (updateK θ k j t) u 0 d hc i j) (θ.H k j) ∂μU) -
          (∫ u, (u * WBar) i j *
            deriv (fun t ↦ bcTruncZ (updateK θ k j t) u 0 d hc i j) (θ.H k j) ∂μU)) =
          θ.H k j * (if k.1 ≤ i.1 then 2 * ∑ ℓ : Fin d, (θ.W ℓ j) ^ 2 * ∫ u, (u i ℓ) ^ 2 *
            (u ⟨i.1 - k.1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ j) ^ 2 ∂μU else 0) := by
      rw [expected_linearPrim_mul_deriv_K hU hB₁ hc WBar i k j, sub_zero]
      by_cases hk : k.1 ≤ i.1
      · have h1 := expected_Z_mul_deriv_K_of_le hU hB₁ 0 d hc i k j hk; rw [hj] at h1
        simp only [hk, ↓reduceIte, h1]; ring
      · have h1 := expected_Z_mul_deriv_K_of_gt (μU := μU) θ 0 d hc i k j (Nat.lt_of_not_ge hk)
        rw [hj] at h1; simp only [hk, ↓reduceIte, h1, mul_zero]
    simp_rw [hterm, ← Finset.mul_sum] at hg
    have hpos := sum_ite_sq_mul_sq_pos hU (fun ℓ ↦ θ.W ℓ j)
      (by obtain ⟨ℓ₀, hℓ₀⟩ := (hθcol j).2; rw [hj] at hℓ₀; exact ⟨ℓ₀, hℓ₀⟩) k j
    exact (mul_eq_zero.mp hg).resolve_right hpos.ne'
  have hW_eq : ∀ ℓ j, θ.W ℓ j = WBar ℓ j / b j := fun ℓ j ↦ by
    have hj := colShift_zero hc j; have hg := hgW ℓ j
    rw [← hj, expectedGradW_colShift_eq hU hE θ (linearPrim WBar) hMem 0 hc ℓ j] at hg
    simp_rw [hj, linearPrim_apply] at hg
    have hterm (i : Fin N) :
        2 * ((∫ u, bcTruncZ θ u 0 d hc i j *
            deriv (fun t ↦ bcTruncZ (updateW θ ℓ j t) u 0 d hc i j) (θ.W ℓ j) ∂μU) -
          (∫ u, (u * WBar) i j *
            deriv (fun t ↦ bcTruncZ (updateW θ ℓ j t) u 0 d hc i j) (θ.W ℓ j) ∂μU)) =
          (2 * b j * (θ.W ℓ j * b j - WBar ℓ j)) * ∫ u, (u i ℓ) ^ 2 ∂μU := by
      have h1 := expected_Z_mul_deriv_W hU hB₁ 0 d hc i j ℓ
      simp only [hj, hH_eq, Matrix.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_mul, Finset.sum_const_zero, mul_zero, zero_add] at h1
      rw [h1, expected_linearPrim_mul_deriv_W hU θ hc WBar i j ℓ, hB₂_eq i j]; ring
    simp_rw [hterm, ← Finset.mul_sum] at hg
    have hsum_pos : 0 < ∑ i : Fin N, ∫ u, (u i ℓ) ^ 2 ∂μU :=
      Finset.sum_pos' (fun i _ ↦ (hU.integral_sq_pos i ℓ).le)
        ⟨⟨0, hN⟩, Finset.mem_univ _, hU.integral_sq_pos ⟨0, hN⟩ ℓ⟩
    have hlin : 2 * b j * (θ.W ℓ j * b j - WBar ℓ j) = 0 :=
      (mul_eq_zero.mp hg).resolve_right hsum_pos.ne'
    exact eq_div_of_mul_eq (hb_ne j)
      (sub_eq_zero.mp ((mul_eq_zero.mp hlin).resolve_left (mul_ne_zero (by norm_num) (hb_ne j))))
  exact ⟨hH_eq, hb_ne, hB₂_eq, hW_eq⟩

/-- Exact linear recovery (`thm: exactly-linear`, with repaired row-isotropy hypothesis
`IsRowIsotropicSecondMoment μU`): at any non-degenerate, aligned stationary point of
`expectedSqLoss` for `linearPrim WBar`, `bcTruncZ θ u 0 d hc = linearPrim WBar u` identically. -/
theorem exactly_linear_recovery {N d : ℕ} {μU : Measure (Matrix (Fin N) (Fin d) ℝ)}
    {μE : Measure (Matrix (Fin N) (Fin d) ℝ)} (hN : 1 ≤ N) (hU : IsMomentSymmetricPos μU)
    (hIso : IsRowIsotropicSecondMoment μU) (hE : IsZeroMeanNoise μE) {θ : BaseConvLayer N d}
    (hc : 0 + d ≤ d) (hθ : IsNondegColumnWeights 0 d hc θ) {WBar : Matrix (Fin d) (Fin d) ℝ}
    (hAlign : IsLinearColAligned 0 d hc θ.W WBar)
    (hgW : ∀ ℓ j, expectedGradW μU μE θ (linearPrim WBar) 0 hc ℓ j = 0)
    (hgK : ∀ k j, expectedGradK μU μE θ (linearPrim WBar) 0 hc k j = 0)
    (hgB₂ : ∀ i j, expectedGradB₂ μU μE θ (linearPrim WBar) 0 hc i j = 0) :
    ∀ u : Matrix (Fin N) (Fin d) ℝ, bcTruncZ θ u 0 d hc = linearPrim WBar u := by
  obtain ⟨hH, hb_ne, hB₂, hW⟩ :=
    exactly_linear_params hN hU hIso hE hc hθ hAlign hgW hgK hgB₂
  have hB₁ : θ.B₁ = 0 := (isNondegColumnWeights_iff.mp hθ).1
  intro u; ext i j
  rw [bcTruncZ_apply_eq, colShift_zero, hB₁, Matrix.zero_apply, add_zero, hH]
  simp only [Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, hB₂ i j,
    linearPrim_apply, Matrix.mul_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [hW ℓ j, mul_assoc, div_mul_cancel₀ _ (hb_ne j)]

/-- Joint non-vacuity witness for `exactly_linear_recovery`: all hypotheses hold simultaneously on
`symFourMeasure 2 2` with a non-identity target `WBar`. -/
theorem exactly_linear_witness :
    let WBar : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 else 2
    let θ : BaseConvLayer 2 2 := { W := WBar, B₁ := 0, H := 0, B₂ := Matrix.of fun _ _ ↦ 1 }
    let hc : 0 + 2 ≤ 2 := by omega
    WBar ≠ 1 ∧ IsMomentSymmetricPos (symFourMeasure 2 2) ∧
      IsRowIsotropicSecondMoment (symFourMeasure 2 2) ∧ IsZeroMeanNoise (symFourMeasure 2 2) ∧
      IsNondegColumnWeights 0 2 hc θ ∧ IsLinearColAligned 0 2 hc θ.W WBar ∧
      (∀ ℓ j, expectedGradW (symFourMeasure 2 2) (symFourMeasure 2 2) θ
        (linearPrim WBar) 0 hc ℓ j = 0) ∧
      (∀ k j, expectedGradK (symFourMeasure 2 2) (symFourMeasure 2 2) θ
        (linearPrim WBar) 0 hc k j = 0) ∧
      (∀ i j, expectedGradB₂ (symFourMeasure 2 2) (symFourMeasure 2 2) θ
        (linearPrim WBar) 0 hc i j = 0) ∧
      (∀ u, bcTruncZ θ u 0 2 hc = linearPrim WBar u) := by
  intro WBar θ hc
  have hU := isMomentSymmetricPos_symFourMeasure 2 2
  have hIso := isRowIsotropicSecondMoment_symFourMeasure 2 2
  have hE := isZeroMeanNoise_symFourMeasure 2 2
  have hne1 : WBar ≠ 1 := fun h ↦ by have h01 := congrFun (congrFun h 0) 1; simp [WBar] at h01
  have hθ : IsNondegColumnWeights 0 2 hc θ := by
    rw [isNondegColumnWeights_iff]
    exact ⟨rfl, fun j ↦ ⟨Or.inr ⟨0, by simp [θ]⟩, ⟨j, by simp [θ, WBar, colShift_zero]⟩⟩⟩
  have hAlign : IsLinearColAligned 0 2 hc θ.W WBar := by
    rw [isLinearColAligned_iff]; intro j; refine ⟨?_, ⟨j, by simp [WBar, colShift_zero]⟩⟩
    fin_cases j <;> simp [θ, WBar, Fin.sum_univ_two] <;> norm_num
  have heq : ∀ u, bcTruncZ θ u 0 2 hc = linearPrim WBar u := fun u ↦ by
    ext i j; rw [bcTruncZ_apply_eq, colShift_zero]; simp [θ, linearPrim_apply, Matrix.mul_apply]
  have hgrads := expectedGrad_eq_zero_of_bcTruncZ_eq hU hE (hU.memLp_linearPrim WBar) hc heq
  exact ⟨hne1, hU, hIso, hE, hθ, hAlign, hgrads.1, hgrads.2.1, hgrads.2.2.2, heq⟩

/-! ### 4. Multiply Target Expectations (`lem: exp-val-of-MULTIPLY-times-partialdiv`) -/

/-- Expectation `E[(u_{i, j+a} u_{i, j+b}) (∂Z_{i, j} / ∂B₂_{i, j+c})] = 0` when `B₁ = 0`. -/
theorem expected_multiplyPrim_mul_deriv_B₂ {N d : ℕ} {μU : Measure (Matrix (Fin N) (Fin d) ℝ)}
    (hU : IsMomentSymmetricPos μU) {θ : BaseConvLayer N d} (hB₁ : θ.B₁ = 0)
    (a b c dOut : ℕ) (ha : a + dOut ≤ d) (hb : b + dOut ≤ d) (hc : c + dOut ≤ d)
    (i : Fin N) (j : Fin dOut) :
    (∫ u, multiplyPrim a b dOut ha hb u i j *
        deriv (fun t ↦ bcTruncZ (updateB₂ θ i (colShift c hc j) t) u c dOut hc i j)
          (θ.B₂ i (colShift c hc j)) ∂μU) = 0 := by
  let ja := colShift a ha j; let jb := colShift b hb j; let jc := colShift c hc j
  have hexp : (fun u ↦ multiplyPrim a b dOut ha hb u i j *
      deriv (fun t ↦ bcTruncZ (updateB₂ θ i jc t) u c dOut hc i j) (θ.B₂ i jc)) = fun u ↦
        ∑ ℓ' : Fin d, θ.W ℓ' jc * (u i ja * u i jb * u i ℓ') := by
    funext u
    have hd : deriv (fun t ↦ bcTruncZ (updateB₂ θ i jc t) u c dOut hc i j) (θ.B₂ i jc) =
        gateBranch θ u i jc :=
      (deriv_bcTruncZ_B₂_eq θ u c dOut hc i j).trans (by rw [deriv_convBranch_B₂, mul_one])
    rw [hd, multiplyPrim_apply_colShift, gateBranch_def, hB₁, Matrix.zero_apply, add_zero,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun ℓ' _ ↦ by
      change (u i ja * u i jb) * (u i ℓ' * θ.W ℓ' jc) = _; ring
  rw [hexp]
  exact integral_sum_eq_zero_fun _ (fun _ _ ↦ (hU.integrable_mul₃ i i i ja jb _).const_mul _)
    fun _ _ ↦ by rw [integral_const_mul, hU.integral_mul₃_eq_zero, mul_zero]

/-- Expectation `E[(u_{i, j+a} u_{i, j+b}) (∂Z_{i, j} / ∂K_{k, j+c})] = 0` for `k > 0` when
`B₁ = 0`. -/
theorem expected_multiplyPrim_mul_deriv_K_of_pos {N d : ℕ}
    {μU : Measure (Matrix (Fin N) (Fin d) ℝ)} (hU : IsMomentSymmetricPos μU)
    {θ : BaseConvLayer N d} (hB₁ : θ.B₁ = 0) (a b c dOut : ℕ)
    (ha : a + dOut ≤ d) (hb : b + dOut ≤ d) (hc : c + dOut ≤ d)
    (i k : Fin N) (hk0 : 0 < k.1) (j : Fin dOut) :
    (∫ u, multiplyPrim a b dOut ha hb u i j *
        deriv (fun t ↦ bcTruncZ (updateK θ k (colShift c hc j) t) u c dOut hc i j)
          (θ.H k (colShift c hc j)) ∂μU) = 0 := by
  let ja := colShift a ha j; let jb := colShift b hb j; let jc := colShift c hc j
  by_cases hki : k.1 ≤ i.1
  · let ik : Fin N := ⟨i.1 - k.1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
    have hik_ne : ik ≠ i := fun h ↦ by
      have hv := congrArg Fin.val h; dsimp [ik] at hv; omega
    have hexp : (fun u ↦ multiplyPrim a b dOut ha hb u i j *
        deriv (fun t ↦ bcTruncZ (updateK θ k jc t) u c dOut hc i j) (θ.H k jc)) = fun u ↦
          ∑ ℓ' : Fin d, θ.W ℓ' jc * (u i ja * u i jb * u i ℓ' * u ik jc) := by
      funext u
      have hd : deriv (fun t ↦ bcTruncZ (updateK θ k jc t) u c dOut hc i j) (θ.H k jc) =
          gateBranch θ u i jc * u ik jc :=
        (deriv_bcTruncZ_K_eq θ u c dOut hc i k j).trans
          (by rw [deriv_convBranch_K_of_le _ _ _ _ _ hki])
      rw [hd, multiplyPrim_apply_colShift, gateBranch_def, hB₁, Matrix.zero_apply, add_zero,
        Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun ℓ' _ ↦ by
        change (u i ja * u i jb) * (u i ℓ' * θ.W ℓ' jc * u ik jc) = _; ring
    rw [hexp]
    refine integral_sum_eq_zero_fun _
      (fun _ _ ↦ (hU.integrable_mul₄ i i i ik ja jb _ jc).const_mul _) fun ℓ' _ ↦ ?_
    rw [integral_const_mul]
    have hz : (∫ u, u i ja * u i jb * u i ℓ' * u ik jc ∂μU) = 0 := by
      apply hU.integral_mul₄_eq_zero (i, ja) (i, jb) (i, ℓ') (ik, jc)
      rintro (⟨_, h34⟩ | ⟨_, h24⟩ | ⟨h14, _⟩) <;> [exact hik_ne (Prod.mk.inj h34).1.symm;
        exact hik_ne (Prod.mk.inj h24).1.symm; exact hik_ne (Prod.mk.inj h14).1.symm]
    rw [hz, mul_zero]
  · have hz : (fun u ↦ multiplyPrim a b dOut ha hb u i j *
        deriv (fun t ↦ bcTruncZ (updateK θ k jc t) u c dOut hc i j) (θ.H k jc)) = fun _ ↦ 0 := by
      funext u
      have h1 := deriv_bcTruncZ_K_eq θ u c dOut hc i k j
      rw [deriv_convBranch_K_of_gt _ _ _ _ _ (Nat.lt_of_not_ge hki), mul_zero] at h1
      rw [h1, mul_zero]
    rw [hz, integral_zero]

private theorem expected_multiplyPrim_mul_deriv_K_zero_sum {N d : ℕ}
    {μU : Measure (Matrix (Fin N) (Fin d) ℝ)} (hU : IsMomentSymmetricPos μU)
    {θ : BaseConvLayer N d} (hB₁ : θ.B₁ = 0) (a b c dOut : ℕ)
    (ha : a + dOut ≤ d) (hb : b + dOut ≤ d) (hc : c + dOut ≤ d)
    (i k : Fin N) (hk0 : k.1 = 0) (j : Fin dOut) :
    (∫ u, multiplyPrim a b dOut ha hb u i j *
        deriv (fun t ↦ bcTruncZ (updateK θ k (colShift c hc j) t) u c dOut hc i j)
          (θ.H k (colShift c hc j)) ∂μU) =
      ∑ ℓ' : Fin d, θ.W ℓ' (colShift c hc j) *
        ∫ u, u i (colShift a ha j) * u i (colShift b hb j) * u i ℓ' *
          u i (colShift c hc j) ∂μU := by
  let ja := colShift a ha j; let jb := colShift b hb j; let jc := colShift c hc j
  have hki : k.1 ≤ i.1 := by omega
  have hik : (⟨i.1 - k.1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ : Fin N) = i := by
    ext; simp [hk0]
  have hexp : (fun u ↦ multiplyPrim a b dOut ha hb u i j *
      deriv (fun t ↦ bcTruncZ (updateK θ k jc t) u c dOut hc i j) (θ.H k jc)) = fun u ↦
        ∑ ℓ' : Fin d, θ.W ℓ' jc * (u i ja * u i jb * u i ℓ' * u i jc) := by
    funext u
    have hd : deriv (fun t ↦ bcTruncZ (updateK θ k jc t) u c dOut hc i j) (θ.H k jc) =
        gateBranch θ u i jc * u i jc :=
      (deriv_bcTruncZ_K_eq θ u c dOut hc i k j).trans
        (by rw [deriv_convBranch_K_of_le _ _ _ _ _ hki, hik])
    rw [hd, multiplyPrim_apply_colShift, gateBranch_def, hB₁, Matrix.zero_apply, add_zero,
      Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ℓ' _ ↦ by
      change (u i ja * u i jb) * (u i ℓ' * θ.W ℓ' jc * u i jc) = _; ring
  rw [hexp, integral_sum_fun _ fun _ _ ↦ (hU.integrable_mul₄ i i i i ja jb _ jc).const_mul _]
  exact Finset.sum_congr rfl fun _ _ ↦ integral_const_mul _ _

/-- Expectation `E[(u_{i, j+a} u_{i, j+b}) (∂Z_{i, j} / ∂K_{0, j+c})]` when `a = b`. -/
theorem expected_multiplyPrim_mul_deriv_K_zero_eq_of_eq_ab {N d : ℕ}
    {μU : Measure (Matrix (Fin N) (Fin d) ℝ)} (hU : IsMomentSymmetricPos μU)
    {θ : BaseConvLayer N d} (hB₁ : θ.B₁ = 0) (a b c dOut : ℕ)
    (ha : a + dOut ≤ d) (hb : b + dOut ≤ d) (hc : c + dOut ≤ d) (hab : a = b)
    (i k : Fin N) (hk0 : k.1 = 0) (j : Fin dOut) :
    (∫ u, multiplyPrim a b dOut ha hb u i j *
        deriv (fun t ↦ bcTruncZ (updateK θ k (colShift c hc j) t) u c dOut hc i j)
          (θ.H k (colShift c hc j)) ∂μU) =
      (∫ u, (u i (colShift a ha j)) ^ 2 * (u i (colShift c hc j)) ^ 2 ∂μU) *
        θ.W (colShift c hc j) (colShift c hc j) := by
  rw [expected_multiplyPrim_mul_deriv_K_zero_sum hU hB₁ a b c dOut ha hb hc i k hk0 j]
  have hjab : colShift a ha j = colShift b hb j := (colShift_eq_iff ha hb j).mpr hab
  rw [Finset.sum_eq_single (colShift c hc j)]
  · rw [← hjab]; have hsq : (fun u : Matrix (Fin N) (Fin d) ℝ ↦ u i (colShift a ha j) *
        u i (colShift a ha j) * u i (colShift c hc j) * u i (colShift c hc j)) =
        fun u ↦ (u i (colShift a ha j)) ^ 2 * (u i (colShift c hc j)) ^ 2 := by funext u; ring
    rw [hsq, mul_comm]
  · intro ℓ' _ hne
    have hz : (∫ u, u i (colShift a ha j) * u i (colShift b hb j) * u i ℓ' *
        u i (colShift c hc j) ∂μU) = 0 := by
      apply hU.integral_mul₄_eq_zero (i, colShift a ha j) (i, colShift b hb j) (i, ℓ')
        (i, colShift c hc j)
      rintro (⟨_, h34⟩ | ⟨h13, h24⟩ | ⟨h14, h23⟩)
      · exact hne (Prod.mk.inj h34).2
      · exact hne ((Prod.mk.inj h13).2.symm.trans (hjab.trans (Prod.mk.inj h24).2))
      · exact hne ((Prod.mk.inj h23).2.symm.trans (hjab.symm.trans (Prod.mk.inj h14).2))
    rw [hz, mul_zero]
  · exact fun h ↦ False.elim (h (Finset.mem_univ _))

/-- Expectation `E[(u_{i, j+a} u_{i, j+b}) (∂Z_{i, j} / ∂K_{0, j+c})]` when `a = c`. -/
theorem expected_multiplyPrim_mul_deriv_K_zero_eq_of_eq_ac {N d : ℕ}
    {μU : Measure (Matrix (Fin N) (Fin d) ℝ)} (hU : IsMomentSymmetricPos μU)
    {θ : BaseConvLayer N d} (hB₁ : θ.B₁ = 0) (a b c dOut : ℕ)
    (ha : a + dOut ≤ d) (hb : b + dOut ≤ d) (hc : c + dOut ≤ d) (hac : a = c)
    (i k : Fin N) (hk0 : k.1 = 0) (j : Fin dOut) :
    (∫ u, multiplyPrim a b dOut ha hb u i j *
        deriv (fun t ↦ bcTruncZ (updateK θ k (colShift c hc j) t) u c dOut hc i j)
          (θ.H k (colShift c hc j)) ∂μU) =
      (∫ u, (u i (colShift c hc j)) ^ 2 * (u i (colShift b hb j)) ^ 2 ∂μU) *
        θ.W (colShift b hb j) (colShift c hc j) := by
  rw [expected_multiplyPrim_mul_deriv_K_zero_sum hU hB₁ a b c dOut ha hb hc i k hk0 j]
  have hjac : colShift a ha j = colShift c hc j := (colShift_eq_iff ha hc j).mpr hac
  rw [Finset.sum_eq_single (colShift b hb j)]
  · rw [hjac]; have hsq : (fun u : Matrix (Fin N) (Fin d) ℝ ↦ u i (colShift c hc j) *
        u i (colShift b hb j) * u i (colShift b hb j) * u i (colShift c hc j)) =
        fun u ↦ (u i (colShift c hc j)) ^ 2 * (u i (colShift b hb j)) ^ 2 := by funext u; ring
    rw [hsq, mul_comm]
  · intro ℓ' _ hne
    have hz : (∫ u, u i (colShift a ha j) * u i (colShift b hb j) * u i ℓ' *
        u i (colShift c hc j) ∂μU) = 0 := by
      apply hU.integral_mul₄_eq_zero (i, colShift a ha j) (i, colShift b hb j) (i, ℓ')
        (i, colShift c hc j)
      rintro (⟨h12, h34⟩ | ⟨h13, h24⟩ | ⟨_, h23⟩)
      · exact hne ((Prod.mk.inj h34).2.trans (hjac.symm.trans (Prod.mk.inj h12).2))
      · exact hne ((Prod.mk.inj h24).2.trans (hjac.symm.trans (Prod.mk.inj h13).2)).symm
      · exact hne (Prod.mk.inj h23).2.symm
    rw [hz, mul_zero]
  · exact fun h ↦ False.elim (h (Finset.mem_univ _))

/-- Expectation `E[(u_{i, j+a} u_{i, j+b}) (∂Z_{i, j} / ∂K_{0, j+c})]` when `b = c`. -/
theorem expected_multiplyPrim_mul_deriv_K_zero_eq_of_eq_bc {N d : ℕ}
    {μU : Measure (Matrix (Fin N) (Fin d) ℝ)} (hU : IsMomentSymmetricPos μU)
    {θ : BaseConvLayer N d} (hB₁ : θ.B₁ = 0) (a b c dOut : ℕ)
    (ha : a + dOut ≤ d) (hb : b + dOut ≤ d) (hc : c + dOut ≤ d) (hbc : b = c)
    (i k : Fin N) (hk0 : k.1 = 0) (j : Fin dOut) :
    (∫ u, multiplyPrim a b dOut ha hb u i j *
        deriv (fun t ↦ bcTruncZ (updateK θ k (colShift c hc j) t) u c dOut hc i j)
          (θ.H k (colShift c hc j)) ∂μU) =
      (∫ u, (u i (colShift c hc j)) ^ 2 * (u i (colShift a ha j)) ^ 2 ∂μU) *
        θ.W (colShift a ha j) (colShift c hc j) := by
  have hcomm : (fun u ↦ multiplyPrim a b dOut ha hb u i j *
      deriv (fun t ↦ bcTruncZ (updateK θ k (colShift c hc j) t) u c dOut hc i j)
        (θ.H k (colShift c hc j))) = fun u ↦ multiplyPrim b a dOut hb ha u i j *
      deriv (fun t ↦ bcTruncZ (updateK θ k (colShift c hc j) t) u c dOut hc i j)
        (θ.H k (colShift c hc j)) := by funext u; simp only [multiplyPrim_apply, mul_comm]
  rw [hcomm]
  exact expected_multiplyPrim_mul_deriv_K_zero_eq_of_eq_ac hU hB₁ b a c dOut hb ha hc hbc i k hk0 j

/-- Expectation `E[(u_{i, j+a} u_{i, j+b}) (∂Z_{i, j} / ∂K_{0, j+c})] = 0` when `a, b, c` are
pairwise distinct. -/
theorem expected_multiplyPrim_mul_deriv_K_zero_eq_zero_of_ne {N d : ℕ}
    {μU : Measure (Matrix (Fin N) (Fin d) ℝ)} (hU : IsMomentSymmetricPos μU)
    {θ : BaseConvLayer N d} (hB₁ : θ.B₁ = 0) (a b c dOut : ℕ)
    (ha : a + dOut ≤ d) (hb : b + dOut ≤ d) (hc : c + dOut ≤ d)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (i k : Fin N) (hk0 : k.1 = 0) (j : Fin dOut) :
    (∫ u, multiplyPrim a b dOut ha hb u i j *
        deriv (fun t ↦ bcTruncZ (updateK θ k (colShift c hc j) t) u c dOut hc i j)
          (θ.H k (colShift c hc j)) ∂μU) = 0 := by
  rw [expected_multiplyPrim_mul_deriv_K_zero_sum hU hB₁ a b c dOut ha hb hc i k hk0 j]
  refine Finset.sum_eq_zero fun ℓ' _ ↦ ?_
  have hz : (∫ u, u i (colShift a ha j) * u i (colShift b hb j) * u i ℓ' *
      u i (colShift c hc j) ∂μU) = 0 := by
    apply hU.integral_mul₄_eq_zero (i, colShift a ha j) (i, colShift b hb j) (i, ℓ')
      (i, colShift c hc j)
    rintro (⟨h12, _⟩ | ⟨_, h24⟩ | ⟨h14, _⟩)
    · exact hab ((colShift_eq_iff ha hb j).mp (Prod.mk.inj h12).2)
    · exact hbc ((colShift_eq_iff hb hc j).mp (Prod.mk.inj h24).2)
    · exact hac ((colShift_eq_iff ha hc j).mp (Prod.mk.inj h14).2)
  rw [hz, mul_zero]

private theorem expected_multiplyPrim_mul_deriv_W_eq_single {N d : ℕ}
    {μU : Measure (Matrix (Fin N) (Fin d) ℝ)} (hU : IsMomentSymmetricPos μU)
    (θ : BaseConvLayer N d) (a b c dOut : ℕ)
    (ha : a + dOut ≤ d) (hb : b + dOut ≤ d) (hc : c + dOut ≤ d)
    (i : Fin N) (j : Fin dOut) (ℓ : Fin d) :
    (∫ u, multiplyPrim a b dOut ha hb u i j *
        deriv (fun t ↦ bcTruncZ (updateW θ ℓ (colShift c hc j) t) u c dOut hc i j)
          (θ.W ℓ (colShift c hc j)) ∂μU) =
      θ.H ⟨0, Nat.zero_lt_of_lt i.isLt⟩ (colShift c hc j) *
        ∫ u, u i (colShift a ha j) * u i (colShift b hb j) * u i (colShift c hc j) * u i ℓ ∂μU := by
  let ja := colShift a ha j; let jb := colShift b hb j; let jc := colShift c hc j
  let kf (r : Fin (i.1 + 1)) : Fin N :=
    ⟨r.1, Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp r.isLt) i.isLt⟩
  let ik (r : Fin (i.1 + 1)) : Fin N := ⟨i.1 - r.1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
  have hexp : (fun u ↦ multiplyPrim a b dOut ha hb u i j *
      deriv (fun t ↦ bcTruncZ (updateW θ ℓ jc t) u c dOut hc i j) (θ.W ℓ jc)) = fun u ↦
        (∑ k' : Fin (i.1 + 1), θ.H (kf k') jc * (u i ja * u i jb * u (ik k') jc * u i ℓ)) +
          θ.B₂ i jc * (u i ja * u i jb * u i ℓ) := by
    funext u
    have hd : deriv (fun t ↦ bcTruncZ (updateW θ ℓ jc t) u c dOut hc i j) (θ.W ℓ jc) =
        convBranch θ u i jc * u i ℓ :=
      (deriv_bcTruncZ_W_eq θ u c dOut hc i j ℓ).trans (by rw [deriv_gateBranch_W])
    rw [hd, multiplyPrim_apply_colShift, convBranch_eq_sum, add_mul, mul_add, Finset.sum_mul,
      Finset.mul_sum]
    congr 1; · exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · ring
  rw [hexp, integral_add
    (integrable_sum_fun _ fun _ _ ↦ (hU.integrable_mul₄ i i _ i ja jb jc ℓ).const_mul _)
    ((hU.integrable_mul₃ i i i ja jb ℓ).const_mul _),
    integral_const_mul, hU.integral_mul₃_eq_zero, mul_zero, add_zero]
  let k0 : Fin (i.1 + 1) := ⟨0, Nat.succ_pos i.1⟩
  rw [integral_sum_eq_single_fun k0 (fun _ ↦ (hU.integrable_mul₄ i i _ i ja jb jc ℓ).const_mul _)
    fun k' hk' ↦ by
      have hik_ne : ik k' ≠ i := fun h ↦ by
        have hv := congrArg Fin.val h; dsimp [ik] at hv
        have hk0 : k'.1 ≠ 0 := fun hz ↦ hk' (Fin.ext hz); omega
      rw [integral_const_mul]
      have hz : (∫ u, u i ja * u i jb * u (ik k') jc * u i ℓ ∂μU) = 0 := by
        apply hU.integral_mul₄_eq_zero (i, ja) (i, jb) (ik k', jc) (i, ℓ)
        rintro (⟨_, h34⟩ | ⟨h13, _⟩ | ⟨_, h23⟩) <;>
          [exact hik_ne (Prod.mk.inj h34).1; exact hik_ne (Prod.mk.inj h13).1.symm;
            exact hik_ne (Prod.mk.inj h23).1.symm]
      rw [hz, mul_zero]]
  rw [show kf k0 = ⟨0, Nat.zero_lt_of_lt i.isLt⟩ from Fin.ext rfl,
    show ik k0 = i from Fin.ext (Nat.sub_zero i.1), integral_const_mul]

/-- Expectation `E[(u_{i, j+a} u_{i, j+b}) (∂Z_{i, j} / ∂W_{j+a, j+c})]` when `b = c`. -/
theorem expected_multiplyPrim_mul_deriv_W_eq_of_bc {N d : ℕ}
    {μU : Measure (Matrix (Fin N) (Fin d) ℝ)} (hU : IsMomentSymmetricPos μU)
    (θ : BaseConvLayer N d) (a b c dOut : ℕ)
    (ha : a + dOut ≤ d) (hb : b + dOut ≤ d) (hc : c + dOut ≤ d) (hbc : b = c)
    (i : Fin N) (j : Fin dOut) :
    (∫ u, multiplyPrim a b dOut ha hb u i j *
        deriv (fun t ↦ bcTruncZ (updateW θ (colShift a ha j) (colShift c hc j) t) u c dOut hc i j)
          (θ.W (colShift a ha j) (colShift c hc j)) ∂μU) =
      (∫ u, (u i (colShift c hc j)) ^ 2 * (u i (colShift a ha j)) ^ 2 ∂μU) *
        θ.H ⟨0, Nat.zero_lt_of_lt i.isLt⟩ (colShift c hc j) := by
  rw [expected_multiplyPrim_mul_deriv_W_eq_single hU θ a b c dOut ha hb hc i j (colShift a ha j),
    (colShift_eq_iff hb hc j).mpr hbc]
  have hsq : (fun u : Matrix (Fin N) (Fin d) ℝ ↦ u i (colShift a ha j) * u i (colShift c hc j) *
      u i (colShift c hc j) * u i (colShift a ha j)) =
      fun u ↦ (u i (colShift c hc j)) ^ 2 * (u i (colShift a ha j)) ^ 2 := by funext u; ring
  rw [hsq, mul_comm]

/-- Expectation `E[(u_{i, j+a} u_{i, j+b}) (∂Z_{i, j} / ∂W_{j+b, j+c})]` when `a = c`. -/
theorem expected_multiplyPrim_mul_deriv_W_eq_of_ac {N d : ℕ}
    {μU : Measure (Matrix (Fin N) (Fin d) ℝ)} (hU : IsMomentSymmetricPos μU)
    (θ : BaseConvLayer N d) (a b c dOut : ℕ)
    (ha : a + dOut ≤ d) (hb : b + dOut ≤ d) (hc : c + dOut ≤ d) (hac : a = c)
    (i : Fin N) (j : Fin dOut) :
    (∫ u, multiplyPrim a b dOut ha hb u i j *
        deriv (fun t ↦ bcTruncZ (updateW θ (colShift b hb j) (colShift c hc j) t) u c dOut hc i j)
          (θ.W (colShift b hb j) (colShift c hc j)) ∂μU) =
      (∫ u, (u i (colShift c hc j)) ^ 2 * (u i (colShift b hb j)) ^ 2 ∂μU) *
        θ.H ⟨0, Nat.zero_lt_of_lt i.isLt⟩ (colShift c hc j) := by
  have hcomm : (fun u ↦ multiplyPrim a b dOut ha hb u i j *
      deriv (fun t ↦ bcTruncZ (updateW θ (colShift b hb j) (colShift c hc j) t) u c dOut hc i j)
        (θ.W (colShift b hb j) (colShift c hc j))) = fun u ↦ multiplyPrim b a dOut hb ha u i j *
      deriv (fun t ↦ bcTruncZ (updateW θ (colShift b hb j) (colShift c hc j) t) u c dOut hc i j)
        (θ.W (colShift b hb j) (colShift c hc j)) :=
    funext fun _ ↦ by simp only [multiplyPrim_apply, mul_comm]
  rw [hcomm]; exact expected_multiplyPrim_mul_deriv_W_eq_of_bc hU θ b a c dOut hb ha hc hac i j

/-- Expectation `E[(u_{i, j+a} u_{i, j+b}) (∂Z_{i, j} / ∂W_{j+c, j+c})]` when `a = b`. -/
theorem expected_multiplyPrim_mul_deriv_W_eq_of_ab {N d : ℕ}
    {μU : Measure (Matrix (Fin N) (Fin d) ℝ)} (hU : IsMomentSymmetricPos μU)
    (θ : BaseConvLayer N d) (a b c dOut : ℕ)
    (ha : a + dOut ≤ d) (hb : b + dOut ≤ d) (hc : c + dOut ≤ d) (hab : a = b)
    (i : Fin N) (j : Fin dOut) :
    (∫ u, multiplyPrim a b dOut ha hb u i j *
        deriv (fun t ↦ bcTruncZ (updateW θ (colShift c hc j) (colShift c hc j) t) u c dOut hc i j)
          (θ.W (colShift c hc j) (colShift c hc j)) ∂μU) =
      (∫ u, (u i (colShift a ha j)) ^ 2 * (u i (colShift c hc j)) ^ 2 ∂μU) *
        θ.H ⟨0, Nat.zero_lt_of_lt i.isLt⟩ (colShift c hc j) := by
  rw [expected_multiplyPrim_mul_deriv_W_eq_single hU θ a b c dOut ha hb hc i j (colShift c hc j),
    ← (colShift_eq_iff ha hb j).mpr hab]
  have hsq : (fun u : Matrix (Fin N) (Fin d) ℝ ↦ u i (colShift a ha j) * u i (colShift a ha j) *
      u i (colShift c hc j) * u i (colShift c hc j)) =
      fun u ↦ (u i (colShift a ha j)) ^ 2 * (u i (colShift c hc j)) ^ 2 := funext fun _ ↦ by ring
  rw [hsq, mul_comm]

/-- Expectation `E[(u_{i, j+a} u_{i, j+b}) (∂Z_{i, j} / ∂W_{ℓ, j+c})] = 0` outside the three
matching cases. -/
theorem expected_multiplyPrim_mul_deriv_W_eq_zero_of_ne {N d : ℕ}
    {μU : Measure (Matrix (Fin N) (Fin d) ℝ)} (hU : IsMomentSymmetricPos μU)
    (θ : BaseConvLayer N d) (a b c dOut : ℕ)
    (ha : a + dOut ≤ d) (hb : b + dOut ≤ d) (hc : c + dOut ≤ d)
    (i : Fin N) (j : Fin dOut) (ℓ : Fin d)
    (h1 : ¬ (ℓ = colShift a ha j ∧ b = c))
    (h2 : ¬ (ℓ = colShift b hb j ∧ a = c))
    (h3 : ¬ (ℓ = colShift c hc j ∧ a = b)) :
    (∫ u, multiplyPrim a b dOut ha hb u i j *
        deriv (fun t ↦ bcTruncZ (updateW θ ℓ (colShift c hc j) t) u c dOut hc i j)
          (θ.W ℓ (colShift c hc j)) ∂μU) = 0 := by
  rw [expected_multiplyPrim_mul_deriv_W_eq_single hU θ a b c dOut ha hb hc i j ℓ]
  have hz : (∫ u, u i (colShift a ha j) * u i (colShift b hb j) * u i (colShift c hc j) *
      u i ℓ ∂μU) = 0 := by
    apply hU.integral_mul₄_eq_zero (i, colShift a ha j) (i, colShift b hb j)
      (i, colShift c hc j) (i, ℓ)
    rintro (⟨h12, h34⟩ | ⟨h13, h24⟩ | ⟨h14, h23⟩)
    · exact h3 ⟨(Prod.mk.inj h34).2.symm, (colShift_eq_iff ha hb j).mp (Prod.mk.inj h12).2⟩
    · exact h2 ⟨(Prod.mk.inj h24).2.symm, (colShift_eq_iff ha hc j).mp (Prod.mk.inj h13).2⟩
    · exact h1 ⟨(Prod.mk.inj h14).2.symm, (colShift_eq_iff hb hc j).mp (Prod.mk.inj h23).2⟩
  rw [hz, mul_zero]

/-! ### 5. Exact Multiply and Square Recovery (`thm: exactly-multiply`, `cor: exactly-square`) -/

/-- Symmetry of the `Multiply` primitive in its two column offsets `a` and `b`. -/
theorem multiplyPrim_comm {N D : ℕ} (a b dOut : ℕ) (ha : a + dOut ≤ D) (hb : b + dOut ≤ D) :
    multiplyPrim (N := N) a b dOut ha hb = multiplyPrim (N := N) b a dOut hb ha := by
  ext u i j; simp only [multiplyPrim_apply, mul_comm]

private theorem sum_fin_succ_eq_zero_term {N : ℕ} (hN : 1 ≤ N) (i : Fin N)
    {g : Fin N → ℝ} (hg : ∀ k : Fin N, 0 < k.1 → g k = 0) (f : Fin N → ℝ) :
    (∑ k : Fin (i.1 + 1),
        g ⟨k.1, Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp k.isLt) i.isLt⟩ *
          f ⟨i.1 - k.1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩) =
      g ⟨0, hN⟩ * f i := by
  let k0 : Fin (i.1 + 1) := ⟨0, Nat.succ_pos i.1⟩
  rw [Finset.sum_eq_single k0]
  · rw [show (⟨k0.1, Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp k0.isLt) i.isLt⟩ : Fin N) =
        ⟨0, hN⟩ from Fin.ext rfl,
      show (⟨i.1 - k0.1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ : Fin N) = i from
        Fin.ext (Nat.sub_zero i.1)]
  · intro k' _ hk'; rw [hg _ (Nat.pos_of_ne_zero fun hz ↦ hk' (Fin.ext hz)), zero_mul]
  · exact fun h ↦ False.elim (h (Finset.mem_univ _))

/-- Exact parameter characterization on active columns `[a, a + dOut)` at a stationary point of
`expectedSqLoss` for `multiplyPrim a b dOut ha hb`. -/
theorem exactly_multiply_params_left {N d a b dOut : ℕ}
    {μU : Measure (Matrix (Fin N) (Fin d) ℝ)} {μE : Measure (Matrix (Fin N) (Fin dOut) ℝ)}
    (hN : 1 ≤ N) (ha : a + dOut ≤ d) (hb : b + dOut ≤ d) (hU : IsMomentSymmetricPos μU)
    (hE : IsZeroMeanNoise μE) {θ : BaseConvLayer N d}
    (hθ : IsNondegColumnWeights a dOut ha θ)
    (hgW : ∀ (ℓ : Fin d) (j : Fin dOut),
      expectedGradW μU μE θ (multiplyPrim a b dOut ha hb) a ha ℓ (colShift a ha j) = 0)
    (hgK : ∀ (k : Fin N) (j : Fin dOut),
      expectedGradK μU μE θ (multiplyPrim a b dOut ha hb) a ha k (colShift a ha j) = 0)
    (hgB₂ : ∀ (i : Fin N) (j : Fin dOut),
      expectedGradB₂ μU μE θ (multiplyPrim a b dOut ha hb) a ha i (colShift a ha j) = 0) :
    (∀ (i : Fin N) (j : Fin dOut), θ.B₂ i (colShift a ha j) = 0) ∧
      (∀ (k : Fin N) (j : Fin dOut), 0 < k.1 → θ.H k (colShift a ha j) = 0) ∧
      (∀ (j : Fin dOut) (ℓ : Fin d), ℓ ≠ colShift b hb j → θ.W ℓ (colShift a ha j) = 0) ∧
      (∀ j : Fin dOut, θ.W (colShift b hb j) (colShift a ha j) ≠ 0 ∧
        θ.H ⟨0, hN⟩ (colShift a ha j) = (θ.W (colShift b hb j) (colShift a ha j))⁻¹) := by
  obtain ⟨hB₁, hθcol⟩ := isNondegColumnWeights_iff.mp hθ
  have hMem := hU.memLp_multiplyPrim a b dOut ha hb
  have hB₂_eq : ∀ (i : Fin N) (j : Fin dOut), θ.B₂ i (colShift a ha j) = 0 := fun i j ↦ by
    have hg := hgB₂ i j
    rw [expectedGradB₂_colShift_eq hU hE θ (multiplyPrim a b dOut ha hb) hMem a ha i j,
      expected_Z_mul_deriv_B₂ hU hB₁ a dOut ha i j,
      expected_multiplyPrim_mul_deriv_B₂ hU hB₁ a b a dOut ha hb ha i j, sub_zero] at hg
    obtain ⟨ℓ₀, hℓ₀⟩ := (hθcol j).2
    have hpos : 0 < ∑ ℓ' : Fin d, (∫ u, (u i ℓ') ^ 2 ∂μU) * (θ.W ℓ' (colShift a ha j)) ^ 2 :=
      Finset.sum_pos' (fun ℓ' _ ↦ mul_nonneg (hU.integral_sq_pos i ℓ').le (sq_nonneg _))
        ⟨ℓ₀, Finset.mem_univ _, mul_pos (hU.integral_sq_pos i ℓ₀) (sq_pos_of_ne_zero hℓ₀)⟩
    have hfac : 2 * θ.B₂ i (colShift a ha j) *
        ∑ ℓ' : Fin d, (∫ u, (u i ℓ') ^ 2 ∂μU) * (θ.W ℓ' (colShift a ha j)) ^ 2 = 0 := by linarith
    linarith [(mul_eq_zero.mp hfac).resolve_right hpos.ne']
  have hK_pos_eq : ∀ (k : Fin N) (j : Fin dOut), 0 < k.1 → θ.H k (colShift a ha j) = 0 :=
    fun k j hk0 ↦ by
      have hg := hgK k j
      rw [expectedGradK_colShift_eq hU hE θ (multiplyPrim a b dOut ha hb) hMem a ha k j] at hg
      have hterm (i : Fin N) :
          2 * ((∫ u, bcTruncZ θ u a dOut ha i j *
              deriv (fun t ↦ bcTruncZ (updateK θ k (colShift a ha j) t) u a dOut ha i j)
                (θ.H k (colShift a ha j)) ∂μU) -
            (∫ u, multiplyPrim a b dOut ha hb u i j *
              deriv (fun t ↦ bcTruncZ (updateK θ k (colShift a ha j) t) u a dOut ha i j)
                (θ.H k (colShift a ha j)) ∂μU)) = θ.H k (colShift a ha j) *
            (if k.1 ≤ i.1 then 2 * ∑ ℓ' : Fin d, (θ.W ℓ' (colShift a ha j)) ^ 2 *
              ∫ u, (u i ℓ') ^ 2 * (u ⟨i.1 - k.1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
                (colShift a ha j)) ^ 2 ∂μU else 0) := by
        rw [expected_multiplyPrim_mul_deriv_K_of_pos hU hB₁ a b a dOut ha hb ha i k hk0 j, sub_zero]
        by_cases hki : k.1 ≤ i.1
        · simp only [hki, ↓reduceIte, expected_Z_mul_deriv_K_of_le hU hB₁ a dOut ha i k j hki]; ring
        · simp only [hki, ↓reduceIte,
            expected_Z_mul_deriv_K_of_gt θ a dOut ha i k j (Nat.lt_of_not_ge hki), mul_zero]
      simp_rw [hterm, ← Finset.mul_sum] at hg
      have hpos := sum_ite_sq_mul_sq_pos hU (fun ℓ' ↦ θ.W ℓ' (colShift a ha j))
        (hθcol j).2 k (colShift a ha j)
      exact (mul_eq_zero.mp hg).resolve_right hpos.ne'
  have hK0_ne : ∀ j : Fin dOut, θ.H ⟨0, hN⟩ (colShift a ha j) ≠ 0 := fun j ↦ by
    rcases (hθcol j).1 with ⟨k, hk⟩ | ⟨i, hi⟩
    · by_cases hk0 : k.1 = 0
      · exact (Fin.ext hk0 : k = ⟨0, hN⟩) ▸ hk
      · exact False.elim (hk (hK_pos_eq k j (Nat.pos_of_ne_zero hk0)))
    · exact False.elim (hi (hB₂_eq i j))
  have hT1_W (i : Fin N) (j : Fin dOut) (ℓ : Fin d) :
      (∫ u, bcTruncZ θ u a dOut ha i j *
          deriv (fun t ↦ bcTruncZ (updateW θ ℓ (colShift a ha j) t) u a dOut ha i j)
            (θ.W ℓ (colShift a ha j)) ∂μU) =
        θ.W ℓ (colShift a ha j) * (θ.H ⟨0, hN⟩ (colShift a ha j)) ^ 2 *
          ∫ u, (u i (colShift a ha j)) ^ 2 * (u i ℓ) ^ 2 ∂μU := by
    rw [expected_Z_mul_deriv_W hU hB₁ a dOut ha i j ℓ, hB₂_eq i j]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, add_zero]
    rw [sum_fin_succ_eq_zero_term hN i (g := fun k ↦ (θ.H k (colShift a ha j)) ^ 2)
      (fun k hk ↦ by rw [hK_pos_eq k j hk, zero_pow (by decide)])
      (fun r ↦ ∫ u, (u r (colShift a ha j)) ^ 2 * (u i ℓ) ^ 2 ∂μU)]; ring
  have hW_ne_eq : ∀ (j : Fin dOut) (ℓ : Fin d),
      ℓ ≠ colShift b hb j → θ.W ℓ (colShift a ha j) = 0 := fun j ℓ hne ↦ by
    have hg := hgW ℓ j
    rw [expectedGradW_colShift_eq hU hE θ (multiplyPrim a b dOut ha hb) hMem a ha ℓ j] at hg
    have h1 : ¬ (ℓ = colShift a ha j ∧ b = a) := fun ⟨hl, hba⟩ ↦
      hne (hl.trans ((colShift_eq_iff ha hb j).mpr hba.symm))
    have h2 : ¬ (ℓ = colShift b hb j ∧ a = a) := fun ⟨hl, _⟩ ↦ hne hl
    have h3 : ¬ (ℓ = colShift a ha j ∧ a = b) := fun ⟨hl, hab⟩ ↦
      hne (hl.trans ((colShift_eq_iff ha hb j).mpr hab))
    have hterm (i : Fin N) :
        2 * ((∫ u, bcTruncZ θ u a dOut ha i j *
            deriv (fun t ↦ bcTruncZ (updateW θ ℓ (colShift a ha j) t) u a dOut ha i j)
              (θ.W ℓ (colShift a ha j)) ∂μU) -
          (∫ u, multiplyPrim a b dOut ha hb u i j *
            deriv (fun t ↦ bcTruncZ (updateW θ ℓ (colShift a ha j) t) u a dOut ha i j)
              (θ.W ℓ (colShift a ha j)) ∂μU)) =
          (2 * θ.W ℓ (colShift a ha j) * (θ.H ⟨0, hN⟩ (colShift a ha j)) ^ 2) *
            ∫ u, (u i (colShift a ha j)) ^ 2 * (u i ℓ) ^ 2 ∂μU := by
      rw [hT1_W i j ℓ, expected_multiplyPrim_mul_deriv_W_eq_zero_of_ne hU θ a b a dOut
        ha hb ha i j ℓ h1 h2 h3, sub_zero]; ring
    simp_rw [hterm, ← Finset.mul_sum] at hg
    have hpos := sum_integral_sq_mul_sq_pos hN hU (colShift a ha j) ℓ
    have hlin : 2 * θ.W ℓ (colShift a ha j) * (θ.H ⟨0, hN⟩ (colShift a ha j)) ^ 2 = 0 :=
      (mul_eq_zero.mp hg).resolve_right hpos.ne'
    linarith [(mul_eq_zero.mp hlin).resolve_right (pow_ne_zero 2 (hK0_ne j))]
  have hWK_eq : ∀ j : Fin dOut, θ.W (colShift b hb j) (colShift a ha j) ≠ 0 ∧
      θ.H ⟨0, hN⟩ (colShift a ha j) = (θ.W (colShift b hb j) (colShift a ha j))⁻¹ := fun j ↦ by
    have hW_ne : θ.W (colShift b hb j) (colShift a ha j) ≠ 0 := by
      obtain ⟨ℓ₀, hℓ₀⟩ := (hθcol j).2
      by_cases hl : ℓ₀ = colShift b hb j
      · exact hl ▸ hℓ₀
      · exact False.elim (hℓ₀ (hW_ne_eq j ℓ₀ hl))
    have hg := hgW (colShift b hb j) j
    rw [expectedGradW_colShift_eq hU hE θ (multiplyPrim a b dOut ha hb) hMem a ha
      (colShift b hb j) j] at hg
    have hterm (i : Fin N) :
        2 * ((∫ u, bcTruncZ θ u a dOut ha i j *
            deriv (fun t ↦ bcTruncZ (updateW θ (colShift b hb j) (colShift a ha j) t)
                u a dOut ha i j) (θ.W (colShift b hb j) (colShift a ha j)) ∂μU) -
          (∫ u, multiplyPrim a b dOut ha hb u i j *
            deriv (fun t ↦ bcTruncZ (updateW θ (colShift b hb j) (colShift a ha j) t)
                u a dOut ha i j) (θ.W (colShift b hb j) (colShift a ha j)) ∂μU)) =
          (2 * θ.H ⟨0, hN⟩ (colShift a ha j) *
            (θ.W (colShift b hb j) (colShift a ha j) * θ.H ⟨0, hN⟩ (colShift a ha j) - 1)) *
            ∫ u, (u i (colShift a ha j)) ^ 2 * (u i (colShift b hb j)) ^ 2 ∂μU := by
      rw [hT1_W i j (colShift b hb j),
        expected_multiplyPrim_mul_deriv_W_eq_of_ac hU θ a b a dOut ha hb ha rfl i j]; ring
    simp_rw [hterm, ← Finset.mul_sum] at hg
    have hpos := sum_integral_sq_mul_sq_pos hN hU (colShift a ha j) (colShift b hb j)
    have hlin : 2 * θ.H ⟨0, hN⟩ (colShift a ha j) *
        (θ.W (colShift b hb j) (colShift a ha j) * θ.H ⟨0, hN⟩ (colShift a ha j) - 1) = 0 :=
      (mul_eq_zero.mp hg).resolve_right hpos.ne'
    have hprod : θ.W (colShift b hb j) (colShift a ha j) * θ.H ⟨0, hN⟩ (colShift a ha j) = 1 :=
      sub_eq_zero.mp ((mul_eq_zero.mp hlin).resolve_left (mul_ne_zero (by norm_num) (hK0_ne j)))
    exact ⟨hW_ne, eq_inv_of_mul_eq_one_right hprod⟩
  exact ⟨hB₂_eq, hK_pos_eq, hW_ne_eq, hWK_eq⟩

/-- Exact `Multiply` recovery (`thm: exactly-multiply`, case `c = a`): at any non-degenerate
stationary point of `expectedSqLoss` for `multiplyPrim a b dOut ha hb`, `bcTruncZ θ u a dOut ha`
equals `multiplyPrim a b dOut ha hb u` for every input matrix `u`. -/
theorem exactly_multiply_recovery {N d a b dOut : ℕ}
    {μU : Measure (Matrix (Fin N) (Fin d) ℝ)} {μE : Measure (Matrix (Fin N) (Fin dOut) ℝ)}
    (hN : 1 ≤ N) (ha : a + dOut ≤ d) (hb : b + dOut ≤ d) (hU : IsMomentSymmetricPos μU)
    (hE : IsZeroMeanNoise μE) {θ : BaseConvLayer N d}
    (hθ : IsNondegColumnWeights a dOut ha θ)
    (hgW : ∀ (ℓ : Fin d) (j : Fin dOut),
      expectedGradW μU μE θ (multiplyPrim a b dOut ha hb) a ha ℓ (colShift a ha j) = 0)
    (hgK : ∀ (k : Fin N) (j : Fin dOut),
      expectedGradK μU μE θ (multiplyPrim a b dOut ha hb) a ha k (colShift a ha j) = 0)
    (hgB₂ : ∀ (i : Fin N) (j : Fin dOut),
      expectedGradB₂ μU μE θ (multiplyPrim a b dOut ha hb) a ha i (colShift a ha j) = 0) :
    ∀ u : Matrix (Fin N) (Fin d) ℝ, bcTruncZ θ u a dOut ha = multiplyPrim a b dOut ha hb u := by
  obtain ⟨hB₂, hKpos, hWne, hWK⟩ :=
    exactly_multiply_params_left hN ha hb hU hE hθ hgW hgK hgB₂
  have hB₁ : θ.B₁ = 0 := (isNondegColumnWeights_iff.mp hθ).1
  intro u; ext i j
  rw [bcTruncZ_apply_eq, hB₁, Matrix.zero_apply, add_zero, hB₂ i j, add_zero,
    multiplyPrim_apply_colShift]
  have hsumW : (∑ ℓ : Fin d, u i ℓ * θ.W ℓ (colShift a ha j)) =
      u i (colShift b hb j) * θ.W (colShift b hb j) (colShift a ha j) :=
    Finset.sum_eq_single (colShift b hb j) (fun ℓ _ hne ↦ by rw [hWne j ℓ hne, mul_zero])
      (fun h ↦ False.elim (h (Finset.mem_univ _)))
  have hsumK := sum_fin_succ_eq_zero_term hN i (g := fun k ↦ θ.H k (colShift a ha j))
    (fun k hk ↦ hKpos k j hk) (fun r ↦ u r (colShift a ha j))
  rw [hsumW, hsumK]
  have hprod : θ.W (colShift b hb j) (colShift a ha j) * θ.H ⟨0, hN⟩ (colShift a ha j) = 1 := by
    rw [(hWK j).2, mul_inv_cancel₀ (hWK j).1]
  calc (u i (colShift b hb j) * θ.W (colShift b hb j) (colShift a ha j)) *
        (θ.H ⟨0, hN⟩ (colShift a ha j) * u i (colShift a ha j))
      = (u i (colShift a ha j) * u i (colShift b hb j)) *
          (θ.W (colShift b hb j) (colShift a ha j) * θ.H ⟨0, hN⟩ (colShift a ha j)) := by ring
    _ = u i (colShift a ha j) * u i (colShift b hb j) := by rw [hprod, mul_one]

/-- Symmetric corollary of `exactly_multiply_recovery` for output slice `c = b`. -/
theorem exactly_multiply_recovery_right {N d a b dOut : ℕ}
    {μU : Measure (Matrix (Fin N) (Fin d) ℝ)} {μE : Measure (Matrix (Fin N) (Fin dOut) ℝ)}
    (hN : 1 ≤ N) (ha : a + dOut ≤ d) (hb : b + dOut ≤ d) (hU : IsMomentSymmetricPos μU)
    (hE : IsZeroMeanNoise μE) {θ : BaseConvLayer N d}
    (hθ : IsNondegColumnWeights b dOut hb θ)
    (hgW : ∀ (ℓ : Fin d) (j : Fin dOut),
      expectedGradW μU μE θ (multiplyPrim a b dOut ha hb) b hb ℓ (colShift b hb j) = 0)
    (hgK : ∀ (k : Fin N) (j : Fin dOut),
      expectedGradK μU μE θ (multiplyPrim a b dOut ha hb) b hb k (colShift b hb j) = 0)
    (hgB₂ : ∀ (i : Fin N) (j : Fin dOut),
      expectedGradB₂ μU μE θ (multiplyPrim a b dOut ha hb) b hb i (colShift b hb j) = 0) :
    ∀ u : Matrix (Fin N) (Fin d) ℝ, bcTruncZ θ u b dOut hb = multiplyPrim a b dOut ha hb u := by
  rw [multiplyPrim_comm] at hgW hgK hgB₂ ⊢
  exact exactly_multiply_recovery hN hb ha hU hE hθ hgW hgK hgB₂

/-- Joint non-vacuity witness for `exactly_multiply_recovery`: all hypotheses hold jointly on
`symFourMeasure 2 4` and `symFourMeasure 2 2` with `a = 0, b = 2, dOut = 2` and non-unit weights. -/
theorem exactly_multiply_witness :
    let ha : 0 + 2 ≤ 4 := by omega
    let hb : 2 + 2 ≤ 4 := by omega
    let θ : BaseConvLayer 2 4 :=
      { W := Matrix.of fun ℓ j' ↦
          if j'.1 < 2 ∧ ℓ.1 = 2 + j'.1 then ((j'.1 + 2 : ℕ) : ℝ) else 0
        B₁ := 0
        H := Matrix.of fun k j' ↦
          if k.1 = 0 ∧ j'.1 < 2 then (((j'.1 + 2 : ℕ) : ℝ))⁻¹ else 0
        B₂ := 0 }
    IsMomentSymmetricPos (symFourMeasure 2 4) ∧
      IsZeroMeanNoise (symFourMeasure 2 2) ∧
      IsNondegColumnWeights 0 2 ha θ ∧
      (∀ (ℓ : Fin 4) (j : Fin 2), expectedGradW (symFourMeasure 2 4) (symFourMeasure 2 2) θ
        (multiplyPrim 0 2 2 ha hb) 0 ha ℓ (colShift 0 ha j) = 0) ∧
      (∀ (k : Fin 2) (j : Fin 2), expectedGradK (symFourMeasure 2 4) (symFourMeasure 2 2) θ
        (multiplyPrim 0 2 2 ha hb) 0 ha k (colShift 0 ha j) = 0) ∧
      (∀ (i : Fin 2) (j : Fin 2), expectedGradB₂ (symFourMeasure 2 4) (symFourMeasure 2 2) θ
        (multiplyPrim 0 2 2 ha hb) 0 ha i (colShift 0 ha j) = 0) ∧
      (∀ u, bcTruncZ θ u 0 2 ha = multiplyPrim 0 2 2 ha hb u) := by
  intro ha hb θ
  have hU := isMomentSymmetricPos_symFourMeasure 2 4
  have hE := isZeroMeanNoise_symFourMeasure 2 2
  have hθ : IsNondegColumnWeights 0 2 ha θ := by
    rw [isNondegColumnWeights_iff]
    refine ⟨rfl, fun j ↦ ⟨Or.inl ⟨0, ?_⟩, ⟨colShift 2 hb j, ?_⟩⟩⟩
    · fin_cases j <;> simp [θ, colShift_fin]; norm_num
    · fin_cases j <;> simp [θ, colShift_fin]; norm_num
  have heq : ∀ u, bcTruncZ θ u 0 2 ha = multiplyPrim 0 2 2 ha hb u := fun u ↦ by
    ext i j; rw [bcTruncZ_apply_eq, multiplyPrim_apply]
    fin_cases i <;> fin_cases j <;>
      simp [θ, colShift_fin, Fin.sum_univ_four] <;> norm_num <;> ring
  have hgrads :=
    expectedGrad_eq_zero_of_bcTruncZ_eq hU hE (hU.memLp_multiplyPrim 0 2 2 ha hb) ha heq
  exact ⟨hU, hE, hθ, fun ℓ j ↦ hgrads.1 ℓ _, fun k j ↦ hgrads.2.1 k _,
    fun i j ↦ hgrads.2.2.2 i _, heq⟩

/-- Exact `Square` recovery (`cor: exactly-square`), deduced directly from
`exactly_multiply_recovery` and `squarePrim_eq_multiplyPrim`. -/
theorem exactly_square_recovery {N d : ℕ}
    {μU : Measure (Matrix (Fin N) (Fin d) ℝ)} {μE : Measure (Matrix (Fin N) (Fin d) ℝ)}
    (hN : 1 ≤ N) (hU : IsMomentSymmetricPos μU) (hE : IsZeroMeanNoise μE)
    {θ : BaseConvLayer N d} (hc : 0 + d ≤ d) (hθ : IsNondegColumnWeights 0 d hc θ)
    (hgW : ∀ ℓ j, expectedGradW μU μE θ squarePrim 0 hc ℓ j = 0)
    (hgK : ∀ k j, expectedGradK μU μE θ squarePrim 0 hc k j = 0)
    (hgB₂ : ∀ i j, expectedGradB₂ μU μE θ squarePrim 0 hc i j = 0) :
    ∀ u : Matrix (Fin N) (Fin d) ℝ, bcTruncZ θ u 0 d hc = squarePrim u := by
  have hsq : (squarePrim : Matrix (Fin N) (Fin d) ℝ → Matrix (Fin N) (Fin d) ℝ) =
      multiplyPrim 0 0 d hc hc := funext fun u ↦ squarePrim_eq_multiplyPrim u
  rw [hsq]
  exact exactly_multiply_recovery hN hc hc hU hE hθ (fun ℓ j ↦ hsq ▸ hgW ℓ (colShift 0 hc j))
    (fun k j ↦ hsq ▸ hgK k (colShift 0 hc j)) (fun i j ↦ hsq ▸ hgB₂ i (colShift 0 hc j))

/-! ### 6. Complement of Non-Degeneracy and Zero-Gradient Non-Recovery (`def: not-assumption`) -/

/-- Complement `(assumption)^c` (`def: not-assumption` under the section convention `B₁ = 0`):
`B₁ = 0`, `B₂ = 0`, and in every column `j`, either `W[:, j] = 0` and `K[0, j] = 0`, or
`K[:, j] = 0` and `W[j, j] = 0`. -/
def SatisfiesNotAssumption {N d : ℕ} (θ : BaseConvLayer N d) : Prop :=
  θ.B₁ = 0 ∧ θ.B₂ = 0 ∧
    ∀ j : Fin d,
      ((∀ ℓ : Fin d, θ.W ℓ j = 0) ∧ (∀ k : Fin N, k.1 = 0 → θ.H k j = 0)) ∨
        ((∀ k : Fin N, θ.H k j = 0) ∧ θ.W j j = 0)

theorem satisfiesNotAssumption_def {N d : ℕ} (θ : BaseConvLayer N d) :
    SatisfiesNotAssumption θ = (θ.B₁ = 0 ∧ θ.B₂ = 0 ∧ ∀ j : Fin d,
      ((∀ ℓ : Fin d, θ.W ℓ j = 0) ∧ (∀ k : Fin N, k.1 = 0 → θ.H k j = 0)) ∨
        ((∀ k : Fin N, θ.H k j = 0) ∧ θ.W j j = 0)) := by rfl

@[simp, grind =] theorem satisfiesNotAssumption_iff {N d : ℕ} {θ : BaseConvLayer N d} :
    SatisfiesNotAssumption θ ↔ θ.B₁ = 0 ∧ θ.B₂ = 0 ∧ ∀ j : Fin d,
      ((∀ ℓ : Fin d, θ.W ℓ j = 0) ∧ (∀ k : Fin N, k.1 = 0 → θ.H k j = 0)) ∨
        ((∀ k : Fin N, θ.H k j = 0) ∧ θ.W j j = 0) := by rfl

/-- For `1 ≤ d`, `SatisfiesNotAssumption θ` implies `¬ IsNondegColumnWeights 0 d hc θ`. -/
theorem not_isNondegColumnWeights_of_satisfiesNotAssumption {N d : ℕ} (hd : 1 ≤ d)
    {θ : BaseConvLayer N d} (hNA : SatisfiesNotAssumption θ) (hc : 0 + d ≤ d) :
    ¬ IsNondegColumnWeights 0 d hc θ := fun hθ ↦ by
  obtain ⟨_, hB₂, hcol⟩ := satisfiesNotAssumption_iff.mp hNA
  have hcol0 := (isNondegColumnWeights_iff.mp hθ).2 ⟨0, hd⟩; rw [colShift_zero] at hcol0
  rcases hcol ⟨0, hd⟩ with ⟨hW, _⟩ | ⟨hH, _⟩
  · obtain ⟨ℓ, hℓ⟩ := hcol0.2; exact hℓ (hW ℓ)
  · rcases hcol0.1 with ⟨k, hk⟩ | ⟨i, hi⟩
    · exact hk (hH k)
    · exact hi (congrFun (congrFun hB₂ i) ⟨0, hd⟩)

/-- Any parameter tuple satisfying `SatisfiesNotAssumption` computes the zero matrix identically. -/
theorem bcTruncZ_eq_zero_of_satisfiesNotAssumption {N d : ℕ} {θ : BaseConvLayer N d}
    (hNA : SatisfiesNotAssumption θ) (hc : 0 + d ≤ d) (u : Matrix (Fin N) (Fin d) ℝ) :
    bcTruncZ θ u 0 d hc = 0 := by
  obtain ⟨hB₁, hB₂, hcol⟩ := satisfiesNotAssumption_iff.mp hNA
  ext i j; rw [bcTruncZ_apply_eq, colShift_zero, hB₁, hB₂]; simp only [Matrix.zero_apply, add_zero]
  rcases hcol j with ⟨hW, _⟩ | ⟨hH, _⟩
  · rw [Finset.sum_eq_zero fun ℓ _ ↦ by rw [hW ℓ, mul_zero], zero_mul]
  · have hconv : (∑ k : Fin (i.1 + 1),
        θ.H ⟨k.1, Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp k.isLt) i.isLt⟩ j *
          u ⟨i.1 - k.1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ j) = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ by rw [hH _, zero_mul]
    rw [hconv, mul_zero]

/-- Stationary-point theorem on `(assumption)^c` (`statements.tex:906-908`): for every `θ`
satisfying `SatisfiesNotAssumption θ`, every `IsMomentSymmetricPos μU`, and every
`IsZeroMeanNoise μE`, all four expected gradients (`W`, `K`, `B₁`, `B₂`) vanish for `squarePrim`.
-/
theorem satisfiesNotAssumption_expectedGrad_eq_zero {N d : ℕ}
    {μU : Measure (Matrix (Fin N) (Fin d) ℝ)} {μE : Measure (Matrix (Fin N) (Fin d) ℝ)}
    (hU : IsMomentSymmetricPos μU) (hE : IsZeroMeanNoise μE) {θ : BaseConvLayer N d}
    (hNA : SatisfiesNotAssumption θ) (hc : 0 + d ≤ d) :
    (∀ ℓ j', expectedGradW μU μE θ squarePrim 0 hc ℓ j' = 0) ∧
      (∀ k j', expectedGradK μU μE θ squarePrim 0 hc k j' = 0) ∧
      (∀ i' j', expectedGradB₁ μU μE θ squarePrim 0 hc i' j' = 0) ∧
      (∀ i' j', expectedGradB₂ μU μE θ squarePrim 0 hc i' j' = 0) := by
  obtain ⟨hB₁, hB₂, hcol⟩ := satisfiesNotAssumption_iff.mp hNA
  have hZ0 := bcTruncZ_eq_zero_of_satisfiesNotAssumption hNA hc
  have hMem := hU.memLp_squarePrim
  have hsq : (squarePrim : Matrix (Fin N) (Fin d) ℝ → Matrix (Fin N) (Fin d) ℝ) =
      multiplyPrim 0 0 d hc hc := funext fun u ↦ squarePrim_eq_multiplyPrim u
  have hZ0_mul (g : Matrix (Fin N) (Fin d) ℝ → ℝ) (i : Fin N) (j : Fin d) :
      (∫ u, bcTruncZ θ u 0 d hc i j * g u ∂μU) = 0 := by
    simp only [hZ0, Matrix.zero_apply, zero_mul, integral_zero]
  refine ⟨fun ℓ j ↦ ?_, fun k j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · have hj := colShift_zero hc j
    rw [← hj, expectedGradW_colShift_eq hU hE θ squarePrim hMem 0 hc ℓ j]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have h2 : (∫ u, squarePrim u i j *
        deriv (fun t ↦ bcTruncZ (updateW θ ℓ j t) u 0 d hc i j) (θ.W ℓ j) ∂μU) = 0 := by
      rw [hsq]; by_cases hl : ℓ = j
      · subst hl
        have hm := expected_multiplyPrim_mul_deriv_W_eq_of_ab hU θ 0 0 0 d hc hc hc rfl i ℓ
        rw [hj] at hm; rw [hm]
        rcases hcol ℓ with ⟨_, hH0⟩ | ⟨hH, _⟩ <;> [rw [hH0 _ rfl, mul_zero]; rw [hH _, mul_zero]]
      · have hne : ¬ (ℓ = colShift 0 hc j ∧ 0 = 0) := fun ⟨h, _⟩ ↦ hl (h.trans hj)
        simpa [hj] using expected_multiplyPrim_mul_deriv_W_eq_zero_of_ne hU θ 0 0 0 d
          hc hc hc i j ℓ hne hne hne
    simp only [hj, hZ0_mul, h2, sub_self, mul_zero]
  · have hj := colShift_zero hc j
    rw [← hj, expectedGradK_colShift_eq hU hE θ squarePrim hMem 0 hc k j]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have h2 : (∫ u, squarePrim u i j *
        deriv (fun t ↦ bcTruncZ (updateK θ k j t) u 0 d hc i j) (θ.H k j) ∂μU) = 0 := by
      rw [hsq]; by_cases hk0 : k.1 = 0
      · have hm := expected_multiplyPrim_mul_deriv_K_zero_eq_of_eq_ab hU hB₁ 0 0 0 d
          hc hc hc rfl i k hk0 j
        rw [hj] at hm; rw [hm]
        rcases hcol j with ⟨hW, _⟩ | ⟨_, hWjj⟩ <;> [rw [hW j, mul_zero]; rw [hWjj, mul_zero]]
      · simpa [hj] using expected_multiplyPrim_mul_deriv_K_of_pos hU hB₁ 0 0 0 d
          hc hc hc i k (Nat.pos_of_ne_zero hk0) j
    simp only [hj, hZ0_mul, h2, sub_self, mul_zero]
  · have hj := colShift_zero hc j
    rw [← hj, expectedGradB₁_colShift_eq hU hE θ squarePrim hMem 0 hc i j]
    have h2 : (∫ u, squarePrim u i j *
        deriv (fun t ↦ bcTruncZ (updateB₁ θ i j t) u 0 d hc i j) (θ.B₁ i j) ∂μU) = 0 := by
      let kf (r : Fin (i.1 + 1)) : Fin N :=
        ⟨r.1, Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp r.isLt) i.isLt⟩
      let ik (r : Fin (i.1 + 1)) : Fin N := ⟨i.1 - r.1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
      have hexp : (fun u ↦ squarePrim u i j *
          deriv (fun t ↦ bcTruncZ (updateB₁ θ i j t) u 0 d hc i j) (θ.B₁ i j)) = fun u ↦
            ∑ k' : Fin (i.1 + 1), θ.H (kf k') j * (u i j * u i j * u (ik k') j) := by
        funext u
        have hd : deriv (fun t ↦ bcTruncZ (updateB₁ θ i j t) u 0 d hc i j) (θ.B₁ i j) =
            convBranch θ u i j :=
          (deriv_bcTruncZ_B₁_eq θ u 0 d hc i j).trans (by rw [hj, deriv_gateBranch_B₁, mul_one])
        rw [hd, squarePrim_apply, convBranch_eq_sum, hB₂, Matrix.zero_apply, add_zero,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hexp]
      exact integral_sum_eq_zero_fun _ (fun _ _ ↦ (hU.integrable_mul₃ i i _ j j j).const_mul _)
        fun _ _ ↦ by rw [integral_const_mul, hU.integral_mul₃_eq_zero, mul_zero]
    simp only [hj, hZ0_mul, h2, sub_self, mul_zero]
  · have hj := colShift_zero hc j
    rw [← hj, expectedGradB₂_colShift_eq hU hE θ squarePrim hMem 0 hc i j]
    have h2 : (∫ u, squarePrim u i j *
        deriv (fun t ↦ bcTruncZ (updateB₂ θ i j t) u 0 d hc i j) (θ.B₂ i j) ∂μU) = 0 := by
      rw [hsq]; simpa [hj] using expected_multiplyPrim_mul_deriv_B₂ hU hB₁ 0 0 0 d hc hc hc i j
    simp only [hj, hZ0_mul, h2, sub_self, mul_zero]

/-- For `1 ≤ N` and `1 ≤ d`, no `θ` satisfying `SatisfiesNotAssumption` recovers `squarePrim`. -/
theorem bcTruncZ_ne_squarePrim_of_satisfiesNotAssumption {N d : ℕ} (hN : 1 ≤ N) (hd : 1 ≤ d)
    {θ : BaseConvLayer N d} (hNA : SatisfiesNotAssumption θ) (hc : 0 + d ≤ d) :
    ∃ u : Matrix (Fin N) (Fin d) ℝ, bcTruncZ θ u 0 d hc ≠ squarePrim u := by
  refine ⟨Matrix.of fun _ _ ↦ 1, fun h ↦ ?_⟩
  have h00 := congrFun (congrFun h ⟨0, hN⟩) ⟨0, hd⟩
  rw [bcTruncZ_eq_zero_of_satisfiesNotAssumption hNA hc] at h00; simp [squarePrim_apply] at h00

/-- For every `θ` satisfying `SatisfiesNotAssumption θ`, `expectedSqLoss` for `squarePrim` equals
the fixed constant `∑ i j, (E[u_{i, j}^4] + E[E_{i, j}^2])`, independent of the unconstrained
entries of `θ.H` and `θ.W`. -/
theorem expectedSqLoss_eq_of_satisfiesNotAssumption {N d : ℕ}
    {μU : Measure (Matrix (Fin N) (Fin d) ℝ)} {μE : Measure (Matrix (Fin N) (Fin d) ℝ)}
    (hU : IsMomentSymmetricPos μU) (hE : IsZeroMeanNoise μE) {θ : BaseConvLayer N d}
    (hNA : SatisfiesNotAssumption θ) (hc : 0 + d ≤ d) :
    expectedSqLoss μU μE θ squarePrim 0 hc =
      ∑ i : Fin N, ∑ j : Fin d, ((∫ u, (u i j) ^ 4 ∂μU) + ∫ E, (E i j) ^ 2 ∂μE) := by
  have := hU.isProbabilityMeasure; obtain ⟨_, hE1, hE2, hE0⟩ := isZeroMeanNoise_iff.mp hE
  have hZ0 := bcTruncZ_eq_zero_of_satisfiesNotAssumption hNA hc
  have h1 i j : Integrable (fun p ↦ (p.1 i j) ^ 4) (μU.prod μE) := by
    simpa using (hU.integrable_pow_four i j).mul_prod (integrable_const (1 : ℝ) (μ := μE))
  have h2 i j : Integrable (fun p ↦ 2 * (p.1 i j) ^ 2 * p.2 i j) (μU.prod μE) :=
    ((hU.integrable_sq i j).const_mul 2).mul_prod (hE1 i j)
  have h3 i j : Integrable (fun p ↦ (p.2 i j) ^ 2) (μU.prod μE) := by
    simpa using (integrable_const (1 : ℝ) (μ := μU)).mul_prod (hE2 i j)
  have heq (p : _ × _) (i : Fin N) (j : Fin d) : entrySqLoss θ squarePrim 0 hc p.1 p.2 i j =
      ((p.1 i j) ^ 4 + 2 * (p.1 i j) ^ 2 * p.2 i j) + (p.2 i j) ^ 2 := by
    simp only [entrySqLoss_def, hZ0, Matrix.zero_apply, squarePrim_apply]; ring
  have h12 i j : Integrable (fun p ↦ (p.1 i j) ^ 4 + 2 * (p.1 i j) ^ 2 * p.2 i j) (μU.prod μE) :=
    (h1 i j).add (h2 i j)
  have hint i j : Integrable (fun p ↦ ((p.1 i j) ^ 4 + 2 * (p.1 i j) ^ 2 * p.2 i j) +
      (p.2 i j) ^ 2) (μU.prod μE) := (h12 i j).add (h3 i j)
  rw [expectedSqLoss_def]; simp_rw [sampleSqLoss_def, heq]
  rw [integral_sum_fun _ fun i _ ↦ integrable_sum_fun _ fun j _ ↦ hint i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_sum_fun _ fun j _ ↦ hint i j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_add (h12 i j) (h3 i j), integral_add (h1 i j) (h2 i j)]
  have hi1 : (∫ p, (p.1 i j) ^ 4 ∂(μU.prod μE)) = ∫ u, (u i j) ^ 4 ∂μU := by
    simpa using integral_prod_mul (μ := μU) (ν := μE) (fun u ↦ (u i j) ^ 4) (fun _ ↦ (1 : ℝ))
  have hi2 : (∫ p, 2 * (p.1 i j) ^ 2 * p.2 i j ∂(μU.prod μE)) = 0 :=
    (integral_prod_mul (μ := μU) (ν := μE) (fun u ↦ 2 * (u i j) ^ 2)
      (fun E ↦ E i j)).trans (by rw [hE0 i j, mul_zero])
  have hi3 : (∫ p, (p.2 i j) ^ 2 ∂(μU.prod μE)) = ∫ E, (E i j) ^ 2 ∂μE := by
    simpa using integral_prod_mul (μ := μU) (ν := μE) (fun _ ↦ (1 : ℝ)) (fun E ↦ (E i j) ^ 2)
  rw [hi1, hi2, hi3, add_zero]

/-- For `1 ≤ N` and `1 ≤ d`, the constant expected loss on `SatisfiesNotAssumption` is strictly
positive. -/
theorem expectedSqLoss_pos_of_satisfiesNotAssumption {N d : ℕ}
    {μU : Measure (Matrix (Fin N) (Fin d) ℝ)} {μE : Measure (Matrix (Fin N) (Fin d) ℝ)}
    (hN : 1 ≤ N) (hd : 1 ≤ d) (hU : IsMomentSymmetricPos μU) (hE : IsZeroMeanNoise μE)
    {θ : BaseConvLayer N d} (hNA : SatisfiesNotAssumption θ) (hc : 0 + d ≤ d) :
    0 < expectedSqLoss μU μE θ squarePrim 0 hc := by
  rw [expectedSqLoss_eq_of_satisfiesNotAssumption hU hE hNA hc]
  have hnn (i : Fin N) (j : Fin d) : 0 ≤ (∫ u, (u i j) ^ 4 ∂μU) + ∫ E, (E i j) ^ 2 ∂μE :=
    add_nonneg (hU.integral_pow_four_pos i j).le (integral_nonneg fun _ ↦ sq_nonneg _)
  exact Finset.sum_pos' (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hnn i j)
    ⟨⟨0, hN⟩, Finset.mem_univ _, Finset.sum_pos' (fun j _ ↦ hnn _ j)
      ⟨⟨0, hd⟩, Finset.mem_univ _, add_pos_of_pos_of_nonneg
        (hU.integral_pow_four_pos ⟨0, hN⟩ ⟨0, hd⟩) (integral_nonneg fun _ ↦ sq_nonneg _)⟩⟩

/-- One-parameter kernel family in `(assumption)^c` scaling entries `K_{k, j}` for `k > 0` by
`M : ℝ`. -/
def notAssumptionKernelFamily (N d : ℕ) (M : ℝ) : BaseConvLayer N d where
  W := 0; B₁ := 0; H := Matrix.of fun k _ ↦ if k.1 = 1 then M else 0; B₂ := 0

theorem notAssumptionKernelFamily_def (N d : ℕ) (M : ℝ) :
    notAssumptionKernelFamily N d M =
      { W := 0, B₁ := 0, H := Matrix.of fun k _ ↦ if k.1 = 1 then M else 0, B₂ := 0 } := by rfl

/-- Every member of `notAssumptionKernelFamily N d M` satisfies `SatisfiesNotAssumption`. -/
theorem notAssumptionKernelFamily_satisfiesNotAssumption (N d : ℕ) (M : ℝ) :
    SatisfiesNotAssumption (notAssumptionKernelFamily N d M) :=
  satisfiesNotAssumption_iff.mpr ⟨rfl, rfl, fun _ ↦
    Or.inl ⟨fun _ ↦ rfl, fun k hk0 ↦ by simp [notAssumptionKernelFamily, hk0]⟩⟩

/-- For `2 ≤ N` and `1 ≤ d`, `M ↦ notAssumptionKernelFamily N d M` is injective, giving infinitely
many zero-gradient parameter tuples with identical constant expected loss. -/
theorem notAssumptionKernelFamily_injective {N d : ℕ} (hN : 2 ≤ N) (hd : 1 ≤ d) :
    Function.Injective (notAssumptionKernelFamily N d) := fun _ _ h ↦ by
  simpa [notAssumptionKernelFamily] using
    congrFun (congrFun (congrArg BaseConvLayer.H h) ⟨1, hN⟩) ⟨0, hd⟩

/-- One-parameter weight family in `(assumption)^c` scaling off-diagonal entries `W_{ℓ, j}`
(`ℓ ≠ j`) by `M : ℝ`. -/
def notAssumptionWeightFamily (N d : ℕ) (M : ℝ) : BaseConvLayer N d where
  W := Matrix.of fun ℓ j ↦ if ℓ ≠ j then M else 0; B₁ := 0; H := 0; B₂ := 0

theorem notAssumptionWeightFamily_def (N d : ℕ) (M : ℝ) :
    notAssumptionWeightFamily N d M =
      { W := Matrix.of fun ℓ j ↦ if ℓ ≠ j then M else 0, B₁ := 0, H := 0, B₂ := 0 } := by rfl

/-- Every member of `notAssumptionWeightFamily N d M` satisfies `SatisfiesNotAssumption`. -/
theorem notAssumptionWeightFamily_satisfiesNotAssumption (N d : ℕ) (M : ℝ) :
    SatisfiesNotAssumption (notAssumptionWeightFamily N d M) :=
  satisfiesNotAssumption_iff.mpr
    ⟨rfl, rfl, fun _ ↦ Or.inr ⟨fun _ ↦ rfl, by simp [notAssumptionWeightFamily]⟩⟩

/-- For `2 ≤ d`, `M ↦ notAssumptionWeightFamily N d M` is injective, giving infinitely many
zero-gradient parameter tuples with identical constant expected loss. -/
theorem notAssumptionWeightFamily_injective (N : ℕ) {d : ℕ} (hd : 2 ≤ d) :
    Function.Injective (notAssumptionWeightFamily N d) := fun _ _ h ↦ by
  simpa [notAssumptionWeightFamily, Fin.ext_iff] using
    congrFun (congrFun (congrArg BaseConvLayer.W h) ⟨1, hd⟩) ⟨0, Nat.lt_of_lt_of_le (by decide) hd⟩

end Papers.arxiv_2503_12295
