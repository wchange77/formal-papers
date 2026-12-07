module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruiming Guo, Ayush Bhandari, "Blind
   Time-of-Flight Imaging: Sparse Deconvolution on the Continuum with Unknown Kernels",
   arXiv:2411.00893 (v1), https://arxiv.org/abs/2411.00893v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_00893.Defs

/-!
# Prony Recovery of Time-of-Flight Delays and Amplitudes (Known Kernel)

Formalization of Section 3 (`\ref{thm:annihilation filter}`, `\eqref{eq:kernel reproduction}`,
`\eqref{eq:h filter}`, `\eqref{eq:annihilation}`, `SBD.tex:305-341`) of `arXiv:2411.00893v1`
(Ruiming Guo and Ayush Bhandari, *Blind Time-of-Flight Imaging: Sparse Deconvolution on the
Continuum with Unknown Kernels*).

## Main declarations

* `int_mem_Ico_of_shift_mem_Ico`, `expMoments_eq_pronyMoment`: Collapse of the integer
  Strang–Fix reproduction series to finite `N`-sample exponential moments `expMoments`, yielding
  `NumericalAnalysis.pronyMoment (pronyNodes τ τs) Γ m.val`.
* `pronyFilterCoeffs`, `pronyFilterEval_eq_zpow_mul_pronyPoly`, `pronyFilterEval_eq_prod`,
  `pronyFilterEval_node_eq_zero`, `annihilation_filter_conv_eq_zero`: Laurent annihilating filter
  `H_r(z)` and its difference-convolution annihilation of exponential moments.
* `pronyNodes_injective_of_Ico`, `pronyNodes_and_weights_unique_of_moments`,
  `prop_annihilation_filter_recovery`, `unique_tofParams_of_expMoments_eq`: Full-rank Hankel
  matrix invertibility, Prony polynomial recovery via
  `NumericalAnalysis.neg_inv_hankelMatrix_mulVec_pronyMoment`, Vandermonde amplitude recovery,
  conversive `2K`-moment reconstruction via `NumericalAnalysis.pronyMoment_eq_of_hankel_mulVec`,
  and permutation uniqueness of `(τs, Γ)`.
* `prop_annihilation_filter_nonvacuous`: Explicit real `C¹`-smooth 3rd-order exponential
  B-spline kernel supported on `[0, 3)` jointly satisfying all hypotheses of
  `prop_annihilation_filter_recovery`.

## Source correspondence

* `\eqref{eq:kernel reproduction}` (`SBD.tex:319-325`): `int_mem_Ico_of_shift_mem_Ico`,
  `expMoments_eq_pronyMoment`.
* `\eqref{eq:h filter}` (`SBD.tex:327-331`): `pronyFilterCoeffs`,
  `pronyFilterEval_eq_zpow_mul_pronyPoly`, `pronyFilterEval_eq_prod`,
  `pronyFilterEval_node_eq_zero`.
* `\eqref{eq:annihilation}` (`SBD.tex:333-339`): `annihilation_filter_conv_eq_zero_on`,
  `annihilation_filter_conv_eq_zero`.
* `thm:annihilation filter` (`SBD.tex:305-341`): `pronyNodes_injective_of_Ico`,
  `pronyNodes_and_weights_unique_of_moments`, `prop_annihilation_filter_recovery`,
  `unique_tofParams_of_expMoments_eq`, `prop_annihilation_filter_nonvacuous`.
-/

public section

namespace Papers.arxiv_2411_00893

open scoped BigOperators Matrix Polynomial
open Complex

/-! ### 1. Exponential moments from compact-support Strang–Fix reproduction -/

/-- Support reduction bound for ToF sample shifts: when `φ` is supported in `[0, Lφ)` and a delay
`τk` lies in `[0, τ - Lφ]` with `τ = N * T` (`T > 0`), any integer sample index `n : ℤ` with
`n * T - τk ∈ [0, Lφ)` satisfies `0 ≤ n < N`. -/
theorem int_mem_Ico_of_shift_mem_Ico {N : ℕ} {T τ Lφ τk : ℝ}
    (hT : 0 < T) (hτ : τ = (N : ℝ) * T)
    (hτk : τk ∈ Set.Icc 0 (τ - Lφ)) {n : ℤ}
    (hn : (n : ℝ) * T - τk ∈ Set.Ico 0 Lφ) :
    0 ≤ n ∧ n < (N : ℤ) := by
  rcases hτk with ⟨h0, hle⟩
  rcases hn with ⟨hn0, hnL⟩
  have h0' : (0 : ℝ) ≤ (n : ℝ) :=
    le_of_mul_le_mul_right (by linarith : (0 : ℝ) * T ≤ (n : ℝ) * T) hT
  have hN' : (n : ℝ) < (N : ℝ) :=
    lt_of_mul_lt_mul_right (by linarith [hτ] : (n : ℝ) * T < (N : ℝ) * T) hT.le
  exact ⟨by exact_mod_cast h0', by exact_mod_cast hN'⟩

/-- **Exponential moment identity** (`\eqref{eq:kernel reproduction}`, `SBD.tex:319-325`): under
kernel support in `[0, Lφ)`, delays `τs k ∈ [0, τ - Lφ]`, sampling period `T > 0`, `τ = N * T`,
frequencies `ν m = 2π i m / N`, and generalized Strang–Fix reproduction `HasExpPolyReprod`, the
finite `N`-sample exponential moments equal `NumericalAnalysis.pronyMoment (pronyNodes τ τs) Γ`.
-/
theorem expMoments_eq_pronyMoment {K M N : ℕ} {T τ Lφ : ℝ}
    (hN : 0 < N) (hT : 0 < T) (hτ : τ = (N : ℝ) * T)
    {φ : ℝ → ℂ} (hsupp : ∀ t ∉ Set.Ico 0 Lφ, φ t = 0)
    {τs : Fin K → ℝ} (hτs : ∀ k : Fin K, τs k ∈ Set.Icc 0 (τ - Lφ))
    (Γ : Fin K → ℂ) {ν : Fin M → ℂ}
    (hν : ∀ m : Fin M, ν m = 2 * Real.pi * Complex.I * (m.val : ℂ) / (N : ℂ))
    {μ : Fin M → ℤ → Fin 1 → ℂ} (hreprod : HasExpPolyReprod φ T ν μ)
    (m : Fin M) :
    expMoments (Matrix.of fun (m' : Fin M) (n : Fin N) ↦ μ m' n.val 0)
        (tofSampleVec N Γ τs φ T) m =
      NumericalAnalysis.pronyMoment (pronyNodes τ τs) Γ m.val := by
  rw [expMoments_apply, NumericalAnalysis.pronyMoment_def]
  simp_rw [tofSampleVec_apply, Matrix.of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hinner :
      ∑ n : Fin N, μ m n.val 0 * (Γ k * φ ((n.val : ℝ) * T - τs k)) =
        Γ k * ∑ n : Fin N, μ m n.val 0 * reflectKernel φ (τs k - (n.val : ℝ) * T) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [reflectKernel_apply, neg_sub]
    ring
  rw [hinner]
  congr 1
  let sN : Finset ℤ := (Finset.univ : Finset (Fin N)).image fun n : Fin N ↦ (n.val : ℤ)
  have hsupp_term : ∀ n : ℤ, n ∉ sN →
      μ m n 0 * reflectKernel φ (τs k - (n : ℝ) * T) = 0 := by
    intro n hn
    have hnot : (n : ℝ) * T - τs k ∉ Set.Ico 0 Lφ := by
      intro hmem
      obtain ⟨hn0, hnN⟩ := int_mem_Ico_of_shift_mem_Ico hT hτ (hτs k) hmem
      apply hn
      refine Finset.mem_image.mpr ⟨⟨n.toNat, by omega⟩, Finset.mem_univ _, ?_⟩
      dsimp
      omega
    rw [reflectKernel_apply, neg_sub, hsupp _ hnot, mul_zero]
  have htsum :
      (∑' n : ℤ, μ m n 0 * reflectKernel φ (τs k - (n : ℝ) * T)) =
        ∑ n : Fin N, μ m n.val 0 * reflectKernel φ (τs k - (n.val : ℝ) * T) := by
    rw [tsum_eq_sum hsupp_term]
    exact Finset.sum_image fun a _ b _ hab ↦ Fin.ext (Int.ofNat.inj hab)
  rw [← htsum]
  have hsum := (hasExpPolyReprod_iff φ T ν μ).mp hreprod m 0 (τs k)
  rw [hsum.tsum_eq]
  simp only [Fin.val_zero, pow_zero, one_mul, hν m]
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hT0 : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  have hτC : (τ : ℂ) = (N : ℂ) * (T : ℂ) := by rw [hτ]; push_cast; rfl
  have hexp :
      -(2 * (Real.pi : ℂ) * I * (m.val : ℂ) / (N : ℂ)) * (τs k : ℂ) / (T : ℂ) =
        (m.val : ℂ) * (-2 * (Real.pi : ℂ) * I * (τs k : ℂ) / (τ : ℂ)) := by
    rw [hτC]
    field_simp
  rw [hexp, Complex.exp_nat_mul, ← pronyNodes_apply]

/-! ### 2. Annihilating filter polynomial and convolution identity -/

/-- Coefficients `h[l] = (pronyPoly u).coeff (K - l)` of the degree-`K` Laurent annihilating
filter `\eqref{eq:h filter}` (`SBD.tex:328-330`). -/
noncomputable def pronyFilterCoeffs {K : ℕ} (u : Fin K → ℂ) : Fin (K + 1) → ℂ :=
  fun l ↦ (NumericalAnalysis.pronyPoly u).coeff (K - l.val)

/-- Definitional unfolding of `pronyFilterCoeffs`. -/
theorem pronyFilterCoeffs_def {K : ℕ} (u : Fin K → ℂ) :
    pronyFilterCoeffs u = fun l ↦ (NumericalAnalysis.pronyPoly u).coeff (K - l.val) := by
  unfold pronyFilterCoeffs; rfl

@[simp]
theorem pronyFilterCoeffs_apply {K : ℕ} (u : Fin K → ℂ) (l : Fin (K + 1)) :
    pronyFilterCoeffs u l = (NumericalAnalysis.pronyPoly u).coeff (K - l.val) := by
  unfold pronyFilterCoeffs; rfl

/-- The leading filter coefficient `h[0]` is `1`. -/
theorem pronyFilterCoeffs_zero {K : ℕ} (u : Fin K → ℂ) :
    pronyFilterCoeffs u 0 = 1 := by
  simp [pronyFilterCoeffs_apply]

/-- Relation between the Laurent filter evaluation `H_r(z)` and `pronyPoly u`: for `z ≠ 0`,
`pronyFilterEval (pronyFilterCoeffs u) z = z ^ (-(K : ℤ)) * (pronyPoly u).eval z`. -/
theorem pronyFilterEval_eq_zpow_mul_pronyPoly {K : ℕ} (u : Fin K → ℂ)
    {z : ℂ} (hz : z ≠ 0) :
    pronyFilterEval (pronyFilterCoeffs u) z =
      z ^ (-(K : ℤ)) * (NumericalAnalysis.pronyPoly u).eval z := by
  rw [pronyFilterEval_def]
  have hrev :
      ∑ l : Fin (K + 1), pronyFilterCoeffs u l * z ^ (-(l.val : ℤ)) =
        ∑ j : Fin (K + 1),
          (NumericalAnalysis.pronyPoly u).coeff j.val * z ^ ((j.val : ℤ) - (K : ℤ)) := by
    refine Fintype.sum_equiv Fin.revPerm _ _ fun l ↦ ?_
    have hl : (Fin.rev l).val = K - l.val := by simp [Fin.val_rev]
    rw [Fin.revPerm_apply, pronyFilterCoeffs_apply, hl]
    have hpow : -((l.val : ℕ) : ℤ) = ((K - l.val : ℕ) : ℤ) - (K : ℤ) := by
      have := l.isLt
      omega
    rw [hpow]
  rw [hrev]
  have hfac :
      ∑ j : Fin (K + 1),
          (NumericalAnalysis.pronyPoly u).coeff j.val * z ^ ((j.val : ℤ) - (K : ℤ)) =
        z ^ (-(K : ℤ)) *
          ∑ j : Fin (K + 1), (NumericalAnalysis.pronyPoly u).coeff j.val * z ^ j.val := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsub : (j.val : ℤ) - (K : ℤ) = -(K : ℤ) + (j.val : ℤ) := by omega
    rw [hsub, zpow_add₀ hz, zpow_natCast]
    ring
  rw [hfac, Fin.sum_univ_eq_sum_range fun j ↦ (NumericalAnalysis.pronyPoly u).coeff j * z ^ j]
  have hdeg : (NumericalAnalysis.pronyPoly u).natDegree < K + 1 := by
    have hdeg_eq : (NumericalAnalysis.pronyPoly u).degree = K :=
      NumericalAnalysis.degree_pronyPoly u
    have hnat : (NumericalAnalysis.pronyPoly u).natDegree = K := by
      rw [Polynomial.degree_eq_natDegree (NumericalAnalysis.monic_pronyPoly u).ne_zero] at hdeg_eq
      exact Nat.cast_injective hdeg_eq
    omega
  rw [← Polynomial.eval_eq_sum_range' hdeg z]

/-- Factored Laurent representation `\eqref{eq:h filter}` (`SBD.tex:329`): for `z ≠ 0`,
`pronyFilterEval (pronyFilterCoeffs u) z = ∏ k : Fin K, (1 - u k * z⁻¹)`. -/
theorem pronyFilterEval_eq_prod {K : ℕ} (u : Fin K → ℂ) {z : ℂ} (hz : z ≠ 0) :
    pronyFilterEval (pronyFilterCoeffs u) z = ∏ k : Fin K, (1 - u k * z⁻¹) := by
  rw [pronyFilterEval_eq_zpow_mul_pronyPoly u hz, NumericalAnalysis.eval_pronyPoly]
  have hpow : z ^ (-(K : ℤ)) = ∏ _ : Fin K, z⁻¹ := by
    rw [zpow_neg, zpow_natCast, ← inv_pow, Finset.prod_const, Finset.card_fin]
  rw [hpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [mul_sub, inv_mul_cancel₀ hz, mul_comm]

/-- Every nonzero node `u k` is a root of the Laurent annihilating filter `pronyFilterEval`. -/
theorem pronyFilterEval_node_eq_zero {K : ℕ} (u : Fin K → ℂ) (k : Fin K) (hu : u k ≠ 0) :
    pronyFilterEval (pronyFilterCoeffs u) (u k) = 0 := by
  rw [pronyFilterEval_eq_zpow_mul_pronyPoly u hu,
    NumericalAnalysis.eval_pronyPoly_node, mul_zero]

/-- Windowed annihilation identity (`\eqref{eq:annihilation}`): if `y n = pronyMoment u Γ n` for
all `n ≤ m` with `K ≤ m`, then `∑ l, pronyFilterCoeffs u l * y (m - l.val) = 0`. -/
theorem annihilation_filter_conv_eq_zero_on {K : ℕ} (u Γ : Fin K → ℂ) {y : ℕ → ℂ}
    {m : ℕ} (hm : K ≤ m) (hy : ∀ n ≤ m, y n = NumericalAnalysis.pronyMoment u Γ n) :
    ∑ l : Fin (K + 1), pronyFilterCoeffs u l * y (m - l.val) = 0 := by
  have hrev :
      ∑ l : Fin (K + 1), pronyFilterCoeffs u l * y (m - l.val) =
        ∑ j : Fin (K + 1), (NumericalAnalysis.pronyPoly u).coeff j.val *
          NumericalAnalysis.pronyMoment u Γ (j.val + (m - K)) := by
    refine Fintype.sum_equiv Fin.revPerm _ _ fun l ↦ ?_
    have hl : (Fin.rev l).val = K - l.val := by simp [Fin.val_rev]
    rw [Fin.revPerm_apply, pronyFilterCoeffs_apply, hl]
    have hidx : m - l.val = (K - l.val) + (m - K) := by
      have := l.isLt
      omega
    rw [hy _ (Nat.sub_le m _), hidx]
  rw [hrev, Fin.sum_univ_eq_sum_range fun j ↦
    (NumericalAnalysis.pronyPoly u).coeff j * NumericalAnalysis.pronyMoment u Γ (j + (m - K))]
  exact NumericalAnalysis.sum_pronyPoly_coeff_mul_pronyMoment u Γ (m - K)

/-- Global annihilation convolution identity (`\eqref{eq:annihilation}`, `SBD.tex:333-339`):
for `y n = pronyMoment u Γ n`, `pronyFilterCoeffs u` annihilates `y` for all `m ≥ K`. -/
theorem annihilation_filter_conv_eq_zero {K : ℕ} (u Γ : Fin K → ℂ) {y : ℕ → ℂ}
    (hy : ∀ n, y n = NumericalAnalysis.pronyMoment u Γ n) :
    ∀ m : ℕ, K ≤ m → ∑ l : Fin (K + 1), pronyFilterCoeffs u l * y (m - l.val) = 0 :=
  fun _ hm ↦ annihilation_filter_conv_eq_zero_on u Γ hm fun n _ ↦ hy n

/-! ### 3. Unique recovery theorem (`thm:annihilation filter`) -/

/-- On `[0, τ)` with `0 < τ`, two exponential delay nodes `pronyNodes τ τs₁ i` and
`pronyNodes τ τs₂ j` coincide if and only if the underlying delays `τs₁ i` and `τs₂ j` coincide.
-/
theorem pronyNodes_eq_iff_of_mem_Ico {K : ℕ} {τ : ℝ} (hτ : 0 < τ)
    {τs₁ τs₂ : Fin K → ℝ}
    (h₁ : ∀ k, τs₁ k ∈ Set.Ico 0 τ) (h₂ : ∀ k, τs₂ k ∈ Set.Ico 0 τ) (i j : Fin K) :
    pronyNodes τ τs₁ i = pronyNodes τ τs₂ j ↔ τs₁ i = τs₂ j := by
  constructor
  · intro hij
    rw [pronyNodes_apply, pronyNodes_apply, Complex.exp_eq_exp_iff_exists_int] at hij
    obtain ⟨n, hn⟩ := hij
    have him := congrArg Complex.im hn
    have him_term : ∀ a : ℝ,
        (-2 * (Real.pi : ℂ) * I * (a : ℂ) / (τ : ℂ)).im = -2 * Real.pi * a / τ := by
      intro a
      have heq :
          -2 * (Real.pi : ℂ) * I * (a : ℂ) / (τ : ℂ) =
            ((-2 * Real.pi * a / τ : ℝ) : ℂ) * I := by
        push_cast; ring
      rw [heq]
      simp
    have him_rhs : ((n : ℂ) * (2 * (Real.pi : ℂ) * I)).im = 2 * Real.pi * (n : ℝ) := by
      have heq :
          (n : ℂ) * (2 * (Real.pi : ℂ) * I) = ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * I := by
        push_cast; ring
      rw [heq]
      simp
    rw [Complex.add_im, him_term (τs₁ i), him_term (τs₂ j), him_rhs] at him
    have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
    have heq_div : -(τs₁ i / τ) = (n : ℝ) - τs₂ j / τ :=
      mul_left_cancel₀ hpi.ne' (by linear_combination him)
    have hmulτ : (n : ℝ) * τ = τs₂ j - τs₁ i := by
      have h1 : (n : ℝ) = (τs₂ j - τs₁ i) / τ := by
        calc
          (n : ℝ) = τs₂ j / τ - τs₁ i / τ := by linarith
          _ = (τs₂ j - τs₁ i) / τ := (sub_div _ _ _).symm
      rw [h1, div_mul_cancel₀ _ hτ.ne']
    rcases h₁ i with ⟨hi0, hiτ⟩
    rcases h₂ j with ⟨hj0, hjτ⟩
    have hn_lt : (n : ℝ) < (1 : ℤ) := by
      exact_mod_cast lt_of_mul_lt_mul_right (by linarith : (n : ℝ) * τ < 1 * τ) hτ.le
    have hn_gt : (-1 : ℤ) < n := by
      exact_mod_cast lt_of_mul_lt_mul_right (by linarith : (-1 : ℝ) * τ < (n : ℝ) * τ) hτ.le
    have hn_lt_int : n < 1 := by exact_mod_cast hn_lt
    have hn0 : n = 0 := by omega
    rw [hn0, Int.cast_zero, zero_mul] at hmulτ
    linarith
  · intro hij
    simp [pronyNodes_apply, hij]

/-- Injectivity and nonvanishing of `pronyNodes τ τs` when `0 < τ`, `τs k ∈ [0, τ)`, and `τs` is
injective. -/
theorem pronyNodes_injective_of_Ico {K : ℕ} {τ : ℝ} (hτ : 0 < τ)
    {τs : Fin K → ℝ} (hIco : ∀ k, τs k ∈ Set.Ico 0 τ) (hinj : Function.Injective τs) :
    Function.Injective (pronyNodes τ τs) ∧ ∀ k, pronyNodes τ τs k ≠ 0 := by
  refine ⟨fun i j hij ↦
    hinj ((pronyNodes_eq_iff_of_mem_Ico hτ hIco hIco i j).mp hij), fun k ↦ ?_⟩
  rw [pronyNodes_apply]
  exact Complex.exp_ne_zero _

/-- If two monic Prony polynomials `pronyPoly u'` and `pronyPoly u` agree over `ℂ` and `u` is
injective, then `u'` is a permutation of `u`. -/
theorem exists_perm_of_pronyPoly_eq {K : ℕ} {u u' : Fin K → ℂ}
    (hpoly : NumericalAnalysis.pronyPoly u' = NumericalAnalysis.pronyPoly u)
    (hinj : Function.Injective u) :
    ∃ e : Fin K ≃ Fin K, u' = u ∘ e := by
  have hroots : ∀ w : Fin K → ℂ,
      (NumericalAnalysis.pronyPoly w).roots = (Finset.univ : Finset (Fin K)).val.map w := by
    intro w
    have hprod :
        NumericalAnalysis.pronyPoly w =
          (Multiset.map (fun a ↦ Polynomial.X - Polynomial.C a)
            ((Finset.univ : Finset (Fin K)).val.map w)).prod := by
      rw [NumericalAnalysis.pronyPoly_def, Multiset.map_map, Finset.prod_eq_multiset_prod]
      rfl
    rw [hprod, Polynomial.roots_multiset_prod_X_sub_C]
  have hmap :
      (Finset.univ : Finset (Fin K)).val.map u' = (Finset.univ : Finset (Fin K)).val.map u := by
    rw [← hroots u', ← hroots u, hpoly]
  have hnodup_u' : ((Finset.univ : Finset (Fin K)).val.map u').Nodup := by
    rw [hmap]
    exact (Multiset.nodup_map_iff_inj_on Finset.univ.nodup).mpr fun x _ y _ hxy ↦ hinj hxy
  have hinj_u' : Function.Injective u' := fun i j hij ↦
    (Multiset.nodup_map_iff_inj_on Finset.univ.nodup).mp hnodup_u' i
      (Finset.mem_univ i) j (Finset.mem_univ j) hij
  have hex : ∀ k : Fin K, ∃ j : Fin K, u j = u' k := by
    intro k
    have hk : u' k ∈ (Finset.univ : Finset (Fin K)).val.map u := by
      rw [← hmap]
      exact Multiset.mem_map.mpr ⟨k, Finset.mem_univ k, rfl⟩
    obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp hk
    exact ⟨j, hj⟩
  let f : Fin K → Fin K := fun k ↦ Classical.choose (hex k)
  have hf : ∀ k : Fin K, u (f k) = u' k := fun k ↦ Classical.choose_spec (hex k)
  have hf_inj : Function.Injective f := fun i j hij ↦
    hinj_u' (by rw [← hf i, ← hf j, hij])
  let e : Fin K ≃ Fin K := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  exact ⟨e, funext fun k ↦ (hf k).symm⟩

/-- **Conversive uniqueness of delays and amplitudes**: if `(τs', Γ')` with `τs' k ∈ [0, τ)`
reproduces the same first `2 * K` Prony moments as `(τs, Γ)` (with `τs` injective in `[0, τ)`
and `Γ k ≠ 0`), then `(τs', Γ')` equals `(τs, Γ)` up to a permutation `e : Fin K ≃ Fin K`. -/
theorem pronyNodes_and_weights_unique_of_moments {K : ℕ} {τ : ℝ} (hτ : 0 < τ)
    {τs τs' : Fin K → ℝ} {Γ Γ' : Fin K → ℂ}
    (hIco : ∀ k, τs k ∈ Set.Ico 0 τ) (hIco' : ∀ k, τs' k ∈ Set.Ico 0 τ)
    (hinj : Function.Injective τs) (hΓ : ∀ k, Γ k ≠ 0)
    (hmom : ∀ m : ℕ, m < 2 * K →
      NumericalAnalysis.pronyMoment (pronyNodes τ τs') Γ' m =
        NumericalAnalysis.pronyMoment (pronyNodes τ τs) Γ m) :
    ∃ e : Fin K ≃ Fin K, τs' = τs ∘ e ∧ Γ' = Γ ∘ e := by
  let u := pronyNodes τ τs
  let u' := pronyNodes τ τs'
  let y := NumericalAnalysis.pronyMoment u Γ
  let y' := NumericalAnalysis.pronyMoment u' Γ'
  have hu_inj : Function.Injective u := (pronyNodes_injective_of_Ico hτ hIco hinj).1
  have hH_eq : NumericalAnalysis.hankelMatrix K y' = NumericalAnalysis.hankelMatrix K y := by
    ext r s; simp only [NumericalAnalysis.hankelMatrix_apply]; exact hmom (r.val + s.val) (by omega)
  have hT_eq : NumericalAnalysis.hankelTailVec K y' = NumericalAnalysis.hankelTailVec K y := by
    ext r; simp only [NumericalAnalysis.hankelTailVec_apply]; exact hmom (K + r.val) (by omega)
  have hI_eq : NumericalAnalysis.hankelInitVec K y' = NumericalAnalysis.hankelInitVec K y := by
    ext r; simp only [NumericalAnalysis.hankelInitVec_apply]; exact hmom r.val (by omega)
  have hsys :
      NumericalAnalysis.hankelMatrix K y *ᵥ NumericalAnalysis.pronyCoeffVec u' =
        -NumericalAnalysis.hankelTailVec K y := by
    rw [← hH_eq, ← hT_eq]
    exact NumericalAnalysis.hankelMatrix_mulVec_pronyCoeffVec u' Γ'
  have hdet : IsUnit (NumericalAnalysis.hankelMatrix K y).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      ((NumericalAnalysis.isUnit_hankelMatrix_pronyMoment_iff u Γ).mpr ⟨hu_inj, hΓ⟩)
  have hcoeff : NumericalAnalysis.pronyCoeffVec u' = NumericalAnalysis.pronyCoeffVec u := by
    calc
      NumericalAnalysis.pronyCoeffVec u'
          = ((NumericalAnalysis.hankelMatrix K y)⁻¹ * NumericalAnalysis.hankelMatrix K y) *ᵥ
              NumericalAnalysis.pronyCoeffVec u' := by
            rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
      _ = (NumericalAnalysis.hankelMatrix K y)⁻¹ *ᵥ
            (NumericalAnalysis.hankelMatrix K y *ᵥ NumericalAnalysis.pronyCoeffVec u') := by
          rw [Matrix.mulVec_mulVec]
      _ = -(NumericalAnalysis.hankelMatrix K y)⁻¹ *ᵥ NumericalAnalysis.hankelTailVec K y := by
          rw [hsys, Matrix.neg_mulVec, Matrix.mulVec_neg]
      _ = NumericalAnalysis.pronyCoeffVec u :=
          NumericalAnalysis.neg_inv_hankelMatrix_mulVec_pronyMoment hu_inj hΓ
  have hpoly : NumericalAnalysis.pronyPoly u' = NumericalAnalysis.pronyPoly u := by
    rw [NumericalAnalysis.pronyPoly_eq_X_pow_add_sum u', hcoeff,
      ← NumericalAnalysis.pronyPoly_eq_X_pow_add_sum u]
  obtain ⟨e, he⟩ := exists_perm_of_pronyPoly_eq hpoly hu_inj
  have hτs' : τs' = τs ∘ e := funext fun k ↦
    (pronyNodes_eq_iff_of_mem_Ico hτ hIco' hIco k (e k)).mp (congrFun he k)
  have hy'_reindex : y' = NumericalAnalysis.pronyMoment u (Γ' ∘ e.symm) := by
    ext m
    simp only [y', NumericalAnalysis.pronyMoment_def, he, Function.comp_apply]
    exact Fintype.sum_equiv e _ _ fun k ↦ by simp
  have hV_eq : (Matrix.vandermonde u)ᵀ *ᵥ (Γ' ∘ e.symm) = (Matrix.vandermonde u)ᵀ *ᵥ Γ := by
    rw [NumericalAnalysis.vandermonde_transpose_mulVec_weights,
      NumericalAnalysis.vandermonde_transpose_mulVec_weights, ← hy'_reindex, hI_eq]
  have hV_det : IsUnit ((Matrix.vandermonde u)ᵀ).det := by
    rw [Matrix.det_transpose, isUnit_iff_ne_zero]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hu_inj
  have hΓ'_symm : Γ' ∘ e.symm = Γ := by
    calc
      Γ' ∘ e.symm
          = (((Matrix.vandermonde u)ᵀ)⁻¹ * (Matrix.vandermonde u)ᵀ) *ᵥ (Γ' ∘ e.symm) := by
            rw [Matrix.nonsing_inv_mul _ hV_det, Matrix.one_mulVec]
      _ = ((Matrix.vandermonde u)ᵀ)⁻¹ *ᵥ ((Matrix.vandermonde u)ᵀ *ᵥ (Γ' ∘ e.symm)) := by
          rw [Matrix.mulVec_mulVec]
      _ = ((Matrix.vandermonde u)ᵀ)⁻¹ *ᵥ ((Matrix.vandermonde u)ᵀ *ᵥ Γ) := by rw [hV_eq]
      _ = (((Matrix.vandermonde u)ᵀ)⁻¹ * (Matrix.vandermonde u)ᵀ) *ᵥ Γ := by
          rw [Matrix.mulVec_mulVec]
      _ = Γ := by rw [Matrix.nonsing_inv_mul _ hV_det, Matrix.one_mulVec]
  exact ⟨e, hτs', funext fun k ↦ by simpa using congrFun hΓ'_symm (e k)⟩

/-- **Unique recovery theorem** (`thm:annihilation filter`, `SBD.tex:305-341`): given
`0 < K`, `2 * K ≤ M`, `M ≤ N`, `T > 0`, `τ = N * T`, `φ` supported in `[0, Lφ)`,
`τs k ∈ [0, τ - Lφ]` with `τ - Lφ < τ`, `τs` injective, `Γ k ≠ 0`, and Strang–Fix reproduction
`HasExpPolyReprod φ T ν μ`, the Hankel matrix of the first `2 * K` exponential moments is
invertible, its linear system recovers `pronyCoeffVec (pronyNodes τ τs)` (whose monic polynomial
roots are precisely `pronyNodes τ τs k`), the transposed Vandermonde inverse recovers `Γ`,
conversive moment reconstruction holds via `NumericalAnalysis.pronyMoment_eq_of_hankel_mulVec`,
and `(τs, Γ)` are uniquely determined up to permutation by those `2 * K` exponential moments. -/
theorem prop_annihilation_filter_recovery {K M N : ℕ} {T τ Lφ : ℝ}
    (hK : 0 < K) (hKM : 2 * K ≤ M) (hMN : M ≤ N)
    (hT : 0 < T) (hτ : τ = (N : ℝ) * T) (hτL : τ - Lφ < τ)
    {φ : ℝ → ℂ} (hsupp : ∀ t ∉ Set.Ico 0 Lφ, φ t = 0)
    {τs : Fin K → ℝ} (hτs : ∀ k : Fin K, τs k ∈ Set.Icc 0 (τ - Lφ))
    (hinj : Function.Injective τs) {Γ : Fin K → ℂ} (hΓ : ∀ k : Fin K, Γ k ≠ 0)
    {ν : Fin M → ℂ}
    (hν : ∀ m : Fin M, ν m = 2 * Real.pi * Complex.I * (m.val : ℂ) / (N : ℂ))
    {μ : Fin M → ℤ → Fin 1 → ℂ} (hreprod : HasExpPolyReprod φ T ν μ) :
    let μ_mat : Matrix (Fin M) (Fin N) ℂ := Matrix.of fun m n ↦ μ m n.val 0
    let y_seq : ℕ → ℂ := fun m ↦
      if hm : m < M then expMoments μ_mat (tofSampleVec N Γ τs φ T) ⟨m, hm⟩ else 0
    let u := pronyNodes τ τs
    let p :=
      -(NumericalAnalysis.hankelMatrix K y_seq)⁻¹ *ᵥ NumericalAnalysis.hankelTailVec K y_seq
    IsUnit (NumericalAnalysis.hankelMatrix K y_seq) ∧
      p = NumericalAnalysis.pronyCoeffVec u ∧
      (∀ w : ℂ, (Polynomial.X ^ K +
          ∑ k : Fin K, Polynomial.C (p k) * Polynomial.X ^ k.val).IsRoot w ↔
        ∃ k : Fin K, w = u k) ∧
      ((Matrix.vandermonde u)ᵀ)⁻¹ *ᵥ NumericalAnalysis.hankelInitVec K y_seq = Γ ∧
      (∀ (p' u' : Fin K → ℂ),
        NumericalAnalysis.hankelMatrix K y_seq *ᵥ p' = -NumericalAnalysis.hankelTailVec K y_seq →
        Polynomial.X ^ K + ∑ k : Fin K, Polynomial.C (p' k) * Polynomial.X ^ k.val =
          NumericalAnalysis.pronyPoly u' →
        Function.Injective u' →
        ∀ m : ℕ, m < 2 * K →
          NumericalAnalysis.pronyMoment u'
            (((Matrix.vandermonde u')ᵀ)⁻¹ *ᵥ NumericalAnalysis.hankelInitVec K y_seq) m =
            y_seq m) ∧
      (∀ (τs' : Fin K → ℝ) (Γ' : Fin K → ℂ),
        (∀ k, τs' k ∈ Set.Ico 0 τ) →
        (∀ m : ℕ, m < 2 * K →
          NumericalAnalysis.pronyMoment (pronyNodes τ τs') Γ' m = y_seq m) →
        ∃ e : Fin K ≃ Fin K, τs' = τs ∘ e ∧ Γ' = Γ ∘ e) := by
  have hN : 0 < N := by omega
  have hLφτ : Lφ ≤ τ := by
    have h0 := (hτs ⟨0, hK⟩).1
    have h1 := (hτs ⟨0, hK⟩).2
    linarith
  have hτ_pos : 0 < τ := by linarith
  have hIco : ∀ k, τs k ∈ Set.Ico 0 τ := fun k ↦
    ⟨(hτs k).1, lt_of_le_of_lt (hτs k).2 hτL⟩
  intro μ_mat y_seq u p
  have hy_eq : ∀ m : ℕ, m < M → y_seq m = NumericalAnalysis.pronyMoment u Γ m := by
    intro m hm
    dsimp only [y_seq]
    split_ifs
    exact expMoments_eq_pronyMoment hN hT hτ hsupp hτs Γ hν hreprod ⟨m, hm⟩
  have hH_eq : NumericalAnalysis.hankelMatrix K y_seq =
      NumericalAnalysis.hankelMatrix K (NumericalAnalysis.pronyMoment u Γ) := by
    ext r s; simp only [NumericalAnalysis.hankelMatrix_apply]
    exact hy_eq (r.val + s.val) (by omega)
  have hT_eq : NumericalAnalysis.hankelTailVec K y_seq =
      NumericalAnalysis.hankelTailVec K (NumericalAnalysis.pronyMoment u Γ) := by
    ext r; simp only [NumericalAnalysis.hankelTailVec_apply]
    exact hy_eq (K + r.val) (by omega)
  have hI_eq : NumericalAnalysis.hankelInitVec K y_seq =
      NumericalAnalysis.hankelInitVec K (NumericalAnalysis.pronyMoment u Γ) := by
    ext r; simp only [NumericalAnalysis.hankelInitVec_apply]
    exact hy_eq r.val (by omega)
  have hu_inj : Function.Injective u := (pronyNodes_injective_of_Ico hτ_pos hIco hinj).1
  have hunit : IsUnit (NumericalAnalysis.hankelMatrix K y_seq) := by
    rw [hH_eq]
    exact (NumericalAnalysis.isUnit_hankelMatrix_pronyMoment_iff u Γ).mpr ⟨hu_inj, hΓ⟩
  have hp : p = NumericalAnalysis.pronyCoeffVec u := by
    dsimp only [p]
    rw [hH_eq, hT_eq]
    exact NumericalAnalysis.neg_inv_hankelMatrix_mulVec_pronyMoment hu_inj hΓ
  have hroots : ∀ w : ℂ, (Polynomial.X ^ K +
      ∑ k : Fin K, Polynomial.C (p k) * Polynomial.X ^ k.val).IsRoot w ↔
      ∃ k : Fin K, w = u k := by
    intro w
    rw [hp, ← NumericalAnalysis.pronyPoly_eq_X_pow_add_sum u]
    exact NumericalAnalysis.isRoot_pronyPoly_iff u w
  have hΓ_rec :
      ((Matrix.vandermonde u)ᵀ)⁻¹ *ᵥ NumericalAnalysis.hankelInitVec K y_seq = Γ := by
    rw [hI_eq, ← NumericalAnalysis.vandermonde_transpose_mulVec_weights u Γ, Matrix.mulVec_mulVec]
    have hV_det : IsUnit ((Matrix.vandermonde u)ᵀ).det := by
      rw [Matrix.det_transpose, isUnit_iff_ne_zero]
      exact Matrix.det_vandermonde_ne_zero_iff.mpr hu_inj
    rw [Matrix.nonsing_inv_mul _ hV_det, Matrix.one_mulVec]
  refine ⟨hunit, hp, hroots, hΓ_rec, ?_, ?_⟩
  · intro p' u' hh hpoly hu' m hm
    exact NumericalAnalysis.pronyMoment_eq_of_hankel_mulVec hh hpoly hu' hm
  · intro τs' Γ' hIco' hmom'
    refine pronyNodes_and_weights_unique_of_moments hτ_pos hIco hIco' hinj hΓ fun m hm ↦ ?_
    rw [hmom' m hm, hy_eq m (lt_of_lt_of_le hm hKM)]

/-- Uniqueness corollary directly in terms of equal `expMoments` of ToF samples: if `(τs', Γ')`
with `τs' k ∈ [0, τ - Lφ]` produces the same first `2 * K` exponential moments of `tofSampleVec`,
then `(τs', Γ')` matches `(τs, Γ)` up to a permutation `e : Fin K ≃ Fin K`. -/
theorem unique_tofParams_of_expMoments_eq {K M N : ℕ} {T τ Lφ : ℝ}
    (hK : 0 < K) (hKM : 2 * K ≤ M) (hMN : M ≤ N)
    (hT : 0 < T) (hτ : τ = (N : ℝ) * T) (hτL : τ - Lφ < τ)
    {φ : ℝ → ℂ} (hsupp : ∀ t ∉ Set.Ico 0 Lφ, φ t = 0)
    {τs τs' : Fin K → ℝ}
    (hτs : ∀ k : Fin K, τs k ∈ Set.Icc 0 (τ - Lφ))
    (hτs' : ∀ k : Fin K, τs' k ∈ Set.Icc 0 (τ - Lφ))
    (hinj : Function.Injective τs) {Γ Γ' : Fin K → ℂ} (hΓ : ∀ k : Fin K, Γ k ≠ 0)
    {ν : Fin M → ℂ}
    (hν : ∀ m : Fin M, ν m = 2 * Real.pi * Complex.I * (m.val : ℂ) / (N : ℂ))
    {μ : Fin M → ℤ → Fin 1 → ℂ} (hreprod : HasExpPolyReprod φ T ν μ)
    (heq : ∀ m : Fin M, m.val < 2 * K →
      expMoments (Matrix.of fun (m' : Fin M) (n : Fin N) ↦ μ m' n.val 0)
          (tofSampleVec N Γ' τs' φ T) m =
        expMoments (Matrix.of fun (m' : Fin M) (n : Fin N) ↦ μ m' n.val 0)
          (tofSampleVec N Γ τs φ T) m) :
    ∃ e : Fin K ≃ Fin K, τs' = τs ∘ e ∧ Γ' = Γ ∘ e := by
  have hN : 0 < N := by omega
  have hLφτ : Lφ ≤ τ := by
    have h0 := (hτs ⟨0, hK⟩).1
    have h1 := (hτs ⟨0, hK⟩).2
    linarith
  have hτ_pos : 0 < τ := by linarith
  have hIco : ∀ k, τs k ∈ Set.Ico 0 τ := fun k ↦ ⟨(hτs k).1, lt_of_le_of_lt (hτs k).2 hτL⟩
  have hIco' : ∀ k, τs' k ∈ Set.Ico 0 τ :=
    fun k ↦ ⟨(hτs' k).1, lt_of_le_of_lt (hτs' k).2 hτL⟩
  refine pronyNodes_and_weights_unique_of_moments hτ_pos hIco hIco' hinj hΓ fun m hm ↦ ?_
  have hmM : m < M := lt_of_lt_of_le hm hKM
  rw [← expMoments_eq_pronyMoment hN hT hτ hsupp hτs' Γ' hν hreprod ⟨m, hmM⟩,
    ← expMoments_eq_pronyMoment hN hT hτ hsupp hτs Γ hν hreprod ⟨m, hmM⟩]
  exact heq ⟨m, hmM⟩ hm

/-! ### 4. Genuine non-vacuity witness (3rd-order real E-spline on `[0, 3)`) -/

private noncomputable def witnessPhiReal (t : ℝ) : ℝ :=
  if t ≤ 0 then 0
  else if t ≤ 1 then 1 - Real.cos (Real.pi * t / 3)
  else if t ≤ 2 then Real.sqrt 3 * Real.sin (Real.pi * t / 3) - 1
  else if t ≤ 3 then 1 - Real.cos (Real.pi * (3 - t) / 3)
  else 0

private noncomputable def witnessPhi (t : ℝ) : ℂ :=
  (witnessPhiReal t : ℂ)

private noncomputable def witnessNu (m : Fin 2) : ℂ :=
  2 * Real.pi * Complex.I * (m.val : ℂ) / (6 : ℂ)

private noncomputable def witnessMu (m : Fin 2) (n : ℤ) (_ : Fin 1) : ℂ :=
  if m = 0 then 1
  else (2 / (Real.sqrt 3 : ℂ)) * Complex.I *
    Complex.exp (-Complex.I * Real.pi * (n : ℂ) / 3)

private noncomputable def witnessPhiReal' (t : ℝ) : ℝ :=
  if t ≤ 0 then 0
  else if t ≤ 1 then (Real.pi / 3) * Real.sin (Real.pi * t / 3)
  else if t ≤ 2 then (Real.sqrt 3 * Real.pi / 3) * Real.cos (Real.pi * t / 3)
  else if t ≤ 3 then -(Real.pi / 3) * Real.sin (Real.pi * (3 - t) / 3)
  else 0

private lemma continuous_witnessPhiReal' : Continuous witnessPhiReal' := by
  have hc3 : Continuous fun t : ℝ ↦
      if t ≤ 3 then -(Real.pi / 3) * Real.sin (Real.pi * (3 - t) / 3) else 0 := by
    refine Continuous.if_le ?_ continuous_zero continuous_id continuous_const fun t ht ↦ ?_
    · exact continuous_const.mul (Real.continuous_sin.comp
        ((continuous_const.mul (continuous_const.sub continuous_id)).div_const _))
    · rw [ht]; simp
  have hc2 : Continuous fun t : ℝ ↦
      if t ≤ 2 then (Real.sqrt 3 * Real.pi / 3) * Real.cos (Real.pi * t / 3)
      else if t ≤ 3 then -(Real.pi / 3) * Real.sin (Real.pi * (3 - t) / 3) else 0 := by
    refine Continuous.if_le ?_ hc3 continuous_id continuous_const fun t ht ↦ ?_
    · exact continuous_const.mul (Real.continuous_cos.comp
        ((continuous_const.mul continuous_id).div_const _))
    · rw [ht, ite_eq_left_iff.mpr (by intro h; exfalso; norm_num at h)]
      rw [show Real.pi * 2 / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
        show Real.pi * (3 - 2 : ℝ) / 3 = Real.pi / 3 by ring,
        Real.cos_pi_div_three, Real.sin_pi_div_three]
      ring
  have hc1 : Continuous fun t : ℝ ↦
      if t ≤ 1 then (Real.pi / 3) * Real.sin (Real.pi * t / 3)
      else if t ≤ 2 then (Real.sqrt 3 * Real.pi / 3) * Real.cos (Real.pi * t / 3)
      else if t ≤ 3 then -(Real.pi / 3) * Real.sin (Real.pi * (3 - t) / 3) else 0 := by
    refine Continuous.if_le ?_ hc2 continuous_id continuous_const fun t ht ↦ ?_
    · exact continuous_const.mul (Real.continuous_sin.comp
        ((continuous_const.mul continuous_id).div_const _))
    · rw [ht, ite_eq_left_iff.mpr (by intro h; exfalso; norm_num at h),
        mul_one, Real.sin_pi_div_three, Real.cos_pi_div_three]
      ring
  refine Continuous.if_le continuous_zero hc1 continuous_id continuous_const fun t ht ↦ ?_
  rw [ht, ite_eq_left_iff.mpr (by intro h; exfalso; norm_num at h)]; simp

private lemma hasDerivAt_witnessPhiReal (x : ℝ) :
    HasDerivAt witnessPhiReal (witnessPhiReal' x) x := by
  let f1 : ℝ → ℝ := fun t ↦ 1 - Real.cos (Real.pi * t / 3)
  let f2 : ℝ → ℝ := fun t ↦ Real.sqrt 3 * Real.sin (Real.pi * t / 3) - 1
  let f3 : ℝ → ℝ := fun t ↦ 1 - Real.cos (Real.pi * (3 - t) / 3)
  have hf1 : ∀ t : ℝ, HasDerivAt f1 ((Real.pi / 3) * Real.sin (Real.pi * t / 3)) t := fun t ↦ by
    have ha : HasDerivAt (fun s : ℝ ↦ Real.pi * s / 3) (Real.pi / 3) t := by
      simpa using ((hasDerivAt_id t).const_mul Real.pi).div_const 3
    have hd := (hasDerivAt_const t (1 : ℝ)).sub ((Real.hasDerivAt_cos (Real.pi * t / 3)).comp t ha)
    exact hd.congr_deriv (by ring)
  have hf2 : ∀ t : ℝ,
      HasDerivAt f2 ((Real.sqrt 3 * Real.pi / 3) * Real.cos (Real.pi * t / 3)) t := fun t ↦ by
    have ha : HasDerivAt (fun s : ℝ ↦ Real.pi * s / 3) (Real.pi / 3) t := by
      simpa using ((hasDerivAt_id t).const_mul Real.pi).div_const 3
    have hd :=
      (((Real.hasDerivAt_sin (Real.pi * t / 3)).comp t ha).const_mul (Real.sqrt 3)).sub
        (hasDerivAt_const t (1 : ℝ))
    exact hd.congr_deriv (by ring)
  have hf3 : ∀ t : ℝ,
      HasDerivAt f3 (-(Real.pi / 3) * Real.sin (Real.pi * (3 - t) / 3)) t := fun t ↦ by
    have hs : HasDerivAt (fun s : ℝ ↦ (3 : ℝ) - s) (0 - 1) t :=
      (hasDerivAt_const t (3 : ℝ)).sub (hasDerivAt_id t)
    have ha : HasDerivAt (fun s : ℝ ↦ Real.pi * (3 - s) / 3) (-(Real.pi / 3)) t :=
      ((hs.const_mul Real.pi).div_const 3).congr_deriv (by ring)
    have hd :=
      (hasDerivAt_const t (1 : ℝ)).sub ((Real.hasDerivAt_cos (Real.pi * (3 - t) / 3)).comp t ha)
    exact hd.congr_deriv (by ring)
  have eq0 : ∀ t ∈ Set.Iic (0 : ℝ), witnessPhiReal t = 0 := fun t ht ↦ by
    simp only [witnessPhiReal, Set.mem_Iic.mp ht, ↓reduceIte]
  have eq1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, witnessPhiReal t = f1 t := fun t ⟨ht0, ht1⟩ ↦ by
    dsimp only [witnessPhiReal, f1]
    rcases eq_or_lt_of_le ht0 with rfl | h0
    · simp
    · split_ifs <;> linarith
  have eq2 : ∀ t ∈ Set.Icc (1 : ℝ) 2, witnessPhiReal t = f2 t := fun t ⟨ht1, ht2⟩ ↦ by
    dsimp only [witnessPhiReal, f2]
    rcases eq_or_lt_of_le ht1 with rfl | h1
    · split_ifs; all_goals try linarith
      rw [mul_one, Real.cos_pi_div_three, Real.sin_pi_div_three]
      linear_combination -(Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3) / 2)
    · split_ifs <;> linarith
  have eq3 : ∀ t ∈ Set.Icc (2 : ℝ) 3, witnessPhiReal t = f3 t := fun t ⟨ht2, ht3⟩ ↦ by
    dsimp only [witnessPhiReal, f3]
    rcases eq_or_lt_of_le ht2 with rfl | h2
    · split_ifs; all_goals try linarith
      rw [show Real.pi * 2 / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
        show Real.pi * (3 - 2 : ℝ) / 3 = Real.pi / 3 by ring,
        Real.sin_pi_div_three, Real.cos_pi_div_three]
      linear_combination Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3) / 2
    · split_ifs <;> linarith
  have eq4 : ∀ t ∈ Set.Ici (3 : ℝ), witnessPhiReal t = 0 := fun t ht ↦ by
    dsimp only [witnessPhiReal]
    rcases eq_or_lt_of_le (Set.mem_Ici.mp ht) with rfl | h3
    · split_ifs; all_goals try linarith
      simp
    · split_ifs <;> linarith
  rcases lt_trichotomy x 0 with hx0 | rfl | hx0
  · rw [show witnessPhiReal' x = 0 by simp [witnessPhiReal', hx0.le]]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds hx0) fun t ht ↦ eq0 t ht.le)
  · rw [show witnessPhiReal' 0 = 0 by simp [witnessPhiReal']]
    have hL : HasDerivWithinAt witnessPhiReal 0 (Set.Iic 0) 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr eq0 (eq0 0 le_rfl)
    have hR : HasDerivWithinAt witnessPhiReal 0 (Set.Icc 0 1) 0 :=
      (((hf1 0).hasDerivWithinAt.congr_deriv (by
        rw [mul_zero, zero_div, Real.sin_zero, mul_zero])).congr
          eq1 (eq1 0 ⟨le_rfl, by norm_num⟩))
    have hU := hL.union hR
    rw [show Set.Iic (0 : ℝ) ∪ Set.Icc 0 1 = Set.Iic 1 by
      ext y; simp only [Set.mem_union, Set.mem_Iic, Set.mem_Icc]; constructor <;> intro h
      · rcases h with hy | ⟨_, hy⟩ <;> linarith
      · exact (le_total y 0).imp id fun hy ↦ ⟨hy, h⟩] at hU
    exact hU.hasDerivAt (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1))
  · rcases lt_trichotomy x 1 with hx1 | rfl | hx1
    · rw [show witnessPhiReal' x = (Real.pi / 3) * Real.sin (Real.pi * x / 3) by
        simp [witnessPhiReal', not_le.mpr hx0, hx1.le]]
      exact (hf1 x).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioo_mem_nhds hx0 hx1) fun t ht ↦ eq1 t ⟨ht.1.le, ht.2.le⟩)
    · rw [show witnessPhiReal' 1 = (Real.pi / 3) * Real.sin (Real.pi / 3) by
        simp [witnessPhiReal']]
      have hL : HasDerivWithinAt witnessPhiReal ((Real.pi / 3) * Real.sin (Real.pi / 3))
          (Set.Icc 0 1) 1 :=
        ((hf1 1).hasDerivWithinAt.congr_deriv (by rw [mul_one])).congr
          eq1 (eq1 1 ⟨by norm_num, le_rfl⟩)
      have hR : HasDerivWithinAt witnessPhiReal ((Real.pi / 3) * Real.sin (Real.pi / 3))
          (Set.Icc 1 2) 1 :=
        ((hf2 1).hasDerivWithinAt.congr_deriv (by
          rw [mul_one, Real.cos_pi_div_three, Real.sin_pi_div_three]; ring)).congr
            eq2 (eq2 1 ⟨le_rfl, by norm_num⟩)
      have hU := hL.union hR
      rw [show Set.Icc (0 : ℝ) 1 ∪ Set.Icc 1 2 = Set.Icc 0 2 by
        ext y; simp only [Set.mem_union, Set.mem_Icc]; constructor <;> intro h
        · rcases h with ⟨h0, h1⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
        · rcases le_total y 1 with hy | hy
          · exact Or.inl ⟨h.1, hy⟩
          · exact Or.inr ⟨hy, h.2⟩] at hU
      exact hU.hasDerivAt (Icc_mem_nhds (by norm_num) (by norm_num))
    · rcases lt_trichotomy x 2 with hx2 | rfl | hx2
      · rw [show witnessPhiReal' x = (Real.sqrt 3 * Real.pi / 3) * Real.cos (Real.pi * x / 3) by
          simp [witnessPhiReal', not_le.mpr hx0, not_le.mpr hx1, hx2.le]]
        exact (hf2 x).congr_of_eventuallyEq
          (Filter.eventually_of_mem (Ioo_mem_nhds hx1 hx2) fun t ht ↦ eq2 t ⟨ht.1.le, ht.2.le⟩)
      · rw [show witnessPhiReal' 2 = (Real.sqrt 3 * Real.pi / 3) * Real.cos (Real.pi * 2 / 3) by
          simp [witnessPhiReal']]
        have hL : HasDerivWithinAt witnessPhiReal
            ((Real.sqrt 3 * Real.pi / 3) * Real.cos (Real.pi * 2 / 3)) (Set.Icc 1 2) 2 :=
          (hf2 2).hasDerivWithinAt.congr eq2 (eq2 2 ⟨by norm_num, le_rfl⟩)
        have hR : HasDerivWithinAt witnessPhiReal
            ((Real.sqrt 3 * Real.pi / 3) * Real.cos (Real.pi * 2 / 3)) (Set.Icc 2 3) 2 :=
          ((hf3 2).hasDerivWithinAt.congr_deriv (by
            rw [show Real.pi * 2 / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
              show Real.pi * (3 - 2 : ℝ) / 3 = Real.pi / 3 by ring,
              Real.cos_pi_div_three, Real.sin_pi_div_three]; ring)).congr
              eq3 (eq3 2 ⟨le_rfl, by norm_num⟩)
        have hU := hL.union hR
        rw [show Set.Icc (1 : ℝ) 2 ∪ Set.Icc 2 3 = Set.Icc 1 3 by
          ext y; simp only [Set.mem_union, Set.mem_Icc]; constructor <;> intro h
          · rcases h with ⟨h1, h2⟩ | ⟨h2, h3⟩ <;> exact ⟨by linarith, by linarith⟩
          · rcases le_total y 2 with hy | hy
            · exact Or.inl ⟨h.1, hy⟩
            · exact Or.inr ⟨hy, h.2⟩] at hU
        exact hU.hasDerivAt (Icc_mem_nhds (by norm_num) (by norm_num))
      · rcases lt_trichotomy x 3 with hx3 | rfl | hx3
        · rw [show witnessPhiReal' x = -(Real.pi / 3) * Real.sin (Real.pi * (3 - x) / 3) by
            simp [witnessPhiReal', not_le.mpr hx0, not_le.mpr hx1, not_le.mpr hx2, hx3.le]]
          exact (hf3 x).congr_of_eventuallyEq
            (Filter.eventually_of_mem (Ioo_mem_nhds hx2 hx3) fun t ht ↦ eq3 t ⟨ht.1.le, ht.2.le⟩)
        · rw [show witnessPhiReal' 3 = 0 by
            dsimp only [witnessPhiReal']; split_ifs; all_goals try linarith
            simp]
          have hL : HasDerivWithinAt witnessPhiReal 0 (Set.Icc 2 3) 3 :=
            ((hf3 3).hasDerivWithinAt.congr_deriv (by
              rw [sub_self, mul_zero, zero_div, Real.sin_zero, mul_zero])).congr
                eq3 (eq3 3 ⟨by norm_num, le_rfl⟩)
          have hR : HasDerivWithinAt witnessPhiReal 0 (Set.Ici 3) 3 :=
            (hasDerivAt_const (3 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr eq4 (eq4 3 le_rfl)
          have hU := hL.union hR
          rw [show Set.Icc (2 : ℝ) 3 ∪ Set.Ici 3 = Set.Ici 2 by
            ext y; simp only [Set.mem_union, Set.mem_Icc, Set.mem_Ici]; constructor <;> intro h
            · rcases h with ⟨h2, _⟩ | h3 <;> linarith
            · rcases le_total y 3 with hy | hy
              · exact Or.inl ⟨h, hy⟩
              · exact Or.inr hy] at hU
          exact hU.hasDerivAt (Ici_mem_nhds (by norm_num : (2 : ℝ) < 3))
        · rw [show witnessPhiReal' x = 0 by
            simp [witnessPhiReal', not_le.mpr hx0, not_le.mpr hx1, not_le.mpr hx2, not_le.mpr hx3]]
          exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
            (Filter.eventually_of_mem (Ioi_mem_nhds hx3) fun t ht ↦ eq4 t ht.le)

private lemma contDiff_witnessPhi : ContDiff ℝ 1 witnessPhi := by
  have hdiff : Differentiable ℝ witnessPhiReal := fun x ↦
    (hasDerivAt_witnessPhiReal x).differentiableAt
  have hderiv : deriv witnessPhiReal = witnessPhiReal' :=
    funext fun x ↦ (hasDerivAt_witnessPhiReal x).deriv
  have hreal : ContDiff ℝ 1 witnessPhiReal :=
    contDiff_one_iff_deriv.mpr ⟨hdiff, hderiv.symm ▸ continuous_witnessPhiReal'⟩
  exact Complex.ofRealCLM.contDiff.comp hreal

private lemma witnessPhi_support {t : ℝ} (ht : t ∉ Set.Ico (0 : ℝ) 3) :
    witnessPhi t = 0 := by
  simp only [witnessPhi, witnessPhiReal]
  rw [Set.mem_Ico, not_and_or, not_le, not_lt] at ht
  have hreal : (if t ≤ 0 then (0 : ℝ)
      else if t ≤ 1 then 1 - Real.cos (Real.pi * t / 3)
      else if t ≤ 2 then Real.sqrt 3 * Real.sin (Real.pi * t / 3) - 1
      else if t ≤ 3 then 1 - Real.cos (Real.pi * (3 - t) / 3)
      else 0) = 0 := by
    rcases ht with hlt0 | hge3
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt0.le h)]
    · rcases eq_or_lt_of_le hge3 with rfl | hgt3
      · split_ifs <;> first | linarith | simp
      · split_ifs <;> linarith
  rw [hreal, Complex.ofReal_zero]

private lemma witnessPhi_zero : witnessPhi 0 = 0 := by
  simp [witnessPhi, witnessPhiReal]

private lemma witnessPhiReal_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    witnessPhiReal (1 - x) = 1 - Real.cos (Real.pi * (1 - x) / 3) := by
  dsimp only [witnessPhiReal]; split_ifs <;> first | rfl | linarith

private lemma witnessPhiReal_two_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    witnessPhiReal (2 - x) = Real.sqrt 3 * Real.sin (Real.pi * (2 - x) / 3) - 1 := by
  dsimp only [witnessPhiReal]; split_ifs <;> first | rfl | linarith

private lemma witnessPhiReal_three_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    witnessPhiReal (3 - x) = 1 - Real.cos (Real.pi * x / 3) := by
  dsimp only [witnessPhiReal]
  split_ifs <;> try linarith
  rw [show Real.pi * (3 - (3 - x)) / 3 = Real.pi * x / 3 by ring]

private lemma witness_hasExpPolyReprod :
    HasExpPolyReprod witnessPhi 1 witnessNu witnessMu := by
  rw [hasExpPolyReprod_iff]
  intro m h t
  have hh0 : h = 0 := Subsingleton.elim h 0
  subst hh0
  rw [Fin.val_zero, pow_zero, one_mul]
  let k : ℤ := ⌊t⌋
  let x : ℝ := t - (k : ℝ)
  have hx0 : 0 ≤ x := sub_nonneg.mpr (Int.floor_le t)
  have hx1 : x < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one t)
  let s : Finset ℤ := {k + 1, k + 2, k + 3}
  have hne : ∀ n : ℤ, n ∉ s →
      witnessMu m n 0 * reflectKernel witnessPhi (t - (n : ℝ) * 1) = 0 := by
    intro n hn
    have hcases : n ≤ k ∨ k + 4 ≤ n := by
      simp only [s, Finset.mem_insert, Finset.mem_singleton] at hn; omega
    have hphi : witnessPhi ((n : ℝ) - t) = 0 := by
      rcases hcases with hnk | hkn
      · have hle : (n : ℝ) - t ≤ 0 := by
          have : (n : ℝ) ≤ (k : ℝ) := by exact_mod_cast hnk
          linarith [Int.floor_le t]
        rcases eq_or_lt_of_le hle with heq | hlt
        · rw [heq, witnessPhi_zero]
        · exact witnessPhi_support fun hm ↦ absurd hm.1 (not_le.mpr hlt)
      · have hgt : 3 < (n : ℝ) - t := by
          have : (k : ℝ) + 4 ≤ (n : ℝ) := by exact_mod_cast hkn
          linarith [Int.lt_floor_add_one t]
        exact witnessPhi_support fun hm ↦ absurd hm.2 (not_lt.mpr hgt.le)
    rw [reflectKernel_apply, mul_one, neg_sub, hphi, mul_zero]
  have hsum_eq :
      ∑ n ∈ s, witnessMu m n 0 * reflectKernel witnessPhi (t - (n : ℝ) * 1) =
        witnessMu m (k + 1) 0 * witnessPhi (1 - x) +
          witnessMu m (k + 2) 0 * witnessPhi (2 - x) +
          witnessMu m (k + 3) 0 * witnessPhi (3 - x) := by
    have h12 : k + 1 ∉ ({k + 2, k + 3} : Finset ℤ) := by simp
    have h23 : k + 2 ∉ ({k + 3} : Finset ℤ) := by simp
    rw [Finset.sum_insert h12, Finset.sum_insert h23, Finset.sum_singleton]
    have hsub1 : -((t - ((k + 1 : ℤ) : ℝ) * 1)) = 1 - x := by push_cast; simp [x]; ring
    have hsub2 : -((t - ((k + 2 : ℤ) : ℝ) * 1)) = 2 - x := by push_cast; simp [x]; ring
    have hsub3 : -((t - ((k + 3 : ℤ) : ℝ) * 1)) = 3 - x := by push_cast; simp [x]; ring
    simp only [reflectKernel_apply, hsub1, hsub2, hsub3, add_assoc]
  have hphi1 : (witnessPhi (1 - x) : ℂ) =
      1 - (1 / 2 * (Real.cos (Real.pi * x / 3) : ℂ) +
        ((Real.sqrt 3 : ℂ) / 2) * (Real.sin (Real.pi * x / 3) : ℂ)) := by
    simp only [witnessPhi, witnessPhiReal_one_sub hx0 hx1]
    rw [show Real.pi * (1 - x) / 3 = Real.pi / 3 - Real.pi * x / 3 by ring, Real.cos_sub,
      Real.cos_pi_div_three, Real.sin_pi_div_three]
    push_cast; ring
  have hphi2 : (witnessPhi (2 - x) : ℂ) =
      (Real.sqrt 3 : ℂ) * (((Real.sqrt 3 : ℂ) / 2) * (Real.cos (Real.pi * x / 3) : ℂ) +
        1 / 2 * (Real.sin (Real.pi * x / 3) : ℂ)) - 1 := by
    simp only [witnessPhi, witnessPhiReal_two_sub hx0 hx1]
    rw [show Real.pi * (2 - x) / 3 = Real.pi - (Real.pi / 3 + Real.pi * x / 3) by ring,
      Real.sin_pi_sub, Real.sin_add, Real.cos_pi_div_three, Real.sin_pi_div_three]
    push_cast; ring
  have hphi3 : (witnessPhi (3 - x) : ℂ) = 1 - (Real.cos (Real.pi * x / 3) : ℂ) := by
    simp only [witnessPhi, witnessPhiReal_three_sub hx0 hx1]; push_cast; rfl
  have hsq3 : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = 3 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hexp_ofReal : ∀ r : ℝ, Complex.exp (-(r : ℂ) * I) =
      (Real.cos r : ℂ) - (Real.sin r : ℂ) * I := by
    intro r
    rw [show -(r : ℂ) * I = ((-r : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hval :
      ∑ n ∈ s, witnessMu m n 0 * reflectKernel witnessPhi (t - (n : ℝ) * 1) =
        Complex.exp (-witnessNu m * (t : ℂ) / (1 : ℂ)) := by
    rw [hsum_eq]
    by_cases hm0 : m = 0
    · subst hm0
      simp only [witnessMu, ite_true, one_mul, witnessNu, Fin.val_zero, Nat.cast_zero,
        mul_zero, zero_div, neg_zero, zero_mul, div_one, Complex.exp_zero, hphi1, hphi2, hphi3]
      linear_combination ((Real.cos (Real.pi * x / 3) : ℂ) / 2) * hsq3
    · have hm1 : m = 1 := by omega
      subst hm1
      have hnu1 : witnessNu 1 = I * (Real.pi : ℂ) / 3 := by
        simp only [witnessNu, Fin.val_one, Nat.cast_one, mul_one]; ring
      rw [hnu1, div_one]
      have ht_split :
          -(I * (Real.pi : ℂ) / 3) * (t : ℂ) =
            (-I * (Real.pi : ℂ) * (k : ℂ) / 3) + (-I * (Real.pi : ℂ) * (x : ℂ) / 3) := by
        have htC : (t : ℂ) = (k : ℂ) + (x : ℂ) := by dsimp [x]; push_cast; ring
        rw [htC]; ring
      rw [ht_split, Complex.exp_add]
      have hexp_shift : ∀ j : ℤ,
          Complex.exp (-I * (Real.pi : ℂ) * ((k + j : ℤ) : ℂ) / 3) =
            Complex.exp (-I * (Real.pi : ℂ) * (k : ℂ) / 3) *
              Complex.exp (-I * (Real.pi : ℂ) * (j : ℂ) / 3) := by
        intro j; rw [← Complex.exp_add]; congr 1; push_cast; ring
      have h1 : Complex.exp (-I * (Real.pi : ℂ) * ((1 : ℤ) : ℂ) / 3) =
          1 / 2 - ((Real.sqrt 3 : ℂ) / 2) * I := by
        rw [show -I * (Real.pi : ℂ) * ((1 : ℤ) : ℂ) / 3 = -((Real.pi / 3 : ℝ) : ℂ) * I by
          push_cast; ring, hexp_ofReal, Real.cos_pi_div_three, Real.sin_pi_div_three]
        push_cast; ring
      have h2 : Complex.exp (-I * (Real.pi : ℂ) * ((2 : ℤ) : ℂ) / 3) =
          -1 / 2 - ((Real.sqrt 3 : ℂ) / 2) * I := by
        rw [show -I * (Real.pi : ℂ) * ((2 : ℤ) : ℂ) / 3 = -((2 * Real.pi / 3 : ℝ) : ℂ) * I by
          push_cast; ring, hexp_ofReal,
          show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
          Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
        push_cast; ring
      have h3 : Complex.exp (-I * (Real.pi : ℂ) * ((3 : ℤ) : ℂ) / 3) = -1 := by
        rw [show -I * (Real.pi : ℂ) * ((3 : ℤ) : ℂ) / 3 = -((Real.pi : ℂ) * I) by
          push_cast; ring, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
      have hx_exp : Complex.exp (-I * (Real.pi : ℂ) * (x : ℂ) / 3) =
          (Real.cos (Real.pi * x / 3) : ℂ) - (Real.sin (Real.pi * x / 3) : ℂ) * I := by
        rw [show -I * (Real.pi : ℂ) * (x : ℂ) / 3 = -((Real.pi * x / 3 : ℝ) : ℂ) * I by
          push_cast; ring, hexp_ofReal]
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      have hrt0 : (Real.sqrt 3 : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
      have hrat : (2 : ℂ) / (Real.sqrt 3 : ℂ) = 2 * (Real.sqrt 3 : ℂ) / 3 := by
        rw [div_eq_div_iff hrt0 (by norm_num)]; linear_combination -2 * hsq3
      have hsq3_pow : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by rw [sq, hsq3]
      have hcub3 : (Real.sqrt 3 : ℂ) ^ 3 = 3 * (Real.sqrt 3 : ℂ) := by rw [pow_succ, hsq3_pow]
      have hpow4 : (Real.sqrt 3 : ℂ) ^ 4 = 9 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq3_pow]; norm_num
      simp only [witnessMu, h10, ite_false, hrat,
        hexp_shift 1, hexp_shift 2, hexp_shift 3, h1, h2, h3, hx_exp, hphi1, hphi2, hphi3]
      ring_nf; simp only [Complex.I_sq, hsq3_pow, hcub3, hpow4]; ring
  rw [Complex.ofReal_one, ← hval]
  exact hasSum_sum_of_ne_finset_zero hne

/-- **Non-vacuity witness** for `prop_annihilation_filter_recovery`: an explicit real-valued,
`C¹`-smooth, compactly-supported 3rd-order exponential B-spline kernel `φ` on `[0, 3)` and explicit
reproduction weights `μ` jointly satisfy every hypothesis of `prop_annihilation_filter_recovery`
with `K = 1`, `M = 2`, `N = 6`, `T = 1`, `τ = 6`, `Lφ = 3`, `τs = ![1]`, `Γ = ![2]`, and
`ν m = 2π i m / 6`. -/
theorem prop_annihilation_filter_nonvacuous :
    let ν : Fin 2 → ℂ := fun m ↦ 2 * Real.pi * Complex.I * (m.val : ℂ) / (6 : ℂ)
    ∃ (φ : ℝ → ℂ) (μ : Fin 2 → ℤ → Fin 1 → ℂ),
      ContDiff ℝ 1 φ ∧
      (∀ t : ℝ, (φ t).im = 0) ∧
      (0 : ℕ) < 1 ∧
      2 * (1 : ℕ) ≤ 2 ∧
      (2 : ℕ) ≤ 6 ∧
      (0 : ℝ) < 1 ∧
      (6 : ℝ) = ((6 : ℕ) : ℝ) * 1 ∧
      (6 : ℝ) - 3 < 6 ∧
      (∀ t ∉ Set.Ico (0 : ℝ) 3, φ t = 0) ∧
      (∀ k : Fin 1, (![(1 : ℝ)] k) ∈ Set.Icc (0 : ℝ) (6 - 3)) ∧
      Function.Injective (![(1 : ℝ)]) ∧
      (∀ k : Fin 1, (![(2 : ℂ)] k) ≠ 0) ∧
      (∀ m : Fin 2, ν m = 2 * Real.pi * Complex.I * (m.val : ℂ) / (6 : ℂ)) ∧
      HasExpPolyReprod φ 1 ν μ := by
  intro ν
  have hν_eq : witnessNu = ν := rfl
  refine ⟨witnessPhi, witnessMu, contDiff_witnessPhi,
    fun t ↦ Complex.ofReal_im (witnessPhiReal t), by omega, by omega, by omega, by norm_num,
    by norm_num, by norm_num, fun _ ↦ witnessPhi_support, ?_, ?_, ?_, fun _ ↦ rfl, ?_⟩
  · intro k; fin_cases k; norm_num
  · intro i j _; exact Subsingleton.elim i j
  · intro k; fin_cases k; norm_num
  · simpa only [← hν_eq] using witness_hasExpPolyReprod

end Papers.arxiv_2411_00893
