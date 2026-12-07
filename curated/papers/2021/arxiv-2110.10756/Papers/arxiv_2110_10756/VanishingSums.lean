module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frederic Matter, Tobias Fischer, Marius
   Pesavento, Marc E. Pfetsch, "Ambiguities in Direction-of-Arrival Estimation with Linear
   Arrays", arXiv:2110.10756 (v1), https://arxiv.org/abs/2110.10756, DOI:
   https://doi.org/10.1109/TSP.2022.3200548. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Papers.arxiv_2110_10756.Defs

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Elementary

/-!
# Vanishing Sums of Roots of Unity and Schur Polynomial Roots

This module formalizes Section 3.4 (`sec:vansums`) of `TSP_identifiability.tex`
(`arXiv:2110.10756v1`), under standard Lean axioms:

1. **Schur exponential representation**: rewriting
   $s_{\boldsymbol{\lambda}}(e^{j\boldsymbol{\Phi}})$ in terms of SSYT weights and modular phases
   (`eq:schurpolyrepresentation`, `eq:ConnectionUnitrootsYT1`, `eq:ConnectionUnitrootsYT2`).
2. **Trivial and nontrivial vanishing sums**: primitive $m$-th roots `omega m`, vanishing of full
   trivial sums for $m > 1$, and the six-term nontrivial vanishing sum (`eq_nontrivialsum`) with
   its decomposition (`fig_nontrivial`).
3. **Real trigonometric and unit-circle characterizations**: equivalence of
   $\sum_\ell e^{j \sigma_\ell} = 0$ with cosine/sine and real/imaginary unit-circle constraints
   (`rem:NoEasyFormulation`).
4. **Assumption (A4) and Mann's decomposition**: rotated minimal vanishing decompositions
   `IsRotatedMinimalVanishingDecomp`, `IsRootOfUnityRotatedDecomp`, `SatisfiesAssumptionA4`
   (`assump:SchurPoly`), Mann's minimal block decomposition (`thm:reducevansum1`), and length-1/4
   impossibility (`rem:NoMinVanSum14`).
5. **Limitation counterexample**: for $\mathbf{r} = (0, 1, 3, 4)^\top$ and $d = 1$, `phiLimit`
   lies in `elecAngleDomain 1`, annihilates the Schur polynomial and steering determinant, has
   pairwise cancellations $\Phi_0 + \Phi_3 = \Phi_1 + \Phi_2 = 0$, and violates Assumption (A4)
   (`ex:LimitationOfApproach`).

## Main declarations

* `Papers.arxiv_2110_10756.eval_diagramSchurPoly_cexp`,
  `Papers.arxiv_2110_10756.eval_diagramSchurPoly_cexp_eq_sum_of_mod_two_pi`.
* `Papers.arxiv_2110_10756.omega`, `Papers.arxiv_2110_10756.sum_omega_fin_eq_zero`,
  `Papers.arxiv_2110_10756.sum_omega_Icc_eq_zero`,
  `Papers.arxiv_2110_10756.fig_nontrivial_decomp`, `Papers.arxiv_2110_10756.eq_nontrivialsum`.
* `Papers.arxiv_2110_10756.sum_cexp_I_mul_eq_zero_iff_cos_sin`,
  `Papers.arxiv_2110_10756.sum_complex_eq_zero_and_norm_eq_one_iff`.
* `Papers.arxiv_2110_10756.IsRotatedMinimalVanishingDecomp`,
  `Papers.arxiv_2110_10756.IsRootOfUnityRotatedDecomp`,
  `Papers.arxiv_2110_10756.SatisfiesAssumptionA4`.
* `Papers.arxiv_2110_10756.thm_reducevansum1`,
  `Papers.arxiv_2110_10756.thm_reducevansum1_blocks`.
* `Papers.arxiv_2110_10756.no_minimalVanishingSum_len_one`,
  `Papers.arxiv_2110_10756.no_minimalVanishingSum_unit_four`,
  `Papers.arxiv_2110_10756.sum_four_unit_eq_zero_splits_pairs`,
  `Papers.arxiv_2110_10756.sum_four_unit_eq_zero_isRotatedMinimalVanishingDecomp`.
* `Papers.arxiv_2110_10756.r0134`, `Papers.arxiv_2110_10756.phiLimit`,
  `Papers.arxiv_2110_10756.isAmbiguousElec_r0134_phiLimit`,
  `Papers.arxiv_2110_10756.not_isRotatedMinimalVanishingDecomp_ex35_ssyt`,
  `Papers.arxiv_2110_10756.not_satisfiesAssumptionA4_r0134`.

## Source correspondence

* Section 3.4 (`sec:vansums`): Eqs. (`eq:schurpolyrepresentation`), (`eq:ConnectionUnitrootsYT1`),
  (`eq:ConnectionUnitrootsYT2`), Eq. (`eq_nontrivialsum`), Figure (`fig_nontrivial`), Remark
  (`rem:NoEasyFormulation`), Assumption (A4) (`assump:SchurPoly`), Theorem (`thm:reducevansum1`),
  Remark (`rem:NoMinVanSum14`), and Example (`ex:LimitationOfApproach`).
-/

public section

namespace Papers.arxiv_2110_10756

/-! ### 1. Schur exponential representation -/

/-- Exponential representation of the Schur polynomial at unit-circle nodes
$z_m = \exp(j \Phi_m)$ (`eq:schurpolyrepresentation`). -/
theorem eval_diagramSchurPoly_cexp {M : ℕ} (r : Fin M → ℕ) (Φ : Fin M → ℝ) :
    MvPolynomial.eval (fun m ↦ Complex.exp (Complex.I * ↑(Φ m)))
        (TauCeti.diagramSchurPoly M ℂ (arrayShape r)) =
      ∑ l : Fin (ssytCard r),
        Complex.exp (Complex.I * ↑(∑ m : Fin M, (ssytWeightMatrix r l m : ℝ) * Φ m)) := by
  rw [eval_diagramSchurPoly_eq_sum_ssytWeightMatrix]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hprod : (∏ m : Fin M, Complex.exp (Complex.I * ↑(Φ m)) ^ ssytWeightMatrix r l m) =
      ∏ m : Fin M, Complex.exp ((ssytWeightMatrix r l m : ℂ) * (Complex.I * ↑(Φ m))) :=
    Finset.prod_congr rfl fun m _ ↦ (Complex.exp_nat_mul _ _).symm
  rw [hprod, ← Complex.exp_sum]
  congr 1; push_cast; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by ring

/-- Modulo-$2\pi$ Schur exponential evaluation (`eq:ConnectionUnitrootsYT1`,
`eq:ConnectionUnitrootsYT2`). -/
theorem eval_diagramSchurPoly_cexp_eq_sum_of_mod_two_pi {M : ℕ} (r : Fin M → ℕ)
    (Φ : Fin M → ℝ) (σ : Fin (ssytCard r) → ℝ)
    (hσ : ∀ l : Fin (ssytCard r),
      ∃ x : ℤ, (∑ m : Fin M, (ssytWeightMatrix r l m : ℝ) * Φ m) - 2 * Real.pi * (x : ℝ) =
        σ l) :
    MvPolynomial.eval (fun m ↦ Complex.exp (Complex.I * ↑(Φ m)))
        (TauCeti.diagramSchurPoly M ℂ (arrayShape r)) =
      ∑ l : Fin (ssytCard r), Complex.exp (Complex.I * ↑(σ l)) := by
  rw [eval_diagramSchurPoly_cexp]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  obtain ⟨x, hx⟩ := hσ l
  refine Complex.exp_eq_exp_iff_exists_int.mpr ⟨x, ?_⟩
  have hre : (∑ m : Fin M, (ssytWeightMatrix r l m : ℝ) * Φ m) = σ l + 2 * Real.pi * (x : ℝ) := by
    linarith
  rw [hre]; push_cast; ring

/-- Equivalence between Schur polynomial vanishing at $z_m = \exp(j \Phi_m)$ and the modular
exponential sum vanishing (`eq:ConnectionUnitrootsYT1`, `eq:ConnectionUnitrootsYT2`). -/
theorem eval_diagramSchurPoly_cexp_eq_zero_iff_sum_cexp_eq_zero {M : ℕ} (r : Fin M → ℕ)
    (Φ : Fin M → ℝ) (σ : Fin (ssytCard r) → ℝ)
    (hσ : ∀ l : Fin (ssytCard r),
      ∃ x : ℤ, (∑ m : Fin M, (ssytWeightMatrix r l m : ℝ) * Φ m) - 2 * Real.pi * (x : ℝ) =
        σ l) :
    MvPolynomial.eval (fun m ↦ Complex.exp (Complex.I * ↑(Φ m)))
        (TauCeti.diagramSchurPoly M ℂ (arrayShape r)) = 0 ↔
      ∑ l : Fin (ssytCard r), Complex.exp (Complex.I * ↑(σ l)) = 0 := by
  rw [eval_diagramSchurPoly_cexp_eq_sum_of_mod_two_pi r Φ σ hσ]

/-! ### 2. Trivial and nontrivial vanishing sums -/

/-- The canonical primitive $m$-th root of unity $\omega_m = \exp(j 2\pi / m)$. -/
noncomputable def omega (m : ℕ) : ℂ :=
  Complex.exp (Complex.I * (2 * Real.pi / m))

/-- Definitional unfolding of `omega`. -/
theorem omega_def : omega = fun m : ℕ ↦ Complex.exp (Complex.I * (2 * Real.pi / m)) := by rfl

/-- Evaluation of `omega`. -/
@[simp]
theorem omega_apply (m : ℕ) : omega m = Complex.exp (Complex.I * (2 * Real.pi / m)) := by rfl

/-- For $m \ne 0$, `omega m` is a primitive $m$-th root of unity in $\mathbb{C}$. -/
theorem isPrimitiveRoot_omega {m : ℕ} (hm : m ≠ 0) : IsPrimitiveRoot (omega m) m := by
  rw [omega_apply, show Complex.I * (2 * ↑Real.pi / ↑m) = 2 * ↑Real.pi * Complex.I / ↑m by ring]
  exact Complex.isPrimitiveRoot_exp m hm

/-- For $m \ne 0$, `(omega m) ^ m = 1`. -/
theorem omega_pow_eq_one {m : ℕ} (hm : m ≠ 0) : omega m ^ m = 1 :=
  (isPrimitiveRoot_omega hm).pow_eq_one

/-- Every `omega m` lies on the complex unit circle. -/
theorem omega_norm_eq_one (m : ℕ) : ‖omega m‖ = 1 := by
  rw [omega_apply, show Complex.I * (2 * ↑Real.pi / (m : ℂ)) =
    ↑(2 * Real.pi / (m : ℝ)) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Trivial vanishing sum of all $m$-th roots of unity indexed by `Fin m` for $1 < m$. -/
theorem sum_omega_fin_eq_zero {m : ℕ} (hm : 1 < m) : ∑ k : Fin m, omega m ^ k.1 = 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ omega m ^ k) m]
  exact (isPrimitiveRoot_omega (by omega)).geom_sum_eq_zero hm

/-- Trivial vanishing sum $\omega_m + \omega_m^2 + \cdots + \omega_m^m = 0$ for $1 < m$. -/
theorem sum_omega_Icc_eq_zero {m : ℕ} (hm : 1 < m) :
    ∑ k ∈ Finset.Icc 1 m, omega m ^ k = 0 := by
  have hm0 : m ≠ 0 := by omega
  have hrange := (isPrimitiveRoot_omega hm0).geom_sum_eq_zero hm
  have hs1 : Finset.range m = insert 0 (Finset.Icc 1 (m - 1)) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have hs2 : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
    ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hs1, Finset.sum_insert (by simp), pow_zero] at hrange
  rw [hs2, Finset.sum_insert (by simp; omega), omega_pow_eq_one hm0]
  exact hrange

/-- `(omega 6) ^ 3 = -1`. -/
theorem omega_six_pow_three : omega 6 ^ 3 = -1 := by
  rw [omega_apply, ← Complex.exp_nat_mul,
    show ((3 : ℕ) : ℂ) * (Complex.I * (2 * ↑Real.pi / (6 : ℕ))) = ↑Real.pi * Complex.I
      by push_cast; ring, Complex.exp_pi_mul_I]

/-- `(omega 6) ^ 2 = omega 3`. -/
theorem omega_six_sq : omega 6 ^ 2 = omega 3 := by
  rw [omega_apply, omega_apply, ← Complex.exp_nat_mul]
  congr 1; push_cast; ring

/-- Explicit decomposition of the six-term nontrivial vanishing sum into a rotated trivial
three-term sum and a trivial five-term sum (`fig_nontrivial`). -/
theorem fig_nontrivial_decomp :
    (omega 6 + omega 6 ^ 3 + omega 6 ^ 5 = omega 6 * (1 + omega 3 + omega 3 ^ 2) ∧
      omega 6 + omega 6 ^ 3 + omega 6 ^ 5 = 0) ∧
    (∑ k ∈ Finset.Icc 1 4, omega 5 ^ k + 1 = 0) ∧
    (omega 6 + omega 6 ^ 5 + omega 5 + omega 5 ^ 2 + omega 5 ^ 3 + omega 5 ^ 4 =
      (omega 6 + omega 6 ^ 3 + omega 6 ^ 5) + (∑ k ∈ Finset.Icc 1 4, omega 5 ^ k + 1)) := by
  have hsum3 : (1 : ℂ) + omega 3 + omega 3 ^ 2 = 0 := by
    simpa [Fin.sum_univ_three, add_assoc] using sum_omega_fin_eq_zero (by decide : 1 < 3)
  have hrot3 : omega 6 + omega 6 ^ 3 + omega 6 ^ 5 = omega 6 * (1 + omega 3 + omega 3 ^ 2) := by
    rw [← omega_six_sq]; ring
  have hIcc : ∑ k ∈ Finset.Icc 1 4, omega 5 ^ k =
      omega 5 + omega 5 ^ 2 + omega 5 ^ 3 + omega 5 ^ 4 := by
    rw [show Finset.Icc 1 4 = {1, 2, 3, 4} by decide]; simp [Finset.sum_insert, add_assoc]
  have hsum5 : ∑ k ∈ Finset.Icc 1 4, omega 5 ^ k + 1 = 0 := by
    have h := sum_omega_fin_eq_zero (by decide : 1 < 5)
    rw [Fin.sum_univ_eq_sum_range, Finset.sum_range_succ'] at h
    rw [show Finset.Icc 1 4 = (Finset.range 4).image Nat.succ by decide,
      Finset.sum_image (fun _ _ _ _ h' ↦ Nat.succ.inj h'), ← pow_zero (omega 5)]
    exact h
  exact ⟨⟨hrot3, by rw [hrot3, hsum3, mul_zero]⟩, hsum5,
    by rw [hIcc, omega_six_pow_three]; ring⟩

/-- The six-term nontrivial vanishing sum of unit roots (`eq_nontrivialsum`). -/
theorem eq_nontrivialsum :
    omega 6 + omega 6 ^ 5 + omega 5 + omega 5 ^ 2 + omega 5 ^ 3 + omega 5 ^ 4 = 0 := by
  have h := fig_nontrivial_decomp
  rw [h.2.2, h.1.2, h.2.1, add_zero]

/-! ### 3. Real trigonometric and unit-circle remark -/

/-- A sum of unit-circle complex exponentials $\sum_\ell \exp(j \sigma_\ell)$ vanishes if and only
if both the cosine sum and sine sum vanish (`rem:NoEasyFormulation`). -/
theorem sum_cexp_I_mul_eq_zero_iff_cos_sin {ι : Type*} [Fintype ι] (σ : ι → ℝ) :
    ∑ l : ι, Complex.exp (Complex.I * ↑(σ l)) = 0 ↔
      ∑ l : ι, Real.cos (σ l) = 0 ∧ ∑ l : ι, Real.sin (σ l) = 0 := by
  rw [Complex.ext_iff, Complex.zero_re, Complex.zero_im, Complex.re_sum, Complex.im_sum]
  simp_rw [mul_comm Complex.I _, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- Unit-modulus complex sum vanishing expressed in terms of real and imaginary parts
(`rem:NoEasyFormulation`). -/
theorem sum_complex_eq_zero_and_norm_eq_one_iff {ι : Type*} [Fintype ι] (ω : ι → ℂ) :
    (∑ l : ι, ω l = 0 ∧ ∀ l, ‖ω l‖ = 1) ↔
      (∑ l : ι, (ω l).re = 0 ∧ ∑ l : ι, (ω l).im = 0 ∧
        ∀ l, (ω l).re ^ 2 + (ω l).im ^ 2 = 1) := by
  have hsum : (∑ l : ι, ω l = 0) ↔ (∑ l : ι, (ω l).re = 0 ∧ ∑ l : ι, (ω l).im = 0) := by
    rw [Complex.ext_iff, Complex.zero_re, Complex.zero_im, Complex.re_sum, Complex.im_sum]
  have hnorm : (∀ l, ‖ω l‖ = 1) ↔ (∀ l, (ω l).re ^ 2 + (ω l).im ^ 2 = 1) := by
    refine forall_congr' fun l ↦ ?_
    have hns : (ω l).re ^ 2 + (ω l).im ^ 2 = ‖ω l‖ ^ 2 := by
      have h := Complex.normSq_eq_norm_sq (ω l)
      rwa [Complex.normSq_apply, ← pow_two, ← pow_two] at h
    exact ⟨fun h ↦ by rw [hns, h, one_pow],
      fun h ↦ by have hsq : ‖ω l‖ ^ 2 = 1 ^ 2 := by rw [← hns, h, one_pow]
                 nlinarith [norm_nonneg (ω l)]⟩
  rw [hsum, hnorm, and_assoc]

/-- Complex exponentials `ω l = exp (I * σ l)` lie on the unit circle and sum to zero iff their
real and imaginary parts both sum to zero (`rem:NoEasyFormulation`). -/
theorem cexp_I_mul_unit_circle {ι : Type*} [Fintype ι] (σ : ι → ℝ) :
    let ω : ι → ℂ := fun l ↦ Complex.exp (Complex.I * ↑(σ l))
    (∀ l, ‖ω l‖ = 1 ∧ (ω l).re ^ 2 + (ω l).im ^ 2 = 1) ∧
      (∑ l : ι, ω l = 0 ↔ ∑ l : ι, (ω l).re = 0 ∧ ∑ l : ι, (ω l).im = 0) := by
  intro ω
  have h1 : ∀ l, ‖ω l‖ = 1 := fun l ↦ by
    dsimp [ω]; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
  refine ⟨fun l ↦ ⟨h1 l, by
    have h := Complex.normSq_eq_norm_sq (ω l)
    rwa [h1 l, one_pow, Complex.normSq_apply, ← pow_two, ← pow_two] at h⟩, ?_⟩
  rw [Complex.ext_iff, Complex.zero_re, Complex.zero_im, Complex.re_sum, Complex.im_sum]

/-- A complex number lies on the unit circle if and only if it is `exp (I * σ)` for some
$\sigma \in [0, 2\pi)$ (`rem:NoEasyFormulation`). -/
theorem norm_eq_one_iff_exists_cexp_I_mul (z : ℂ) :
    ‖z‖ = 1 ↔ ∃ σ ∈ Set.Ico 0 (2 * Real.pi), z = Complex.exp (Complex.I * ↑σ) :=
  ⟨fun hz ↦ ⟨mvsAngle z, mvsAngle_mem_Ico z, (cexp_I_mul_mvsAngle hz).symm⟩,
    fun ⟨_, _, h⟩ ↦ by rw [h, mul_comm]; exact Complex.norm_exp_ofReal_mul_I _⟩

/-! ### 4. Assumption (A4) and rotated minimal vanishing decompositions -/

private lemma isMinimalVanishingSum_equiv {R : Type*} [CommRing R] {α β : Type*}
    [Fintype α] [Fintype β] (e : β ≃ α) {a : α → ℤ} {ν : α → R}
    (hmin : rootsOfUnity.IsMinimalVanishingSum R a ν) :
    rootsOfUnity.IsMinimalVanishingSum R (a ∘ e) (ν ∘ e) := by
  classical
  rw [rootsOfUnity.isMinimalVanishingSum_iff] at hmin ⊢
  obtain ⟨⟨x₀⟩, ha, hν, hsum, hsub⟩ := hmin
  refine ⟨⟨e.symm x₀⟩, fun b ↦ ha (e b), fun b ↦ hν (e b),
    (e.sum_comp (fun x ↦ (a x : R) * ν x)).trans hsum, fun S hSne hSuniv ↦ ?_⟩
  have hS'_univ : S.image e ≠ Finset.univ := fun heq ↦ hSuniv <|
    Finset.eq_univ_of_forall fun b ↦ by
      obtain ⟨b', hb', hbb'⟩ := Finset.mem_image.mp (heq.symm ▸ Finset.mem_univ (e b))
      simpa [e.injective hbb'] using hb'
  have hsum_eq : ∑ b ∈ S, ((a ∘ e) b : R) * (ν ∘ e) b = ∑ x ∈ S.image e, (a x : R) * ν x := by
    rw [Finset.sum_image (fun _ _ _ _ hxy ↦ e.injective hxy)]; rfl
  rw [hsum_eq]
  exact hsub (S.image e) (hSne.image e) hS'_univ

private lemma sum_eq_zero_of_partition_min_vanishing {R : Type*} [CommRing R] {k : ℕ}
    {f : Fin k → R} {parts : Finset (Finset (Fin k))}
    (hdisj : (parts : Set (Finset (Fin k))).PairwiseDisjoint id)
    (hunion : parts.biUnion id = Finset.univ)
    (hblocks : ∀ B ∈ parts, ∃ (ζ : R) (ν : B → R),
      rootsOfUnity.IsMinimalVanishingSum R (fun _ : B ↦ (1 : ℤ)) ν ∧
      ∀ i : B, f i.1 = ζ * ν i) :
    ∑ i : Fin k, f i = 0 := by
  classical
  have hsum_univ : ∑ i : Fin k, f i = ∑ B ∈ parts, ∑ i ∈ B, f i := by
    rw [← hunion, Finset.sum_biUnion (fun B₁ h₁ B₂ h₂ hne ↦ hdisj h₁ h₂ hne)]
    simp only [id_eq]
  rw [hsum_univ]
  refine Finset.sum_eq_zero fun B hB ↦ ?_
  obtain ⟨ζ, ν, hmin, hf⟩ := hblocks B hB
  have hν_sum : ∑ i : B, ν i = 0 := by
    simpa only [Int.cast_one, one_mul] using
      (rootsOfUnity.isMinimalVanishingSum_iff R _ _).mp hmin |>.2.2.2.1
  calc ∑ i ∈ B, f i = ∑ i : B, f i.1 := by rw [← Finset.sum_attach B f, Finset.univ_eq_attach]
    _ = ζ * ∑ i : B, ν i := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ hf i
    _ = 0 := by rw [hν_sum, mul_zero]

/-- A tuple `f : Fin k → ℂ` admits a rotated minimal vanishing decomposition (`assump:SchurPoly`)
when `Finset.univ` partitions into nonempty blocks on each of which `f` is a unit-circle scalar
multiple of a unit-coefficient minimal vanishing sum of roots of unity. -/
def IsRotatedMinimalVanishingDecomp {k : ℕ} (f : Fin k → ℂ) : Prop :=
  ∃ parts : Finset (Finset (Fin k)),
    (∀ B ∈ parts, B.Nonempty) ∧ (parts : Set (Finset (Fin k))).PairwiseDisjoint id ∧
    parts.biUnion id = Finset.univ ∧
    ∀ B ∈ parts, ∃ (ζ : ℂ) (ν : B → ℂ), ‖ζ‖ = 1 ∧
      rootsOfUnity.IsMinimalVanishingSum ℂ (fun _ : B ↦ (1 : ℤ)) ν ∧ ∀ i : B, f i.1 = ζ * ν i

/-- Definitional unfolding of `IsRotatedMinimalVanishingDecomp`. -/
theorem isRotatedMinimalVanishingDecomp_def {k : ℕ} (f : Fin k → ℂ) :
    IsRotatedMinimalVanishingDecomp f =
      (∃ parts : Finset (Finset (Fin k)),
        (∀ B ∈ parts, B.Nonempty) ∧ (parts : Set (Finset (Fin k))).PairwiseDisjoint id ∧
        parts.biUnion id = Finset.univ ∧
        ∀ B ∈ parts, ∃ (ζ : ℂ) (ν : B → ℂ), ‖ζ‖ = 1 ∧
          rootsOfUnity.IsMinimalVanishingSum ℂ (fun _ : B ↦ (1 : ℤ)) ν ∧
          ∀ i : B, f i.1 = ζ * ν i) := by rfl

/-- Characterization equivalence for `IsRotatedMinimalVanishingDecomp`. -/
@[simp]
theorem isRotatedMinimalVanishingDecomp_iff {k : ℕ} (f : Fin k → ℂ) :
    IsRotatedMinimalVanishingDecomp f ↔
      ∃ parts : Finset (Finset (Fin k)),
        (∀ B ∈ parts, B.Nonempty) ∧ (parts : Set (Finset (Fin k))).PairwiseDisjoint id ∧
        parts.biUnion id = Finset.univ ∧
        ∀ B ∈ parts, ∃ (ζ : ℂ) (ν : B → ℂ), ‖ζ‖ = 1 ∧
          rootsOfUnity.IsMinimalVanishingSum ℂ (fun _ : B ↦ (1 : ℤ)) ν ∧
          ∀ i : B, f i.1 = ζ * ν i := by rfl

/-- Every tuple admitting a rotated minimal vanishing decomposition sums to `0`. -/
theorem isRotatedMinimalVanishingDecomp_sum_eq_zero {k : ℕ} {f : Fin k → ℂ}
    (h : IsRotatedMinimalVanishingDecomp f) : ∑ i : Fin k, f i = 0 := by
  obtain ⟨parts, _, hdisj, hunion, hblocks⟩ := (isRotatedMinimalVanishingDecomp_iff f).mp h
  exact sum_eq_zero_of_partition_min_vanishing hdisj hunion
    fun B hB ↦ let ⟨ζ, ν, _, hmin, hf⟩ := hblocks B hB; ⟨ζ, ν, hmin, hf⟩

/-- Reindexing along an index equivalence preserves `IsRotatedMinimalVanishingDecomp`. -/
theorem IsRotatedMinimalVanishingDecomp.comp_equiv {k₁ k₂ : ℕ} {f : Fin k₁ → ℂ}
    (e : Fin k₂ ≃ Fin k₁) (h : IsRotatedMinimalVanishingDecomp f) :
    IsRotatedMinimalVanishingDecomp (f ∘ e) := by
  classical
  rw [isRotatedMinimalVanishingDecomp_iff] at h ⊢
  obtain ⟨parts, hne, hdisj, hunion, hblocks⟩ := h
  let mapSet : Finset (Fin k₁) → Finset (Fin k₂) := fun B ↦ B.image e.symm
  refine ⟨parts.image mapSet, ?_, ?_, ?_, ?_⟩
  · rintro _ hB'; obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hB'; exact (hne B hB).image e.symm
  · intro B₁' h₁' B₂' h₂' hne'
    obtain ⟨B₁, h₁, rfl⟩ := Finset.mem_image.mp h₁'
    obtain ⟨B₂, h₂, rfl⟩ := Finset.mem_image.mp h₂'
    rw [Function.onFun, id_eq, id_eq, Finset.disjoint_left]
    intro y hy₁ hy₂
    obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hy₁
    obtain ⟨x₂, hx₂, hx_eq⟩ := Finset.mem_image.mp hy₂
    obtain rfl := e.symm.injective hx_eq.symm
    exact Finset.disjoint_left.mp (hdisj h₁ h₂ fun heq ↦ hne' (by rw [heq])) hx₁ hx₂
  · ext y; simp only [Finset.mem_biUnion, Finset.mem_image, id_eq, Finset.mem_univ, iff_true]
    obtain ⟨B, hB, hyB⟩ := Finset.mem_biUnion.mp (hunion.symm ▸ Finset.mem_univ (e y))
    exact ⟨mapSet B, ⟨B, hB, rfl⟩, Finset.mem_image.mpr ⟨e y, hyB, e.symm_apply_apply y⟩⟩
  · intro B' hB'
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hB'
    obtain ⟨ζ, ν, hζ, hmin, hf⟩ := hblocks B hB
    have heB : ∀ i : mapSet B, e i.1 ∈ B := fun i ↦ by
      obtain ⟨x, hx, hx_eq⟩ := Finset.mem_image.mp i.2; rwa [← hx_eq, e.apply_symm_apply]
    let eqB : mapSet B ≃ B :=
      ⟨fun i ↦ ⟨e i.1, heB i⟩, fun x ↦ ⟨e.symm x.1, Finset.mem_image.mpr ⟨x.1, x.2, rfl⟩⟩,
        fun i ↦ Subtype.ext (e.symm_apply_apply i.1),
        fun x ↦ Subtype.ext (e.apply_symm_apply x.1)⟩
    exact ⟨ζ, ν ∘ eqB, hζ, isMinimalVanishingSum_equiv eqB hmin, fun i ↦ hf (eqB i)⟩

/-- A tuple `f : Fin k → R` admits a root-of-unity rotated minimal vanishing decomposition when
each block scaling factor `ζ` is a root of unity (`thm:reducevansum1`). -/
def IsRootOfUnityRotatedDecomp {R : Type*} [CommRing R] {k : ℕ} (f : Fin k → R) : Prop :=
  ∃ parts : Finset (Finset (Fin k)),
    (∀ B ∈ parts, B.Nonempty) ∧ (parts : Set (Finset (Fin k))).PairwiseDisjoint id ∧
    parts.biUnion id = Finset.univ ∧
    ∀ B ∈ parts, ∃ (ζ : R) (ν : B → R), (∃ n : ℕ, 0 < n ∧ ζ ^ n = 1) ∧
      rootsOfUnity.IsMinimalVanishingSum R (fun _ : B ↦ (1 : ℤ)) ν ∧ ∀ i : B, f i.1 = ζ * ν i

/-- Definitional unfolding of `IsRootOfUnityRotatedDecomp`. -/
theorem isRootOfUnityRotatedDecomp_def {R : Type*} [CommRing R] {k : ℕ} (f : Fin k → R) :
    IsRootOfUnityRotatedDecomp f =
      (∃ parts : Finset (Finset (Fin k)),
        (∀ B ∈ parts, B.Nonempty) ∧ (parts : Set (Finset (Fin k))).PairwiseDisjoint id ∧
        parts.biUnion id = Finset.univ ∧
        ∀ B ∈ parts, ∃ (ζ : R) (ν : B → R), (∃ n : ℕ, 0 < n ∧ ζ ^ n = 1) ∧
          rootsOfUnity.IsMinimalVanishingSum R (fun _ : B ↦ (1 : ℤ)) ν ∧
          ∀ i : B, f i.1 = ζ * ν i) := by rfl

/-- Characterization equivalence for `IsRootOfUnityRotatedDecomp`. -/
@[simp]
theorem isRootOfUnityRotatedDecomp_iff {R : Type*} [CommRing R] {k : ℕ} (f : Fin k → R) :
    IsRootOfUnityRotatedDecomp f ↔
      ∃ parts : Finset (Finset (Fin k)),
        (∀ B ∈ parts, B.Nonempty) ∧ (parts : Set (Finset (Fin k))).PairwiseDisjoint id ∧
        parts.biUnion id = Finset.univ ∧
        ∀ B ∈ parts, ∃ (ζ : R) (ν : B → R), (∃ n : ℕ, 0 < n ∧ ζ ^ n = 1) ∧
          rootsOfUnity.IsMinimalVanishingSum R (fun _ : B ↦ (1 : ℤ)) ν ∧
          ∀ i : B, f i.1 = ζ * ν i := by rfl

/-- Every tuple admitting a root-of-unity rotated minimal vanishing decomposition sums to `0`. -/
theorem isRootOfUnityRotatedDecomp_sum_eq_zero {R : Type*} [CommRing R] {k : ℕ} {f : Fin k → R}
    (h : IsRootOfUnityRotatedDecomp f) : ∑ i : Fin k, f i = 0 := by
  obtain ⟨parts, _, hdisj, hunion, hblocks⟩ := (isRootOfUnityRotatedDecomp_iff f).mp h
  exact sum_eq_zero_of_partition_min_vanishing hdisj hunion
    fun B hB ↦ let ⟨ζ, ν, _, hmin, hf⟩ := hblocks B hB; ⟨ζ, ν, hmin, hf⟩

/-- Over $\mathbb{C}$, any root-of-unity rotated decomposition is a unit-circle rotated minimal
vanishing decomposition (`assump:SchurPoly`). -/
theorem IsRootOfUnityRotatedDecomp.isRotatedMinimalVanishingDecomp {k : ℕ} {f : Fin k → ℂ}
    (h : IsRootOfUnityRotatedDecomp f) : IsRotatedMinimalVanishingDecomp f := by
  obtain ⟨parts, hne, hdisj, hunion, hblocks⟩ := (isRootOfUnityRotatedDecomp_iff f).mp h
  refine (isRotatedMinimalVanishingDecomp_iff f).mpr ⟨parts, hne, hdisj, hunion, fun B hB ↦ ?_⟩
  obtain ⟨ζ, ν, ⟨n, hn_pos, hn_pow⟩, hmin, hf⟩ := hblocks B hB
  exact ⟨ζ, ν, Complex.norm_eq_one_of_pow_eq_one hn_pow hn_pos.ne', hmin, hf⟩

/-- Assumption (A4) (`assump:SchurPoly`): every electrical-angle root `Φ` of the Schur polynomial
of array `r` in `elecAngleDomain d` gives a rotated minimal vanishing decomposition of the SSYT
exponential summands. -/
def SatisfiesAssumptionA4 {M : ℕ} (r : Fin M → ℕ) (d : ℝ) : Prop :=
  ∀ Φ : Fin M → ℝ, (∀ m, Φ m ∈ elecAngleDomain d) →
    MvPolynomial.eval (fun m ↦ Complex.exp (Complex.I * ↑(Φ m)))
        (TauCeti.diagramSchurPoly M ℂ (arrayShape r)) = 0 →
      IsRotatedMinimalVanishingDecomp
        (fun l : Fin (ssytCard r) ↦
          Complex.exp (Complex.I * ↑(∑ m : Fin M, (ssytWeightMatrix r l m : ℝ) * Φ m)))

/-- Definitional unfolding of `SatisfiesAssumptionA4`. -/
theorem satisfiesAssumptionA4_def {M : ℕ} (r : Fin M → ℕ) (d : ℝ) :
    SatisfiesAssumptionA4 r d =
      (∀ Φ : Fin M → ℝ, (∀ m, Φ m ∈ elecAngleDomain d) →
        MvPolynomial.eval (fun m ↦ Complex.exp (Complex.I * ↑(Φ m)))
            (TauCeti.diagramSchurPoly M ℂ (arrayShape r)) = 0 →
          IsRotatedMinimalVanishingDecomp
            (fun l : Fin (ssytCard r) ↦
              Complex.exp
                (Complex.I * ↑(∑ m : Fin M, (ssytWeightMatrix r l m : ℝ) * Φ m)))) := by rfl

/-- Characterization equivalence for `SatisfiesAssumptionA4`. -/
@[simp]
theorem satisfiesAssumptionA4_iff {M : ℕ} (r : Fin M → ℕ) (d : ℝ) :
    SatisfiesAssumptionA4 r d ↔
      ∀ Φ : Fin M → ℝ, (∀ m, Φ m ∈ elecAngleDomain d) →
        MvPolynomial.eval (fun m ↦ Complex.exp (Complex.I * ↑(Φ m)))
            (TauCeti.diagramSchurPoly M ℂ (arrayShape r)) = 0 →
          IsRotatedMinimalVanishingDecomp
            (fun l : Fin (ssytCard r) ↦
              Complex.exp
                (Complex.I * ↑(∑ m : Fin M, (ssytWeightMatrix r l m : ℝ) * Φ m))) := by rfl

/-! ### 5. Mann's minimal block decomposition -/

/-- Mann's minimal block decomposition (`thm:reducevansum1`): every vanishing $\mathbb{Z}$-linear
combination of roots of unity with nonzero integer weights partitions into minimal vanishing
blocks scaled by roots of unity, with all normalized roots of order dividing the primorial of the
largest block size. -/
theorem thm_reducevansum1 {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {a : ι → ℤ} {η : ι → R}
    (ha : ∀ i, a i ≠ 0) (hη : ∀ i, ∃ n : ℕ, 0 < n ∧ η i ^ n = 1)
    (hsum : ∑ i, (a i : R) * η i = 0) :
    ∃ (parts : Finset (Finset ι)) (ζ : Finset ι → R) (ν : ι → R),
      (∀ B ∈ parts, B.Nonempty) ∧
      (parts : Set (Finset ι)).PairwiseDisjoint id ∧
      parts.biUnion id = Finset.univ ∧
      let P := ∏ p ∈ (Finset.Icc 1 (parts.sup Finset.card)).filter Nat.Prime, p
      ∀ B ∈ parts,
        rootsOfUnity.IsMinimalVanishingSum R (fun i : B ↦ a i.1) (fun i : B ↦ ν i.1) ∧
        (∃ n : ℕ, 0 < n ∧ ζ B ^ n = 1) ∧
        (∀ i ∈ B, η i = ζ B * ν i) ∧ (∀ i ∈ B, ν i ^ P = 1) := by
  obtain ⟨parts, ζ, ν, hne, hdisj, hunion, hblocks⟩ :=
    rootsOfUnity.exists_partition_minimalVanishingSum ha hη hsum
  refine ⟨parts, ζ, ν, hne, hdisj, hunion, fun B hB ↦ ?_⟩
  obtain ⟨hmin, hζ, hηB, hνP⟩ := hblocks B hB
  rw [← rootsOfUnity.primorial_eq_prod_Icc_filter_prime]
  exact ⟨hmin, hζ, hηB, hνP⟩

/-- Contiguous-block permutation formulation of Mann's decomposition (`thm:reducevansum1`):
after permuting indices by `τ : Equiv.Perm (Fin k)`, the sum breaks into contiguous blocks
$[c_j, c_{j+1})$ with $0 = c_0 < c_1 < \dots < c_u = k$, root-of-unity multipliers $\zeta_j$,
and minimal blocks of roots $\nu_i$ whose orders divide
$\prod_{p \le \max_j (c_{j+1} - c_j),\, p\text{ prime}} p$. -/
theorem thm_reducevansum1_blocks {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {k : ℕ} {a : Fin k → ℤ} {η : Fin k → R}
    (ha : ∀ i, a i ≠ 0) (hη : ∀ i, ∃ n : ℕ, 0 < n ∧ η i ^ n = 1)
    (hsum : ∑ i, (a i : R) * η i = 0) :
    ∃ (τ : Equiv.Perm (Fin k)) (u : ℕ) (c : Fin (u + 1) → ℕ)
      (ζ : Fin u → R) (ν : Fin k → R),
      c ⟨0, Nat.zero_lt_succ u⟩ = 0 ∧ c ⟨u, Nat.lt_succ_self u⟩ = k ∧ StrictMono c ∧
      (∀ j : Fin u, ∃ n : ℕ, 0 < n ∧ ζ j ^ n = 1) ∧
      (let maxBlock := Finset.univ.sup (fun j : Fin u ↦ c j.succ - c j.castSucc)
       let P := ∏ p ∈ (Finset.Icc 1 maxBlock).filter Nat.Prime, p
       0 < P ∧ ∀ i : Fin k, ν i ^ P = 1 ∧ orderOf (ν i) ∣ P) ∧
      (∀ (j : Fin u) (i : Fin k), c j.castSucc ≤ i.1 → i.1 < c j.succ →
        η (τ i) = ζ j * ν i) ∧
      (∀ j : Fin u,
        let block := Finset.univ.filter (fun i : Fin k ↦ c j.castSucc ≤ i.1 ∧ i.1 < c j.succ)
        rootsOfUnity.IsMinimalVanishingSum R
          (fun i : block ↦ a (τ i.1)) (fun i : block ↦ ν i.1)) ∧
      (∑ i : Fin k, (a i : R) * η i =
        ∑ j : Fin u, ζ j *
          ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ c j.castSucc ≤ i.1 ∧ i.1 < c j.succ),
            (a (τ i) : R) * ν i) := by
  classical
  obtain ⟨parts, ζ₀, ν₀, hne, hdisj, hunion, hblocks⟩ :=
    rootsOfUnity.exists_partition_minimalVanishingSum ha hη hsum
  let u := parts.card
  let eParts : Fin u ≃ parts := (Finset.equivFin parts).symm
  let B : Fin u → Finset (Fin k) := fun j ↦ (eParts j).1
  have hB_mem : ∀ j : Fin u, B j ∈ parts := fun j ↦ (eParts j).2
  have hB_disj : ∀ j₁ j₂ : Fin u, j₁ ≠ j₂ → Disjoint (B j₁) (B j₂) := fun j₁ j₂ hne_j ↦
    hdisj (hB_mem j₁) (hB_mem j₂) fun heq ↦ hne_j (eParts.injective (Subtype.ext heq))
  have hB_union : Finset.univ.biUnion B = Finset.univ := by
    ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    obtain ⟨B₀, hB₀, hxB₀⟩ := Finset.mem_biUnion.mp (hunion.symm ▸ Finset.mem_univ x)
    exact ⟨eParts.symm ⟨B₀, hB₀⟩, by simpa [B] using hxB₀⟩
  let sz : Fin u → ℕ := fun j ↦ (B j).card
  have hsum_sz : ∑ j : Fin u, sz j = k := by
    rw [← Finset.card_biUnion (fun j₁ _ j₂ _ h ↦ hB_disj j₁ j₂ h), hB_union,
      Finset.card_univ, Fintype.card_fin]
  let c : Fin (u + 1) → ℕ := fun i ↦ ∑ j : Fin u, if j.1 < i.1 then sz j else 0
  have hc0 : c ⟨0, Nat.zero_lt_succ u⟩ = 0 := by simp [c]
  have hcu : c ⟨u, Nat.lt_succ_self u⟩ = k := by simp [c, hsum_sz]
  have hc_succ : ∀ j : Fin u, c j.succ = c j.castSucc + sz j := fun j ↦ by
    have hsplit : ∀ j' : Fin u, (if j'.1 < j.1 + 1 then sz j' else 0) =
        (if j'.1 < j.1 then sz j' else 0) + (if j' = j then sz j' else 0) := fun j' ↦ by
      by_cases h1 : j'.1 < j.1
      · simp [h1, Nat.lt_succ_of_lt h1, show j' ≠ j from fun h ↦ by subst h; omega]
      · by_cases heq : j' = j
        · subst heq; simp
        · have hv : j'.1 ≠ j.1 := fun h ↦ heq (Fin.ext h)
          simp [h1, heq, show ¬ j'.1 < j.1 + 1 by omega]
    calc c j.succ = ∑ j' : Fin u,
          ((if j'.1 < j.1 then sz j' else 0) + (if j' = j then sz j' else 0)) := by
          simp only [c, Fin.val_succ]; exact Finset.sum_congr rfl fun j' _ ↦ hsplit j'
      _ = c j.castSucc + sz j := by rw [Finset.sum_add_distrib]; simp [c]
  have hc_mono : StrictMono c := Fin.strictMono_iff_lt_succ.mpr fun j ↦ by
    rw [hc_succ j]; exact Nat.lt_add_of_pos_right (hne (B j) (hB_mem j)).card_pos
  have hc_le_k : ∀ i : Fin (u + 1), c i ≤ k := fun i ↦ hcu ▸ hc_mono.monotone (Fin.le_last i)
  let eBlock : ∀ j : Fin u, Fin (sz j) ≃ B j := fun j ↦ (Finset.equivFin (B j)).symm
  let f₁ : (Σ j : Fin u, Fin (sz j)) → Fin k := fun p ↦ (eBlock p.1 p.2).1
  have hf₁_inj : Function.Injective f₁ := by
    rintro ⟨j₁, s₁⟩ ⟨j₂, s₂⟩ heq
    have hx₁ : f₁ ⟨j₁, s₁⟩ ∈ B j₁ := (eBlock j₁ s₁).2
    have hx₂ : f₁ ⟨j₂, s₂⟩ ∈ B j₂ := (eBlock j₂ s₂).2
    rw [heq] at hx₁
    obtain rfl : j₁ = j₂ := by
      by_contra hne_j; exact Finset.disjoint_left.mp (hB_disj j₁ j₂ hne_j) hx₁ hx₂
    obtain rfl : s₁ = s₂ := (eBlock j₁).injective (Subtype.ext heq)
    rfl
  let f₂ : (Σ j : Fin u, Fin (sz j)) → Fin k := fun p ↦
    ⟨c p.1.castSucc + p.2.1,
      lt_of_lt_of_le (by rw [hc_succ p.1]; exact Nat.add_lt_add_left p.2.isLt _)
        (hc_le_k p.1.succ)⟩
  have hf₂_inj : Function.Injective f₂ := by
    rintro ⟨j₁, s₁⟩ ⟨j₂, s₂⟩ heq
    have hval : c j₁.castSucc + s₁.1 = c j₂.castSucc + s₂.1 := congrArg Fin.val heq
    obtain rfl : j₁ = j₂ := by
      rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
      · have := hc_mono.monotone (Fin.succ_le_castSucc_iff.mpr hlt)
        have := hc_succ j₁ ▸ Nat.add_lt_add_left s₁.isLt (c j₁.castSucc); omega
      · rfl
      · have := hc_mono.monotone (Fin.succ_le_castSucc_iff.mpr hgt)
        have := hc_succ j₂ ▸ Nat.add_lt_add_left s₂.isLt (c j₂.castSucc); omega
    obtain rfl : s₁ = s₂ := Fin.ext (by omega)
    rfl
  have hcard_sig : Fintype.card (Σ j : Fin u, Fin (sz j)) = Fintype.card (Fin k) := by
    simpa [Fintype.card_sigma, Fintype.card_fin] using hsum_sz
  let e₁ : (Σ j : Fin u, Fin (sz j)) ≃ Fin k :=
    Equiv.ofBijective f₁ ((Fintype.bijective_iff_injective_and_card f₁).mpr ⟨hf₁_inj, hcard_sig⟩)
  let e₂ : (Σ j : Fin u, Fin (sz j)) ≃ Fin k :=
    Equiv.ofBijective f₂ ((Fintype.bijective_iff_injective_and_card f₂).mpr ⟨hf₂_inj, hcard_sig⟩)
  let τ : Equiv.Perm (Fin k) := e₂.symm.trans e₁
  let ζ : Fin u → R := fun j ↦ ζ₀ (B j)
  let ν : Fin k → R := fun i ↦ ν₀ (τ i)
  have hmax_eq : Finset.univ.sup (fun j : Fin u ↦ c j.succ - c j.castSucc) =
      parts.sup Finset.card := by
    rw [show (fun j : Fin u ↦ c j.succ - c j.castSucc) = fun j ↦ (B j).card from
      funext fun j ↦ by rw [hc_succ j, Nat.add_sub_cancel_left]]
    refine le_antisymm (Finset.sup_le fun j _ ↦ Finset.le_sup (hB_mem j))
      (Finset.sup_le fun B₀ hB₀ ↦ ?_)
    have heq : (B (eParts.symm ⟨B₀, hB₀⟩)).card = B₀.card := by simp [B]
    exact heq ▸ Finset.le_sup (f := fun j ↦ (B j).card) (Finset.mem_univ (eParts.symm ⟨B₀, hB₀⟩))
  have hτ_mem : ∀ (j : Fin u) (i : Fin k), c j.castSucc ≤ i.1 → i.1 < c j.succ →
      τ i ∈ B j := fun j i hlo hhi ↦ by
    let s : Fin (sz j) := ⟨i.1 - c j.castSucc, by rw [hc_succ j] at hhi; omega⟩
    have he₂_symm : e₂.symm i = ⟨j, s⟩ := e₂.injective <| by
      rw [e₂.apply_symm_apply]; exact Fin.ext (by simp [e₂, f₂, s]; omega)
    change e₁ (e₂.symm i) ∈ B j; rw [he₂_symm]; exact (eBlock j s).2
  let blockOf : Fin u → Finset (Fin k) := fun j ↦
    Finset.univ.filter (fun i : Fin k ↦ c j.castSucc ≤ i.1 ∧ i.1 < c j.succ)
  have hblock_card : ∀ j : Fin u, (blockOf j).card = sz j := fun j ↦ by
    let emb : Fin (sz j) ↪ Fin k := ⟨fun s ↦ f₂ ⟨j, s⟩, fun s₁ s₂ h ↦
      Fin.ext (by
        have hv : c j.castSucc + s₁.1 = c j.castSucc + s₂.1 := congrArg Fin.val h; omega)⟩
    have heq : blockOf j = Finset.univ.map emb := by
      ext i
      simp only [blockOf, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · rintro ⟨hlo, hhi⟩
        refine ⟨⟨i.1 - c j.castSucc, by rw [hc_succ j] at hhi; omega⟩, Fin.ext ?_⟩
        change c j.castSucc + (i.1 - c j.castSucc) = i.1; omega
      · rintro ⟨s, rfl⟩
        change c j.castSucc ≤ c j.castSucc + s.1 ∧ c j.castSucc + s.1 < c j.succ
        exact ⟨Nat.le_add_right _ _, by rw [hc_succ j]; exact Nat.add_lt_add_left s.isLt _⟩
    rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hblock_disj : ∀ j₁ j₂ : Fin u, j₁ ≠ j₂ → Disjoint (blockOf j₁) (blockOf j₂) := by
    intro j₁ j₂ hne_j; rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    have h1 := (Finset.mem_filter.mp hi₁).2; have h2 := (Finset.mem_filter.mp hi₂).2
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · have := hc_mono.monotone (Fin.succ_le_castSucc_iff.mpr hlt); omega
    · exact hne_j rfl
    · have := hc_mono.monotone (Fin.succ_le_castSucc_iff.mpr hgt); omega
  have hblock_union : Finset.univ.biUnion blockOf = Finset.univ := by
    ext i; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, blockOf,
      Finset.mem_filter]
    obtain ⟨⟨j, s⟩, hjs⟩ := e₂.surjective i
    have hval : c j.castSucc + s.1 = i.1 := congrArg Fin.val hjs
    exact ⟨j, by omega, by rw [← hval, hc_succ j]; exact Nat.add_lt_add_left s.isLt _⟩
  refine ⟨τ, u, c, ζ, ν, hc0, hcu, hc_mono, fun j ↦ (hblocks (B j) (hB_mem j)).2.1,
    ?_, fun j i hlo hhi ↦ (hblocks (B j) (hB_mem j)).2.2.1 (τ i) (hτ_mem j i hlo hhi), ?_, ?_⟩
  · dsimp only
    rw [hmax_eq, ← rootsOfUnity.primorial_eq_prod_Icc_filter_prime]
    refine ⟨primorial_pos _, fun i ↦ ?_⟩
    obtain ⟨B₀, hB₀, hiB₀⟩ := Finset.mem_biUnion.mp (hunion.symm ▸ Finset.mem_univ (τ i))
    have hpow := (hblocks B₀ hB₀).2.2.2 (τ i) hiB₀
    exact ⟨hpow, orderOf_dvd_iff_pow_eq_one.mpr hpow⟩
  · intro j
    have himg : (blockOf j).image τ = B j := Finset.eq_of_subset_of_card_le
      (fun x hx ↦ by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
        have h1 := (Finset.mem_filter.mp hi).2; exact hτ_mem j i h1.1 h1.2)
      (by rw [Finset.card_image_of_injective _ τ.injective, hblock_card j])
    let eqB : blockOf j ≃ B j :=
      ⟨fun i ↦ ⟨τ i.1, himg ▸ Finset.mem_image_of_mem τ i.2⟩,
        fun x ↦ ⟨τ.symm x.1, by
          obtain ⟨i, hi, hix⟩ := Finset.mem_image.mp (by rw [himg]; exact x.2)
          rwa [← hix, τ.symm_apply_apply]⟩,
        fun i ↦ Subtype.ext (τ.symm_apply_apply i.1),
        fun x ↦ Subtype.ext (τ.apply_symm_apply x.1)⟩
    exact isMinimalVanishingSum_equiv eqB (hblocks (B j) (hB_mem j)).1
  · calc ∑ i : Fin k, (a i : R) * η i = ∑ i : Fin k, (a (τ i) : R) * η (τ i) :=
          (Equiv.sum_comp τ (fun i ↦ (a i : R) * η i)).symm
      _ = ∑ j : Fin u, ∑ i ∈ blockOf j, (a (τ i) : R) * η (τ i) := by
          rw [← hblock_union, Finset.sum_biUnion (fun j₁ _ j₂ _ h ↦ hblock_disj j₁ j₂ h)]
      _ = ∑ j : Fin u, ζ j * ∑ i ∈ blockOf j, (a (τ i) : R) * ν i := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have h1 := (Finset.mem_filter.mp hi).2
          rw [(hblocks (B j) (hB_mem j)).2.2.1 (τ i) (hτ_mem j i h1.1 h1.2)]
          dsimp only [ν]; ring

/-! ### 6. Impossibility of minimal vanishing sums of length 1 and 4 -/

/-- No minimal vanishing sum of roots of unity of length `1` exists in a characteristic-zero
integral domain (`rem:NoMinVanSum14`). -/
theorem no_minimalVanishingSum_len_one {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (a : Fin 1 → ℤ) (η : Fin 1 → R) :
    ¬ rootsOfUnity.IsMinimalVanishingSum R a η :=
  rootsOfUnity.not_minimalVanishingSum_of_card_eq_one (Fintype.card_fin 1) a η

/-- No unit-coefficient minimal vanishing sum of roots of unity of length `4` exists in a
characteristic-zero integral domain (`rem:NoMinVanSum14`). -/
theorem no_minimalVanishingSum_unit_four {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (η : Fin 4 → R) :
    ¬ rootsOfUnity.IsMinimalVanishingSum R (fun _ ↦ (1 : ℤ)) η :=
  rootsOfUnity.not_minimalVanishingSum_unit_four (Fintype.card_fin 4) η

/-- Any four unit-modulus complex numbers summing to `0` split into two cancelling pairs
(`rem:NoMinVanSum14`). -/
theorem sum_four_unit_eq_zero_splits_pairs (z : Fin 4 → ℂ) (hz : ∀ i, ‖z i‖ = 1)
    (hsum : ∑ i : Fin 4, z i = 0) :
    (z 0 + z 1 = 0 ∧ z 2 + z 3 = 0) ∨
    (z 0 + z 2 = 0 ∧ z 1 + z 3 = 0) ∨
    (z 0 + z 3 = 0 ∧ z 1 + z 2 = 0) :=
  Complex.eq_neg_or_of_sum_four_eq_zero_of_norm_eq_one (hz 0) (hz 1) (hz 2) (hz 3)
    (by simpa [Fin.sum_univ_four, add_assoc] using hsum)

private lemma two_pair_min_vanishing {R : Type*} [CommRing R] [CharZero R]
    {a b : Fin 4} (hab : a ≠ b) :
    rootsOfUnity.IsMinimalVanishingSum R (fun _ : ({a, b} : Finset (Fin 4)) ↦ (1 : ℤ))
      (fun i : ({a, b} : Finset (Fin 4)) ↦ if i.1 = a then (1 : R) else -1) := by
  rw [rootsOfUnity.isMinimalVanishingSum_iff]
  let S : Finset (Fin 4) := {a, b}
  let ia : S := ⟨a, by simp [S]⟩; let ib : S := ⟨b, by simp [S]⟩
  have hne : ia ≠ ib := fun h ↦ hab (congrArg Subtype.val h)
  have huniv : (Finset.univ : Finset S) = {ia, ib} := by
    ext ⟨x, hx⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff,
      true_iff]
    exact (Finset.mem_insert.mp hx).imp id Finset.mem_singleton.mp
  refine ⟨⟨ia⟩, fun _ ↦ by decide, fun i ↦ ?_, ?_, ?_⟩
  · by_cases hi : i.1 = a <;> [exact ⟨1, Nat.one_pos, by simp [hi]⟩;
      exact ⟨2, by decide, by simp [hi]⟩]
  · rw [huniv, Finset.sum_pair hne]
    simp only [Int.cast_one, one_mul]
    change (if a = a then (1 : R) else -1) + (if b = a then 1 else -1) = 0
    simp [hab.symm]
  · intro T hT_ne hT_univ
    have hlt : T.card < (Finset.univ : Finset S).card :=
      Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ T, hT_univ⟩)
    rw [Finset.card_univ, Fintype.card_coe, Finset.card_pair hab] at hlt
    have hpos := hT_ne.card_pos
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (by omega : T.card = 1)
    rw [Finset.sum_singleton, Int.cast_one, one_mul]
    by_cases hi : i.1 = a <;> simp [hi]

private lemma sum_four_unit_pair_blocks (z : Fin 4 → ℂ) (hz : ∀ i, ‖z i‖ = 1)
    (hsum : ∑ i : Fin 4, z i = 0) :
    ∃ parts : Finset (Finset (Fin 4)),
      (∀ B ∈ parts, B.Nonempty) ∧ (parts : Set (Finset (Fin 4))).PairwiseDisjoint id ∧
      parts.biUnion id = Finset.univ ∧ ∀ B ∈ parts, ∃ (i₀ : Fin 4) (ν : B → ℂ),
        rootsOfUnity.IsMinimalVanishingSum ℂ (fun _ : B ↦ (1 : ℤ)) ν ∧
        ∀ i : B, z i.1 = z i₀ * ν i := by
  have hbuild : ∀ {a₁ b₁ a₂ b₂ : Fin 4}, a₁ ≠ b₁ → a₂ ≠ b₂ →
      Disjoint ({a₁, b₁} : Finset (Fin 4)) {a₂, b₂} →
      ({a₁, b₁} : Finset (Fin 4)) ∪ {a₂, b₂} = Finset.univ →
      z a₁ + z b₁ = 0 → z a₂ + z b₂ = 0 →
      ∃ parts : Finset (Finset (Fin 4)),
        (∀ B ∈ parts, B.Nonempty) ∧ (parts : Set (Finset (Fin 4))).PairwiseDisjoint id ∧
        parts.biUnion id = Finset.univ ∧ ∀ B ∈ parts, ∃ (i₀ : Fin 4) (ν : B → ℂ),
          rootsOfUnity.IsMinimalVanishingSum ℂ (fun _ : B ↦ (1 : ℤ)) ν ∧
          ∀ i : B, z i.1 = z i₀ * ν i := by
    intro a₁ b₁ a₂ b₂ hne1 hne2 hdisj hunion h1 h2
    refine ⟨{{a₁, b₁}, {a₂, b₂}}, ?_, ?_, by simp [hunion], ?_⟩
    · intro B hB; rcases Finset.mem_insert.mp hB with rfl | hB2
      · exact ⟨a₁, by simp⟩
      · rw [Finset.mem_singleton.mp hB2]; exact ⟨a₂, by simp⟩
    · simp only [Finset.coe_insert, Finset.coe_singleton, Set.pairwiseDisjoint_insert,
        Set.pairwiseDisjoint_singleton, Set.mem_singleton_iff, ne_eq, id_eq, true_and]
      intro B hB _; rwa [hB]
    · intro B hB; rcases Finset.mem_insert.mp hB with rfl | hB2
      · refine ⟨a₁, fun i ↦ if i.1 = a₁ then 1 else -1, two_pair_min_vanishing hne1, fun i ↦ ?_⟩
        rcases Finset.mem_insert.mp i.2 with h | h
        · simp [h]
        · dsimp; rw [Finset.mem_singleton.mp h]
          split_ifs with heq
          · exact absurd heq hne1.symm
          · linear_combination h1
      · rw [Finset.mem_singleton.mp hB2]
        refine ⟨a₂, fun i ↦ if i.1 = a₂ then 1 else -1, two_pair_min_vanishing hne2, fun i ↦ ?_⟩
        rcases Finset.mem_insert.mp i.2 with h | h
        · simp [h]
        · dsimp; rw [Finset.mem_singleton.mp h]
          split_ifs with heq
          · exact absurd heq hne2.symm
          · linear_combination h2
  rcases sum_four_unit_eq_zero_splits_pairs z hz hsum with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hbuild (by decide) (by decide) (by decide) (by decide) h1 h2
  · exact hbuild (by decide) (by decide) (by decide) (by decide) h1 h2
  · exact hbuild (by decide) (by decide) (by decide) (by decide) h1 h2

/-- Every four-term vanishing sum of unit-modulus complex numbers admits a rotated minimal
vanishing decomposition into two length-`2` blocks (`rem:NoMinVanSum14`). -/
theorem sum_four_unit_eq_zero_isRotatedMinimalVanishingDecomp (z : Fin 4 → ℂ)
    (hz : ∀ i, ‖z i‖ = 1) (hsum : ∑ i : Fin 4, z i = 0) :
    IsRotatedMinimalVanishingDecomp z := by
  obtain ⟨parts, hne, hdisj, hunion, hblocks⟩ := sum_four_unit_pair_blocks z hz hsum
  refine (isRotatedMinimalVanishingDecomp_iff z).mpr ⟨parts, hne, hdisj, hunion, fun B hB ↦ ?_⟩
  obtain ⟨i₀, ν, hmin, hf⟩ := hblocks B hB; exact ⟨z i₀, ν, hz i₀, hmin, hf⟩

/-- Every four-term vanishing sum of roots of unity in $\mathbb{C}$ splits into two length-`2`
blocks rotated by roots of unity (`rem:NoMinVanSum14`). -/
theorem sum_four_rootsOfUnity_eq_zero_isRootOfUnityRotatedDecomp (z : Fin 4 → ℂ)
    (hz : ∀ i, ∃ n : ℕ, 0 < n ∧ z i ^ n = 1) (hsum : ∑ i : Fin 4, z i = 0) :
    IsRootOfUnityRotatedDecomp z := by
  have hzn : ∀ i, ‖z i‖ = 1 := fun i ↦
    let ⟨_, hn, hp⟩ := hz i; Complex.norm_eq_one_of_pow_eq_one hp hn.ne'
  obtain ⟨parts, hne, hdisj, hunion, hblocks⟩ := sum_four_unit_pair_blocks z hzn hsum
  refine (isRootOfUnityRotatedDecomp_iff z).mpr ⟨parts, hne, hdisj, hunion, fun B hB ↦ ?_⟩
  obtain ⟨i₀, ν, hmin, hf⟩ := hblocks B hB; exact ⟨z i₀, ν, hz i₀, hmin, hf⟩

/-! ### 7. Counterexample to Assumption (A4) -/

/-- The four-element linear array $\mathbf{r} = (0, 1, 3, 4)^\top$ (`ex:LimitationOfApproach`). -/
def r0134 : Fin 4 → ℕ := ![0, 1, 3, 4]

/-- Definitional unfolding of `r0134`. -/
theorem r0134_def : r0134 = ![0, 1, 3, 4] := by rfl

/-- Evaluation of `r0134`. -/
@[simp]
theorem r0134_apply (m : Fin 4) : r0134 m = ![0, 1, 3, 4] m := by rfl

/-- `r0134` is strictly increasing. -/
theorem strictMono_r0134 : StrictMono r0134 :=
  Fin.strictMono_iff_lt_succ.mpr (by decide)

private lemma ofRowLens_one_one_colLen :
    (YoungDiagram.ofRowLens [1, 1] (by decide)).colLen 0 = 2 := by
  rw [← YoungDiagram.length_rowLens, YoungDiagram.rowLens_length_ofRowLens (by decide)]; decide

/-- The Young diagram associated with `r0134` is `(1, 1)` (`ex:LimitationOfApproach`). -/
theorem arrayShape_r0134 :
    arrayShape r0134 = YoungDiagram.ofRowLens [1, 1] (by decide) := by
  rw [arrayShape_def]
  have hmono : Monotone (fun i : Fin 4 ↦ r0134 i - i.1) :=
    Fin.monotone_iff_le_succ.mpr (by decide)
  have hcol := ofRowLens_one_one_colLen
  refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
  rcases lt_or_ge i 4 with hi | hi
  · interval_cases i
    · have h0 : (YoungDiagram.ofRowLens [1, 1] (by decide)).rowLen 0 = 1 :=
        YoungDiagram.rowLen_ofRowLens ⟨0, by decide⟩
      simpa [h0] using YoungDiagram.rowLen_diagramOfArray_of_monotone hmono ⟨0, by decide⟩
    · have h1 : (YoungDiagram.ofRowLens [1, 1] (by decide)).rowLen 1 = 1 :=
        YoungDiagram.rowLen_ofRowLens ⟨1, by decide⟩
      simpa [h1] using YoungDiagram.rowLen_diagramOfArray_of_monotone hmono ⟨1, by decide⟩
    · have h := YoungDiagram.rowLen_diagramOfArray_of_monotone hmono ⟨2, by decide⟩
      have h0 :
          r0134 (Fin.rev (⟨2, by decide⟩ : Fin 4)) -
            (Fin.rev (⟨2, by decide⟩ : Fin 4)).1 = 0 := by decide
      rw [h0] at h
      rw [YoungDiagram.rowLen_eq_zero_of_colLen_le
        (show (YoungDiagram.ofRowLens [1, 1] (by decide)).colLen 0 ≤ 2 by omega)]
      exact h
    · have h := YoungDiagram.rowLen_diagramOfArray_of_monotone hmono ⟨3, by decide⟩
      have h0 :
          r0134 (Fin.rev (⟨3, by decide⟩ : Fin 4)) -
            (Fin.rev (⟨3, by decide⟩ : Fin 4)).1 = 0 := by decide
      rw [h0] at h
      rw [YoungDiagram.rowLen_eq_zero_of_colLen_le
        (show (YoungDiagram.ofRowLens [1, 1] (by decide)).colLen 0 ≤ 3 by omega)]
      exact h
  · rw [YoungDiagram.rowLen_diagramOfArray_eq_zero_of_le r0134 hi,
      YoungDiagram.rowLen_eq_zero_of_colLen_le
        (show (YoungDiagram.ofRowLens [1, 1] (by decide)).colLen 0 ≤ i by omega)]

private lemma arrayShape_r0134_rowLen_le_one : (arrayShape r0134).rowLen 0 ≤ 1 := by
  rw [arrayShape_r0134]
  have h0 : (YoungDiagram.ofRowLens [1, 1] (by decide)).rowLen 0 = 1 :=
    YoungDiagram.rowLen_ofRowLens ⟨0, by decide⟩
  omega

private lemma arrayShape_r0134_colLen : (arrayShape r0134).colLen 0 = 2 := by
  rw [arrayShape_r0134]; exact ofRowLens_one_one_colLen

/-- The Schur polynomial of `r0134` is the second elementary symmetric polynomial in 4 variables
(`ex:LimitationOfApproach`). -/
theorem diagramSchurPoly_r0134 (R : Type*) [CommSemiring R] :
    TauCeti.diagramSchurPoly 4 R (arrayShape r0134) = MvPolynomial.esymm (Fin 4) R 2 := by
  have hcard : (arrayShape r0134).card = 2 := by
    rw [YoungDiagram.card_eq_colLen_of_rowLen_le_one arrayShape_r0134_rowLen_le_one,
      arrayShape_r0134_colLen]
  rw [TauCeti.diagramSchurPoly_eq_esymm_of_rowLen_le_one arrayShape_r0134_rowLen_le_one, hcard]

/-- `r0134` has `6` bounded SSYTs (`ex:LimitationOfApproach`). -/
theorem ssytCard_r0134 : ssytCard r0134 = 6 := by
  rw [ssytCard_def, TauCeti.BoundedSSYT.card_of_rowLen_le_one 4 arrayShape_r0134_rowLen_le_one,
    arrayShape_r0134_colLen]
  decide

private def ex35Pairs : Fin 6 → {s : Finset (Fin 4) // s.card = 2} :=
  ![⟨{0, 1}, by decide⟩, ⟨{0, 2}, by decide⟩, ⟨{0, 3}, by decide⟩,
    ⟨{1, 2}, by decide⟩, ⟨{1, 3}, by decide⟩, ⟨{2, 3}, by decide⟩]

private lemma ex35Pairs_injective : Function.Injective ex35Pairs := fun a b hab ↦ by
  fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab (by decide)

private noncomputable def ex35SSYTEquiv : Fin 6 ≃ Fin (ssytCard r0134) :=
  let hrow := arrayShape_r0134_rowLen_le_one
  let hcol := arrayShape_r0134_colLen
  let hcard : Fintype.card (Fin 6) =
      Fintype.card {s : Finset (Fin 4) // s.card = (arrayShape r0134).colLen 0} := by
    rw [Fintype.card_fin, ← Fintype.card_congr (TauCeti.BoundedSSYT.colFinsetEquiv hrow),
      ← ssytCard_def, ssytCard_r0134]
  let pairs' : Fin 6 → {s : Finset (Fin 4) // s.card = (arrayShape r0134).colLen 0} :=
    fun p ↦ ⟨(ex35Pairs p).1, (ex35Pairs p).2.trans hcol.symm⟩
  have hp_inj : Function.Injective pairs' := fun a b hab ↦
    ex35Pairs_injective (Subtype.ext (congrArg (Subtype.val :
      {s : Finset (Fin 4) // s.card = (arrayShape r0134).colLen 0} → Finset (Fin 4)) hab))
  let ePair : Fin 6 ≃ {s : Finset (Fin 4) // s.card = (arrayShape r0134).colLen 0} :=
    Equiv.ofBijective pairs'
      ((Fintype.bijective_iff_injective_and_card pairs').mpr ⟨hp_inj, hcard⟩)
  (ePair.trans (TauCeti.BoundedSSYT.colFinsetEquiv hrow).symm).trans (ssytEnum r0134).symm

private lemma ex35SSYTEquiv_weight_apply (p : Fin 6) (m : Fin 4) :
    ssytWeightMatrix r0134 (ex35SSYTEquiv p) m = if m ∈ (ex35Pairs p).1 then 1 else 0 := by
  classical
  have hrow := arrayShape_r0134_rowLen_le_one
  rw [ssytWeightMatrix_apply]; dsimp [ex35SSYTEquiv]
  rw [Equiv.apply_symm_apply,
    DFunLike.congr_fun (TauCeti.BoundedSSYT.weight_eq_sum_single hrow _) m,
    TauCeti.BoundedSSYT.colFinsetEquiv_symm_apply, TauCeti.BoundedSSYT.colFinset_ofColFinset,
    Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply, Finset.sum_ite_eq']

/-- Evaluation of the Schur polynomial for `r0134` equals the six-term sum of pairwise products
(`ex:LimitationOfApproach`). -/
theorem eval_diagramSchurPoly_r0134_eq_sum_pairs {R : Type*} [CommRing R] (z : Fin 4 → R) :
    MvPolynomial.eval z (TauCeti.diagramSchurPoly 4 R (arrayShape r0134)) =
      z 0 * z 1 + z 0 * z 2 + z 0 * z 3 + z 1 * z 2 + z 1 * z 3 + z 2 * z 3 := by
  classical
  rw [eval_diagramSchurPoly_eq_sum_ssytWeightMatrix,
    ← ex35SSYTEquiv.sum_comp (fun l ↦ ∏ m : Fin 4, z m ^ ssytWeightMatrix r0134 l m)]
  have hw : ∀ p : Fin 6,
      (∏ m : Fin 4, z m ^ ssytWeightMatrix r0134 (ex35SSYTEquiv p) m) =
        ∏ m ∈ (ex35Pairs p).1, z m := fun p ↦ by
    calc ∏ m : Fin 4, z m ^ ssytWeightMatrix r0134 (ex35SSYTEquiv p) m =
          ∏ m : Fin 4, (if m ∈ (ex35Pairs p).1 then z m else 1) :=
        Finset.prod_congr rfl fun m _ ↦ by rw [ex35SSYTEquiv_weight_apply p m]; split_ifs <;> simp
      _ = ∏ m ∈ (ex35Pairs p).1, z m := by
        rw [← Finset.prod_filter]; exact Finset.prod_congr (by ext m; simp) fun _ _ ↦ rfl
  simp_rw [hw, Fin.sum_univ_six, ex35Pairs, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  rw [Finset.prod_pair (by decide : (0 : Fin 4) ≠ 1),
    Finset.prod_pair (by decide : (0 : Fin 4) ≠ 2),
    Finset.prod_pair (by decide : (0 : Fin 4) ≠ 3),
    Finset.prod_pair (by decide : (1 : Fin 4) ≠ 2),
    Finset.prod_pair (by decide : (1 : Fin 4) ≠ 3),
    Finset.prod_pair (by decide : (2 : Fin 4) ≠ 3)]

/-- The parameter $\Delta_1 = \sqrt{(12 - \sqrt{129})/3}$ (`ex:LimitationOfApproach`). -/
noncomputable def delta1 : ℝ := Real.sqrt ((12 - Real.sqrt 129) / 3)

/-- Definitional unfolding of `delta1`. -/
theorem delta1_def : delta1 = Real.sqrt ((12 - Real.sqrt 129) / 3) := by rfl

/-- The parameter $\Delta_2 = \sqrt{(12 + \sqrt{129})/3}$ (`ex:LimitationOfApproach`). -/
noncomputable def delta2 : ℝ := Real.sqrt ((12 + Real.sqrt 129) / 3)

/-- Definitional unfolding of `delta2`. -/
theorem delta2_def : delta2 = Real.sqrt ((12 + Real.sqrt 129) / 3) := by rfl

private lemma sqrt_129_bounds : 11 < Real.sqrt 129 ∧ Real.sqrt 129 < 12 :=
  ⟨Real.lt_sqrt_of_sq_lt (by norm_num), Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)⟩

/-- `0 < delta1`. -/
theorem delta1_pos : 0 < delta1 := by
  rw [delta1_def]; exact Real.sqrt_pos.mpr (by linarith [sqrt_129_bounds.2])

/-- `delta1 < 1`. -/
theorem delta1_lt_one : delta1 < 1 := by
  rw [delta1_def, ← Real.sqrt_one]
  have h9 : (9 : ℝ) < Real.sqrt 129 := Real.lt_sqrt_of_sq_lt (by norm_num)
  exact Real.sqrt_lt_sqrt (by linarith [sqrt_129_bounds.2]) (by linarith)

/-- `0 < delta2`. -/
theorem delta2_pos : 0 < delta2 := by
  rw [delta2_def]; exact Real.sqrt_pos.mpr (by linarith [Real.sqrt_nonneg 129])

/-- `1 < delta2`. -/
theorem one_lt_delta2 : 1 < delta2 := by
  rw [delta2_def, ← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt (by norm_num) (by linarith [sqrt_129_bounds.1])

/-- `delta1 < delta2`. -/
theorem delta1_lt_delta2 : delta1 < delta2 := delta1_lt_one.trans one_lt_delta2

/-- `delta1 ^ 2 = (12 - √129) / 3`. -/
theorem delta1_sq : delta1 ^ 2 = (12 - Real.sqrt 129) / 3 := by
  rw [delta1_def, Real.sq_sqrt (by linarith [sqrt_129_bounds.2])]

/-- `delta2 ^ 2 = (12 + √129) / 3`. -/
theorem delta2_sq : delta2 ^ 2 = (12 + Real.sqrt 129) / 3 := by
  rw [delta2_def, Real.sq_sqrt (by linarith [Real.sqrt_nonneg 129])]

/-- `delta1 ^ 2 + delta2 ^ 2 = 8`. -/
theorem delta1_sq_add_delta2_sq : delta1 ^ 2 + delta2 ^ 2 = 8 := by
  rw [delta1_sq, delta2_sq]; ring

/-- `delta1 ^ 2 * delta2 ^ 2 = 5 / 3`. -/
theorem delta1_sq_mul_delta2_sq : delta1 ^ 2 * delta2 ^ 2 = 5 / 3 := by
  rw [delta1_sq, delta2_sq]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 129)]

/-- The limiting non-uniform electrical-angle vector $\boldsymbol{\Phi}$ for
$\mathbf{r} = (0, 1, 3, 4)$ (`ex:LimitationOfApproach`). -/
noncomputable def phiLimit : Fin 4 → ℝ :=
  ![2 * Real.arctan delta1 - Real.pi, 2 * Real.arctan delta2 - Real.pi,
    Real.pi - 2 * Real.arctan delta2, Real.pi - 2 * Real.arctan delta1]

/-- Definitional unfolding of `phiLimit`. -/
theorem phiLimit_def :
    phiLimit = ![2 * Real.arctan delta1 - Real.pi, 2 * Real.arctan delta2 - Real.pi,
      Real.pi - 2 * Real.arctan delta2, Real.pi - 2 * Real.arctan delta1] := by rfl

/-- Entrywise evaluation of `phiLimit`. -/
@[simp]
theorem phiLimit_apply (m : Fin 4) :
    phiLimit m = ![2 * Real.arctan delta1 - Real.pi, 2 * Real.arctan delta2 - Real.pi,
      Real.pi - 2 * Real.arctan delta2, Real.pi - 2 * Real.arctan delta1] m := by rfl

/-- `phiLimit` is strictly increasing on `Fin 4` (`ex:LimitationOfApproach`). -/
theorem strictMono_phiLimit : StrictMono phiLimit := by
  refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
  have h12 : Real.arctan delta1 < Real.arctan delta2 :=
    Real.arctan_lt_arctan_iff.mpr delta1_lt_delta2
  have h2hi : Real.arctan delta2 < Real.pi / 2 := Real.arctan_lt_pi_div_two delta2
  fin_cases i
  · change phiLimit 0 < phiLimit 1
    simp only [phiLimit_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
  · change phiLimit 1 < phiLimit 2
    simp only [phiLimit_apply, Matrix.cons_val_one, Matrix.cons_val]; linarith
  · change phiLimit 2 < phiLimit 3
    simp only [phiLimit_apply, Matrix.cons_val]; linarith

/-- Every component of `phiLimit` lies in `elecAngleDomain 1 = [-π, π)`
(`ex:LimitationOfApproach`). -/
theorem phiLimit_mem_elecAngleDomain (m : Fin 4) : phiLimit m ∈ elecAngleDomain 1 := by
  rw [elecAngleDomain_one, Set.mem_Ico]
  have h1p : 0 < Real.arctan delta1 := Real.arctan_pos.mpr delta1_pos
  have h2p : 0 < Real.arctan delta2 := Real.arctan_pos.mpr delta2_pos
  have h1hi : Real.arctan delta1 < Real.pi / 2 := Real.arctan_lt_pi_div_two delta1
  have h2hi : Real.arctan delta2 < Real.pi / 2 := Real.arctan_lt_pi_div_two delta2
  have h0 : phiLimit 0 = 2 * Real.arctan delta1 - Real.pi := by simp [phiLimit_apply]
  have h1 : phiLimit 1 = 2 * Real.arctan delta2 - Real.pi := by simp [phiLimit_apply]
  have h2 : phiLimit 2 = Real.pi - 2 * Real.arctan delta2 := by simp [phiLimit_apply]
  have h3 : phiLimit 3 = Real.pi - 2 * Real.arctan delta1 := by simp [phiLimit_apply]
  fin_cases m
  · change -Real.pi ≤ phiLimit 0 ∧ phiLimit 0 < Real.pi; rw [h0]; constructor <;> linarith
  · change -Real.pi ≤ phiLimit 1 ∧ phiLimit 1 < Real.pi; rw [h1]; constructor <;> linarith
  · change -Real.pi ≤ phiLimit 2 ∧ phiLimit 2 < Real.pi; rw [h2]; constructor <;> linarith
  · change -Real.pi ≤ phiLimit 3 ∧ phiLimit 3 < Real.pi; rw [h3]; constructor <;> linarith

/-- Pairwise cancellation `phiLimit 0 + phiLimit 3 = 0` (`ex:LimitationOfApproach`). -/
theorem phiLimit_pair_sum_03 : phiLimit 0 + phiLimit 3 = 0 := by
  simp only [phiLimit_apply, Matrix.cons_val_zero, Matrix.cons_val]; ring

/-- Pairwise cancellation `phiLimit 1 + phiLimit 2 = 0` (`ex:LimitationOfApproach`). -/
theorem phiLimit_pair_sum_12 : phiLimit 1 + phiLimit 2 = 0 := by
  simp only [phiLimit_apply, Matrix.cons_val_one, Matrix.cons_val]; ring

private lemma cos_two_mul_arctan_mul :
    Real.cos (2 * Real.arctan delta1) * Real.cos (2 * Real.arctan delta2) = -(1 / 2) := by
  have hc : ∀ x : ℝ, Real.cos (2 * Real.arctan x) = (1 - x ^ 2) / (1 + x ^ 2) := fun x ↦ by
    rw [Real.cos_two_mul, Real.cos_sq_arctan]
    have hpos : 1 + x ^ 2 ≠ 0 := by positivity
    field_simp [hpos]; ring
  rw [hc delta1, hc delta2, div_mul_div_comm,
    div_eq_iff (mul_ne_zero (by positivity) (by positivity))]
  nlinarith [delta1_sq_add_delta2_sq, delta1_sq_mul_delta2_sq]

private lemma cexp_add_cexp_neg (θ : ℝ) :
    Complex.exp (Complex.I * ↑θ) + Complex.exp (Complex.I * ↑(-θ)) = 2 * ↑(Real.cos θ) := by
  rw [mul_comm Complex.I ↑θ, mul_comm Complex.I ↑(-θ), Complex.exp_mul_I, Complex.exp_mul_I]
  push_cast; rw [Complex.cos_neg, Complex.sin_neg]; ring

/-- The Schur polynomial for `r0134` vanishes at `z m = exp (I * phiLimit m)`
(`ex:LimitationOfApproach`). -/
theorem eval_diagramSchurPoly_r0134_phiLimit :
    MvPolynomial.eval (fun m ↦ Complex.exp (Complex.I * ↑(phiLimit m)))
        (TauCeti.diagramSchurPoly 4 ℂ (arrayShape r0134)) = 0 := by
  rw [eval_diagramSchurPoly_r0134_eq_sum_pairs]
  have hexp : ∀ a b : Fin 4,
      Complex.exp (Complex.I * ↑(phiLimit a)) * Complex.exp (Complex.I * ↑(phiLimit b)) =
        Complex.exp (Complex.I * ↑(phiLimit a + phiLimit b)) := fun a b ↦ by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp 0 1, hexp 0 2, hexp 0 3, hexp 1 2, hexp 1 3, hexp 2 3,
    phiLimit_pair_sum_03, phiLimit_pair_sum_12]
  set α₁ := 2 * Real.arctan delta1; set α₂ := 2 * Real.arctan delta2
  have h01 : Complex.exp (Complex.I * ↑(phiLimit 0 + phiLimit 1)) =
      Complex.exp (Complex.I * ↑(α₁ + α₂)) := Complex.exp_eq_exp_iff_exists_int.mpr ⟨-1, by
    simp only [phiLimit_apply, Matrix.cons_val_zero, Matrix.cons_val_one, α₁, α₂]
    push_cast; ring⟩
  have h23 : Complex.exp (Complex.I * ↑(phiLimit 2 + phiLimit 3)) =
      Complex.exp (Complex.I * ↑(-(α₁ + α₂))) := Complex.exp_eq_exp_iff_exists_int.mpr ⟨1, by
    simp only [phiLimit_apply, Matrix.cons_val, α₁, α₂]; push_cast; ring⟩
  have h02 : Complex.exp (Complex.I * ↑(phiLimit 0 + phiLimit 2)) =
      Complex.exp (Complex.I * ↑(α₁ - α₂)) := by
    congr 2; simp only [phiLimit_apply, Matrix.cons_val_zero, Matrix.cons_val, α₁, α₂]
    push_cast; ring
  have h13 : Complex.exp (Complex.I * ↑(phiLimit 1 + phiLimit 3)) =
      Complex.exp (Complex.I * ↑(-(α₁ - α₂))) := by
    congr 2; simp only [phiLimit_apply, Matrix.cons_val_one, Matrix.cons_val, α₁, α₂]
    push_cast; ring
  rw [h01, h23, h02, h13, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have hcos : Real.cos (α₁ + α₂) + Real.cos (α₁ - α₂) = 2 * Real.cos α₁ * Real.cos α₂ := by
    rw [Real.cos_add, Real.cos_sub]; ring
  calc Complex.exp (Complex.I * ↑(α₁ + α₂)) + Complex.exp (Complex.I * ↑(α₁ - α₂)) + 1 + 1 +
        Complex.exp (Complex.I * ↑(-(α₁ - α₂))) + Complex.exp (Complex.I * ↑(-(α₁ + α₂))) =
      2 + (Complex.exp (Complex.I * ↑(α₁ + α₂)) + Complex.exp (Complex.I * ↑(-(α₁ + α₂)))) +
        (Complex.exp (Complex.I * ↑(α₁ - α₂)) +
          Complex.exp (Complex.I * ↑(-(α₁ - α₂)))) := by ring
    _ = 2 + 2 * ↑(Real.cos (α₁ + α₂) + Real.cos (α₁ - α₂)) := by
      rw [cexp_add_cexp_neg, cexp_add_cexp_neg]; push_cast; ring
    _ = 2 + 4 * ↑(Real.cos α₁ * Real.cos α₂) := by rw [hcos]; push_cast; ring
    _ = 0 := by rw [cos_two_mul_arctan_mul]; push_cast; norm_num

/-- `phiLimit` defines a genuine ambiguous electrical-angle vector for `r0134`
(`ex:LimitationOfApproach`). -/
theorem isAmbiguousElec_r0134_phiLimit :
    IsAmbiguousElec (fun m ↦ (r0134 m : ℝ)) phiLimit := by
  rw [isAmbiguousElec_square_iff_det_eq_zero, det_steeringMatrix_nat_eq]
  have hschur := eval_diagramSchurPoly_r0134_phiLimit; rw [arrayShape_def] at hschur
  exact Matrix.det_genVandermonde_eq_zero_of_eval_diagramSchurPoly_eq_zero (by decide)
    (Fin.monotone_iff_le_succ.mpr (by decide)) hschur

/-- The six exponential summands of $s_{(0,0,1,1)}(e^{j \boldsymbol{\Phi}})$ at `phiLimit`
(`ex:LimitationOfApproach`). -/
noncomputable def ex35PairExp : Fin 6 → ℂ :=
  ![Complex.exp (Complex.I * ↑(phiLimit 0 + phiLimit 1)),
    Complex.exp (Complex.I * ↑(phiLimit 0 + phiLimit 2)),
    Complex.exp (Complex.I * ↑(phiLimit 0 + phiLimit 3)),
    Complex.exp (Complex.I * ↑(phiLimit 1 + phiLimit 2)),
    Complex.exp (Complex.I * ↑(phiLimit 1 + phiLimit 3)),
    Complex.exp (Complex.I * ↑(phiLimit 2 + phiLimit 3))]

/-- Definitional unfolding of `ex35PairExp`. -/
theorem ex35PairExp_def :
    ex35PairExp =
      ![Complex.exp (Complex.I * ↑(phiLimit 0 + phiLimit 1)),
        Complex.exp (Complex.I * ↑(phiLimit 0 + phiLimit 2)),
        Complex.exp (Complex.I * ↑(phiLimit 0 + phiLimit 3)),
        Complex.exp (Complex.I * ↑(phiLimit 1 + phiLimit 2)),
        Complex.exp (Complex.I * ↑(phiLimit 1 + phiLimit 3)),
        Complex.exp (Complex.I * ↑(phiLimit 2 + phiLimit 3))] := by rfl

/-- Entrywise evaluation of `ex35PairExp`. -/
@[simp]
theorem ex35PairExp_apply (p : Fin 6) :
    ex35PairExp p =
      (![Complex.exp (Complex.I * ↑(phiLimit 0 + phiLimit 1)),
        Complex.exp (Complex.I * ↑(phiLimit 0 + phiLimit 2)),
        Complex.exp (Complex.I * ↑(phiLimit 0 + phiLimit 3)),
        Complex.exp (Complex.I * ↑(phiLimit 1 + phiLimit 2)),
        Complex.exp (Complex.I * ↑(phiLimit 1 + phiLimit 3)),
        Complex.exp (Complex.I * ↑(phiLimit 2 + phiLimit 3))]) p := by rfl

private lemma ex35_angles_bounds :
    let α₁ := 2 * Real.arctan delta1; let α₂ := 2 * Real.arctan delta2
    0 < α₁ ∧ α₁ < Real.pi ∧ α₁ < α₂ ∧ α₂ < Real.pi ∧
      Real.pi < α₁ + α₂ ∧ α₁ + α₂ < 2 * Real.pi := by
  dsimp only
  have h1p : 0 < Real.arctan delta1 := Real.arctan_pos.mpr delta1_pos
  have h12 : Real.arctan delta1 < Real.arctan delta2 :=
    Real.arctan_lt_arctan_iff.mpr delta1_lt_delta2
  have h2hi : Real.arctan delta2 < Real.pi / 2 := Real.arctan_lt_pi_div_two delta2
  have hsum : Real.pi / 2 < Real.arctan delta1 + Real.arctan delta2 := by
    have hcos_neg : Real.cos (Real.arctan delta1 + Real.arctan delta2) < 0 := by
      rw [Real.cos_add, Real.cos_arctan, Real.cos_arctan, Real.sin_arctan, Real.sin_arctan]
      have hd12 : 1 < delta1 * delta2 := by
        have hsq : 1 < (delta1 * delta2) ^ 2 := by rw [mul_pow, delta1_sq_mul_delta2_sq]; norm_num
        by_contra hle; rw [not_lt] at hle
        nlinarith [mul_nonneg delta1_pos.le delta2_pos.le]
      rw [show 1 / Real.sqrt (1 + delta1 ^ 2) * (1 / Real.sqrt (1 + delta2 ^ 2)) -
          delta1 / Real.sqrt (1 + delta1 ^ 2) * (delta2 / Real.sqrt (1 + delta2 ^ 2)) =
          (1 - delta1 * delta2) /
            (Real.sqrt (1 + delta1 ^ 2) * Real.sqrt (1 + delta2 ^ 2)) by ring]
      exact div_neg_of_neg_of_pos (by linarith)
        (mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (by positivity)))
    by_contra hle; rw [not_lt] at hle
    exact absurd (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hle⟩)
      (not_le_of_gt hcos_neg)
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- `ex35PairExp 2 = 1` and `ex35PairExp 3 = 1` (`ex:LimitationOfApproach`). -/
theorem ex35PairExp_two_and_three : ex35PairExp 2 = 1 ∧ ex35PairExp 3 = 1 := by
  simp only [ex35PairExp_apply, Matrix.cons_val]
  rw [phiLimit_pair_sum_03, phiLimit_pair_sum_12, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  exact ⟨rfl, rfl⟩

/-- The four remaining exponents `(0,1)`, `(0,2)`, `(1,3)`, `(2,3)` yield complex numbers strictly
different from `1` and `-1`, and pairwise distinct (`ex:LimitationOfApproach`). -/
theorem ex35PairExp_distinct_ne_one :
    (∀ p : Fin 6, ex35PairExp p ≠ -1) ∧
    (∀ p ∈ ({0, 1, 4, 5} : Finset (Fin 6)), ex35PairExp p ≠ 1) ∧
    Set.InjOn ex35PairExp ({0, 1, 4, 5} : Finset (Fin 6)) := by
  have hb := ex35_angles_bounds
  set α₁ := 2 * Real.arctan delta1; set α₂ := 2 * Real.arctan delta2
  have h0_eq : ex35PairExp 0 = Complex.exp (↑(α₁ + α₂ - 2 * Real.pi) * Complex.I) := by
    simp only [ex35PairExp_apply, Matrix.cons_val_zero, phiLimit_apply, Matrix.cons_val_one,
      α₁, α₂]
    congr 1; push_cast; ring
  have h1_eq : ex35PairExp 1 = Complex.exp (↑(α₁ - α₂) * Complex.I) := by
    simp only [ex35PairExp_apply, Matrix.cons_val_one, phiLimit_apply, Matrix.cons_val_zero,
      Matrix.cons_val, α₁, α₂]; congr 1; push_cast; ring
  have h4_eq : ex35PairExp 4 = Complex.exp (↑(α₂ - α₁) * Complex.I) := by
    simp only [ex35PairExp_apply, Matrix.cons_val, phiLimit_apply, Matrix.cons_val_one, α₁, α₂]
    congr 1; push_cast; ring
  have h5_eq : ex35PairExp 5 = Complex.exp (↑(2 * Real.pi - (α₁ + α₂)) * Complex.I) := by
    simp only [ex35PairExp_apply, Matrix.cons_val, phiLimit_apply, α₁, α₂]
    congr 1; push_cast; ring
  have him0 : (ex35PairExp 0).im < 0 := by
    rw [h0_eq, Complex.exp_ofReal_mul_I_im]
    exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [hb.2.2.2.2.2])
      (by linarith [hb.2.2.2.2.1])
  have him1 : (ex35PairExp 1).im < 0 := by
    rw [h1_eq, Complex.exp_ofReal_mul_I_im]
    exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [hb.2.2.1])
      (by linarith [hb.1, hb.2.2.2.1])
  have him4 : 0 < (ex35PairExp 4).im := by
    rw [h4_eq, Complex.exp_ofReal_mul_I_im]
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hb.2.2.1]) (by linarith [hb.1, hb.2.2.2.1])
  have him5 : 0 < (ex35PairExp 5).im := by
    rw [h5_eq, Complex.exp_ofReal_mul_I_im]
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hb.2.2.2.2.2]) (by linarith [hb.2.2.2.2.1])
  have hsin_prod : 0 < 2 * Real.sin α₁ * Real.sin α₂ :=
    mul_pos (mul_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi hb.1 hb.2.1))
      (Real.sin_pos_of_pos_of_lt_pi (by linarith [hb.1, hb.2.2.1]) hb.2.2.2.1)
  have hdiff_cos : Real.cos (α₁ - α₂) - Real.cos (α₁ + α₂) = 2 * Real.sin α₁ * Real.sin α₂ := by
    rw [Real.cos_sub, Real.cos_add]; ring
  have hre45 : (ex35PairExp 5).re < (ex35PairExp 4).re := by
    rw [h4_eq, h5_eq, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re,
      Real.cos_two_pi_sub, show α₂ - α₁ = -(α₁ - α₂) by ring, Real.cos_neg]; linarith
  have hre01 : (ex35PairExp 0).re < (ex35PairExp 1).re := by
    rw [h0_eq, h1_eq, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re,
      ← Real.cos_neg (α₁ + α₂ - 2 * Real.pi),
      show -(α₁ + α₂ - 2 * Real.pi) = 2 * Real.pi - (α₁ + α₂) by ring, Real.cos_two_pi_sub]
    linarith
  refine ⟨fun p h ↦ ?_, fun p hp h ↦ ?_, fun a ha b hb' hab ↦ ?_⟩
  · have him : (ex35PairExp p).im = 0 := by rw [h]; simp
    fin_cases p <;> dsimp at h him
    · exact him0.ne him
    · exact him1.ne him
    · rw [ex35PairExp_two_and_three.1] at h; norm_num at h
    · rw [ex35PairExp_two_and_three.2] at h; norm_num at h
    · exact him4.ne' him
    · exact him5.ne' him
  · have him : (ex35PairExp p).im = 0 := by rw [h]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> linarith
  · simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb'
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl | rfl <;>
      first | rfl | exact absurd (congrArg Complex.re hab) (by linarith) |
        exact absurd (congrArg Complex.im hab) (by linarith)

private lemma unit_three_sum_eq_zero_of_one {z₁ z₂ : ℂ} (h1 : ‖z₁‖ = 1) (h2 : ‖z₂‖ = 1)
    (hsum : 1 + z₁ + z₂ = 0) :
    z₁ ∈ ({⟨-(1 / 2 : ℝ), Real.sqrt 3 / 2⟩, ⟨-(1 / 2 : ℝ), -(Real.sqrt 3 / 2)⟩} :
      Finset ℂ) := by
  have hns : ∀ z : ℂ, ‖z‖ = 1 → z.re ^ 2 + z.im ^ 2 = 1 := fun z hz ↦ by
    have h := Complex.normSq_eq_norm_sq z
    rwa [hz, one_pow, Complex.normSq_apply, ← pow_two, ← pow_two] at h
  have hns1 := hns z₁ h1
  have hns2 := hns z₂ h2
  rw [show z₂ = -1 - z₁ by linear_combination hsum] at hns2
  simp only [Complex.sub_re, Complex.neg_re, Complex.one_re, Complex.sub_im, Complex.neg_im,
    Complex.one_im, neg_zero, zero_sub] at hns2
  have hre : z₁.re = -(1 / 2 : ℝ) := by linarith
  have him_sq : z₁.im ^ 2 = 3 / 4 := by nlinarith [hns1, hns2, hre]
  have hsqrt : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have him_eq : z₁.im = Real.sqrt 3 / 2 ∨ z₁.im = -(Real.sqrt 3 / 2) := by
    have hfac : (z₁.im - Real.sqrt 3 / 2) * (z₁.im + Real.sqrt 3 / 2) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases him_eq with him | him <;> [left; right] <;> exact Complex.ext hre him

private lemma ex35PairExp_norm (p : Fin 6) : ‖ex35PairExp p‖ = 1 := by
  fin_cases p <;> dsimp [ex35PairExp] <;> rw [mul_comm Complex.I _] <;>
    exact Complex.norm_exp_ofReal_mul_I _

private lemma ex35_three_block_other_mem (B : Finset (Fin 6)) (hB3 : B.card = 3)
    {i₀ : Fin 6} (hi₀ : i₀ ∈ B) (hval : ex35PairExp i₀ = 1) (hBsum : ∑ i ∈ B, ex35PairExp i = 0)
    {i : Fin 6} (hi : i ∈ B) (hine : i ≠ i₀) :
    ex35PairExp i ∈ ({⟨-(1 / 2 : ℝ), Real.sqrt 3 / 2⟩,
      ⟨-(1 / 2 : ℝ), -(Real.sqrt 3 / 2)⟩} : Finset ℂ) := by
  have hrem : (B.erase i₀).card = 2 := by rw [Finset.card_erase_of_mem hi₀, hB3]
  obtain ⟨j₁, j₂, hjne, hj_eq⟩ := Finset.card_eq_two.mp hrem
  have hsum_pair : 1 + ex35PairExp j₁ + ex35PairExp j₂ = 0 := by
    rw [← Finset.add_sum_erase B ex35PairExp hi₀, hval, hj_eq, Finset.sum_pair hjne,
      ← add_assoc] at hBsum
    exact hBsum
  have hi_er := Finset.mem_erase.mpr ⟨hine, hi⟩
  rw [hj_eq, Finset.mem_insert, Finset.mem_singleton] at hi_er
  rcases hi_er with rfl | rfl
  · exact unit_three_sum_eq_zero_of_one (ex35PairExp_norm i) (ex35PairExp_norm j₂) hsum_pair
  · exact unit_three_sum_eq_zero_of_one (ex35PairExp_norm i) (ex35PairExp_norm j₁)
      (by linear_combination hsum_pair)

/-- The six-term sum `ex35PairExp` cannot be represented as a sum of rotated minimal vanishing
sums of roots of unity (`ex:LimitationOfApproach`). -/
theorem not_isRotatedMinimalVanishingDecomp_ex35_pairs :
    ¬ IsRotatedMinimalVanishingDecomp ex35PairExp := by
  classical
  rw [isRotatedMinimalVanishingDecomp_iff]
  rintro ⟨parts, hne, hdisj, hunion, hblocks⟩
  have hsum_card : ∑ B ∈ parts, B.card = 6 := by
    have hcu : (parts.biUnion id).card = ∑ B ∈ parts, B.card := by
      simpa only [id_eq] using Finset.card_biUnion (fun B₁ h₁ B₂ h₂ hne_B ↦ hdisj h₁ h₂ hne_B)
    rw [← hcu, hunion, Finset.card_univ, Fintype.card_fin]
  have hcard_ge2 : ∀ B ∈ parts, 2 ≤ B.card := fun B hB ↦ by
    obtain ⟨_, ν, _, hmin, _⟩ := hblocks B hB
    simpa [Fintype.card_coe] using rootsOfUnity.two_le_card_of_isMinimalVanishingSum hmin
  have hcard_ne4 : ∀ B ∈ parts, B.card ≠ 4 := fun B hB h4 ↦ by
    obtain ⟨_, ν, _, hmin, _⟩ := hblocks B hB
    exact rootsOfUnity.not_minimalVanishingSum_unit_four (by simpa [Fintype.card_coe] using h4)
      ν hmin
  have hcard_ne5 : ∀ B ∈ parts, B.card ≠ 5 := fun B₀ hB₀ h5 ↦ by
    have hrem : ∑ B ∈ parts.erase B₀, B.card = 1 := by
      have := Finset.add_sum_erase parts (fun B ↦ B.card) hB₀; omega
    rcases (parts.erase B₀).eq_empty_or_nonempty with hemp | ⟨B₁, hB₁⟩
    · rw [hemp, Finset.sum_empty] at hrem; omega
    · have := hrem ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hB₁
      have := hcard_ge2 B₁ (Finset.mem_of_mem_erase hB₁); omega
  have hcard_cases : ∀ B ∈ parts, B.card = 2 ∨ B.card = 3 ∨ B.card = 6 := fun B hB ↦ by
    have h1 := hcard_ge2 B hB; have h4 := hcard_ne4 B hB; have h5 := hcard_ne5 B hB
    have h6 : B.card ≤ 6 := by simpa using Finset.card_le_univ B
    omega
  have hblock_sum : ∀ B ∈ parts, ∑ i ∈ B, ex35PairExp i = 0 := fun B hB ↦ by
    obtain ⟨ζ, ν, _, hmin, hf⟩ := hblocks B hB
    have hν : ∑ i : B, ν i = 0 := by
      simpa only [Int.cast_one, one_mul] using
        (rootsOfUnity.isMinimalVanishingSum_iff ℂ _ _).mp hmin |>.2.2.2.1
    calc ∑ i ∈ B, ex35PairExp i = ∑ i : B, ex35PairExp i.1 := by
          rw [← Finset.sum_attach B ex35PairExp, Finset.univ_eq_attach]
      _ = ζ * ∑ i : B, ν i := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ hf i
      _ = 0 := by rw [hν, mul_zero]
  by_cases hex6 : ∃ B ∈ parts, B.card = 6
  · obtain ⟨B₀, hB₀, h6⟩ := hex6
    obtain ⟨ζ, ν, hζ, hmin, hf⟩ := hblocks B₀ hB₀
    have hB0_univ : B₀ = Finset.univ := Finset.eq_univ_of_card B₀ (by rw [h6, Fintype.card_fin])
    have h2 : (2 : Fin 6) ∈ B₀ := hB0_univ ▸ Finset.mem_univ _
    have h3 : (3 : Fin 6) ∈ B₀ := hB0_univ ▸ Finset.mem_univ _
    have hinj := rootsOfUnity.not_minimalVanishingSum_unit_six_repeated
      (by simpa [Fintype.card_coe] using h6) hmin
    have hζ_ne : ζ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hζ; norm_num at hζ
    have hν_eq : ν ⟨2, h2⟩ = ν ⟨3, h3⟩ := mul_left_cancel₀ hζ_ne <| by
      rw [← hf ⟨2, h2⟩, ← hf ⟨3, h3⟩, ex35PairExp_two_and_three.1, ex35PairExp_two_and_three.2]
    have h23 : (2 : Fin 6) = 3 := congrArg Subtype.val (hinj hν_eq)
    exact absurd h23 (by decide)
  · push Not at hex6
    have hcard_23 : ∀ B ∈ parts, B.card = 2 ∨ B.card = 3 := fun B hB ↦
      (hcard_cases B hB).elim Or.inl fun h ↦ h.elim Or.inr fun h6 ↦ absurd h6 (hex6 B hB)
    by_cases hex3 : ∃ B ∈ parts, B.card = 3
    · obtain ⟨B₁, hB₁, hB1_3⟩ := hex3
      have hrem : ∑ B ∈ parts.erase B₁, B.card = 3 := by
        have := Finset.add_sum_erase parts (fun B ↦ B.card) hB₁; omega
      rcases (parts.erase B₁).eq_empty_or_nonempty with hemp | ⟨B₂, hB₂⟩
      · rw [hemp, Finset.sum_empty] at hrem; omega
      · have hB₂_parts : B₂ ∈ parts := Finset.mem_of_mem_erase hB₂
        have hB12_ne : B₁ ≠ B₂ := (Finset.ne_of_mem_erase hB₂).symm
        have hB2_3 : B₂.card = 3 := (hcard_23 B₂ hB₂_parts).resolve_left fun h2 ↦ by
          have hrem2 : ∑ B ∈ (parts.erase B₁).erase B₂, B.card = 1 := by
            have := Finset.add_sum_erase (parts.erase B₁) (fun B ↦ B.card) hB₂; omega
          rcases ((parts.erase B₁).erase B₂).eq_empty_or_nonempty with hemp2 | ⟨B₃, hB₃⟩
          · rw [hemp2, Finset.sum_empty] at hrem2; omega
          · have := hrem2 ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hB₃
            have := hcard_ge2 B₃ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hB₃)); omega
        have hBdisj : Disjoint B₁ B₂ := hdisj hB₁ hB₂_parts hB12_ne
        have hunion12 : B₁ ∪ B₂ = Finset.univ := Finset.eq_univ_of_card (B₁ ∪ B₂) <| by
          rw [Finset.card_union_of_disjoint hBdisj, hB1_3, hB2_3, Fintype.card_fin]
        have hsub3 : ∀ B ∈ parts, B.card = 3 → ¬ ((2 : Fin 6) ∈ B ∧ (3 : Fin 6) ∈ B) := by
          intro B hB hB3 ⟨h2B, h3B⟩
          have h23 : (2 : Fin 6) ≠ 3 := by decide
          have hrc : (B \ {2, 3}).card = 1 := by
            have := Finset.card_sdiff_add_card_eq_card (fun x hx ↦ by
              rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact h2B
              · exact (Finset.mem_singleton.mp hx') ▸ h3B : ({2, 3} : Finset (Fin 6)) ⊆ B)
            rw [Finset.card_pair h23, hB3] at this; omega
          obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hrc
          have ha_mem := Finset.mem_sdiff.mp (ha ▸ Finset.mem_singleton_self a)
          have ha2 : a ≠ 2 := fun h ↦ ha_mem.2 (by simp [h])
          have ha3 : a ≠ 3 := fun h ↦ ha_mem.2 (by simp [h])
          have hBeq : B = insert a {2, 3} := by
            ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor
            · intro hx
              by_cases h : x ∈ ({2, 3} : Finset (Fin 6))
              · right; simpa using h
              · left; exact Finset.mem_singleton.mp (ha ▸ Finset.mem_sdiff.mpr ⟨hx, h⟩)
            · rintro (rfl | rfl | rfl) <;> [exact ha_mem.1; exact h2B; exact h3B]
          have hs := hblock_sum B hB
          rw [hBeq, Finset.sum_insert (by simp [ha2, ha3]), Finset.sum_pair h23,
            ex35PairExp_two_and_three.1, ex35PairExp_two_and_three.2] at hs
          have hnorm := ex35PairExp_norm a
          rw [show ex35PairExp a = -2 by linear_combination hs] at hnorm; norm_num at hnorm
        have hfour_in_c : ∀ p ∈ ({0, 1, 4, 5} : Finset (Fin 6)), ex35PairExp p ∈
            ({⟨-(1 / 2 : ℝ), Real.sqrt 3 / 2⟩, ⟨-(1 / 2 : ℝ), -(Real.sqrt 3 / 2)⟩} :
              Finset ℂ) := by
          intro p hp
          have hp23 : p ≠ 2 ∧ p ≠ 3 := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hp
            rcases hp with rfl | rfl | rfl | rfl <;> decide
          have hB1_23 : (2 : Fin 6) ∈ B₁ ∨ (3 : Fin 6) ∈ B₁ := by
            by_contra hno; push Not at hno
            exact hsub3 B₂ hB₂_parts hB2_3
              ⟨(Finset.mem_union.mp (hunion12.symm ▸ Finset.mem_univ 2)).resolve_left hno.1,
               (Finset.mem_union.mp (hunion12.symm ▸ Finset.mem_univ 3)).resolve_left hno.2⟩
          have hB2_23 : (2 : Fin 6) ∈ B₂ ∨ (3 : Fin 6) ∈ B₂ := by
            by_contra hno; push Not at hno
            exact hsub3 B₁ hB₁ hB1_3
              ⟨(Finset.mem_union.mp (hunion12.symm ▸ Finset.mem_univ 2)).resolve_right hno.1,
               (Finset.mem_union.mp (hunion12.symm ▸ Finset.mem_univ 3)).resolve_right hno.2⟩
          rcases Finset.mem_union.mp (hunion12.symm ▸ Finset.mem_univ p) with hp1 | hp2
          · rcases hB1_23 with h2B | h3B
            · exact ex35_three_block_other_mem B₁ hB1_3 h2B ex35PairExp_two_and_three.1
                (hblock_sum B₁ hB₁) hp1 hp23.1
            · exact ex35_three_block_other_mem B₁ hB1_3 h3B ex35PairExp_two_and_three.2
                (hblock_sum B₁ hB₁) hp1 hp23.2
          · rcases hB2_23 with h2B | h3B
            · exact ex35_three_block_other_mem B₂ hB2_3 h2B ex35PairExp_two_and_three.1
                (hblock_sum B₂ hB₂_parts) hp2 hp23.1
            · exact ex35_three_block_other_mem B₂ hB2_3 h3B ex35PairExp_two_and_three.2
                (hblock_sum B₂ hB₂_parts) hp2 hp23.2
        have hle := Finset.card_le_card (fun z hz ↦ by
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz; exact hfour_in_c p hp :
          ({0, 1, 4, 5} : Finset (Fin 6)).image ex35PairExp ⊆
            {⟨-(1 / 2 : ℝ), Real.sqrt 3 / 2⟩, ⟨-(1 / 2 : ℝ), -(Real.sqrt 3 / 2)⟩})
        rw [Finset.card_image_of_injOn ex35PairExp_distinct_ne_one.2.2] at hle
        have h4 : ({0, 1, 4, 5} : Finset (Fin 6)).card = 4 := by decide
        have h2 : ({⟨-(1 / 2 : ℝ), Real.sqrt 3 / 2⟩,
            ⟨-(1 / 2 : ℝ), -(Real.sqrt 3 / 2)⟩} : Finset ℂ).card ≤ 2 := Finset.card_le_two
        omega
    · push Not at hex3
      obtain ⟨B, hB, h2B⟩ := Finset.mem_biUnion.mp (hunion.symm ▸ Finset.mem_univ (2 : Fin 6))
      have h2B' : (2 : Fin 6) ∈ B := h2B
      have hB2 := (hcard_23 B hB).resolve_right (hex3 B hB)
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem h2B', hB2])
      have ha_mem := Finset.mem_erase.mp (ha ▸ Finset.mem_singleton_self a)
      have hBeq : B = {2, a} := (Finset.eq_of_subset_of_card_le (fun x hx ↦ by
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact h2B'
          · exact (Finset.mem_singleton.mp hx') ▸ ha_mem.2)
        (by rw [hB2, Finset.card_pair ha_mem.1.symm])).symm
      have hsumB := hblock_sum B hB
      rw [hBeq, Finset.sum_pair ha_mem.1.symm, ex35PairExp_two_and_three.1] at hsumB
      exact ex35PairExp_distinct_ne_one.1 a (by linear_combination hsumB)

/-- The six SSYT exponential summands of $s_{(0,0,1,1)}(e^{j \boldsymbol{\Phi}})$ at `phiLimit`
do not admit a rotated minimal vanishing decomposition (`ex:LimitationOfApproach`). -/
theorem not_isRotatedMinimalVanishingDecomp_ex35_ssyt :
    ¬ IsRotatedMinimalVanishingDecomp
      (fun l : Fin (ssytCard r0134) ↦
        Complex.exp
          (Complex.I * ↑(∑ m : Fin 4, (ssytWeightMatrix r0134 l m : ℝ) * phiLimit m))) := by
  intro h
  have hcomp := h.comp_equiv ex35SSYTEquiv
  have heq :
      (fun l : Fin (ssytCard r0134) ↦
          Complex.exp
            (Complex.I * ↑(∑ m : Fin 4, (ssytWeightMatrix r0134 l m : ℝ) * phiLimit m))) ∘
        ex35SSYTEquiv = ex35PairExp := by
    funext p
    have hw : (∑ m : Fin 4, (ssytWeightMatrix r0134 (ex35SSYTEquiv p) m : ℝ) * phiLimit m) =
        ∑ m ∈ (ex35Pairs p).1, phiLimit m := by
      calc ∑ m : Fin 4, (ssytWeightMatrix r0134 (ex35SSYTEquiv p) m : ℝ) * phiLimit m =
            ∑ m : Fin 4, (if m ∈ (ex35Pairs p).1 then phiLimit m else 0) :=
          Finset.sum_congr rfl fun m _ ↦ by
            rw [ex35SSYTEquiv_weight_apply p m]; split_ifs <;> simp
        _ = ∑ m ∈ (ex35Pairs p).1, phiLimit m := by
          rw [← Finset.sum_filter]; exact Finset.sum_congr (by ext m; simp) fun _ _ ↦ rfl
    simp only [Function.comp_apply, hw]
    fin_cases p <;>
      simp [ex35Pairs, ex35PairExp_apply, Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1),
        Finset.sum_pair (by decide : (0 : Fin 4) ≠ 2),
        Finset.sum_pair (by decide : (0 : Fin 4) ≠ 3),
        Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2),
        Finset.sum_pair (by decide : (1 : Fin 4) ≠ 3),
        Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3)]
  rw [heq] at hcomp
  exact not_isRotatedMinimalVanishingDecomp_ex35_pairs hcomp

/-- Assumption (A4) (`assump:SchurPoly`) fails for the linear array $\mathbf{r} = (0, 1, 3, 4)$
and baseline $d = 1$ (`ex:LimitationOfApproach`). -/
theorem not_satisfiesAssumptionA4_r0134 : ¬ SatisfiesAssumptionA4 r0134 1 := fun hA4 ↦
  not_isRotatedMinimalVanishingDecomp_ex35_ssyt
    ((satisfiesAssumptionA4_iff r0134 1).mp hA4 phiLimit phiLimit_mem_elecAngleDomain
      eval_diagramSchurPoly_r0134_phiLimit)

end Papers.arxiv_2110_10756
