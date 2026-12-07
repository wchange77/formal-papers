module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lianggui Feng and Kaiming Zhao,
   "A new method of finding all Roots of simple quaternionic polynomials", arXiv:1109.2503v2,
   https://arxiv.org/abs/1109.2503. Original paper copyright (c) 2011 Lianggui Feng and Kaiming
   Zhao, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1109_2503.CompanionAlgorithm
public import Papers.arxiv_1109_2503.CorollariesAndGcd

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Worked Examples and Numerical Comparison Benchmarks

This module formalizes all four worked examples in Sections 4 and 5 of Lianggui Feng and Kaiming
Zhao, *A new method of finding all Roots of simple quaternionic polynomials* (`arXiv:1109.2503v2`):

1. **Example 1 (`main.tex:1183-1254`)**:
   $p_1(x) = \mathbf{i}x^3 + \mathbf{j}x^2 + \mathbf{k}x + 1 = 0$, derived polynomials $f_1, f_2$,
   discriminant $\tilde{p}_1(t) = (t^2 + 1)(t^4 + 1)$, coprime reduction $g(t) = t + \mathbf{i}$,
   $g_1(t) = \mathbf{i}t^2 + t - \mathbf{i}$, $g_2(t) = t$, $\tilde{g}(t) = t^4 + 1$, and exact
   zero set $\{\mathbf{k},\; \frac{\sqrt{2}}{2} + \frac{1}{2}\mathbf{i} + \frac{1}{2}\mathbf{k},\;
   -\frac{\sqrt{2}}{2} + \frac{1}{2}\mathbf{i} + \frac{1}{2}\mathbf{k}\}$.
2. **Example 2 (`main.tex:1257-1290`)**:
   $p_2(x) = x^3 + x^2 + x + 1 = 0$, companion polynomial $(x^3 + x^2 + x + 1)^2$, and exact
   quaternionic zero set $\{-1\} \cup [\mathbf{i}]$.
3. **Example 3 (`main.tex:1298-1513`, Example 3.8 of Janovská–Opfer)**:
   $p_3(z) = z^6 + \mathbf{j}z^5 + \mathbf{i}z^4 - z^2 - \mathbf{j}z - \mathbf{i} = 0$, left
   normalization $\mathbf{i}p_3$, coprime reduction $g(t) = t^4 - 1$,
   $g_1(t) = \mathbf{i}t^2 - 1$, $g_2(t) = \mathbf{i}t$, $\tilde{g}(t) = t^4 + t^2 + 1$, companion
   polynomial $q_{12}(x) = (x^4 - 1)(x^2 + 1)(x^6 - 1)$ with complex roots $\pm 1$, $\pm\mathbf{i}$,
   and $\frac{1}{2}(\pm 1 \pm \sqrt{3}\mathbf{i})$, and exact zero set
   $\{1, -1, \frac{1}{2} - \frac{1}{2}\mathbf{i} - \frac{1}{2}\mathbf{j} - \frac{1}{2}\mathbf{k},
   -\frac{1}{2} + \frac{1}{2}\mathbf{i} - \frac{1}{2}\mathbf{j} - \frac{1}{2}\mathbf{k}\} \cup
   [\mathbf{i}]$.
4. **Example 4 (`main.tex:1597-1609`)**:
   $p_4(z) = z^{1000} - 2 = 0$, exact zero set
   $\{\pm 2^{1/1000}\} \cup \bigcup_{k = 1}^{499} [2^{1/1000} e^{k\pi\mathbf{i}/500}]$, and
   verification that $\pm 1$ are not roots of $p_4$.

## Main declarations

* `example1Poly`, `example1_derived`, `example1_discriminantPoly`, `example1_coprime_decomp`,
  `example1_zeroSet`.
* `example2Poly`, `example2_companionPoly`, `example2_zeroSet`.
* `example3Poly`, `example3_left_mul_I`, `example3_coprime_decomp`, `example3_companionPoly`,
  `example3_zeroSet`.
* `example4Poly`, `example4_zeroSet`, `example4_one_not_root`.

## Source correspondence

* Section 4, Example 1 (`main.tex:1183-1254`): `example1Poly`, `example1_derived`,
  `example1_discriminantPoly`, `example1_coprime_decomp`, `example1_zeroSet`.
* Section 4, Example 2 (`main.tex:1257-1290`): `example2Poly`, `example2_companionPoly`,
  `example2_zeroSet`.
* Section 4, Example 3 (`main.tex:1298-1513`): `example3Poly`, `example3_left_mul_I`,
  `example3_coprime_decomp`, `example3_companionPoly`, `example3_zeroSet`.
* Section 5, Example 4 (`main.tex:1597-1609`): `example4Poly`, `example4_zeroSet`,
  `example4_one_not_root`.

## Formalization notes

* Section 5, Example 4 (`main.tex:1603`): the final display writes $\{\pm 1\}$ for the two real
  roots of $z^{1000} - 2 = 0$ instead of $\{\pm 2^{1/1000}\}$ (as correctly written on
  `main.tex:1601`); `example4_one_not_root` confirms $(\pm 1)^{1000} - 2 \neq 0$ and
  `example4_zeroSet` establishes the sharp zero set.
-/

public section

open scoped Quaternion Polynomial

namespace Papers.arxiv_1109_2503

open Quaternion

/-! ### 1. Example 1: `i x^3 + j x^2 + k x + 1 = 0` -/

/-- The simple quaternionic polynomial $p_1(x) = \mathbf{i}x^3 + \mathbf{j}x^2 + \mathbf{k}x + 1$
from Section 4, Example 1 (`main.tex:1184`). -/
noncomputable def example1Poly : ℍ[ℝ][X] :=
  Polynomial.C quatI * Polynomial.X ^ 3 + Polynomial.C quatJ * Polynomial.X ^ 2 +
    Polynomial.C quatK * Polynomial.X + 1

/-- Defining formula for `example1Poly`. -/
theorem example1Poly_def :
    example1Poly = Polynomial.C quatI * Polynomial.X ^ 3 + Polynomial.C quatJ * Polynomial.X ^ 2 +
      Polynomial.C quatK * Polynomial.X + 1 := (rfl)

/-- Derived polynomials $f_1(t) = \mathbf{i}t^3 + 1$ and $f_2(t) = t^2 + \mathbf{i}t$ for
`example1Poly` (`main.tex:1192`). -/
theorem example1_derived :
    derivedFst example1Poly = Polynomial.C Complex.I * Polynomial.X ^ 3 + 1 ∧
      derivedSnd example1Poly = Polynomial.X ^ 2 + Polynomial.C Complex.I * Polynomial.X := by
  rw [example1Poly_def]
  simp [derivedFst_C_mul, derivedSnd_C_mul, derivedFstConj_def, derivedSndConj_def]

/-- Discriminant polynomial $\tilde{p}_1(t) = (t^2 + 1)(t^4 + 1)$ for `example1Poly`
(`main.tex:1196`). -/
theorem example1_discriminantPoly :
    discriminantPoly example1Poly = (Polynomial.X ^ 2 + 1) * (Polynomial.X ^ 4 + 1) := by
  obtain ⟨hf₁, hf₂⟩ := example1_derived
  have hI2 : (Polynomial.C Complex.I : ℂ[X]) ^ 2 = -1 := by
    rw [← Polynomial.C_pow, Complex.I_sq, map_neg, map_one]
  rw [discriminantPoly_def, derivedFstConj_def, derivedSndConj_def, hf₁, hf₂]
  simp only [map_add, map_mul, map_pow, map_one, conjCoeffPoly_C, conjCoeffPoly_X,
    Complex.star_def, Complex.conj_I, map_neg]
  linear_combination -(Polynomial.X ^ 6 + Polynomial.X ^ 2) * hI2

/-- Coprime derived decomposition $p_1(t) = (t + \mathbf{i})((\mathbf{i}t^2 + t - \mathbf{i}) +
t\mathbf{j})$ with $\tilde{g}(t) = t^4 + 1$ from Solution 2 of Example 1 (`main.tex:1233-1235`). -/
theorem example1_coprime_decomp :
    let g : ℂ[X] := Polynomial.X + Polynomial.C Complex.I
    let g₁ : ℂ[X] := Polynomial.C Complex.I * Polynomial.X ^ 2 + Polynomial.X -
      Polynomial.C Complex.I
    let g₂ : ℂ[X] := Polynomial.X
    IsCoprime g₁ g₂ ∧ derivedFst example1Poly = g * g₁ ∧ derivedSnd example1Poly = g * g₂ ∧
      reducedDiscriminant g₁ g₂ = Polynomial.X ^ 4 + 1 := by
  intro g g₁ g₂
  obtain ⟨hf₁, hf₂⟩ := example1_derived
  have hI2 : (Polynomial.C Complex.I : ℂ[X]) ^ 2 = -1 := by
    rw [← Polynomial.C_pow, Complex.I_sq, map_neg, map_one]
  refine ⟨⟨Polynomial.C Complex.I, Polynomial.X - Polynomial.C Complex.I, ?_⟩, ?_, ?_, ?_⟩
  · dsimp only [g₁, g₂]
    linear_combination (Polynomial.X ^ 2 - 1) * hI2
  · rw [hf₁]; dsimp only [g, g₁]
    linear_combination -(Polynomial.X ^ 2 - 1) * hI2
  · rw [hf₂]; dsimp only [g, g₂]; ring
  · rw [reducedDiscriminant_def]; dsimp only [g₁, g₂]
    simp only [map_sub, map_add, map_mul, map_pow, conjCoeffPoly_C, conjCoeffPoly_X,
      Complex.star_def, Complex.conj_I, map_neg]
    linear_combination -(Polynomial.X ^ 4 - 2 * Polynomial.X ^ 2 + 1) * hI2

private lemma z4_add_one_eval_eq_zero_iff (z : ℂ) :
    ((Polynomial.X ^ 4 + 1 : ℂ[X])).eval z = 0 ↔
      z = ⟨Real.sqrt 2 / 2, Real.sqrt 2 / 2⟩ ∨
        z = ⟨Real.sqrt 2 / 2, -(Real.sqrt 2 / 2)⟩ ∨
        z = ⟨-(Real.sqrt 2 / 2), Real.sqrt 2 / 2⟩ ∨
        z = ⟨-(Real.sqrt 2 / 2), -(Real.sqrt 2 / 2)⟩ := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq4 : Real.sqrt 2 ^ 4 = 4 := by
    calc Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 := by ring
      _ = 4 := by rw [hsq]; norm_num
  have hfac : ((Polynomial.X ^ 4 + 1 : ℂ[X])).eval z =
      (z - ⟨Real.sqrt 2 / 2, Real.sqrt 2 / 2⟩) *
      (z - ⟨Real.sqrt 2 / 2, -(Real.sqrt 2 / 2)⟩) *
      (z - ⟨-(Real.sqrt 2 / 2), Real.sqrt 2 / 2⟩) *
      (z - ⟨-(Real.sqrt 2 / 2), -(Real.sqrt 2 / 2)⟩) := by
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    have hz4 : z ^ 4 = (z ^ 2) ^ 2 := by ring
    rw [hz4]
    apply Complex.ext <;> simp [sq] <;> ring_nf; simp only [hsq4]; ring
  rw [hfac]
  simp only [mul_eq_zero, sub_eq_zero]
  tauto

/-- **Exact quaternionic zero set of Example 1 (`main.tex:1221-1224`)**:
$\mathrm{zeroSet}(\mathbf{i}x^3 + \mathbf{j}x^2 + \mathbf{k}x + 1) =
\{\mathbf{k},\; \frac{\sqrt{2}}{2} + \frac{1}{2}\mathbf{i} + \frac{1}{2}\mathbf{k},\;
-\frac{\sqrt{2}}{2} + \frac{1}{2}\mathbf{i} + \frac{1}{2}\mathbf{k}\}$. -/
theorem example1_zeroSet :
    zeroSet example1Poly =
      {quatK,
        (Real.sqrt 2 / 2 : ℝ) • 1 + (1 / 2 : ℝ) • quatI + (1 / 2 : ℝ) • quatK,
        (-(Real.sqrt 2 / 2) : ℝ) • 1 + (1 / 2 : ℝ) • quatI + (1 / 2 : ℝ) • quatK} := by
  obtain ⟨hg12, hf₁, hf₂, hred⟩ := example1_coprime_decomp
  have hp_ne : example1Poly ≠ 0 := by
    intro h0
    have h1 := congrArg (fun q : ℍ[ℝ][X] ↦ q.coeff 0) h0
    simp [example1Poly_def] at h1
  rw [theorem4_zeroSet_canonical hp_ne hg12 hf₁ hf₂, hred]
  set g : ℂ[X] := Polynomial.X + Polynomial.C Complex.I
  set g₁ : ℂ[X] := Polynomial.C Complex.I * Polynomial.X ^ 2 + Polynomial.X -
    Polynomial.C Complex.I
  set g₂ : ℂ[X] := Polynomial.X
  let η₁ : ℂ := -Complex.I
  let η₂ : ℂ := ⟨Real.sqrt 2 / 2, Real.sqrt 2 / 2⟩
  let η₃ : ℂ := ⟨-(Real.sqrt 2 / 2), Real.sqrt 2 / 2⟩
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq2_3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
    calc Real.sqrt 2 ^ 3 = Real.sqrt 2 ^ 2 * Real.sqrt 2 := by ring
      _ = 2 * Real.sqrt 2 := by rw [hsq2]
  have hspos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hω₁ : reducedRootFormula g₁ g₂ η₁ = quatK := by
    rw [reducedRootFormula_def]
    have hg1s : g₁.eval (star η₁) = -Complex.I := by
      simp [g₁, η₁, Complex.conj_I]
    have hg2s : g₂.eval (star η₁) = Complex.I := by
      simp [g₂, η₁, Complex.conj_I]
    have hn1 : ‖g₁.eval (star η₁)‖ ^ 2 = 1 := by rw [hg1s]; simp
    have hn2 : ‖g₂.eval (star η₁)‖ ^ 2 = 1 := by rw [hg2s]; simp
    have him : η₁.im = -1 := by simp [η₁]
    rw [hn1, hn2, hg1s, hg2s, him]
    ext <;> simp [η₁, quatK_def]; norm_num
  have hω₂ : reducedRootFormula g₁ g₂ η₂ =
      (Real.sqrt 2 / 2 : ℝ) • 1 + (1 / 2 : ℝ) • quatI + (1 / 2 : ℝ) • quatK := by
    rw [reducedRootFormula_def]
    have hg1s : g₁.eval (star η₂) = ⟨1 + Real.sqrt 2 / 2, -(1 + Real.sqrt 2 / 2)⟩ := by
      simp only [g₁, η₂, Complex.star_def, Polynomial.eval_sub, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]
      apply Complex.ext <;> simp [sq] <;> nlinarith
    have hg2s : g₂.eval (star η₂) = ⟨Real.sqrt 2 / 2, -(Real.sqrt 2 / 2)⟩ := by
      apply Complex.ext <;> simp [g₂, η₂]
    have hn1 : ‖g₁.eval (star η₂)‖ ^ 2 = 3 + 2 * Real.sqrt 2 := by
      rw [hg1s, Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith
    have hn2 : ‖g₂.eval (star η₂)‖ ^ 2 = 1 := by
      rw [hg2s, Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith
    have hden : ‖g₁.eval (star η₂)‖ ^ 2 + ‖g₂.eval (star η₂)‖ ^ 2 = 4 + 2 * Real.sqrt 2 := by
      linarith
    have hden_ne : (4 : ℝ) + 2 * Real.sqrt 2 ≠ 0 := by positivity
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, hden, hn1, hn2, hg1s, hg2s,
      inv_smul_eq_iff₀ hden_ne]
    ext <;> simp [η₂, quatI_def, quatK_def] <;> ring_nf <;> simp only [hsq2, hsq2_3] <;> ring
  have hω₃ : reducedRootFormula g₁ g₂ η₃ =
      (-(Real.sqrt 2 / 2) : ℝ) • 1 + (1 / 2 : ℝ) • quatI + (1 / 2 : ℝ) • quatK := by
    rw [reducedRootFormula_def]
    have hg1s : g₁.eval (star η₃) = ⟨-(1 + Real.sqrt 2 / 2), -(1 + Real.sqrt 2 / 2)⟩ := by
      simp only [g₁, η₃, Complex.star_def, Polynomial.eval_sub, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]
      apply Complex.ext <;> simp [sq] <;> nlinarith
    have hg2s : g₂.eval (star η₃) = ⟨-(Real.sqrt 2 / 2), -(Real.sqrt 2 / 2)⟩ := by
      apply Complex.ext <;> simp [g₂, η₃]
    have hn1 : ‖g₁.eval (star η₃)‖ ^ 2 = 3 + 2 * Real.sqrt 2 := by
      rw [hg1s, Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith
    have hn2 : ‖g₂.eval (star η₃)‖ ^ 2 = 1 := by
      rw [hg2s, Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith
    have hden : ‖g₁.eval (star η₃)‖ ^ 2 + ‖g₂.eval (star η₃)‖ ^ 2 = 4 + 2 * Real.sqrt 2 := by
      linarith
    have hden_ne : (4 : ℝ) + 2 * Real.sqrt 2 ≠ 0 := by positivity
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, hden, hn1, hn2, hg1s, hg2s,
      inv_smul_eq_iff₀ hden_ne]
    ext <;> simp [η₃, quatI_def, quatK_def] <;> ring_nf <;> simp only [hsq2, hsq2_3] <;> ring
  ext x
  simp only [Set.mem_union, Set.mem_image, Set.mem_ofPred_eq, Set.mem_iUnion,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (((⟨t, ht, rfl⟩ | ⟨η, ⟨_, hgη, _⟩, rfl⟩) | ⟨η, ⟨hηim, hredη, _⟩, rfl⟩) |
      ⟨ζ, ⟨hζim, hgζ, _⟩, _⟩)
    · exfalso
      have hg0 : g.eval (t : ℂ) = 0 := by simpa [g] using ht
      have him := congrArg Complex.im hg0
      simp [g] at him
    · have hη_eq : η = η₁ := by
        have hg0 : η + Complex.I = 0 := by simpa [g] using hgη
        exact eq_neg_of_add_eq_zero_left hg0
      exact Or.inl (hη_eq ▸ hω₁)
    · have hred0 : (Polynomial.X ^ 4 + 1 : ℂ[X]).eval η = 0 := by
        simpa [g₂] using hredη
      rcases (z4_add_one_eval_eq_zero_iff η).mp hred0 with rfl | h | rfl | h
      · exact Or.inr (Or.inl hω₂)
      · subst h; simp at hηim; linarith
      · exact Or.inr (Or.inr hω₃)
      · subst h; simp at hηim; linarith
    · exfalso
      have hg0 : ζ + Complex.I = 0 := by simpa [g] using hgζ
      have hζ_eq : ζ = -Complex.I := eq_neg_of_add_eq_zero_left hg0
      rw [hζ_eq] at hζim
      simp at hζim; linarith
  · rintro (rfl | rfl | rfl)
    · refine Or.inl (Or.inl (Or.inr ⟨η₁, ⟨?_, ?_, ?_⟩, hω₁⟩))
      · simp [η₁]
      · simp [g, η₁]
      · simp [g, η₁, Complex.conj_I]
    · refine Or.inl (Or.inr ⟨η₂, ⟨by simp [η₂], ?_, ?_⟩, hω₂⟩)
      · exact (z4_add_one_eval_eq_zero_iff η₂).mpr (Or.inl rfl)
      · refine ⟨?_, ?_⟩ <;> intro h0 <;> have hre := congrArg Complex.re h0 <;>
          simp [g, η₂] at hre
    · refine Or.inl (Or.inr ⟨η₃, ⟨by simp [η₃], ?_, ?_⟩, hω₃⟩)
      · exact (z4_add_one_eval_eq_zero_iff η₃).mpr (Or.inr (Or.inr (Or.inl rfl)))
      · refine ⟨?_, ?_⟩ <;> intro h0 <;> have hre := congrArg Complex.re h0 <;>
          simp [g, η₃] at hre

/-! ### 2. Example 2: `x^3 + x^2 + x + 1 = 0` -/

/-- The real-coefficient simple quaternionic polynomial $p_2(x) = x^3 + x^2 + x + 1$ from
Section 4, Example 2 (`main.tex:1258`). -/
noncomputable def example2Poly : ℍ[ℝ][X] :=
  Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1

/-- Defining formula for `example2Poly`. -/
theorem example2Poly_def :
    example2Poly = Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1 := (rfl)

/-- Companion polynomial $q_6(x) = (x^3 + x^2 + x + 1)^2$ for `example2Poly` (`main.tex:1269`). -/
theorem example2_companionPoly :
    companionPoly example2Poly = (Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1) ^ 2 := by
  have hreal : example2Poly =
      (Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1 : ℝ[X]).map (algebraMap ℝ ℍ[ℝ]) := by
    simp [example2Poly_def]
  apply Polynomial.map_injective (algebraMap ℝ ℂ) (RingHom.injective (algebraMap ℝ ℂ))
  rw [map_companionPoly_eq_discriminantPoly, hreal, discriminantPoly_def,
    derivedFstConj_def, derivedSndConj_def]
  have hf1 : derivedFst ((Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1 : ℝ[X]).map
      (algebraMap ℝ ℍ[ℝ])) = Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1 := by
    ext n; simp
  have hf2 : derivedSnd ((Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1 : ℝ[X]).map
      (algebraMap ℝ ℍ[ℝ])) = 0 := by
    ext n; simp
  rw [hf1, hf2]
  simp only [map_add, map_one, map_pow, conjCoeffPoly_X, Polynomial.map_add, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_one]
  ring

/-- **Exact quaternionic zero set of Example 2 (`main.tex:1262`)**:
$\mathrm{zeroSet}(x^3 + x^2 + x + 1) = \{-1\} \cup [\mathbf{i}]$. -/
theorem example2_zeroSet :
    zeroSet example2Poly = {(-1 : ℍ[ℝ])} ∪ conjClass quatI := by
  let q : ℝ[X] := Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1
  have hq : example2Poly = q.map (algebraMap ℝ ℍ[ℝ]) := by
    simp [example2Poly_def, q]
  have hq_ne : q ≠ 0 := by
    intro h0; have h1 := congrArg (fun f : ℝ[X] ↦ f.coeff 0) h0; simp [q] at h1
  rw [hq, corollary3a_zeroSet_map_algebraMap_real hq_ne
    (ξ := fun _ : Fin 1 ↦ (-1 : ℝ)) (ζ := fun _ : Fin 1 ↦ Complex.I)
    (fun _ ↦ by simp) ?_]
  · ext x; simp [ofComplex_I]
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_range, Fin.exists_fin_one,
    Complex.ofReal_neg, Complex.ofReal_one, Complex.star_def, Complex.conj_I]
  have hfac : q.map (algebraMap ℝ ℂ) =
      (Polynomial.X + 1) * (Polynomial.X - Polynomial.C Complex.I) *
        (Polynomial.X + Polynomial.C Complex.I) := by
    simp only [q, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
    calc Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1
        = (Polynomial.X + 1) * (Polynomial.X ^ 2 -
            Polynomial.C (Complex.I * Complex.I)) := by
          rw [Complex.I_mul_I, map_neg, map_one]; ring
      _ = (Polynomial.X + 1) * (Polynomial.X - Polynomial.C Complex.I) *
            (Polynomial.X + Polynomial.C Complex.I) := by
          simp only [map_mul]; ring
  rw [hfac]
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_C, mul_eq_zero, add_eq_zero_iff_eq_neg, sub_eq_zero]
  tauto

/-! ### 3. Example 3: `z^6 + j z^5 + i z^4 - z^2 - j z - i = 0` (Janovská–Opfer Example 3.8) -/

/-- The simple quaternionic polynomial
$p_3(z) = z^6 + \mathbf{j}z^5 + \mathbf{i}z^4 - z^2 - \mathbf{j}z - \mathbf{i}$ from Section 4,
Example 3 (`main.tex:1298-1299`, Example 3.8 of Janovská–Opfer). -/
noncomputable def example3Poly : ℍ[ℝ][X] :=
  Polynomial.X ^ 6 + Polynomial.C quatJ * Polynomial.X ^ 5 +
    Polynomial.C quatI * Polynomial.X ^ 4 - Polynomial.X ^ 2 -
    Polynomial.C quatJ * Polynomial.X - Polynomial.C quatI

/-- Defining formula for `example3Poly`. -/
theorem example3Poly_def :
    example3Poly = Polynomial.X ^ 6 + Polynomial.C quatJ * Polynomial.X ^ 5 +
      Polynomial.C quatI * Polynomial.X ^ 4 - Polynomial.X ^ 2 -
      Polynomial.C quatJ * Polynomial.X - Polynomial.C quatI := (rfl)

/-- Constant-term normalization $\mathbf{i} p_3(z) = \mathbf{i}z^6 + \mathbf{k}z^5 - z^4 -
\mathbf{i}z^2 - \mathbf{k}z + 1$ (`main.tex:1303-1304`). -/
theorem example3_left_mul_I :
    Polynomial.C quatI * example3Poly =
      Polynomial.C quatI * Polynomial.X ^ 6 + Polynomial.C quatK * Polynomial.X ^ 5 -
        Polynomial.X ^ 4 - Polynomial.C quatI * Polynomial.X ^ 2 -
        Polynomial.C quatK * Polynomial.X + 1 := by
  rw [example3Poly_def]
  simp only [mul_sub, mul_add, ← mul_assoc, ← Polynomial.C_mul, quatI_mul_quatI, quatI_mul_quatJ,
    map_neg, map_one, neg_mul, one_mul, sub_neg_eq_add, ← sub_eq_add_neg]

/-- Coprime derived decomposition of $\mathbf{i}p_3(t)$ with $g(t) = t^4 - 1$,
$g_1(t) = \mathbf{i}t^2 - 1$, $g_2(t) = \mathbf{i}t$, and $\tilde{g}(t) = t^4 + t^2 + 1$
(`main.tex:1307-1309`). -/
theorem example3_coprime_decomp :
    let g : ℂ[X] := Polynomial.X ^ 4 - 1
    let g₁ : ℂ[X] := Polynomial.C Complex.I * Polynomial.X ^ 2 - 1
    let g₂ : ℂ[X] := Polynomial.C Complex.I * Polynomial.X
    IsCoprime g₁ g₂ ∧ derivedFst (Polynomial.C quatI * example3Poly) = g * g₁ ∧
      derivedSnd (Polynomial.C quatI * example3Poly) = g * g₂ ∧
      reducedDiscriminant g₁ g₂ = Polynomial.X ^ 4 + Polynomial.X ^ 2 + 1 := by
  intro g g₁ g₂
  have hf₁ : derivedFst (Polynomial.C quatI * example3Poly) =
      Polynomial.C Complex.I * Polynomial.X ^ 6 - Polynomial.X ^ 4 -
        Polynomial.C Complex.I * Polynomial.X ^ 2 + 1 := by
    rw [example3_left_mul_I]
    simp [derivedFst_C_mul, derivedSndConj_def]
  have hf₂ : derivedSnd (Polynomial.C quatI * example3Poly) =
      Polynomial.C Complex.I * Polynomial.X ^ 5 - Polynomial.C Complex.I * Polynomial.X := by
    rw [example3_left_mul_I]
    simp [derivedSnd_C_mul, derivedFstConj_def]
  refine ⟨⟨-1, Polynomial.X, ?_⟩, ?_, ?_, ?_⟩
  · dsimp only [g₁, g₂]; ring
  · rw [hf₁]; dsimp only [g, g₁]; ring
  · rw [hf₂]; dsimp only [g, g₂]; ring
  · rw [reducedDiscriminant_def]; dsimp only [g₁, g₂]
    simp only [map_sub, map_mul, map_pow, conjCoeffPoly_C, conjCoeffPoly_X, map_one,
      Complex.star_def, Complex.conj_I]
    calc (Polynomial.C Complex.I * Polynomial.X ^ 2 - 1) *
            (Polynomial.C (-Complex.I) * Polynomial.X ^ 2 - 1) +
          (Polynomial.C Complex.I * Polynomial.X) * (Polynomial.C (-Complex.I) * Polynomial.X)
        = -Polynomial.C (Complex.I * Complex.I) * Polynomial.X ^ 4 -
            Polynomial.C (Complex.I * Complex.I) * Polynomial.X ^ 2 + 1 := by
          simp only [map_neg, map_mul]; ring
      _ = Polynomial.X ^ 4 + Polynomial.X ^ 2 + 1 := by
          rw [Complex.I_mul_I, map_neg, map_one]; ring

/-- Companion polynomial $q_{12}(x) = (x^4 - 1)(x^2 + 1)(x^6 - 1)$ for `example3Poly`
(`main.tex:1375`). -/
theorem example3_companionPoly :
    companionPoly example3Poly =
      (Polynomial.X ^ 4 - 1) * (Polynomial.X ^ 2 + 1) * (Polynomial.X ^ 6 - 1) := by
  obtain ⟨_, hf₁, hf₂, hred⟩ := example3_coprime_decomp
  apply Polynomial.map_injective (algebraMap ℝ ℂ) (RingHom.injective (algebraMap ℝ ℂ))
  rw [map_companionPoly_eq_discriminantPoly]
  have hdisc := discriminantPoly_C_mul quatI example3Poly
  rw [normSq_quatI, Complex.ofReal_one, map_one, one_mul] at hdisc
  rw [← hdisc, discriminantPoly_eq_mul_reducedDiscriminant hf₁ hf₂, hred]
  simp only [map_sub, map_pow, conjCoeffPoly_X, map_one, Polynomial.map_mul, Polynomial.map_sub,
    Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
  ring

private lemma z4_add_z2_add_one_eval_eq_zero_iff (z : ℂ) :
    ((Polynomial.X ^ 4 + Polynomial.X ^ 2 + 1 : ℂ[X])).eval z = 0 ↔
      z = ⟨1 / 2, Real.sqrt 3 / 2⟩ ∨ z = ⟨1 / 2, -(Real.sqrt 3 / 2)⟩ ∨
        z = ⟨-(1 / 2), Real.sqrt 3 / 2⟩ ∨ z = ⟨-(1 / 2), -(Real.sqrt 3 / 2)⟩ := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq4 : Real.sqrt 3 ^ 4 = 9 := by
    calc Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 := by ring
      _ = 9 := by rw [hsq]; norm_num
  have hfac : ((Polynomial.X ^ 4 + Polynomial.X ^ 2 + 1 : ℂ[X])).eval z =
      (z - ⟨1 / 2, Real.sqrt 3 / 2⟩) *
      (z - ⟨1 / 2, -(Real.sqrt 3 / 2)⟩) *
      (z - ⟨-(1 / 2), Real.sqrt 3 / 2⟩) *
      (z - ⟨-(1 / 2), -(Real.sqrt 3 / 2)⟩) := by
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    have hz4 : z ^ 4 = (z ^ 2) ^ 2 := by ring
    rw [hz4]
    apply Complex.ext <;> simp [sq] <;> ring_nf <;> simp only [hsq, hsq4] <;> ring
  rw [hfac]
  simp only [mul_eq_zero, sub_eq_zero]
  tauto

/-- **Exact quaternionic zero set of Example 3 (`main.tex:1352-1354`)**:
$\mathrm{zeroSet}(z^6 + \mathbf{j}z^5 + \mathbf{i}z^4 - z^2 - \mathbf{j}z - \mathbf{i}) =
\{1, -1, \frac{1}{2} - \frac{1}{2}\mathbf{i} - \frac{1}{2}\mathbf{j} - \frac{1}{2}\mathbf{k},
-\frac{1}{2} + \frac{1}{2}\mathbf{i} - \frac{1}{2}\mathbf{j} - \frac{1}{2}\mathbf{k}\} \cup
[\mathbf{i}]$. -/
theorem example3_zeroSet :
    zeroSet example3Poly =
      {(1 : ℍ[ℝ]), (-1 : ℍ[ℝ]),
        (1 / 2 : ℝ) • 1 - (1 / 2 : ℝ) • quatI - (1 / 2 : ℝ) • quatJ - (1 / 2 : ℝ) • quatK,
        -(1 / 2 : ℝ) • 1 + (1 / 2 : ℝ) • quatI - (1 / 2 : ℝ) • quatJ - (1 / 2 : ℝ) • quatK} ∪
        conjClass quatI := by
  have hi_ne : quatI ≠ 0 := by
    intro h0; have h1 := congrArg QuaternionAlgebra.imI h0; simp [quatI_def] at h1
  rw [← zeroSet_C_mul hi_ne]
  obtain ⟨hg12, hf₁, hf₂, hred⟩ := example3_coprime_decomp
  have hp_ne : Polynomial.C quatI * example3Poly ≠ 0 := by
    intro h0
    have h1 := congrArg (fun q : ℍ[ℝ][X] ↦ q.coeff 0) h0
    rw [example3_left_mul_I] at h1
    simp at h1
  rw [theorem4_zeroSet_canonical hp_ne hg12 hf₁ hf₂, hred]
  set g : ℂ[X] := Polynomial.X ^ 4 - 1
  set g₁ : ℂ[X] := Polynomial.C Complex.I * Polynomial.X ^ 2 - 1
  set g₂ : ℂ[X] := Polynomial.C Complex.I * Polynomial.X
  let η₁ : ℂ := ⟨1 / 2, Real.sqrt 3 / 2⟩
  let η₂ : ℂ := ⟨-(1 / 2), Real.sqrt 3 / 2⟩
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
    calc Real.sqrt 3 ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 := by ring
      _ = 3 * Real.sqrt 3 := by rw [hsq]
  have hspos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hg_eval : ∀ z : ℂ, g.eval z = 0 ↔
      z = 1 ∨ z = -1 ∨ z = Complex.I ∨ z = -Complex.I := by
    intro z
    have hfac : g = (Polynomial.X - 1) * (Polynomial.X + 1) *
        (Polynomial.X - Polynomial.C Complex.I) * (Polynomial.X + Polynomial.C Complex.I) := by
      dsimp only [g]
      calc Polynomial.X ^ 4 - 1
          = (Polynomial.X ^ 2 - 1) * (Polynomial.X ^ 2 -
              Polynomial.C (Complex.I * Complex.I)) := by
            rw [Complex.I_mul_I, map_neg, map_one]; ring
        _ = (Polynomial.X - 1) * (Polynomial.X + 1) *
              (Polynomial.X - Polynomial.C Complex.I) *
              (Polynomial.X + Polynomial.C Complex.I) := by
            simp only [map_mul]; ring
    rw [hfac]
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_C, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]
    tauto
  have hω₁ : reducedRootFormula g₁ g₂ η₁ =
      (1 / 2 : ℝ) • 1 - (1 / 2 : ℝ) • quatI - (1 / 2 : ℝ) • quatJ - (1 / 2 : ℝ) • quatK := by
    rw [reducedRootFormula_def]
    have hg1s : g₁.eval (star η₁) = ⟨Real.sqrt 3 / 2 - 1, -(1 / 2)⟩ := by
      simp only [g₁, η₁, Complex.star_def, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]
      apply Complex.ext <;> simp [sq] <;> nlinarith
    have hg2s : g₂.eval (star η₁) = ⟨Real.sqrt 3 / 2, 1 / 2⟩ := by
      simp only [g₂, η₁, Complex.star_def, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]
      apply Complex.ext <;> simp
    have hn1 : ‖g₁.eval (star η₁)‖ ^ 2 = 2 - Real.sqrt 3 := by
      rw [hg1s, Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith
    have hn2 : ‖g₂.eval (star η₁)‖ ^ 2 = 1 := by
      rw [hg2s, Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith
    have hden : ‖g₁.eval (star η₁)‖ ^ 2 + ‖g₂.eval (star η₁)‖ ^ 2 = 3 - Real.sqrt 3 := by
      linarith
    have hden_ne : (3 : ℝ) - Real.sqrt 3 ≠ 0 := by nlinarith
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, hden, hn1, hn2, hg1s, hg2s,
      inv_smul_eq_iff₀ hden_ne]
    ext <;> simp [η₁, quatI_def, quatJ_def, quatK_def] <;> ring_nf <;> simp only [hsq, hsq3] <;>
      ring
  have hω₂ : reducedRootFormula g₁ g₂ η₂ =
      -(1 / 2 : ℝ) • 1 + (1 / 2 : ℝ) • quatI - (1 / 2 : ℝ) • quatJ - (1 / 2 : ℝ) • quatK := by
    rw [reducedRootFormula_def]
    have hg1s : g₁.eval (star η₂) = ⟨-(Real.sqrt 3 / 2) - 1, -(1 / 2)⟩ := by
      simp only [g₁, η₂, Complex.star_def, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]
      apply Complex.ext <;> simp [sq] <;> nlinarith
    have hg2s : g₂.eval (star η₂) = ⟨Real.sqrt 3 / 2, -(1 / 2)⟩ := by
      simp only [g₂, η₂, Complex.star_def, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]
      apply Complex.ext <;> simp
    have hn1 : ‖g₁.eval (star η₂)‖ ^ 2 = 2 + Real.sqrt 3 := by
      rw [hg1s, Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith
    have hn2 : ‖g₂.eval (star η₂)‖ ^ 2 = 1 := by
      rw [hg2s, Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith
    have hden : ‖g₁.eval (star η₂)‖ ^ 2 + ‖g₂.eval (star η₂)‖ ^ 2 = 3 + Real.sqrt 3 := by
      linarith
    have hden_ne : (3 : ℝ) + Real.sqrt 3 ≠ 0 := by nlinarith
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, hden, hn1, hn2, hg1s, hg2s,
      inv_smul_eq_iff₀ hden_ne]
    ext <;> simp [η₂, quatI_def, quatJ_def, quatK_def] <;> ring_nf <;> simp only [hsq, hsq3] <;>
      ring
  ext x
  simp only [Set.mem_union, Set.mem_image, Set.mem_ofPred_eq, Set.mem_iUnion,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (((⟨t, ht, rfl⟩ | ⟨η, ⟨hηim, hgη, hgs_ne⟩, rfl⟩) | ⟨η, ⟨hηim, hredη, _⟩, rfl⟩) |
      ⟨ζ, ⟨hζim, hgζ, _⟩, hmem⟩)
    · have hg0 : g.eval (t : ℂ) = 0 := by simpa [g] using ht
      rcases (hg_eval (t : ℂ)).mp hg0 with h | h | h | h
      · have ht1 : t = 1 := Complex.ofReal_injective (by simpa using h)
        exact Or.inl (Or.inl (by simp [ht1]))
      · have ht1 : t = -1 := Complex.ofReal_injective (by simpa using h)
        exact Or.inl (Or.inr (Or.inl (by simp [ht1])))
      · exfalso; have him := congrArg Complex.im h; simp at him
      · exfalso; have him := congrArg Complex.im h; simp at him
    · exfalso
      rcases (hg_eval η).mp hgη with rfl | rfl | rfl | rfl
      · simp at hηim
      · simp at hηim
      · exact hgs_ne ((hg_eval (star Complex.I)).mpr (Or.inr (Or.inr (Or.inr (by simp)))))
      · exact hgs_ne ((hg_eval (star (-Complex.I))).mpr (Or.inr (Or.inr (Or.inl (by simp)))))
    · have hred0 : (Polynomial.X ^ 4 + Polynomial.X ^ 2 + 1 : ℂ[X]).eval η = 0 := by
        simpa using hredη
      rcases (z4_add_z2_add_one_eval_eq_zero_iff η).mp hred0 with rfl | h | rfl | h
      · exact Or.inl (Or.inr (Or.inr (Or.inl hω₁)))
      · subst h; simp at hηim; linarith
      · exact Or.inl (Or.inr (Or.inr (Or.inr hω₂)))
      · subst h; simp at hηim; linarith
    · rcases (hg_eval ζ).mp hgζ with rfl | rfl | rfl | rfl
      · simp at hζim
      · simp at hζim
      · exact Or.inr (by simpa [ofComplex_I] using hmem)
      · exfalso; simp at hζim; linarith
  · rintro ((rfl | rfl | rfl | rfl) | hmem)
    · refine Or.inl (Or.inl (Or.inl ⟨1, ?_, by simp⟩))
      simp [g]
    · refine Or.inl (Or.inl (Or.inl ⟨-1, ?_, by simp⟩))
      simpa [g] using (hg_eval (-1)).mpr (Or.inr (Or.inl rfl))
    · refine Or.inl (Or.inr ⟨η₁, ⟨by simp [η₁], ?_, ?_⟩, hω₁⟩)
      · exact (z4_add_z2_add_one_eval_eq_zero_iff η₁).mpr (Or.inl rfl)
      · simp only [ne_eq, hg_eval]
        refine ⟨?_, ?_⟩ <;> rintro (h | h | h | h) <;>
          have him := congrArg Complex.im h <;> simp [η₁] at him <;> nlinarith
    · refine Or.inl (Or.inr ⟨η₂, ⟨by simp [η₂], ?_, ?_⟩, hω₂⟩)
      · exact (z4_add_z2_add_one_eval_eq_zero_iff η₂).mpr (Or.inr (Or.inr (Or.inl rfl)))
      · simp only [ne_eq, hg_eval]
        refine ⟨?_, ?_⟩ <;> rintro (h | h | h | h) <;>
          have him := congrArg Complex.im h <;> simp [η₂] at him <;> nlinarith
    · refine Or.inr ⟨Complex.I, ⟨by simp, ?_, ?_⟩, by simpa [ofComplex_I] using hmem⟩
      · exact (hg_eval Complex.I).mpr (Or.inr (Or.inr (Or.inl rfl)))
      · exact (hg_eval (star Complex.I)).mpr (Or.inr (Or.inr (Or.inr (by simp))))

/-! ### 4. Example 4: `z^{1000} - 2 = 0` -/

/-- The high-degree real-coefficient polynomial $p_4(z) = z^{1000} - 2$ from Section 5,
Example 4 (`main.tex:1597`). -/
noncomputable def example4Poly : ℍ[ℝ][X] :=
  Polynomial.X ^ 1000 - Polynomial.C (2 : ℍ[ℝ])

/-- Defining formula for `example4Poly`. -/
theorem example4Poly_def :
    example4Poly = Polynomial.X ^ 1000 - Polynomial.C (2 : ℍ[ℝ]) := (rfl)

/-- Verification of the typographical slip on `main.tex:1603`: neither $1$ nor $-1$ is a root of
$z^{1000} - 2 = 0$. -/
theorem example4_one_not_root :
    example4Poly.eval 1 ≠ 0 ∧ example4Poly.eval (-1) ≠ 0 := by
  rw [example4Poly_def]
  simp only [Polynomial.eval_sub, Polynomial.eval_X_pow, Polynomial.eval_C, ne_eq]
  norm_num

/-- **Exact quaternionic zero set of Example 4 (`main.tex:1601-1603`)**:
$\mathrm{zeroSet}(z^{1000} - 2) = \{\pm 2^{1/1000}\} \cup
\bigcup_{k = 1}^{499} [2^{1/1000} e^{k\pi\mathbf{i}/500}]$. -/
theorem example4_zeroSet :
    let r : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 1000)
    zeroSet example4Poly =
      {(r : ℍ[ℝ]), (-r : ℍ[ℝ])} ∪
        ⋃ k ∈ Finset.Icc (1 : ℕ) 499,
          conjClass (ofComplex ((r : ℂ) *
            Complex.exp ((k : ℂ) * Real.pi * Complex.I / 500))) := by
  intro r
  let q : ℝ[X] := Polynomial.X ^ 1000 - Polynomial.C (2 : ℝ)
  have hq : example4Poly = q.map (algebraMap ℝ ℍ[ℝ]) := by
    simp [example4Poly_def, q, map_ofNat]
  have hq_ne : q ≠ 0 := by
    intro h0; have h1 := congrArg (fun f : ℝ[X] ↦ f.coeff 0) h0; simp [q] at h1
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr_pow : r ^ 1000 = 2 := by
    dsimp only [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hq_eval : ∀ z : ℂ, (q.map (algebraMap ℝ ℂ)).eval z = 0 ↔
      z = (r : ℂ) ∨ z = (-r : ℂ) ∨
        ∃ k ∈ Finset.Icc (1 : ℕ) 499,
          z = (r : ℂ) * Complex.exp ((k : ℂ) * Real.pi * Complex.I / 500) ∨
          z = star ((r : ℂ) * Complex.exp ((k : ℂ) * Real.pi * Complex.I / 500)) := by
    intro z
    simp only [q, Polynomial.C_ofNat, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_ofNat, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_ofNat, sub_eq_zero]
    have hrC_pow : (r : ℂ) ^ 1000 = 2 := by exact_mod_cast hr_pow
    refine ⟨fun hz ↦ ?_, ?_⟩
    · by_cases hz0 : z = 0
      · rw [hz0, zero_pow (by norm_num)] at hz; norm_num at hz
      · have hnorm_pow : ‖z‖ ^ 1000 = 2 := by
          rw [← norm_pow, hz]; norm_num
        have hnorm_eq : ‖z‖ = r := by
          have h1 : ‖z‖ ^ 1000 = r ^ 1000 := by rw [hnorm_pow, hr_pow]
          exact (pow_left_inj₀ (norm_nonneg z) hr_pos.le (by norm_num)).mp h1
        let u : ℂ := z / (r : ℂ)
        have hu_norm : ‖u‖ = 1 := by
          dsimp only [u]
          rw [norm_div, hnorm_eq, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
            div_self hr_pos.ne']
        have hu_pow : u ^ 1000 = 1 := by
          rw [div_pow, hz, hrC_pow, div_self (by norm_num)]
        have harg_le : -Real.pi < u.arg ∧ u.arg ≤ Real.pi :=
          ⟨Complex.neg_pi_lt_arg u, Complex.arg_le_pi u⟩
        have hexp_u : Complex.exp (u.arg * Complex.I) = u := by
          simpa [hu_norm] using Complex.norm_mul_exp_arg_mul_I u
        have hexp_1000 : Complex.exp (((1000 : ℝ) * u.arg : ℝ) * Complex.I) = 1 := by
          calc Complex.exp (((1000 : ℝ) * u.arg : ℝ) * Complex.I)
              = Complex.exp ((1000 : ℕ) * (u.arg * Complex.I)) := by push_cast; ring_nf
            _ = (Complex.exp (u.arg * Complex.I)) ^ 1000 := by rw [Complex.exp_nat_mul]
            _ = u ^ 1000 := by rw [hexp_u]
            _ = 1 := hu_pow
        obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp (by
          simpa [mul_assoc] using hexp_1000)
        have hm_re : (1000 : ℝ) * u.arg = (m : ℝ) * (2 * Real.pi) := by
          have him := congrArg Complex.im hm
          simpa using him
        have hpi_pos : 0 < Real.pi := Real.pi_pos
        have hm_gt : -500 < m := by
          have : (-500 : ℝ) < (m : ℝ) := by nlinarith [harg_le.1]
          exact_mod_cast this
        have hm_le : m ≤ 500 := by
          have : (m : ℝ) ≤ (500 : ℝ) := by nlinarith [harg_le.2]
          exact_mod_cast this
        have hu_form : u = Complex.exp ((m : ℂ) * Real.pi * Complex.I / 500) := by
          rw [← hexp_u]; congr 1
          have harg_eq : u.arg = (m : ℝ) * Real.pi / 500 := by linarith
          rw [harg_eq]; push_cast; ring
        have hz_form : z = (r : ℂ) * Complex.exp ((m : ℂ) * Real.pi * Complex.I / 500) := by
          dsimp only [u] at hu_form
          rw [← hu_form, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr_pos.ne')]
        by_cases hm0 : m = 0
        · left; rw [hz_form, hm0]; simp
        · by_cases hm500 : m = 500
          · right; left; rw [hz_form, hm500]
            have h500 : ((500 : ℤ) : ℂ) * Real.pi * Complex.I / 500 = Real.pi * Complex.I := by
              push_cast; ring
            rw [h500, Complex.exp_pi_mul_I]; ring
          · right; right
            by_cases hm_pos : 0 < m
            · refine ⟨m.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Or.inl ?_⟩
              have hcast : ((m.toNat : ℕ) : ℂ) = (m : ℂ) := by
                exact_mod_cast Int.toNat_of_nonneg hm_pos.le
              rw [hz_form, hcast]
            · refine ⟨(-m).toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Or.inr ?_⟩
              have hcast : (((-m).toNat : ℕ) : ℂ) = -(m : ℂ) := by
                have h1 : ((-m).toNat : ℤ) = -m := Int.toNat_of_nonneg (by omega)
                exact_mod_cast h1
              rw [hz_form, hcast, Complex.star_def, map_mul, Complex.conj_ofReal,
                ← Complex.exp_conj]
              congr 2
              simp only [map_div₀, map_mul, map_neg, map_intCast, Complex.conj_ofReal,
                Complex.conj_I, map_ofNat]
              ring
    · rintro (rfl | rfl | ⟨k, _, rfl | rfl⟩)
      · exact hrC_pow
      · rw [Even.neg_pow (by decide : Even 1000)]; exact hrC_pow
      · rw [mul_pow, hrC_pow, ← Complex.exp_nat_mul]
        have harg : (1000 : ℕ) * ((k : ℂ) * Real.pi * Complex.I / 500) =
            (k : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
        rw [harg, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
      · rw [← star_pow, mul_pow, hrC_pow, ← Complex.exp_nat_mul]
        have harg : (1000 : ℕ) * ((k : ℂ) * Real.pi * Complex.I / 500) =
            (k : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
        rw [harg, Complex.exp_nat_mul_two_pi_mul_I, mul_one]; simp
  have hq_real_iff : ∀ t : ℝ, q.eval t = 0 ↔ (q.map (algebraMap ℝ ℂ)).eval (t : ℂ) = 0 := by
    intro t
    simp only [q, Polynomial.C_ofNat, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_ofNat, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_ofNat, sub_eq_zero]
    rw [← Complex.ofReal_inj]; push_cast; rfl
  rw [hq, zeroSet_map_algebraMap_real hq_ne]
  ext x
  simp only [Set.mem_union, Set.mem_image, Set.mem_ofPred_eq, Set.mem_iUnion,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (⟨t, ht, rfl⟩ | ⟨η, ⟨hηim, hqη⟩, hmem⟩)
    · rcases (hq_eval (t : ℂ)).mp ((hq_real_iff t).mp ht) with h | h | ⟨k, _, h | h⟩
      · left; left; congr 1; exact Complex.ofReal_injective h
      · have hneg : (t : ℂ) = ((-r : ℝ) : ℂ) := by simpa using h
        have ht_eq : t = -r := Complex.ofReal_injective hneg
        exact Or.inl (Or.inr (by simp [ht_eq]))
      · exfalso
        have him : 0 = r * Real.sin ((k : ℝ) * Real.pi / 500) := by
          simpa [Complex.exp_im] using congrArg Complex.im h
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp ‹_›).1
        have hk2 : (k : ℝ) ≤ 499 := by exact_mod_cast (Finset.mem_Icc.mp ‹_›).2
        have hpos : 0 < Real.sin ((k : ℝ) * Real.pi / 500) :=
          Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
        nlinarith
      · exfalso
        have him : 0 = -(r * Real.sin ((k : ℝ) * Real.pi / 500)) := by
          simpa [Complex.exp_im] using congrArg Complex.im h
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp ‹_›).1
        have hk2 : (k : ℝ) ≤ 499 := by exact_mod_cast (Finset.mem_Icc.mp ‹_›).2
        have hpos : 0 < Real.sin ((k : ℝ) * Real.pi / 500) :=
          Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
        nlinarith
    · rcases (hq_eval η).mp hqη with rfl | rfl | ⟨k, hk, rfl | rfl⟩
      · simp at hηim
      · simp at hηim
      · exact Or.inr ⟨k, hk, hmem⟩
      · refine Or.inr ⟨k, hk, ?_⟩
        rwa [conjClass_ofComplex_star] at hmem
  · rintro ((rfl | rfl) | ⟨k, hk, hmem⟩)
    · exact Or.inl ⟨r, (hq_real_iff r).mpr ((hq_eval (r : ℂ)).mpr (Or.inl rfl)), rfl⟩
    · refine Or.inl ⟨-r, (hq_real_iff (-r)).mpr
        ((hq_eval ((-r : ℝ) : ℂ)).mpr (Or.inr (Or.inl (by simp)))), ?_⟩
      simp
    · refine Or.inr ⟨(r : ℂ) * Complex.exp ((k : ℂ) * Real.pi * Complex.I / 500), ⟨?_, ?_⟩, hmem⟩
      · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
        have hk2 : (k : ℝ) ≤ 499 := by exact_mod_cast (Finset.mem_Icc.mp hk).2
        have hsin : 0 < Real.sin ((k : ℝ) * Real.pi / 500) :=
          Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
        have him : ((r : ℂ) * Complex.exp ((k : ℂ) * Real.pi * Complex.I / 500)).im =
            r * Real.sin ((k : ℝ) * Real.pi / 500) := by
          have hexp_eq : ((k : ℂ) * Real.pi * Complex.I / 500) =
              (((k : ℝ) * Real.pi / 500 : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [hexp_eq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
          ring
        rw [him]; exact mul_ne_zero hr_pos.ne' hsin.ne'
      · exact (hq_eval _).mpr (Or.inr (Or.inr ⟨k, hk, Or.inl rfl⟩))

end Papers.arxiv_1109_2503

end
