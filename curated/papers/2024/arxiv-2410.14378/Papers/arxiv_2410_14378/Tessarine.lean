module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rosa M. Fernández-Alcalá, José D.
   Jiménez-López, Nicolas Le Bihan, Clive Cheong Took, "An Optimal Linear Fusion Estimation
   Algorithm of Reduced Dimension for T-Proper Systems with Multiple Packet Dropouts",
   arXiv:2410.14378 (v1), https://arxiv.org/abs/2410.14378, DOI:
   https://doi.org/10.3390/s23084047. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Multicomplex.Star

/-!
# Tessarine Algebra and Klein Four-Group of Conjugations

This module formalizes Definition 1 and the three tessarine involutions of `arXiv:2410.14378v1`
(Section 2) on the canonical bicomplex carrier `Multicomplex ℝ 2`.

## Main declarations

- `Papers.«arxiv-2410.14378».Tessarine`: canonical tessarine carrier `Multicomplex ℝ 2`.
- `Papers.«arxiv-2410.14378».eta`, `etaPrime`, `etaDoublePrime`, `mkTessarine`, `tessarinePart`,
  `tessarineUnit`: hyper-imaginary basis `{1, η, η', η''}` satisfying Definition 1's multiplication
  table and Euclidean norm identity.
- `Papers.«arxiv-2410.14378».tConj`, `tEta`, `tEtaDoublePrime`, `conjAt`, `kleinMul`: the Klein
  four-group of tessarine conjugations `{id, *, η, η''}` and their action on `projℂ`.

## Source correspondence

Source: `template.tex` (`arXiv:2410.14378v1`).

- Definition 1 (`template.tex:284-294`): `Tessarine`, `eta`, `etaPrime`, `etaDoublePrime`,
  `eta_mul_etaPrime`, `etaPrime_mul_etaDoublePrime`, `etaDoublePrime_mul_eta`, `eta_sq`,
  `etaDoublePrime_sq`, `etaPrime_sq`, `mkTessarine`.
- Conjugations (`template.tex:301-311`): `tConj`, `tEta`, `tEtaDoublePrime`, `conjAt`,
  `conjAt_comp`, `conjAt_involutive`, `conjAt_star`.
-/

@[expose] public section

namespace Papers.arxiv_2410_14378

/-- The four-dimensional commutative tessarine algebra `𝕋`, realized on the canonical bicomplex
carrier `Multicomplex ℝ 2`. -/
abbrev Tessarine : Type := Multicomplex ℝ 2

section BasisAndUnits

/-- First hyper-imaginary tessarine unit `η` (`η ^ 2 = -1`). -/
noncomputable def eta : Tessarine := Multicomplex.unit ℝ 2 0

/-- Third hyper-imaginary tessarine unit `η''` (`η'' ^ 2 = -1`). -/
noncomputable def etaDoublePrime : Tessarine := Multicomplex.unit ℝ 2 1

/-- Second hyper-imaginary (hyperbolic) tessarine unit `η'` (`η' ^ 2 = 1`), realized as
`-prodUnit ℝ 2 univ = -(η * η'')`. -/
noncomputable def etaPrime : Tessarine := -(Multicomplex.prodUnit ℝ 2 Finset.univ)

private lemma univ_fin2_eq : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide

private lemma etaPrime_eq_neg_mul : etaPrime = -(eta * etaDoublePrime) := by
  rw [etaPrime, Multicomplex.prodUnit_def, univ_fin2_eq,
    Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1)]
  rfl

/-- `η ^ 2 = -1`. -/
@[simp]
theorem eta_sq : eta ^ 2 = -1 := Multicomplex.unit_sq 2 0

/-- `η'' ^ 2 = -1`. -/
@[simp]
theorem etaDoublePrime_sq : etaDoublePrime ^ 2 = -1 := Multicomplex.unit_sq 2 1

/-- `η * η = -1`. -/
@[simp]
theorem eta_mul_eta : eta * eta = -1 := Multicomplex.unit_mul_unit 2 0

/-- `η'' * η'' = -1`. -/
@[simp]
theorem etaDoublePrime_mul_etaDoublePrime : etaDoublePrime * etaDoublePrime = -1 :=
  Multicomplex.unit_mul_unit 2 1

/-- `η' ^ 2 = 1`. -/
@[simp]
theorem etaPrime_sq : etaPrime ^ 2 = 1 := by
  rw [etaPrime_eq_neg_mul, neg_sq, mul_pow, eta_sq, etaDoublePrime_sq]
  ring

/-- `η' * η' = 1`. -/
@[simp]
theorem etaPrime_mul_etaPrime : etaPrime * etaPrime = 1 := by
  rw [← sq, etaPrime_sq]

/-- `η * η' = η''`. -/
@[simp]
theorem eta_mul_etaPrime : eta * etaPrime = etaDoublePrime := by
  rw [etaPrime_eq_neg_mul]
  calc
    eta * -(eta * etaDoublePrime) = -(eta * eta) * etaDoublePrime := by ring
    _ = -(-1) * etaDoublePrime := by rw [eta_mul_eta]
    _ = etaDoublePrime := by ring

/-- `η' * η'' = η`. -/
@[simp]
theorem etaPrime_mul_etaDoublePrime : etaPrime * etaDoublePrime = eta := by
  rw [etaPrime_eq_neg_mul]
  calc
    -(eta * etaDoublePrime) * etaDoublePrime = -eta * (etaDoublePrime * etaDoublePrime) := by ring
    _ = -eta * (-1) := by rw [etaDoublePrime_mul_etaDoublePrime]
    _ = eta := by ring

/-- `η'' * η = -η'`. -/
@[simp]
theorem etaDoublePrime_mul_eta : etaDoublePrime * eta = -etaPrime := by
  rw [etaPrime_eq_neg_mul, neg_neg, mul_comm]

/-- `η * η'' = -η'`. -/
@[simp]
theorem eta_mul_etaDoublePrime : eta * etaDoublePrime = -etaPrime := by
  rw [mul_comm, etaDoublePrime_mul_eta]

/-- Real component `x_r` of a tessarine `x`. -/
noncomputable def rePart : Tessarine →ₗ[ℝ] ℝ :=
  (Finsupp.lapply (∅ : Finset (Fin 2))).comp (Multicomplex.standardBasis ℝ 2).repr.toLinearMap

/-- `η`-component `x_η` of a tessarine `x`. -/
noncomputable def etaPart : Tessarine →ₗ[ℝ] ℝ :=
  (Finsupp.lapply ({0} : Finset (Fin 2))).comp (Multicomplex.standardBasis ℝ 2).repr.toLinearMap

/-- `η'`-component `x_{η'}` of a tessarine `x`. -/
noncomputable def etaPrimePart : Tessarine →ₗ[ℝ] ℝ :=
  -((Finsupp.lapply (Finset.univ : Finset (Fin 2))).comp
    (Multicomplex.standardBasis ℝ 2).repr.toLinearMap)

/-- `η''`-component `x_{η''}` of a tessarine `x`. -/
noncomputable def etaDoublePrimePart : Tessarine →ₗ[ℝ] ℝ :=
  (Finsupp.lapply ({1} : Finset (Fin 2))).comp (Multicomplex.standardBasis ℝ 2).repr.toLinearMap

/-- Indexed family of the four real-component projections `(r, η, η', η'')`. -/
noncomputable def tessarinePart : Fin 4 → (Tessarine →ₗ[ℝ] ℝ)
  | 0 => rePart
  | 1 => etaPart
  | 2 => etaPrimePart
  | 3 => etaDoublePrimePart

/-- `tessarinePart 0 = rePart`. -/
@[simp] lemma tessarinePart_zero : tessarinePart 0 = rePart := rfl

/-- `tessarinePart 1 = etaPart`. -/
@[simp] lemma tessarinePart_one : tessarinePart 1 = etaPart := rfl

/-- `tessarinePart 2 = etaPrimePart`. -/
@[simp] lemma tessarinePart_two : tessarinePart 2 = etaPrimePart := rfl

/-- `tessarinePart 3 = etaDoublePrimePart`. -/
@[simp] lemma tessarinePart_three : tessarinePart 3 = etaDoublePrimePart := rfl

/-- Indexed family of the four basis units `(1, η, η', η'')`. -/
noncomputable def tessarineUnit : Fin 4 → Tessarine
  | 0 => 1
  | 1 => eta
  | 2 => etaPrime
  | 3 => etaDoublePrime

/-- `tessarineUnit 0 = 1`. -/
@[simp] lemma tessarineUnit_zero : tessarineUnit 0 = 1 := rfl

/-- `tessarineUnit 1 = eta`. -/
@[simp] lemma tessarineUnit_one : tessarineUnit 1 = eta := rfl

/-- `tessarineUnit 2 = etaPrime`. -/
@[simp] lemma tessarineUnit_two : tessarineUnit 2 = etaPrime := rfl

/-- `tessarineUnit 3 = etaDoublePrime`. -/
@[simp] lemma tessarineUnit_three : tessarineUnit 3 = etaDoublePrime := rfl

/-- Constructor `a + b η + c η' + d η''` for a tessarine from its four real components. -/
noncomputable def mkTessarine (a b c d : ℝ) : Tessarine :=
  a • (1 : Tessarine) + b • eta + c • etaPrime + d • etaDoublePrime

/-- Unfolding lemma for `mkTessarine`. -/
theorem mkTessarine_def (a b c d : ℝ) :
    mkTessarine a b c d = a • (1 : Tessarine) + b • eta + c • etaPrime + d • etaDoublePrime :=
  rfl

/-- Component representation of each basis unit `tessarineUnit b`. -/
theorem tessarineUnit_eq_mkTessarine (b : Fin 4) :
    tessarineUnit b = match b.val with
      | 0 => mkTessarine 1 0 0 0
      | 1 => mkTessarine 0 1 0 0
      | 2 => mkTessarine 0 0 1 0
      | _ => mkTessarine 0 0 0 1 := by
  fin_cases b <;> simp [tessarineUnit, mkTessarine_def]

private lemma basis_repr_one (s : Finset (Fin 2)) :
    (Multicomplex.standardBasis ℝ 2).repr (1 : Tessarine) s = if ∅ = s then 1 else 0 := by
  rw [← Multicomplex.prodUnit_empty (R := ℝ) 2, ← Multicomplex.standardBasis_apply,
    Module.Basis.repr_self, Finsupp.single_apply]

private lemma basis_repr_eta (s : Finset (Fin 2)) :
    (Multicomplex.standardBasis ℝ 2).repr eta s = if ({0} : Finset (Fin 2)) = s then 1 else 0 := by
  rw [eta, ← Multicomplex.prodUnit_singleton (R := ℝ) 2 0, ← Multicomplex.standardBasis_apply,
    Module.Basis.repr_self, Finsupp.single_apply]

private lemma basis_repr_etaDoublePrime (s : Finset (Fin 2)) :
    (Multicomplex.standardBasis ℝ 2).repr etaDoublePrime s =
      if ({1} : Finset (Fin 2)) = s then 1 else 0 := by
  rw [etaDoublePrime, ← Multicomplex.prodUnit_singleton (R := ℝ) 2 1,
    ← Multicomplex.standardBasis_apply, Module.Basis.repr_self, Finsupp.single_apply]

private lemma basis_repr_etaPrime (s : Finset (Fin 2)) :
    (Multicomplex.standardBasis ℝ 2).repr etaPrime s =
      if (Finset.univ : Finset (Fin 2)) = s then -1 else 0 := by
  rw [etaPrime, map_neg, Finsupp.neg_apply, ← Multicomplex.standardBasis_apply,
    Module.Basis.repr_self, Finsupp.single_apply]
  split_ifs <;> simp

/-- Real part of `mkTessarine a b c d`. -/
@[simp]
theorem rePart_mkTessarine (a b c d : ℝ) : rePart (mkTessarine a b c d) = a := by
  have h1 : ({0} : Finset (Fin 2)) ≠ ∅ := by decide
  have h2 : (Finset.univ : Finset (Fin 2)) ≠ ∅ := by decide
  have h3 : ({1} : Finset (Fin 2)) ≠ ∅ := by decide
  simp only [rePart, mkTessarine, LinearMap.comp_apply, Finsupp.lapply_apply,
    LinearEquiv.coe_toLinearMap, map_add, map_smul,
    basis_repr_one, basis_repr_eta, basis_repr_etaPrime, basis_repr_etaDoublePrime,
    smul_eq_mul, h1, h2, h3, ↓reduceIte, mul_one, mul_zero, add_zero]

/-- `η`-part of `mkTessarine a b c d`. -/
@[simp]
theorem etaPart_mkTessarine (a b c d : ℝ) : etaPart (mkTessarine a b c d) = b := by
  have h1 : (∅ : Finset (Fin 2)) ≠ {0} := by decide
  have h2 : (Finset.univ : Finset (Fin 2)) ≠ {0} := by decide
  have h3 : ({1} : Finset (Fin 2)) ≠ {0} := by decide
  simp only [etaPart, mkTessarine, LinearMap.comp_apply, Finsupp.lapply_apply,
    LinearEquiv.coe_toLinearMap, map_add, map_smul,
    basis_repr_one, basis_repr_eta, basis_repr_etaPrime, basis_repr_etaDoublePrime,
    smul_eq_mul, h1, h2, h3, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add]

/-- `η'`-part of `mkTessarine a b c d`. -/
@[simp]
theorem etaPrimePart_mkTessarine (a b c d : ℝ) : etaPrimePart (mkTessarine a b c d) = c := by
  have h1 : (∅ : Finset (Fin 2)) ≠ Finset.univ := by decide
  have h2 : ({0} : Finset (Fin 2)) ≠ Finset.univ := by decide
  have h3 : ({1} : Finset (Fin 2)) ≠ Finset.univ := by decide
  simp only [etaPrimePart, mkTessarine, LinearMap.neg_apply, LinearMap.comp_apply,
    Finsupp.lapply_apply, LinearEquiv.coe_toLinearMap, map_add, map_smul,
    basis_repr_one, basis_repr_eta, basis_repr_etaPrime, basis_repr_etaDoublePrime,
    smul_eq_mul, h1, h2, h3, ↓reduceIte, mul_one, mul_zero,
    neg_zero, add_zero, zero_add, neg_neg]

/-- `η''`-part of `mkTessarine a b c d`. -/
@[simp]
theorem etaDoublePrimePart_mkTessarine (a b c d : ℝ) :
    etaDoublePrimePart (mkTessarine a b c d) = d := by
  have h1 : (∅ : Finset (Fin 2)) ≠ {1} := by decide
  have h2 : ({0} : Finset (Fin 2)) ≠ {1} := by decide
  have h3 : (Finset.univ : Finset (Fin 2)) ≠ {1} := by decide
  simp only [etaDoublePrimePart, mkTessarine, LinearMap.comp_apply, Finsupp.lapply_apply,
    LinearEquiv.coe_toLinearMap, map_add, map_smul,
    basis_repr_one, basis_repr_eta, basis_repr_etaPrime, basis_repr_etaDoublePrime,
    smul_eq_mul, h1, h2, h3, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add]

private lemma sum_finset_fin2 {M : Type*} [AddCommMonoid M] (f : Finset (Fin 2) → M) :
    ∑ s : Finset (Fin 2), f s = f ∅ + f {0} + f {1} + f Finset.univ := by
  have huniv : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, Finset.univ} := by decide
  have h1 : (∅ : Finset (Fin 2)) ∉ ({({0} : Finset (Fin 2)), {1}, Finset.univ} :
      Finset (Finset (Fin 2))) := by decide
  have h2 : ({0} : Finset (Fin 2)) ∉ ({({1} : Finset (Fin 2)), Finset.univ} :
      Finset (Finset (Fin 2))) := by decide
  have h3 : ({1} : Finset (Fin 2)) ∉ ({(Finset.univ : Finset (Fin 2))} :
      Finset (Finset (Fin 2))) := by decide
  rw [huniv, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
    Finset.sum_singleton]
  ac_rfl

/-- Reconstruction of any tessarine `x` from its four real components. -/
theorem mkTessarine_parts (x : Tessarine) :
    mkTessarine (rePart x) (etaPart x) (etaPrimePart x) (etaDoublePrimePart x) = x := by
  have hsum : ∑ s : Finset (Fin 2),
      (Multicomplex.standardBasis ℝ 2).repr x s • Multicomplex.prodUnit ℝ 2 s = x := by
    simpa [Multicomplex.standardBasis_apply] using (Multicomplex.standardBasis ℝ 2).sum_repr x
  rw [sum_finset_fin2, Multicomplex.prodUnit_empty, Multicomplex.prodUnit_singleton,
    Multicomplex.prodUnit_singleton] at hsum
  calc
    mkTessarine (rePart x) (etaPart x) (etaPrimePart x) (etaDoublePrimePart x)
      = (Multicomplex.standardBasis ℝ 2).repr x ∅ • (1 : Tessarine) +
          (Multicomplex.standardBasis ℝ 2).repr x {0} • Multicomplex.unit ℝ 2 0 +
          (Multicomplex.standardBasis ℝ 2).repr x {1} • Multicomplex.unit ℝ 2 1 +
          (Multicomplex.standardBasis ℝ 2).repr x Finset.univ •
            Multicomplex.prodUnit ℝ 2 Finset.univ := by
        simp only [mkTessarine_def, rePart, etaPart, etaPrimePart, etaDoublePrimePart,
          eta, etaPrime, etaDoublePrime, LinearMap.neg_apply, LinearMap.comp_apply,
          Finsupp.lapply_apply, LinearEquiv.coe_toLinearMap, neg_smul, smul_neg, neg_neg]
        abel
    _ = x := hsum

/-- Extensionality for tessarines via their four real parts `(r, η, η', η'')`. -/
theorem tessarine_ext {x y : Tessarine}
    (hr : rePart x = rePart y) (hη : etaPart x = etaPart y)
    (hη' : etaPrimePart x = etaPrimePart y) (hη'' : etaDoublePrimePart x = etaDoublePrimePart y) :
    x = y := by
  rw [← mkTessarine_parts x, ← mkTessarine_parts y, hr, hη, hη', hη'']

/-- Expansion of `x : Tessarine` as `∑ ν : Fin 4, tessarinePart ν x • tessarineUnit ν`. -/
theorem sum_tessarinePart_smul_unit (x : Tessarine) :
    ∑ ν : Fin 4, tessarinePart ν x • tessarineUnit ν = x := by
  rw [Fin.sum_univ_four]
  simpa [tessarinePart, tessarineUnit, mkTessarine_def] using mkTessarine_parts x

/-- Squared Euclidean norm of a tessarine equals the sum of squares of its four components. -/
theorem norm_sq_tessarine (x : Tessarine) :
    ‖x‖ ^ 2 = ∑ ν : Fin 4, (tessarinePart ν x) ^ 2 := by
  rw [Multicomplex.norm_sq_eq_sum_standardBasis, sum_finset_fin2, Fin.sum_univ_four]
  simp only [tessarinePart, rePart, etaPart, etaPrimePart, etaDoublePrimePart,
    LinearMap.neg_apply, LinearMap.comp_apply, Finsupp.lapply_apply,
    LinearEquiv.coe_toLinearMap, neg_sq]
  ring

/-- Action of `algebraMap ℝ Tessarine` in component form. -/
@[simp]
theorem algebraMap_eq_mkTessarine (r : ℝ) :
    algebraMap ℝ Tessarine r = mkTessarine r 0 0 0 := by
  rw [mkTessarine_def, Algebra.algebraMap_eq_smul_one]
  simp

/-- Real scalar multiplication on `mkTessarine`. -/
theorem smul_mkTessarine (r a b c d : ℝ) :
    r • mkTessarine a b c d = mkTessarine (r * a) (r * b) (r * c) (r * d) := by
  simp only [mkTessarine_def, smul_add, smul_smul]

/-- Explicit `projℂ 1 0` evaluation on `mkTessarine a b c d`. -/
@[simp]
theorem projℂ_zero_mkTessarine (a b c d : ℝ) :
    Multicomplex.projℂ 1 0 (mkTessarine a b c d) = Complex.mk (a - c) (b - d) := by
  have hu0 : Multicomplex.projℂ 1 0 eta = Complex.I := by
    change Multicomplex.projℂ 1 0 (Multicomplex.unit ℝ 2 0) = Complex.I
    have h : Multicomplex.unit ℝ 2 0 = Multicomplex.complexToMulticomplex 1 Complex.I := by
      change Multicomplex.unit ℝ 2 0 =
        Multicomplex.embed (Nat.succ_le_succ (Nat.zero_le 1))
          (Multicomplex.equivComplex.symm Complex.I)
      rw [Multicomplex.equivComplex_symm_I, Multicomplex.embed_unit]
      rfl
    rw [h, Multicomplex.projℂ_complexToMulticomplex]
  have hgam : Multicomplex.canonIdem ℝ 1 0 = Multicomplex.stdGamma ℝ 0 := by
    have h := Multicomplex.canonIdem_succ_inl (R := ℝ) 0 0
    rw [Multicomplex.finTwoPowEquiv_inl_zero, Multicomplex.canonIdem_zero, map_one, one_mul] at h
    exact h
  have hprod : Multicomplex.projℂ 1 0 (eta * etaDoublePrime) = 1 := by
    have h1 : Multicomplex.projℂ 1 0 (Multicomplex.stdGamma ℝ 0) = 1 := by
      rw [← hgam, Multicomplex.projℂ_canonIdem]; simp
    have hdef : Multicomplex.stdGamma ℝ 0 = (2 : ℝ)⁻¹ • (1 + eta * etaDoublePrime) := by
      rw [Multicomplex.stdGamma_def, invOf_eq_inv]; rfl
    rw [hdef, Multicomplex.projℂ_real_smul, map_add, map_one, Complex.real_smul] at h1
    have h2 : (2 : ℂ) * ((↑(2 : ℝ)⁻¹ : ℂ) *
        (1 + Multicomplex.projℂ 1 0 (eta * etaDoublePrime))) = 2 * 1 := congrArg (2 * ·) h1
    have hinv : (2 : ℂ) * (↑(2 : ℝ)⁻¹ : ℂ) = 1 := by norm_num
    rw [← mul_assoc, hinv, one_mul] at h2
    linear_combination h2
  have hu1 : Multicomplex.projℂ 1 0 etaDoublePrime = -Complex.I := by
    rw [map_mul, hu0] at hprod
    have hmul := congrArg (-Complex.I * ·) hprod
    simpa [← mul_assoc] using hmul
  have hup : Multicomplex.projℂ 1 0 etaPrime = -1 := by
    rw [etaPrime_eq_neg_mul, map_neg, hprod]
  simp only [mkTessarine_def, map_add, Multicomplex.projℂ_real_smul, map_one, hu0, hup, hu1]
  apply Complex.ext
  · simp; ring
  · simp; ring

/-- Explicit `projℂ 1 1` evaluation on `mkTessarine a b c d`. -/
@[simp]
theorem projℂ_one_mkTessarine (a b c d : ℝ) :
    Multicomplex.projℂ 1 1 (mkTessarine a b c d) = Complex.mk (a + c) (b + d) := by
  have hu0 : Multicomplex.projℂ 1 1 eta = Complex.I := by
    change Multicomplex.projℂ 1 1 (Multicomplex.unit ℝ 2 0) = Complex.I
    have h : Multicomplex.unit ℝ 2 0 = Multicomplex.complexToMulticomplex 1 Complex.I := by
      change Multicomplex.unit ℝ 2 0 =
        Multicomplex.embed (Nat.succ_le_succ (Nat.zero_le 1))
          (Multicomplex.equivComplex.symm Complex.I)
      rw [Multicomplex.equivComplex_symm_I, Multicomplex.embed_unit]
      rfl
    rw [h, Multicomplex.projℂ_complexToMulticomplex]
  have hgam : Multicomplex.canonIdem ℝ 1 0 = Multicomplex.stdGamma ℝ 0 := by
    have h := Multicomplex.canonIdem_succ_inl (R := ℝ) 0 0
    rw [Multicomplex.finTwoPowEquiv_inl_zero, Multicomplex.canonIdem_zero, map_one, one_mul] at h
    exact h
  have hprod : Multicomplex.projℂ 1 1 (eta * etaDoublePrime) = -1 := by
    have h0 : Multicomplex.projℂ 1 1 (Multicomplex.stdGamma ℝ 0) = 0 := by
      rw [← hgam, Multicomplex.projℂ_canonIdem]; simp
    have hdef : Multicomplex.stdGamma ℝ 0 = (2 : ℝ)⁻¹ • (1 + eta * etaDoublePrime) := by
      rw [Multicomplex.stdGamma_def, invOf_eq_inv]; rfl
    rw [hdef, Multicomplex.projℂ_real_smul, map_add, map_one, Complex.real_smul] at h0
    have h2 : (2 : ℂ) * ((↑(2 : ℝ)⁻¹ : ℂ) *
        (1 + Multicomplex.projℂ 1 1 (eta * etaDoublePrime))) = 2 * 0 := congrArg (2 * ·) h0
    have hinv : (2 : ℂ) * (↑(2 : ℝ)⁻¹ : ℂ) = 1 := by norm_num
    rw [← mul_assoc, hinv, one_mul] at h2
    linear_combination h2
  have hu1 : Multicomplex.projℂ 1 1 etaDoublePrime = Complex.I := by
    rw [map_mul, hu0] at hprod
    have hmul := congrArg (-Complex.I * ·) hprod
    simpa [← mul_assoc] using hmul
  have hup : Multicomplex.projℂ 1 1 etaPrime = 1 := by
    rw [etaPrime_eq_neg_mul, map_neg, hprod, neg_neg]
  simp only [mkTessarine_def, map_add, Multicomplex.projℂ_real_smul, map_one, hu0, hup, hu1]
  apply Complex.ext
  · simp
  · simp

/-- Uniform `projℂ 1 k` evaluation on `mkTessarine a b c d` for any `k : Fin (2 ^ 1)`. -/
theorem projℂ_mkTessarine (k : Fin (2 ^ 1)) (a b c d : ℝ) :
    Multicomplex.projℂ 1 k (mkTessarine a b c d) =
      match k.val with
      | 0 => Complex.mk (a - c) (b - d)
      | _ => Complex.mk (a + c) (b + d) := by
  fin_cases k
  · exact projℂ_zero_mkTessarine a b c d
  · exact projℂ_one_mkTessarine a b c d

end BasisAndUnits

section Conjugations

/-- Primary tessarine conjugate `x* = x_r - η x_η + η' x_{η'} - η'' x_{η''}`, coinciding with
`star` (`Multicomplex.totalConj ℝ 2`). -/
noncomputable def tConj : Tessarine ≃ₐ[ℝ] Tessarine :=
  Multicomplex.totalConj ℝ 2

/-- Second tessarine involution `x^η = x_r + η x_η - η' x_{η'} - η'' x_{η''}`. -/
noncomputable def tEta : Tessarine ≃ₐ[ℝ] Tessarine :=
  Multicomplex.conj ℝ 2 1

/-- Third tessarine involution `x^{η''} = x_r - η x_η - η' x_{η'} + η'' x_{η''}`. -/
noncomputable def tEtaDoublePrime : Tessarine ≃ₐ[ℝ] Tessarine :=
  Multicomplex.conj ℝ 2 0

/-- Indexed family of the four tessarine conjugations `(id, *, η, η'')`. -/
noncomputable def conjAt : Fin 4 → (Tessarine ≃ₐ[ℝ] Tessarine)
  | 0 => AlgEquiv.refl
  | 1 => tConj
  | 2 => tEta
  | 3 => tEtaDoublePrime

/-- `conjAt 0 = AlgEquiv.refl`. -/
@[simp] lemma conjAt_zero : conjAt 0 = AlgEquiv.refl := rfl

/-- `conjAt 1 = tConj`. -/
@[simp] lemma conjAt_one : conjAt 1 = tConj := rfl

/-- `conjAt 2 = tEta`. -/
@[simp] lemma conjAt_two : conjAt 2 = tEta := rfl

/-- `conjAt 3 = tEtaDoublePrime`. -/
@[simp] lemma conjAt_three : conjAt 3 = tEtaDoublePrime := rfl

/-- Klein four-group multiplication table on `Fin 4` indexing `(id, *, η, η'')`. -/
def kleinMul (a b : Fin 4) : Fin 4 :=
  match a.val, b.val with
  | 0, _ => b
  | _, 0 => a
  | 1, 1 => 0
  | 1, 2 => 3
  | 1, 3 => 2
  | 2, 1 => 3
  | 2, 2 => 0
  | 2, 3 => 1
  | 3, 1 => 2
  | 3, 2 => 1
  | _, _ => 0

/-- Unfolding lemma for `kleinMul`. -/
lemma kleinMul_def (a b : Fin 4) :
    kleinMul a b = match a.val, b.val with
      | 0, _ => b
      | _, 0 => a
      | 1, 1 => 0
      | 1, 2 => 3
      | 1, 3 => 2
      | 2, 1 => 3
      | 2, 2 => 0
      | 2, 3 => 1
      | 3, 1 => 2
      | 3, 2 => 1
      | _, _ => 0 := rfl

/-- `tConj` coincides with `star`. -/
@[simp]
theorem tConj_eq_star (x : Tessarine) : tConj x = star x := rfl

/-- Component formula for `tConj` (`x*`). -/
theorem tConj_mkTessarine (a b c d : ℝ) :
    tConj (mkTessarine a b c d) = mkTessarine a (-b) c (-d) := by
  simp only [tConj, mkTessarine_def, map_add, map_smul, map_one, eta, etaDoublePrime,
    etaPrime_eq_neg_mul, map_neg, map_mul, Multicomplex.totalConj_unit]
  simp only [neg_mul, mul_neg, neg_neg, smul_neg, neg_smul]

/-- Component formula for `star` on `mkTessarine`. -/
@[simp]
theorem star_mkTessarine (a b c d : ℝ) :
    star (mkTessarine a b c d) = mkTessarine a (-b) c (-d) :=
  tConj_mkTessarine a b c d

/-- Component formula for `tEta` (`x^η`). -/
@[simp]
theorem tEta_mkTessarine (a b c d : ℝ) :
    tEta (mkTessarine a b c d) = mkTessarine a b (-c) (-d) := by
  have h0 : Multicomplex.conj ℝ 2 1 (Multicomplex.unit ℝ 2 0) = Multicomplex.unit ℝ 2 0 := by
    rw [Multicomplex.conj_unit]; simp
  have h1 : Multicomplex.conj ℝ 2 1 (Multicomplex.unit ℝ 2 1) = -Multicomplex.unit ℝ 2 1 := by
    rw [Multicomplex.conj_unit]; simp
  simp only [tEta, mkTessarine_def, map_add, map_smul, map_one, eta, etaDoublePrime,
    etaPrime_eq_neg_mul, map_neg, map_mul, h0, h1]
  simp only [mul_neg, neg_neg, smul_neg, neg_smul]

/-- Component formula for `tEtaDoublePrime` (`x^{η''}`). -/
@[simp]
theorem tEtaDoublePrime_mkTessarine (a b c d : ℝ) :
    tEtaDoublePrime (mkTessarine a b c d) = mkTessarine a (-b) (-c) d := by
  have h0 : Multicomplex.conj ℝ 2 0 (Multicomplex.unit ℝ 2 0) = -Multicomplex.unit ℝ 2 0 := by
    rw [Multicomplex.conj_unit]; simp
  have h1 : Multicomplex.conj ℝ 2 0 (Multicomplex.unit ℝ 2 1) = Multicomplex.unit ℝ 2 1 := by
    rw [Multicomplex.conj_unit]; simp
  simp only [tEtaDoublePrime, mkTessarine_def, map_add, map_smul, map_one, eta, etaDoublePrime,
    etaPrime_eq_neg_mul, map_neg, map_mul, h0, h1]
  simp only [neg_mul, neg_neg, smul_neg, neg_smul]

/-- Uniform component formula for `conjAt a` on `mkTessarine`. -/
theorem conjAt_mkTessarine (a : Fin 4) (x0 x1 x2 x3 : ℝ) :
    conjAt a (mkTessarine x0 x1 x2 x3) = match a.val with
      | 0 => mkTessarine x0 x1 x2 x3
      | 1 => mkTessarine x0 (-x1) x2 (-x3)
      | 2 => mkTessarine x0 x1 (-x2) (-x3)
      | _ => mkTessarine x0 (-x1) (-x2) x3 := by
  fin_cases a <;> simp [conjAt]

/-- `conjAt` is a group action of the Klein four-group `kleinMul`. -/
theorem conjAt_comp (a b : Fin 4) (x : Tessarine) :
    conjAt a (conjAt b x) = conjAt (kleinMul a b) x := by
  rw [← mkTessarine_parts x]
  fin_cases a <;> fin_cases b <;> simp [conjAt, kleinMul]

/-- Every `conjAt a` is an involution. -/
@[simp]
theorem conjAt_involutive (a : Fin 4) (x : Tessarine) :
    conjAt a (conjAt a x) = x := by
  rw [conjAt_comp]
  fin_cases a <;> simp [kleinMul, conjAt]

/-- Every `conjAt a` commutes with `star`. -/
@[simp]
theorem conjAt_star (a : Fin 4) (x : Tessarine) :
    conjAt a (star x) = star (conjAt a x) := by
  rw [← tConj_eq_star, ← tConj_eq_star]
  change conjAt a (conjAt 1 x) = conjAt 1 (conjAt a x)
  rw [conjAt_comp, conjAt_comp]
  fin_cases a <;> rfl

/-- `conjAt a` is continuous for every `a : Fin 4`. -/
theorem continuous_conjAt (a : Fin 4) : Continuous (conjAt a) := by
  fin_cases a
  · exact continuous_id
  · exact continuous_star
  · exact Multicomplex.continuous_conj 2 1
  · exact Multicomplex.continuous_conj 2 0

/-- `tEta` swaps the two `ℂ`-projections `projℂ 1 0` and `projℂ 1 1`. -/
@[simp]
theorem projℂ_zero_tEta (x : Tessarine) :
    Multicomplex.projℂ 1 0 (tEta x) = Multicomplex.projℂ 1 1 x := by
  rw [← mkTessarine_parts x, tEta_mkTessarine, projℂ_zero_mkTessarine, projℂ_one_mkTessarine]
  apply Complex.ext <;> simp

/-- `tEta` swaps `projℂ 1 1` to `projℂ 1 0`. -/
@[simp]
theorem projℂ_one_tEta (x : Tessarine) :
    Multicomplex.projℂ 1 1 (tEta x) = Multicomplex.projℂ 1 0 x := by
  rw [← mkTessarine_parts x, tEta_mkTessarine, projℂ_one_mkTessarine, projℂ_zero_mkTessarine]
  apply Complex.ext <;> simp <;> ring

/-- `tEtaDoublePrime` swaps and conjugates `projℂ 1 0` to `star (projℂ 1 1 x)`. -/
@[simp]
theorem projℂ_zero_tEtaDoublePrime (x : Tessarine) :
    Multicomplex.projℂ 1 0 (tEtaDoublePrime x) = star (Multicomplex.projℂ 1 1 x) := by
  have h : tEtaDoublePrime x = tConj (tEta x) := by
    change conjAt 3 x = conjAt 1 (conjAt 2 x)
    rw [conjAt_comp]; rfl
  rw [h, tConj_eq_star, Multicomplex.projℂ_star, projℂ_zero_tEta]

/-- `tEtaDoublePrime` swaps and conjugates `projℂ 1 1` to `star (projℂ 1 0 x)`. -/
@[simp]
theorem projℂ_one_tEtaDoublePrime (x : Tessarine) :
    Multicomplex.projℂ 1 1 (tEtaDoublePrime x) = star (Multicomplex.projℂ 1 0 x) := by
  have h : tEtaDoublePrime x = tConj (tEta x) := by
    change conjAt 3 x = conjAt 1 (conjAt 2 x)
    rw [conjAt_comp]; rfl
  rw [h, tConj_eq_star, Multicomplex.projℂ_star, projℂ_one_tEta]

end Conjugations

end Papers.arxiv_2410_14378
