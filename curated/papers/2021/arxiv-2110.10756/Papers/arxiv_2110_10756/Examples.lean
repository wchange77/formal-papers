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

public import Papers.arxiv_2110_10756.Defs
public import Papers.arxiv_2110_10756.MIPTheory
public import Papers.arxiv_2110_10756.VandermondeSchur
public import Papers.arxiv_2110_10756.VanishingSums

import PaperLib.RingTheory.RootsOfUnity.VanishingSum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Elementary

/-!
# Concrete Examples, Algebraic Root Splitting, and Unique Ambiguities

Worked examples and algebraic root-splitting formulation from `arXiv:2110.10756v1` under
standard Lean axioms: SSYT example (`ssyt134Shape`, `ssyt134Example`), real/imaginary Schur
splitting (`schurPolyReal`, `schurPolyImag`), MVS minimality (`isMinimalVanishingSum_omega_prime`,
`nontrivialSixMVS`, `isMinimalVanishingSum_nontrivialSix`), infinite ambiguity families for
`r0134` (`exInfClass1`–`exInfClass3`, formalization notes), and the eight unique ambiguities
(`r0134UniqueTable`).
-/

public section

namespace Papers.arxiv_2110_10756

/-! ### 1. Semistandard Young tableau example -/

/-- Young diagram with row lengths `[4, 3, 1]` for partition `(1, 3, 4)` (array `![1, 4, 6]`). -/
def ssyt134Shape : YoungDiagram := YoungDiagram.ofRowLens [4, 3, 1] (by decide)

/-- Definitional unfolding of `ssyt134Shape`. -/
theorem ssyt134Shape_def : ssyt134Shape = YoungDiagram.ofRowLens [4, 3, 1] (by decide) := by rfl

/-- `ssyt134Shape` coincides with `arrayShape ![1, 4, 6]`. -/
theorem ssyt134Shape_eq_arrayShape : ssyt134Shape = arrayShape (![1, 4, 6] : Fin 3 → ℕ) := by
  refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
  have hmono : Monotone (fun k : Fin 3 ↦ (![1, 4, 6] : Fin 3 → ℕ) k - k.1) :=
    Fin.monotone_iff_le_succ.mpr (by decide)
  rw [ssyt134Shape_def, arrayShape_def]
  rcases lt_or_ge i 3 with hi | hi
  · change (YoungDiagram.ofRowLens [4, 3, 1] (by decide)).rowLen (⟨i, hi⟩ : Fin 3).1 =
      (YoungDiagram.diagramOfArray (![1, 4, 6] : Fin 3 → ℕ)).rowLen (⟨i, hi⟩ : Fin 3).1
    rw [YoungDiagram.rowLen_ofRowLens (w := [4, 3, 1]) (hw := by decide) ⟨i, hi⟩,
      YoungDiagram.rowLen_diagramOfArray_of_monotone hmono ⟨i, hi⟩]
    interval_cases i <;> rfl
  · rw [YoungDiagram.rowLen_diagramOfArray_eq_zero_of_le _ hi,
      YoungDiagram.rowLen_eq_zero_of_colLen_le]
    rw [← YoungDiagram.length_rowLens, YoungDiagram.rowLens_length_ofRowLens (by decide)]
    exact le_trans (by decide) hi

private lemma mem_ssyt134Shape_iff {a b : ℕ} :
    (a, b) ∈ ssyt134Shape ↔ (a = 0 ∧ b < 4) ∨ (a = 1 ∧ b < 3) ∨ (a = 2 ∧ b < 1) := by
  rw [YoungDiagram.mem_iff_lt_rowLen, ssyt134Shape_def]
  rcases a with _ | _ | _ | a
  · simp [YoungDiagram.rowLen_ofRowLens (w := [4, 3, 1]) (hw := by decide) ⟨0, by decide⟩]
  · simp [YoungDiagram.rowLen_ofRowLens (w := [4, 3, 1]) (hw := by decide) ⟨1, by decide⟩]
  · simp [YoungDiagram.rowLen_ofRowLens (w := [4, 3, 1]) (hw := by decide) ⟨2, by decide⟩]
  · have hcol : (YoungDiagram.ofRowLens [4, 3, 1] (by decide)).colLen 0 = 3 := by
      rw [← YoungDiagram.length_rowLens, YoungDiagram.rowLens_length_ofRowLens (by decide)]; decide
    simp [YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega :
      (YoungDiagram.ofRowLens [4, 3, 1] (by decide)).colLen 0 ≤ a + 3)]

private def ssyt134Entry : ℕ → ℕ → ℕ
  | 0, 0 | 0, 1 => 0
  | 0, 2 | 1, 0 => 1
  | 0, 3 | 1, 1 | 1, 2 | 2, 0 => 2
  | _, _ => 0

/-- Bounded SSYT of shape `ssyt134Shape` with rows `[0, 0, 1, 2]`, `[1, 2, 2]`, and `[2]`. -/
def ssyt134Example : TauCeti.BoundedSSYT 3 ssyt134Shape :=
  ⟨{ entry := ssyt134Entry
     row_weak' := fun {a b₁ b₂} hlt hmem ↦ by
       rcases mem_ssyt134Shape_iff.mp hmem with ⟨rfl, hb₂⟩ | ⟨rfl, hb₂⟩ | ⟨rfl, hb₂⟩ <;>
         (interval_cases b₂ <;> interval_cases b₁ <;> decide)
     col_strict' := fun {a₁ a₂ b} hlt hmem ↦ by
       rcases mem_ssyt134Shape_iff.mp hmem with ⟨rfl, _⟩ | ⟨rfl, hb⟩ | ⟨rfl, hb⟩
       · omega
       · interval_cases a₁; interval_cases b <;> decide
       · interval_cases b; interval_cases a₁ <;> decide
     zeros' := fun {a b} hnot ↦ by
       match a, b with
       | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 1 | 1, 2 | 2, 0 =>
         exact absurd (mem_ssyt134Shape_iff.mpr (by omega)) hnot
       | 0, _ + 4 | 1, _ + 3 | 2, _ + 1 | _ + 3, _ => rfl },
   fun {a b} hmem ↦ by
     rcases mem_ssyt134Shape_iff.mp hmem with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;>
       (interval_cases b <;> decide)⟩

/-- The weight vector of `ssyt134Example` is `(2, 2, 4)`. -/
theorem ssyt134Example_weight : (fun m : Fin 3 ↦ ssyt134Example.weight m) = ![2, 2, 4] := by
  have hcells : ssyt134Shape.cells =
      {(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (2, 0)} := by
    ext ⟨a, b⟩; rw [YoungDiagram.mem_cells, mem_ssyt134Shape_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
  funext m; rw [TauCeti.BoundedSSYT.weight_apply, SemistandardYoungTableau.content_apply, hcells]
  fin_cases m <;> decide

/-! ### 2. Algebraic root splitting of complex Schur polynomials -/

/-- Complex polynomial $s_{\boldsymbol{\lambda}}(\mathbf{x} + j \mathbf{y})$ in split real and
imaginary indeterminates. -/
noncomputable def schurPolyComplex (M : ℕ) (r : Fin M → ℕ) : MvPolynomial (Fin M ⊕ Fin M) ℂ :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun m ↦ MvPolynomial.X (Sum.inl m) + MvPolynomial.C Complex.I * MvPolynomial.X (Sum.inr m))
    (TauCeti.diagramSchurPoly M ℂ (arrayShape r))

/-- Definitional unfolding of `schurPolyComplex`. -/
theorem schurPolyComplex_def (M : ℕ) (r : Fin M → ℕ) :
    schurPolyComplex M r = MvPolynomial.eval₂Hom MvPolynomial.C
      (fun m ↦ MvPolynomial.X (Sum.inl m) + MvPolynomial.C Complex.I * MvPolynomial.X (Sum.inr m))
      (TauCeti.diagramSchurPoly M ℂ (arrayShape r)) := by rfl

/-- Real part polynomial $\mathrm{Re}(s_{\boldsymbol{\lambda}}(\mathbf{x} + j \mathbf{y}))$. -/
noncomputable def schurPolyReal (M : ℕ) (r : Fin M → ℕ) : MvPolynomial (Fin M ⊕ Fin M) ℝ :=
  ∑ d ∈ (schurPolyComplex M r).support, MvPolynomial.monomial d ((schurPolyComplex M r).coeff d).re

/-- Definitional unfolding of `schurPolyReal`. -/
theorem schurPolyReal_def (M : ℕ) (r : Fin M → ℕ) :
    schurPolyReal M r = ∑ d ∈ (schurPolyComplex M r).support,
      MvPolynomial.monomial d ((schurPolyComplex M r).coeff d).re := by rfl

/-- Imaginary part polynomial $\mathrm{Im}(s_{\boldsymbol{\lambda}}(\mathbf{x}+j\mathbf{y}))$. -/
noncomputable def schurPolyImag (M : ℕ) (r : Fin M → ℕ) : MvPolynomial (Fin M ⊕ Fin M) ℝ :=
  ∑ d ∈ (schurPolyComplex M r).support, MvPolynomial.monomial d ((schurPolyComplex M r).coeff d).im

/-- Definitional unfolding of `schurPolyImag`. -/
theorem schurPolyImag_def (M : ℕ) (r : Fin M → ℕ) :
    schurPolyImag M r = ∑ d ∈ (schurPolyComplex M r).support,
      MvPolynomial.monomial d ((schurPolyComplex M r).coeff d).im := by rfl

private lemma eval_schurPolyPart (M : ℕ) (r : Fin M → ℕ) (x y : Fin M → ℝ) (part : ℂ →+ ℝ)
    (hpart : ∀ (z : ℂ) (t : ℝ), part (z * (t : ℂ)) = part z * t) :
    MvPolynomial.eval (Sum.elim x y) (∑ d ∈ (schurPolyComplex M r).support,
        MvPolynomial.monomial d (part ((schurPolyComplex M r).coeff d))) =
      part (MvPolynomial.eval (fun m ↦ (x m : ℂ) + Complex.I * (y m : ℂ))
        (TauCeti.diagramSchurPoly M ℂ (arrayShape r))) := by
  have hev : MvPolynomial.eval (fun s ↦ ((Sum.elim x y s : ℝ) : ℂ)) (schurPolyComplex M r) =
      MvPolynomial.eval (fun m ↦ (x m : ℂ) + Complex.I * (y m : ℂ))
        (TauCeti.diagramSchurPoly M ℂ (arrayShape r)) := by
    rw [schurPolyComplex_def, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval_eval₂,
      show (MvPolynomial.eval (fun s ↦ ((Sum.elim x y s : ℝ) : ℂ))).comp MvPolynomial.C =
        RingHom.id ℂ by ext; simp]
    change MvPolynomial.eval₂Hom (RingHom.id ℂ) _ _ = MvPolynomial.eval₂Hom (RingHom.id ℂ) _ _
    congr 2; funext m; simp
  rw [map_sum, ← hev, MvPolynomial.eval_eq', map_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    show (∏ i, ((Sum.elim x y i : ℝ) : ℂ) ^ d i) = ((∏ i, Sum.elim x y i ^ d i : ℝ) : ℂ) by
      push_cast; rfl, hpart]

/-- Evaluation of `schurPolyReal` yields the real part of the complex Schur polynomial. -/
theorem eval_schurPolyReal (M : ℕ) (r : Fin M → ℕ) (x y : Fin M → ℝ) :
    MvPolynomial.eval (Sum.elim x y) (schurPolyReal M r) =
      (MvPolynomial.eval (fun m ↦ (x m : ℂ) + Complex.I * (y m : ℂ))
        (TauCeti.diagramSchurPoly M ℂ (arrayShape r))).re := by
  rw [schurPolyReal_def]
  exact eval_schurPolyPart M r x y Complex.reAddGroupHom fun _ _ ↦ by simp [Complex.mul_re]

/-- Evaluation of `schurPolyImag` yields the imaginary part of the complex Schur polynomial. -/
theorem eval_schurPolyImag (M : ℕ) (r : Fin M → ℕ) (x y : Fin M → ℝ) :
    MvPolynomial.eval (Sum.elim x y) (schurPolyImag M r) =
      (MvPolynomial.eval (fun m ↦ (x m : ℂ) + Complex.I * (y m : ℂ))
        (TauCeti.diagramSchurPoly M ℂ (arrayShape r))).im := by
  rw [schurPolyImag_def]
  exact eval_schurPolyPart M r x y Complex.imAddGroupHom fun _ _ ↦ by simp [Complex.mul_im]

/-- Vanishing of the complex Schur polynomial splits into `schurPolyReal` and `schurPolyImag`. -/
theorem eval_diagramSchurPoly_eq_zero_iff_real_imag (M : ℕ) (r : Fin M → ℕ) (x y : Fin M → ℝ) :
    MvPolynomial.eval (fun m ↦ (x m : ℂ) + Complex.I * (y m : ℂ))
        (TauCeti.diagramSchurPoly M ℂ (arrayShape r)) = 0 ↔
      MvPolynomial.eval (Sum.elim x y) (schurPolyReal M r) = 0 ∧
        MvPolynomial.eval (Sum.elim x y) (schurPolyImag M r) = 0 := by
  rw [eval_schurPolyReal, eval_schurPolyImag, Complex.ext_iff, Complex.zero_re, Complex.zero_im]

/-! ### 3. Minimal vanishing sum primitives -/

/-- For every prime $p$, the full sum of $p$-th roots of unity is a minimal vanishing sum. -/
theorem isMinimalVanishingSum_omega_prime {p : ℕ} (hp : Nat.Prime p) :
    rootsOfUnity.IsMinimalVanishingSum ℂ (fun _ : Fin p ↦ (1 : ℤ)) (fun k ↦ omega p ^ k.1) := by
  classical
  rw [rootsOfUnity.isMinimalVanishingSum_iff]
  refine ⟨⟨⟨0, hp.pos⟩⟩, fun _ ↦ by decide, fun k ↦
    ⟨p, hp.pos, by rw [← pow_mul, mul_comm, pow_mul, omega_pow_eq_one hp.ne_zero, one_pow]⟩,
    by simpa only [Int.cast_one, one_mul] using sum_omega_fin_eq_zero hp.one_lt,
    fun S hSne hSuniv hS0 ↦ ?_⟩
  let e : Fin S.card ≃ S := S.equivFin.symm
  have hle := Nat.le_of_dvd hSne.card_pos
    (rootsOfUnity.dvd_of_sum_eq_zero_prime_pow (R := ℂ) (k := 1) hp
      (fun i ↦ by rw [pow_one, ← pow_mul, mul_comm, pow_mul, omega_pow_eq_one hp.ne_zero, one_pow])
      (by
        rw [e.sum_comp (fun x : S ↦ omega p ^ x.1.1), Finset.sum_coe_sort S (fun x ↦ omega p ^ x.1)]
        simpa only [Int.cast_one, one_mul] using hS0))
  have hlt : S.card < p := by
    simpa [Finset.card_univ, Fintype.card_fin] using
      Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ S, hSuniv⟩)
  omega

/-- Six-term nontrivial minimal vanishing sum `![ω_6, ω_6^5, ω_5, ω_5^2, ω_5^3, ω_5^4]`. -/
noncomputable def nontrivialSixMVS : Fin 6 → ℂ :=
  ![omega 6, omega 6 ^ 5, omega 5, omega 5 ^ 2, omega 5 ^ 3, omega 5 ^ 4]

/-- Definitional unfolding of `nontrivialSixMVS`. -/
theorem nontrivialSixMVS_def :
    nontrivialSixMVS = ![omega 6, omega 6 ^ 5, omega 5, omega 5 ^ 2, omega 5 ^ 3, omega 5 ^ 4] :=
  by rfl

/-- Entrywise evaluation of `nontrivialSixMVS`. -/
@[simp] theorem nontrivialSixMVS_apply (i : Fin 6) : nontrivialSixMVS i =
    (![omega 6, omega 6 ^ 5, omega 5, omega 5 ^ 2, omega 5 ^ 3, omega 5 ^ 4] : Fin 6 → ℂ) i := by
  rfl

private def nontrivialSixExp : Fin 6 → ℕ := ![5, 25, 6, 12, 18, 24]

private lemma nontrivialSixMVS_eq_omega30 (i : Fin 6) :
    nontrivialSixMVS i = omega 30 ^ nontrivialSixExp i := by
  have h6 : omega 30 ^ 5 = omega 6 := by
    rw [omega_apply, omega_apply, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have h5 : omega 30 ^ 6 = omega 5 := by
    rw [omega_apply, omega_apply, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  fin_cases i
  · exact h6.symm
  · change omega 6 ^ 5 = omega 30 ^ 25; rw [← h6, ← pow_mul]
  · exact h5.symm
  · change omega 5 ^ 2 = omega 30 ^ 12; rw [← h5, ← pow_mul]
  · change omega 5 ^ 3 = omega 30 ^ 18; rw [← h5, ← pow_mul]
  · change omega 5 ^ 4 = omega 30 ^ 24; rw [← h5, ← pow_mul]

private lemma omega30_pow_eq_iff {a b : ℕ} : omega 30 ^ a = omega 30 ^ b ↔ a % 30 = b % 30 := by
  have hmod : ∀ n : ℕ, omega 30 ^ n = omega 30 ^ (n % 30) := fun n ↦ by
    conv_lhs => rw [← Nat.div_add_mod n 30]
    rw [pow_add, pow_mul, omega_pow_eq_one (by decide), one_pow, one_mul]
  rw [hmod a, hmod b]
  have hp := isPrimitiveRoot_omega (m := 30) (by decide)
  exact ⟨fun h ↦ hp.pow_inj (Nat.mod_lt a (by decide)) (Nat.mod_lt b (by decide)) h,
    fun h ↦ by rw [h]⟩

private lemma nontrivialSixMVS_pair_add_ne_zero (a b : Fin 6) :
    nontrivialSixMVS a + nontrivialSixMVS b ≠ 0 := by
  have h15 : omega 30 ^ 15 = -1 := by
    rw [omega_apply, ← Complex.exp_nat_mul,
      show ((15 : ℕ) : ℂ) * (Complex.I * (2 * ↑Real.pi / (30 : ℕ))) = ↑Real.pi * Complex.I by
        push_cast; ring, Complex.exp_pi_mul_I]
  rw [nontrivialSixMVS_eq_omega30 a, nontrivialSixMVS_eq_omega30 b]; intro h
  exact (by decide : ∀ x y : Fin 6, nontrivialSixExp x % 30 ≠ (nontrivialSixExp y + 15) % 30) a b
    (omega30_pow_eq_iff.mp (show omega 30 ^ nontrivialSixExp a =
      omega 30 ^ (nontrivialSixExp b + 15) by rw [pow_add, h15, mul_neg_one]; linear_combination h))

private lemma cube_eq_of_sum_three_unit_eq_zero {z₁ z₂ z₃ : ℂ} (h1 : ‖z₁‖ = 1) (h2 : ‖z₂‖ = 1)
    (h3 : ‖z₃‖ = 1) (hsum : z₁ + z₂ + z₃ = 0) : z₁ ^ 3 = z₂ ^ 3 ∧ z₁ ^ 3 = z₃ ^ 3 := by
  have hz1 : z₁ ≠ 0 := fun h ↦ by rw [h, norm_zero] at h1; norm_num at h1
  have hns : ∀ w : ℂ, ‖w‖ = 1 → w.re ^ 2 + w.im ^ 2 = 1 := fun w hw ↦ by
    have h := Complex.normSq_eq_norm_sq w
    rwa [hw, one_pow, Complex.normSq_apply, ← pow_two, ← pow_two] at h
  have hcube : ∀ {a b : ℂ}, ‖a‖ = 1 → ‖b‖ = 1 → z₁ + a + b = 0 → z₁ ^ 3 = a ^ 3 :=
    fun {a b} ha hb hs ↦ by
      let u : ℂ := a / z₁
      have hnsu := hns u (by rw [norm_div, ha, h1, div_one])
      have hnsv := hns (-1 - u) (by
        rw [show -1 - u = b / z₁ by dsimp only [u]; field_simp [hz1]; linear_combination -hs,
          norm_div, hb, h1, div_one])
      simp only [Complex.sub_re, Complex.neg_re, Complex.one_re, Complex.sub_im, Complex.neg_im,
        Complex.one_im, neg_zero, zero_sub] at hnsv
      have hre : u.re = -(1 / 2 : ℝ) := by linarith
      have hquad : u ^ 2 + u + 1 = 0 := Complex.ext
        (by
          simp only [sq, Complex.add_re, Complex.mul_re, Complex.one_re, Complex.zero_re]
          nlinarith)
        (by
          simp only [sq, Complex.add_im, Complex.mul_im, Complex.one_im, Complex.zero_im]
          rw [hre]; ring)
      have hu3 : u ^ 3 = 1 := by linear_combination (u - 1) * hquad
      rw [show a = z₁ * u by dsimp only [u]; field_simp [hz1], mul_pow, hu3, mul_one]
  exact ⟨hcube h2 h3 hsum, hcube h3 h2 (by linear_combination hsum)⟩

/-- `nontrivialSixMVS` is a minimal vanishing sum of roots of unity in $\mathbb{C}$. -/
theorem isMinimalVanishingSum_nontrivialSix :
    rootsOfUnity.IsMinimalVanishingSum ℂ (fun _ : Fin 6 ↦ (1 : ℤ)) nontrivialSixMVS := by
  classical
  have htot : ∑ i : Fin 6, nontrivialSixMVS i = 0 := by
    simpa [Fin.sum_univ_six, nontrivialSixMVS_apply, add_assoc] using eq_nontrivialsum
  have hnorm : ∀ i : Fin 6, ‖nontrivialSixMVS i‖ = 1 := fun i ↦ by
    rw [nontrivialSixMVS_eq_omega30, norm_pow, omega_norm_eq_one, one_pow]
  have hne0 : ∀ i : Fin 6, nontrivialSixMVS i ≠ 0 := fun i h ↦ by
    have := hnorm i; rw [h, norm_zero] at this; norm_num at this
  rw [rootsOfUnity.isMinimalVanishingSum_iff]
  refine ⟨⟨0⟩, fun _ ↦ by decide, fun i ↦ ⟨30, by decide, by
      rw [nontrivialSixMVS_eq_omega30, ← pow_mul, mul_comm, pow_mul,
        omega_pow_eq_one (by decide), one_pow]⟩,
    by simpa only [Int.cast_one, one_mul] using htot, fun S hSne hSuniv hS0 ↦ ?_⟩
  have hS : ∑ i ∈ S, nontrivialSixMVS i = 0 := by simpa only [Int.cast_one, one_mul] using hS0
  have hpos := hSne.card_pos
  have hlt : S.card < 6 := by
    simpa [Finset.card_univ, Fintype.card_fin] using
      Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ S, hSuniv⟩)
  rcases (by omega : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 ∨ S.card = 4 ∨ S.card = 5) with
    h1 | h2 | h3 | h4 | h5
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1; rw [Finset.sum_singleton] at hS; exact hne0 a hS
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h2
    rw [Finset.sum_pair hab] at hS; exact nontrivialSixMVS_pair_add_ne_zero a b hS
  · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp h3
    rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc, ← add_assoc] at hS
    obtain ⟨hc1, hc2⟩ := cube_eq_of_sum_three_unit_eq_zero (hnorm a) (hnorm b) (hnorm c) hS
    rw [nontrivialSixMVS_eq_omega30 a, nontrivialSixMVS_eq_omega30 b, ← pow_mul, ← pow_mul,
      omega30_pow_eq_iff] at hc1
    rw [nontrivialSixMVS_eq_omega30 a, nontrivialSixMVS_eq_omega30 c, ← pow_mul, ← pow_mul,
      omega30_pow_eq_iff] at hc2
    exact (by decide : ∀ i j k : Fin 6, i ≠ j → i ≠ k → j ≠ k →
      (nontrivialSixExp i * 3) % 30 = (nontrivialSixExp j * 3) % 30 →
      (nontrivialSixExp i * 3) % 30 = (nontrivialSixExp k * 3) % 30 → False)
      a b c hab hac hbc hc1 hc2
  · let e : Fin 4 ≃ S := (finCongr h4.symm).trans S.equivFin.symm
    rcases sum_four_unit_eq_zero_splits_pairs (fun k ↦ nontrivialSixMVS (e k).1)
        (fun k ↦ hnorm (e k).1) (by
          rw [e.sum_comp (fun x : S ↦ nontrivialSixMVS x.1), Finset.sum_coe_sort S nontrivialSixMVS]
          exact hS) with ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩
    · exact nontrivialSixMVS_pair_add_ne_zero (e 0).1 (e 1).1 hp
    · exact nontrivialSixMVS_pair_add_ne_zero (e 0).1 (e 2).1 hp
    · exact nontrivialSixMVS_pair_add_ne_zero (e 0).1 (e 3).1 hp
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
      simp only [Finset.card_univ, Fintype.card_fin] at this; omega : (Finset.univ \ S).card = 1)
    have hadd := Finset.sum_sdiff (Finset.subset_univ S) (f := nontrivialSixMVS)
    rw [ha, Finset.sum_singleton, hS, add_zero, htot] at hadd; exact hne0 a hadd

/-! ### 4. Shared helpers for `r0134 = ![0, 1, 3, 4]` -/

/-- Sorted partitions of `6` into parts `≥ 2` and `≠ 4` are `[2, 2, 2]`, `[3, 3]`, and `[6]`. -/
theorem r0134_non14_partitions {l : List ℕ} (hsorted : l.Pairwise (· ≤ ·))
    (hmem : ∀ p ∈ l, 2 ≤ p ∧ p ≠ 4) (hsum : l.sum = 6) :
    l = [2, 2, 2] ∨ l = [3, 3] ∨ l = [6] := by
  match l with
  | [] => simp at hsum
  | [a] =>
    simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
    exact Or.inr (Or.inr (by rw [hsum]))
  | [a, b] =>
    have hab := (List.pairwise_cons.mp hsorted).1 b (by simp)
    have ha := hmem a (by simp); have hb := hmem b (by simp)
    simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
    have h1 : a = 3 := by omega
    have h2 : b = 3 := by omega
    right; left; subst h1 h2; rfl
  | [a, b, c] =>
    have hab := (List.pairwise_cons.mp hsorted).1 b (by simp)
    have hbc := (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).1 c (by simp)
    have ha := hmem a (by simp); have hb := hmem b (by simp); have hc := hmem c (by simp)
    simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
    have h1 : a = 2 := by omega
    have h2 : b = 2 := by omega
    have h3 : c = 2 := by omega
    left; subst h1 h2 h3; rfl
  | a :: b :: c :: d :: tl =>
    have ha := hmem a (by simp); have hb := hmem b (by simp)
    have hc := hmem c (by simp); have hd := hmem d (by simp)
    simp only [List.sum_cons] at hsum; omega

private lemma isMinimalVanishingSum_comp_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : ι' ≃ ι) {ν : ι → ℂ} (h : rootsOfUnity.IsMinimalVanishingSum ℂ (fun _ ↦ (1 : ℤ)) ν) :
    rootsOfUnity.IsMinimalVanishingSum ℂ (fun _ ↦ (1 : ℤ)) (ν ∘ e) := by
  classical
  rw [rootsOfUnity.isMinimalVanishingSum_iff] at h ⊢
  rcases h with ⟨⟨k₀⟩, _, hη, hsum, hsub⟩
  refine ⟨⟨e.symm k₀⟩, fun _ ↦ by decide, fun i ↦ hη (e i),
    (e.sum_comp (fun k : ι ↦ ((1 : ℤ) : ℂ) * ν k)).trans hsum, fun T hTne hTuniv ↦ ?_⟩
  have hTu : T.image e ≠ Finset.univ := fun heq ↦ hTuniv <| Finset.eq_univ_of_forall fun i ↦ by
    obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp (heq.symm ▸ Finset.mem_univ (e i))
    simpa [e.injective hji] using hj
  dsimp only [Function.comp_apply]
  rw [← Finset.sum_image (f := fun k ↦ ((1 : ℤ) : ℂ) * ν k) (fun _ _ _ _ h ↦ e.injective h)]
  exact hsub (T.image e) (hTne.image e) hTu

private lemma r0134_ge : ∀ i : Fin 4, i.1 ≤ r0134 i := fun i ↦ by fin_cases i <;> simp [r0134_apply]
private lemma r0134_sub_mono : Monotone (fun i : Fin 4 ↦ r0134 i - i.1) :=
  Fin.monotone_iff_le_succ.mpr fun i ↦ by fin_cases i <;> simp [r0134_apply]
private def r0134Pairs : Fin 6 → Fin 4 × Fin 4 := ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
private def r0134PairFinsets : Fin 6 → {s : Finset (Fin 4) // s.card = 2} :=
  ![⟨{0, 1}, by decide⟩, ⟨{0, 2}, by decide⟩, ⟨{0, 3}, by decide⟩,
    ⟨{1, 2}, by decide⟩, ⟨{1, 3}, by decide⟩, ⟨{2, 3}, by decide⟩]
private noncomputable def r0134PairExp (Φ : Fin 4 → ℝ) (p : Fin 6) : ℂ :=
  Complex.exp (Complex.I * ↑(Φ (r0134Pairs p).1 + Φ (r0134Pairs p).2))

private lemma r0134_rowLen_le_one : (arrayShape r0134).rowLen 0 ≤ 1 := by
  rw [arrayShape_r0134]
  have h : (YoungDiagram.ofRowLens [1, 1] (by decide)).rowLen 0 = 1 :=
    YoungDiagram.rowLen_ofRowLens ⟨0, by decide⟩
  omega

private noncomputable def r0134SSYTEquiv : Fin 6 ≃ Fin (ssytCard r0134) :=
  let hrow := r0134_rowLen_le_one
  let hcol : (arrayShape r0134).colLen 0 = 2 := by
    rw [arrayShape_r0134, ← YoungDiagram.length_rowLens,
      YoungDiagram.rowLens_length_ofRowLens (by decide)]; decide
  let pairs' : Fin 6 → {s : Finset (Fin 4) // s.card = (arrayShape r0134).colLen 0} :=
    fun p ↦ ⟨(r0134PairFinsets p).1, (r0134PairFinsets p).2.trans hcol.symm⟩
  have hcard : Fintype.card (Fin 6) =
      Fintype.card {s : Finset (Fin 4) // s.card = (arrayShape r0134).colLen 0} := by
    rw [Fintype.card_fin, ← Fintype.card_congr (TauCeti.BoundedSSYT.colFinsetEquiv hrow),
      ← ssytCard_def, ssytCard_r0134]
  have hp_inj : Function.Injective pairs' := fun a b hab ↦ by
    have hval := congrArg Subtype.val hab
    fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hval (by decide)
  (Equiv.ofBijective pairs' ((Fintype.bijective_iff_injective_and_card pairs').mpr
    ⟨hp_inj, hcard⟩) |>.trans (TauCeti.BoundedSSYT.colFinsetEquiv hrow).symm).trans
      (ssytEnum r0134).symm

private lemma r0134_mvDecomp_of_pairExp (Φ : Fin 4 → ℝ)
    (h : IsRotatedMinimalVanishingDecomp (r0134PairExp Φ)) :
    IsRotatedMinimalVanishingDecomp (fun l : Fin (ssytCard r0134) ↦
      Complex.exp (Complex.I * ↑(∑ m : Fin 4, (ssytWeightMatrix r0134 l m : ℝ) * Φ m))) := by
  classical
  have hcomp_eq : (fun l : Fin (ssytCard r0134) ↦
      Complex.exp (Complex.I * ↑(∑ m : Fin 4, (ssytWeightMatrix r0134 l m : ℝ) * Φ m))) ∘
      r0134SSYTEquiv = r0134PairExp Φ := by
    funext p
    have hwt : ∀ m : Fin 4, ssytWeightMatrix r0134 (r0134SSYTEquiv p) m =
        if m ∈ (r0134PairFinsets p).1 then 1 else 0 := fun m ↦ by
      rw [ssytWeightMatrix_apply]; dsimp [r0134SSYTEquiv]
      rw [Equiv.apply_symm_apply,
        DFunLike.congr_fun (TauCeti.BoundedSSYT.weight_eq_sum_single r0134_rowLen_le_one _) m,
        TauCeti.BoundedSSYT.colFinsetEquiv_symm_apply, TauCeti.BoundedSSYT.colFinset_ofColFinset,
        Finsupp.finsetSum_apply]
      simp only [Finsupp.single_apply, Finset.sum_ite_eq']
    have hsum : (∑ m : Fin 4, (ssytWeightMatrix r0134 (r0134SSYTEquiv p) m : ℝ) * Φ m) =
        ∑ m ∈ (r0134PairFinsets p).1, Φ m := by
      trans ∑ m : Fin 4, if m ∈ (r0134PairFinsets p).1 then Φ m else 0
      · exact Finset.sum_congr rfl fun m _ ↦ by rw [hwt m]; split_ifs <;> simp
      · rw [← Finset.sum_filter]; exact Finset.sum_congr (by ext m; simp) fun _ _ ↦ rfl
    simp only [Function.comp_apply, hsum, r0134PairExp]
    fin_cases p <;> simp [r0134PairFinsets, r0134Pairs]
  rw [show (fun l : Fin (ssytCard r0134) ↦ Complex.exp (Complex.I *
    ↑(∑ m : Fin 4, (ssytWeightMatrix r0134 l m : ℝ) * Φ m))) = r0134PairExp Φ ∘
      r0134SSYTEquiv.symm by rw [← hcomp_eq]; funext l; simp]
  exact h.comp_equiv r0134SSYTEquiv.symm

private lemma r0134_eval_schur_zero (Φ : Fin 4 → ℝ)
    (h : IsRotatedMinimalVanishingDecomp (fun l : Fin (ssytCard r0134) ↦
      Complex.exp (Complex.I * ↑(∑ m : Fin 4, (ssytWeightMatrix r0134 l m : ℝ) * Φ m)))) :
    MvPolynomial.eval (fun m ↦ Complex.exp (Complex.I * ↑(Φ m)))
        (TauCeti.diagramSchurPoly 4 ℂ (arrayShape r0134)) = 0 := by
  rw [eval_diagramSchurPoly_cexp]; exact isRotatedMinimalVanishingDecomp_sum_eq_zero h

private lemma r0134_ambigElec_of_schur (Φ : Fin 4 → ℝ)
    (h : MvPolynomial.eval (fun m ↦ Complex.exp (Complex.I * ↑(Φ m)))
        (TauCeti.diagramSchurPoly 4 ℂ (arrayShape r0134)) = 0) :
    IsAmbiguousElec (fun m ↦ (r0134 m : ℝ)) Φ := by
  rw [isAmbiguousElec_square_iff_det_eq_zero, det_steeringMatrix_nat_eq]; rw [arrayShape_def] at h
  exact Matrix.det_genVandermonde_eq_zero_of_eval_diagramSchurPoly_eq_zero r0134_ge r0134_sub_mono h

private lemma exists_ambigDoA_of_elec {M : ℕ} {r : Fin M → ℝ} {Φ : Fin M → ℝ}
    (hdom : ∀ m, Φ m ∈ elecAngleDomain 1) (hmono : StrictMono Φ) (hamb : IsAmbiguousElec r Φ) :
    ∃ Θ : Fin M → ℝ, (∀ m, Θ m ∈ doaAngleDomain 1) ∧ StrictMono Θ ∧
      (∀ m, electricalAngle 1 (Θ m) = Φ m) ∧ IsAmbiguousDoA 1 r Θ := by
  choose Θ hΘ_mem hΘ_eq using fun m ↦
    (electricalAngle_bijOn (by norm_num : (0 : ℝ) < 1) le_rfl).surjOn (hdom m)
  have hΘ_mono : StrictMono Θ := fun a b hab ↦ by
    have hlt : electricalAngle 1 (Θ a) < electricalAngle 1 (Θ b) := by
      rw [hΘ_eq a, hΘ_eq b]; exact hmono hab
    by_contra hle; rw [not_lt] at hle
    have hcos := Real.strictAntiOn_cos.antitoneOn
      (Set.Ico_subset_Icc_self (by simpa [doaAngleDomain_one] using hΘ_mem b))
      (Set.Ico_subset_Icc_self (by simpa [doaAngleDomain_one] using hΘ_mem a)) hle
    simp only [electricalAngle_apply, mul_one] at hlt; nlinarith [Real.pi_pos]
  have h' := (isAmbiguousElec_iff _ _).mp hamb
  exact ⟨Θ, hΘ_mem, hΘ_mono, hΘ_eq, (isAmbiguousDoA_iff _ _ _).mpr ⟨h'.1, by
    rw [doaSteeringMatrix_def, show (fun m ↦ electricalAngle 1 (Θ m)) = Φ from funext hΘ_eq]
    exact h'.2⟩⟩

private lemma exists_partition_of_mvDecomp {M : ℕ} {r : Fin M → ℕ} {Φ : Fin M → ℝ}
    (hdecomp : IsRotatedMinimalVanishingDecomp (fun l : Fin (ssytCard r) ↦
      Complex.exp (Complex.I * ↑(∑ m : Fin M, (ssytWeightMatrix r l m : ℝ) * Φ m)))) :
    ∃ (parts : Finset (Finset (Fin (ssytCard r)))) (ζ : Finset (Fin (ssytCard r)) → ℂ)
      (ν : (B : Finset (Fin (ssytCard r))) → B → ℂ),
      (parts : Set (Finset (Fin (ssytCard r)))).PairwiseDisjoint id ∧
      parts.biUnion id = Finset.univ ∧ (∀ B ∈ parts, ‖ζ B‖ = 1) ∧
      (∀ B ∈ parts, rootsOfUnity.IsMinimalVanishingSum ℂ (fun _ ↦ (1 : ℤ)) (ν B)) ∧
      (∀ B ∈ parts, ∀ b : B,
        Complex.exp (Complex.I * ↑(∑ m, (ssytWeightMatrix r b.1 m : ℝ) * Φ m)) = ζ B * ν B b) := by
  classical
  obtain ⟨parts, _, hdisj, hunion, hblocks⟩ := (isRotatedMinimalVanishingDecomp_iff _).mp hdecomp
  choose ζ ν hprop using fun B : Finset (Fin (ssytCard r)) ↦ show ∃ (ζ : ℂ) (ν : B → ℂ),
      B ∈ parts → ‖ζ‖ = 1 ∧ rootsOfUnity.IsMinimalVanishingSum ℂ (fun _ ↦ (1 : ℤ)) ν ∧
        ∀ b : B, Complex.exp (Complex.I * ↑(∑ m, (ssytWeightMatrix r b.1 m : ℝ) * Φ m)) =
          ζ * ν b from by
    by_cases hB : B ∈ parts
    · obtain ⟨ζ, ν, hζ, hmin, hf⟩ := hblocks B hB; exact ⟨ζ, ν, fun _ ↦ ⟨hζ, hmin, hf⟩⟩
    · exact ⟨1, fun _ ↦ 1, fun h ↦ absurd h hB⟩
  exact ⟨parts, ζ, ν, hdisj, hunion, fun B hB ↦ (hprop B hB).1, fun B hB ↦ (hprop B hB).2.1,
    fun B hB ↦ (hprop B hB).2.2⟩

private lemma mipFeasible_of_mvDecomp_dom {M : ℕ} {r : Fin M → ℕ} (Φ : Fin M → ℝ)
    (hfirst : ∀ hM : 0 < M, Φ ⟨0, hM⟩ = -Real.pi * 1) (hmono : StrictMono Φ)
    (hdom : ∀ m, Φ m ∈ elecAngleDomain 1)
    (hdecomp : IsRotatedMinimalVanishingDecomp (fun l : Fin (ssytCard r) ↦
      Complex.exp (Complex.I * ↑(∑ m : Fin M, (ssytWeightMatrix r l m : ℝ) * Φ m)))) :
    MIPFeasible r 1 Φ := by
  obtain ⟨parts, ζ, ν, hdisj, hunion, hζ, hmin, hmatch⟩ := exists_partition_of_mvDecomp hdecomp
  refine doaIsFeasSoluMIP Φ hfirst hmono (fun m ↦ ?_) parts hdisj hunion ζ hζ ν hmin hmatch
  have h := hdom m; rw [elecAngleDomain_one] at h; simpa using Set.Ico_subset_Icc_self h

private lemma mvDecomp_three_pairs_perm {f : Fin 6 → ℂ} (hnorm : ∀ i, ‖f i‖ = 1)
    (perm : Equiv.Perm (Fin 6)) (hs0 : f (perm 0) + f (perm 1) = 0)
    (hs1 : f (perm 2) + f (perm 3) = 0) (hs2 : f (perm 4) + f (perm 5) = 0) :
    IsRotatedMinimalVanishingDecomp f := by
  have hω2 : omega 2 = -1 := by
    rw [omega_apply, show Complex.I * (2 * ↑Real.pi / (2 : ℕ)) = ↑Real.pi * Complex.I by
      push_cast; ring, Complex.exp_pi_mul_I]
  have hcanon : IsRotatedMinimalVanishingDecomp (f ∘ perm) := by
    let g := f ∘ perm
    have hblk : ∀ {a b : Fin 6}, a ≠ b → g a + g b = 0 →
        ∃ (ζ : ℂ) (ν : ({a, b} : Finset (Fin 6)) → ℂ), ‖ζ‖ = 1 ∧
          rootsOfUnity.IsMinimalVanishingSum ℂ (fun _ ↦ (1 : ℤ)) ν ∧
          ∀ i : ({a, b} : Finset (Fin 6)), g i.1 = ζ * ν i := fun {a b} hab hs ↦ by
      let e : ({a, b} : Finset (Fin 6)) ≃ Fin 2 :=
        { toFun := fun i ↦ if i.1 = a then 0 else 1
          invFun := fun k ↦ if k = 0 then ⟨a, by simp⟩ else ⟨b, by simp⟩
          left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext <| by
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · simp
            · simp [Finset.mem_singleton.mp hx', hab.symm]
          right_inv := fun k ↦ by fin_cases k <;> simp [hab.symm] }
      refine ⟨g a, (fun k : Fin 2 ↦ omega 2 ^ k.1) ∘ e, hnorm (perm a),
        isMinimalVanishingSum_comp_equiv e (isMinimalVanishingSum_omega_prime Nat.prime_two),
        fun ⟨x, hx⟩ ↦ ?_⟩
      change g x = g a * omega 2 ^ (if x = a then (0 : Fin 2) else 1).1
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · simp
      · rw [Finset.mem_singleton.mp hx']
        simp only [hab.symm, ↓reduceIte, Fin.val_one, pow_one, hω2]
        linear_combination hs
    refine (isRotatedMinimalVanishingDecomp_iff g).mpr
      ⟨{{0, 1}, {2, 3}, {4, 5}}, by decide, ?_, by decide, fun B hB ↦ ?_⟩
    · intro X hX Y hY hXY
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hX hY
      rcases hX with rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl <;>
        first | exact absurd rfl hXY | decide
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hB
      rcases hB with rfl | rfl | rfl
      · exact hblk (by decide) hs0
      · exact hblk (by decide) hs1
      · exact hblk (by decide) hs2
  rw [show f = (f ∘ perm) ∘ perm.symm by funext i; simp]; exact hcanon.comp_equiv perm.symm

private lemma cexp_pair_cancel {a b : ℝ} (h : a - b = -Real.pi) :
    Complex.exp (Complex.I * ↑a) + Complex.exp (Complex.I * ↑b) = 0 := by
  rw [show a = b + -Real.pi by linarith, Complex.ofReal_add, mul_add, Complex.exp_add,
    show Complex.I * ↑(-Real.pi) = -(↑Real.pi * Complex.I) by push_cast; ring, Complex.exp_neg,
    Complex.exp_pi_mul_I]; ring

/-! ### 5. Infinite ambiguity families for `r0134` and source discrepancies -/

/-- Class 1 infinite ambiguity family $-\pi [1, v, 0, -v]^\top$. -/
noncomputable def exInfClass1 (v : ℝ) : Fin 4 → ℝ := fun m ↦ -Real.pi * (![1, v, 0, -v] m)
/-- Definitional unfolding of `exInfClass1`. -/
theorem exInfClass1_def (v : ℝ) : exInfClass1 v = fun m ↦ -Real.pi * (![1, v, 0, -v] m) := by rfl
/-- Entrywise evaluation of `exInfClass1`. -/
@[simp] theorem exInfClass1_apply (v : ℝ) (m : Fin 4) :
    exInfClass1 v m = -Real.pi * (![1, v, 0, -v] m) := by rfl

/-- For `v ∈ (0, 1)`, every entry of `exInfClass1 v` lies in `elecAngleDomain 1`. -/
theorem exInfClass1_mem_elecAngleDomain {v : ℝ} (hv : v ∈ Set.Ioo (0 : ℝ) 1) (m : Fin 4) :
    exInfClass1 v m ∈ elecAngleDomain 1 := by
  rw [elecAngleDomain_one, Set.mem_Ico]
  fin_cases m
  · simp only [Fin.zero_eta, Fin.isValue, exInfClass1_apply, Matrix.cons_val_zero, mul_one,
      Std.le_refl, neg_lt_self_iff, true_and]
    linarith [Real.pi_pos]
  · simp only [Fin.mk_one, Fin.isValue, exInfClass1_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero, neg_mul, neg_le_neg_iff]
    constructor <;> nlinarith [Real.pi_pos, hv.1, hv.2]
  · simp only [Fin.reduceFinMk, exInfClass1_apply, Fin.isValue, Matrix.cons_val, mul_zero,
      Left.neg_nonpos_iff]
    constructor <;> linarith [Real.pi_pos]
  · simp only [Fin.reduceFinMk, exInfClass1_apply, Fin.isValue, Matrix.cons_val, mul_neg, neg_mul,
      neg_neg]
    constructor <;> nlinarith [Real.pi_pos, hv.1, hv.2]

/-- For `v ∈ (0, 1)`, `exInfClass1 v` is strictly increasing. -/
theorem exInfClass1_strictMono {v : ℝ} (hv : v ∈ Set.Ioo (0 : ℝ) 1) : StrictMono (exInfClass1 v) :=
  Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
    fin_cases i <;> simp [exInfClass1_apply] <;> nlinarith [Real.pi_pos, hv.1, hv.2]

/-- For every `v : ℝ`, `exInfClass1 v` admits a `2 + 2 + 2` rotated minimal vanishing sum. -/
theorem exInfClass1_mvDecomp (v : ℝ) :
    IsRotatedMinimalVanishingDecomp (fun l : Fin (ssytCard r0134) ↦ Complex.exp
      (Complex.I * ↑(∑ m : Fin 4, (ssytWeightMatrix r0134 l m : ℝ) * exInfClass1 v m))) := by
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective (![0, 3, 1, 4, 2, 5] : Fin 6 → Fin 6)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by decide, rfl⟩)
  refine r0134_mvDecomp_of_pairExp (exInfClass1 v) (mvDecomp_three_pairs_perm
    (fun _ ↦ by dsimp [r0134PairExp]; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _)
    σ ?_ ?_ ?_) <;>
    exact cexp_pair_cancel (by simp [σ, r0134Pairs, exInfClass1_apply])

/-- For every `v : ℝ`, `exInfClass1 v` annihilates the Schur polynomial of `r0134`. -/
theorem exInfClass1_eval_schur_eq_zero (v : ℝ) :
    MvPolynomial.eval (fun m ↦ Complex.exp (Complex.I * ↑(exInfClass1 v m)))
        (TauCeti.diagramSchurPoly 4 ℂ (arrayShape r0134)) = 0 :=
  r0134_eval_schur_zero (exInfClass1 v) (exInfClass1_mvDecomp v)

/-- For every `v : ℝ`, `exInfClass1 v` is an ambiguous electrical-angle vector for `r0134`. -/
theorem exInfClass1_isAmbiguousElec (v : ℝ) :
    IsAmbiguousElec (fun m ↦ (r0134 m : ℝ)) (exInfClass1 v) :=
  r0134_ambigElec_of_schur (exInfClass1 v) (exInfClass1_eval_schur_eq_zero v)

/-- For `v ∈ (0, 1)`, `exInfClass1 v` lifts to strictly increasing ambiguous DoAs. -/
theorem exInfClass1_isAmbiguousDoA {v : ℝ} (hv : v ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ Θ : Fin 4 → ℝ, (∀ m, Θ m ∈ doaAngleDomain 1) ∧ StrictMono Θ ∧
      (∀ m, electricalAngle 1 (Θ m) = exInfClass1 v m) ∧
      IsAmbiguousDoA 1 (fun m ↦ (r0134 m : ℝ)) Θ :=
  exists_ambigDoA_of_elec (exInfClass1_mem_elecAngleDomain hv) (exInfClass1_strictMono hv)
    (exInfClass1_isAmbiguousElec v)

/-- For `v ∈ (0, 1)`, `exInfClass1 v` is realized by a full MIP solution for `r0134`. -/
theorem exInfClass1_mipFeasible {v : ℝ} (hv : v ∈ Set.Ioo (0 : ℝ) 1) :
    MIPFeasible r0134 1 (exInfClass1 v) :=
  mipFeasible_of_mvDecomp_dom (exInfClass1 v) (fun _ ↦ by simp [exInfClass1_apply])
    (exInfClass1_strictMono hv) (exInfClass1_mem_elecAngleDomain hv) (exInfClass1_mvDecomp v)

/-- Class 2 infinite ambiguity family $-\pi [1, 1 - v, 1 - 2v, -v]^\top$. -/
noncomputable def exInfClass2 (v : ℝ) : Fin 4 → ℝ :=
  fun m ↦ -Real.pi * (![1, 1 - v, 1 - 2 * v, -v] m)
/-- Definitional unfolding of `exInfClass2`. -/
theorem exInfClass2_def (v : ℝ) :
    exInfClass2 v = fun m ↦ -Real.pi * (![1, 1 - v, 1 - 2 * v, -v] m) := by rfl
/-- Entrywise evaluation of `exInfClass2`. -/
@[simp] theorem exInfClass2_apply (v : ℝ) (m : Fin 4) :
    exInfClass2 v m = -Real.pi * (![1, 1 - v, 1 - 2 * v, -v] m) := by rfl

/-- `exInfClass2 v` is strictly increasing if and only if `0 < v ∧ v < 1`. -/
theorem exInfClass2_strictMono_iff (v : ℝ) : StrictMono (exInfClass2 v) ↔ 0 < v ∧ v < 1 := by
  rw [Fin.strictMono_iff_lt_succ]
  refine ⟨fun h ↦ ?_, fun ⟨hv0, hv1⟩ i ↦ by
    fin_cases i <;> simp [exInfClass2_apply] <;> nlinarith [Real.pi_pos]⟩
  have h01 : exInfClass2 v 0 < exInfClass2 v 1 := h 0
  have h23 : exInfClass2 v 2 < exInfClass2 v 3 := h 2
  simp only [exInfClass2_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    at h01 h23
  exact ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩

/-- For `v ∈ (0, 1)`, every entry of `exInfClass2 v` lies in `elecAngleDomain 1`. -/
theorem exInfClass2_mem_elecAngleDomain {v : ℝ} (hv : v ∈ Set.Ioo (0 : ℝ) 1) (m : Fin 4) :
    exInfClass2 v m ∈ elecAngleDomain 1 := by
  rw [elecAngleDomain_one, Set.mem_Ico]
  fin_cases m
  · simp only [Fin.zero_eta, Fin.isValue, exInfClass2_apply, Matrix.cons_val_zero, mul_one,
      Std.le_refl, neg_lt_self_iff, true_and]
    linarith [Real.pi_pos]
  · simp only [Fin.mk_one, Fin.isValue, exInfClass2_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero, neg_mul, neg_le_neg_iff]
    constructor <;> nlinarith [Real.pi_pos, hv.1, hv.2]
  · simp only [Fin.reduceFinMk, exInfClass2_apply, Fin.isValue, Matrix.cons_val, neg_mul,
      neg_le_neg_iff]
    constructor <;> nlinarith [Real.pi_pos, hv.1, hv.2]
  · simp only [Fin.reduceFinMk, exInfClass2_apply, Fin.isValue, Matrix.cons_val, mul_neg, neg_mul,
      neg_neg]
    constructor <;> nlinarith [Real.pi_pos, hv.1, hv.2]

/-- For every `v : ℝ`, `exInfClass2 v` admits a `2 + 2 + 2` rotated minimal vanishing sum. -/
theorem exInfClass2_mvDecomp (v : ℝ) :
    IsRotatedMinimalVanishingDecomp (fun l : Fin (ssytCard r0134) ↦ Complex.exp
      (Complex.I * ↑(∑ m : Fin 4, (ssytWeightMatrix r0134 l m : ℝ) * exInfClass2 v m))) := by
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective (![0, 2, 1, 4, 3, 5] : Fin 6 → Fin 6)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by decide, rfl⟩)
  refine r0134_mvDecomp_of_pairExp (exInfClass2 v) (mvDecomp_three_pairs_perm
    (fun _ ↦ by dsimp [r0134PairExp]; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _)
    σ ?_ ?_ ?_) <;>
    exact cexp_pair_cancel (by simp [σ, r0134Pairs, exInfClass2_apply]; ring)

/-- For every `v : ℝ`, `exInfClass2 v` annihilates the Schur polynomial of `r0134`. -/
theorem exInfClass2_eval_schur_eq_zero (v : ℝ) :
    MvPolynomial.eval (fun m ↦ Complex.exp (Complex.I * ↑(exInfClass2 v m)))
        (TauCeti.diagramSchurPoly 4 ℂ (arrayShape r0134)) = 0 :=
  r0134_eval_schur_zero (exInfClass2 v) (exInfClass2_mvDecomp v)

/-- For every `v : ℝ`, `exInfClass2 v` is an ambiguous electrical-angle vector for `r0134`. -/
theorem exInfClass2_isAmbiguousElec (v : ℝ) :
    IsAmbiguousElec (fun m ↦ (r0134 m : ℝ)) (exInfClass2 v) :=
  r0134_ambigElec_of_schur (exInfClass2 v) (exInfClass2_eval_schur_eq_zero v)

/-- For `v ∈ (0, 1)`, `exInfClass2 v` lifts to strictly increasing ambiguous DoAs. -/
theorem exInfClass2_isAmbiguousDoA {v : ℝ} (hv : v ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ Θ : Fin 4 → ℝ, (∀ m, Θ m ∈ doaAngleDomain 1) ∧ StrictMono Θ ∧
      (∀ m, electricalAngle 1 (Θ m) = exInfClass2 v m) ∧
      IsAmbiguousDoA 1 (fun m ↦ (r0134 m : ℝ)) Θ :=
  exists_ambigDoA_of_elec (exInfClass2_mem_elecAngleDomain hv)
    ((exInfClass2_strictMono_iff v).mpr hv) (exInfClass2_isAmbiguousElec v)

/-- For `v ∈ (0, 1)`, `exInfClass2 v` is realized by a full MIP solution for `r0134`. -/
theorem exInfClass2_mipFeasible {v : ℝ} (hv : v ∈ Set.Ioo (0 : ℝ) 1) :
    MIPFeasible r0134 1 (exInfClass2 v) :=
  mipFeasible_of_mvDecomp_dom (exInfClass2 v) (fun _ ↦ by simp [exInfClass2_apply])
    ((exInfClass2_strictMono_iff v).mpr hv) (exInfClass2_mem_elecAngleDomain hv)
    (exInfClass2_mvDecomp v)

/-- Class 3 infinite ambiguity family $-\pi [1, 1/3, -1/3, v]^\top$. -/
noncomputable def exInfClass3 (v : ℝ) : Fin 4 → ℝ :=
  fun m ↦ -Real.pi * (![1, 1 / 3, -(1 / 3), v] m)
/-- Definitional unfolding of `exInfClass3`. -/
theorem exInfClass3_def (v : ℝ) :
    exInfClass3 v = fun m ↦ -Real.pi * (![1, 1 / 3, -(1 / 3), v] m) := by rfl
/-- Entrywise evaluation of `exInfClass3`. -/
@[simp] theorem exInfClass3_apply (v : ℝ) (m : Fin 4) :
    exInfClass3 v m = -Real.pi * (![1, 1 / 3, -(1 / 3), v] m) := by rfl

/-- All entries of `exInfClass3 v` lie in `elecAngleDomain 1` iff `v ∈ (-1, 1]`. -/
theorem exInfClass3_mem_elecAngleDomain_iff (v : ℝ) :
    (∀ m : Fin 4, exInfClass3 v m ∈ elecAngleDomain 1) ↔ v ∈ Set.Ioc (-1 : ℝ) 1 := by
  simp only [elecAngleDomain_one, Set.mem_Ico, Set.mem_Ioc]
  refine ⟨fun h ↦ ?_, fun ⟨hv1, hv2⟩ m ↦ ?_⟩
  · have h3 := h 3; simp only [exInfClass3_apply, Matrix.cons_val] at h3
    exact ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  · fin_cases m
    · simp only [Fin.zero_eta, Fin.isValue, exInfClass3_apply, Matrix.cons_val_zero, mul_one,
        Std.le_refl, neg_lt_self_iff, true_and]
      linarith [Real.pi_pos]
    · simp only [Fin.mk_one, Fin.isValue, exInfClass3_apply, one_div, Matrix.cons_val_one,
        Matrix.cons_val_zero, neg_mul, neg_le_neg_iff]
      constructor <;> nlinarith [Real.pi_pos]
    · simp only [Fin.reduceFinMk, exInfClass3_apply, one_div, Fin.isValue, Matrix.cons_val,
        mul_neg, neg_mul, neg_neg]
      constructor <;> nlinarith [Real.pi_pos]
    · simp only [Fin.reduceFinMk, exInfClass3_apply, Fin.isValue, Matrix.cons_val, neg_mul,
        neg_le_neg_iff]
      constructor <;> nlinarith [Real.pi_pos]

private def tripleBlockEquiv {a b c : Fin 6} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset (Fin 6)) ≃ Fin 3 :=
  { toFun := fun i ↦ if i.1 = a then 0 else if i.1 = b then 1 else 2
    invFun := fun k ↦ if k = 0 then ⟨a, by simp⟩ else if k = 1 then ⟨b, by simp⟩ else ⟨c, by simp⟩
    left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext <| by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> simp [hab.symm, hac.symm, hbc.symm]
    right_inv := fun k ↦ by fin_cases k <;> simp [hab.symm, hac.symm, hbc.symm] }

/-- For every `v : ℝ`, `exInfClass3 v` admits a `3 + 3` rotated minimal vanishing sum. -/
theorem exInfClass3_mvDecomp (v : ℝ) :
    IsRotatedMinimalVanishingDecomp (fun l : Fin (ssytCard r0134) ↦ Complex.exp
      (Complex.I * ↑(∑ m : Fin 4, (ssytWeightMatrix r0134 l m : ℝ) * exInfClass3 v m))) := by
  refine r0134_mvDecomp_of_pairExp (exInfClass3 v) ?_
  let B₁ : Finset (Fin 6) := {3, 0, 1}; let B₂ : Finset (Fin 6) := {2, 4, 5}
  let e₁ := tripleBlockEquiv (a := 3) (b := 0) (c := 1) (by decide) (by decide) (by decide)
  let e₂ := tripleBlockEquiv (a := 2) (b := 4) (c := 5) (by decide) (by decide) (by decide)
  refine (isRotatedMinimalVanishingDecomp_iff _).mpr ⟨{B₁, B₂}, by decide, ?_, by decide, ?_⟩
  · simp only [Finset.coe_insert, Finset.coe_singleton, Set.pairwiseDisjoint_insert,
      Set.pairwiseDisjoint_singleton, Set.mem_singleton_iff, id_eq, true_and]
    intro B hB _; rw [hB]; decide
  · intro B hB; rcases Finset.mem_insert.mp hB with rfl | hB'
    · refine ⟨1, (fun k : Fin 3 ↦ omega 3 ^ k.1) ∘ e₁, by simp,
        isMinimalVanishingSum_comp_equiv e₁ (isMinimalVanishingSum_omega_prime Nat.prime_three),
        fun ⟨p, hp⟩ ↦ ?_⟩
      simp only [B₁, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · simp [r0134PairExp, r0134Pairs, exInfClass3_apply, e₁, tripleBlockEquiv]
      · simp only [Function.comp_apply, e₁, tripleBlockEquiv, Equiv.coe_fn_mk, r0134PairExp,
          r0134Pairs, exInfClass3_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul,
          omega_apply, show (0 : Fin 6) ≠ 3 by decide, ↓reduceIte, Fin.val_one, pow_one]
        exact Complex.exp_eq_exp_iff_exists_int.mpr ⟨-1, by push_cast; ring⟩
      · simp only [Function.comp_apply, e₁, tripleBlockEquiv, Equiv.coe_fn_mk, r0134PairExp,
          r0134Pairs, exInfClass3_apply, Matrix.cons_val_zero, Matrix.cons_val, one_mul,
          omega_apply, show (1 : Fin 6) ≠ 3 by decide, show (1 : Fin 6) ≠ 0 by decide, ↓reduceIte,
          Fin.val_two, ← Complex.exp_nat_mul]
        exact Complex.exp_eq_exp_iff_exists_int.mpr ⟨-1, by push_cast; ring⟩
    · rw [Finset.mem_singleton.mp hB']
      refine ⟨Complex.exp (Complex.I * ↑(-Real.pi - Real.pi * v)),
        (fun k : Fin 3 ↦ omega 3 ^ k.1) ∘ e₂,
        by rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _,
        isMinimalVanishingSum_comp_equiv e₂ (isMinimalVanishingSum_omega_prime Nat.prime_three),
        fun ⟨p, hp⟩ ↦ ?_⟩
      simp only [B₂, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · simp only [Function.comp_apply, e₂, tripleBlockEquiv, Equiv.coe_fn_mk, r0134PairExp,
          r0134Pairs, exInfClass3_apply, Matrix.cons_val_zero, Matrix.cons_val, ↓reduceIte,
          Fin.val_zero, pow_zero, mul_one]; congr 1; push_cast; ring
      · simp only [Function.comp_apply, e₂, tripleBlockEquiv, Equiv.coe_fn_mk, r0134PairExp,
          r0134Pairs, exInfClass3_apply, Matrix.cons_val_one, Matrix.cons_val, omega_apply,
          show (4 : Fin 6) ≠ 2 by decide, ↓reduceIte, Fin.val_one, pow_one, ← Complex.exp_add]
        congr 1; push_cast; ring
      · simp only [Function.comp_apply, e₂, tripleBlockEquiv, Equiv.coe_fn_mk, r0134PairExp,
          r0134Pairs, exInfClass3_apply, Matrix.cons_val, omega_apply,
          show (5 : Fin 6) ≠ 2 by decide, show (5 : Fin 6) ≠ 4 by decide, ↓reduceIte, Fin.val_two,
          ← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring

/-- For every `v : ℝ`, `exInfClass3 v` annihilates the Schur polynomial of `r0134`. -/
theorem exInfClass3_eval_schur_eq_zero (v : ℝ) :
    MvPolynomial.eval (fun m ↦ Complex.exp (Complex.I * ↑(exInfClass3 v m)))
        (TauCeti.diagramSchurPoly 4 ℂ (arrayShape r0134)) = 0 :=
  r0134_eval_schur_zero (exInfClass3 v) (exInfClass3_mvDecomp v)

/-- For every `v : ℝ`, `exInfClass3 v` is an ambiguous electrical-angle vector for `r0134`. -/
theorem exInfClass3_isAmbiguousElec (v : ℝ) :
    IsAmbiguousElec (fun m ↦ (r0134 m : ℝ)) (exInfClass3 v) :=
  r0134_ambigElec_of_schur (exInfClass3 v) (exInfClass3_eval_schur_eq_zero v)

/-- The `4 × 3` steering matrix on `![-π, -π/3, π/3]` already has rank `< 3`. -/
theorem exInfClass3_prefix_rank_lt :
    (steeringMatrix (fun m ↦ (r0134 m : ℝ)) ![-Real.pi, -Real.pi / 3, Real.pi / 3]).rank < 3 := by
  let Φ₃ : Fin 3 → ℝ := ![-Real.pi, -Real.pi / 3, Real.pi / 3]
  let A := steeringMatrix (fun m ↦ (r0134 m : ℝ)) Φ₃
  let z : Fin 3 → ℂ := fun l ↦ Complex.exp (Complex.I * ↑(Φ₃ l))
  have hz3 : ∀ l : Fin 3, z l ^ 3 = -1 := fun l ↦ by
    dsimp only [z]; rw [← Complex.exp_nat_mul]
    fin_cases l <;> refine (Complex.exp_eq_exp_iff_exists_int.mpr ?_).trans Complex.exp_pi_mul_I
    · exact ⟨-2, by simp [Φ₃]; ring⟩
    · exact ⟨-1, by simp [Φ₃]; ring⟩
    · exact ⟨0, by simp [Φ₃]; ring⟩
  have hA : ∀ m l, A m l = z l ^ r0134 m := fun m l ↦ by
    simp only [A, steeringMatrix_apply, z, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  let c : Fin 3 → ℂ := ![z 1 - z 2, z 2 - z 0, z 0 - z 1]
  have hsum : ∑ l : Fin 3, c l • A.col l = 0 := by
    ext m
    simp only [Finset.sum_apply, Pi.smul_apply, Matrix.col_apply, smul_eq_mul, Pi.zero_apply,
      Fin.sum_univ_three, hA]
    have hz4 : ∀ l : Fin 3, z l ^ 4 = -z l := fun l ↦ by rw [pow_succ, hz3 l]; ring
    fin_cases m
    · simp [r0134_apply, c]
    · simp [r0134_apply, c]; ring
    · simp [r0134_apply, c, hz3 0, hz3 1, hz3 2]
    · change c 0 * z 0 ^ r0134 3 + c 1 * z 1 ^ r0134 3 + c 2 * z 2 ^ r0134 3 = 0
      rw [show r0134 3 = 4 by simp [r0134_apply], hz4 0, hz4 1, hz4 2]; simp [c]; ring
  have hc0 : c 0 ≠ 0 := fun h0 ↦ by
    have him := congrArg Complex.im h0
    simp only [c, Matrix.cons_val_zero, z, Φ₃, Matrix.cons_val_one, Matrix.cons_val,
      Complex.sub_im, Complex.zero_im, mul_comm Complex.I _, Complex.exp_ofReal_mul_I_im,
      neg_div, Real.sin_neg, Real.sin_pi_div_three] at him
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
  refine lt_of_le_of_ne A.rank_le_width fun heq ↦ hc0 (Fintype.linearIndependent_iff.mp ?_ c hsum 0)
  rw [Matrix.rank_eq_finrank_span_cols] at heq
  exact linearIndependent_iff_card_eq_finrank_span.mpr (by rw [Set.finrank, Fintype.card_fin, heq])

/-- `exInfClass3 v` is strictly increasing if and only if `v < -1/3`. -/
theorem exInfClass3_strictMono_iff (v : ℝ) : StrictMono (exInfClass3 v) ↔ v < -(1 / 3 : ℝ) := by
  rw [Fin.strictMono_iff_lt_succ]
  refine ⟨fun h ↦ ?_, fun hv i ↦ by
    fin_cases i <;> simp [exInfClass3_apply] <;> nlinarith [Real.pi_pos]⟩
  have h23 : exInfClass3 v 2 < exInfClass3 v 3 := h 2
  simp only [exInfClass3_apply, Matrix.cons_val] at h23; nlinarith [Real.pi_pos]

/-- `exInfClass3 v` is strictly increasing and inside `elecAngleDomain 1` iff `v ∈ (-1, -1/3)`. -/
theorem exInfClass3_strictMono_and_mem_iff (v : ℝ) :
    (StrictMono (exInfClass3 v) ∧ ∀ m, exInfClass3 v m ∈ elecAngleDomain 1) ↔
      v ∈ Set.Ioo (-1 : ℝ) (-(1 / 3 : ℝ)) := by
  rw [exInfClass3_strictMono_iff, exInfClass3_mem_elecAngleDomain_iff, Set.mem_Ioc, Set.mem_Ioo]
  exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, by linarith⟩⟩

/-- For `v ∈ (-1, -1/3)`, `exInfClass3 v` is strictly ordered and MIP-feasible for `r0134`. -/
theorem exInfClass3_mipFeasible_of_lt {v : ℝ} (hv : v ∈ Set.Ioo (-1 : ℝ) (-(1 / 3 : ℝ))) :
    MIPFeasible r0134 1 (exInfClass3 v) :=
  mipFeasible_of_mvDecomp_dom (exInfClass3 v) (fun _ ↦ by simp [exInfClass3_apply])
    ((exInfClass3_strictMono_iff v).mpr hv.2)
    ((exInfClass3_mem_elecAngleDomain_iff v).mpr ⟨hv.1, by linarith [hv.2]⟩)
    (exInfClass3_mvDecomp v)

/-- For `v ∈ (-1, 1)`, `exInfClass3 v` is injective iff `v ≠ 1/3 ∧ v ≠ -1/3`. -/
theorem exInfClass3_injective_iff {v : ℝ} (hv : v ∈ Set.Ioo (-1 : ℝ) 1) :
    Function.Injective (exInfClass3 v) ↔ v ≠ 1 / 3 ∧ v ≠ -(1 / 3 : ℝ) := by
  refine ⟨fun hinj ↦
    ⟨fun h ↦ absurd (hinj (by simp [exInfClass3_apply, h])) (by decide : (1 : Fin 4) ≠ 3),
     fun h ↦ absurd (hinj (by simp [exInfClass3_apply, h])) (by decide : (2 : Fin 4) ≠ 3)⟩,
    fun ⟨hv1, hv2⟩ a b hab ↦ ?_⟩
  have heq : (![1, 1 / 3, -(1 / 3), v] : Fin 4 → ℝ) a = ![1, 1 / 3, -(1 / 3), v] b :=
    mul_left_cancel₀ (neg_ne_zero.mpr Real.pi_ne_zero) hab
  fin_cases a <;> fin_cases b
  all_goals first
    | rfl
    | exact absurd heq (fun h' ↦ by
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h'
        first
        | exact hv1.symm h' | exact hv1 h' | exact hv2.symm h' | exact hv2 h'
        | linarith [hv.1, hv.2])

/-- At `v = 1/3`, `exInfClass3` has a duplicate angle (`index 1 = index 3`). -/
theorem exInfClass3_collision_third : exInfClass3 (1 / 3) 1 = exInfClass3 (1 / 3) 3 := by
  simp [exInfClass3_apply]

/-- At `v = -1/3`, `exInfClass3` has a duplicate angle (`index 2 = index 3`). -/
theorem exInfClass3_collision_neg_third :
    exInfClass3 (-(1 / 3)) 2 = exInfClass3 (-(1 / 3)) 3 := by simp [exInfClass3_apply]

/-- For `v ∈ (-1, 1) \ {±1/3}`, sorting `exInfClass3 v` yields an MIP solution and four distinct
strictly increasing ambiguous DoAs in `doaAngleDomain 1`. -/
theorem exInfClass3_mipFeasible_sorted {v : ℝ} (hv : v ∈ Set.Ioo (-1 : ℝ) 1)
    (hv1 : v ≠ 1 / 3) (hv2 : v ≠ -(1 / 3 : ℝ)) :
    ∃ τ : Equiv.Perm (Fin 4), StrictMono (exInfClass3 v ∘ τ) ∧
      MIPFeasible r0134 1 (exInfClass3 v ∘ τ) ∧
      ∃ Θ : Fin 4 → ℝ, (∀ m, Θ m ∈ doaAngleDomain 1) ∧ StrictMono Θ ∧
        (∀ m, electricalAngle 1 (Θ m) = (exInfClass3 v ∘ τ) m) ∧
        IsAmbiguousDoA 1 (fun m ↦ (r0134 m : ℝ)) Θ := by
  have hdom : ∀ m, exInfClass3 v m ∈ elecAngleDomain 1 :=
    (exInfClass3_mem_elecAngleDomain_iff v).mpr ⟨hv.1, hv.2.le⟩
  obtain ⟨parts, ζ, ν, hdisj, hunion, hζ, hmin, hmatch⟩ :=
    exists_partition_of_mvDecomp (exInfClass3_mvDecomp v)
  obtain ⟨τ, hmono, hmip⟩ := doaIsFeasSoluMIP_sort (d := 1) (exInfClass3 v)
    ((exInfClass3_injective_iff hv).mpr ⟨hv1, hv2⟩) (fun _ ↦ ⟨0, by simp [exInfClass3_apply]⟩)
    (fun m ↦ by
      have h := hdom m; rw [elecAngleDomain_one] at h; simpa using Set.Ico_subset_Icc_self h)
    parts hdisj hunion ζ hζ ν hmin hmatch
  obtain ⟨X, _, hXΦ⟩ := (mipFeasible_iff r0134 1 (exInfClass3 v ∘ τ)).mp hmip
  exact ⟨τ, hmono, hmip, exists_ambigDoA_of_elec (fun m ↦ hdom (τ m)) hmono
    (by rw [← hXΦ]; exact feasSoluMIP_isAmbiguousElec r0134_ge r0134_sub_mono X)⟩

/-- Source discrepancy: literal `arccos(-π v)` fails `electricalAngle 1 γ = -π v` at `v = 1/2`. -/
theorem not_exInfClass3_arccos_neg_pi_mul_literal :
    (1 / 2 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 ∧
      electricalAngle 1 (Real.arccos (-Real.pi * (1 / 2))) ≠ -Real.pi * (1 / 2) := by
  refine ⟨by norm_num, ?_⟩
  rw [Real.arccos_eq_pi.mpr (by linarith [Real.pi_gt_three]), electricalAngle_apply, Real.cos_pi]
  nlinarith [Real.pi_pos]

/-- Sharp repair: for every `v ∈ (-1, 1)`, `Real.arccos v ∈ doaAngleDomain 1` satisfies
`electricalAngle 1 (Real.arccos v) = -π v`. -/
theorem exInfClass3_arccos_repair {v : ℝ} (hv : v ∈ Set.Ioo (-1 : ℝ) 1) :
    Real.arccos v ∈ doaAngleDomain 1 ∧ electricalAngle 1 (Real.arccos v) = -Real.pi * v := by
  rw [doaAngleDomain_one, Set.mem_Ico, electricalAngle_apply, mul_one,
    Real.cos_arccos hv.1.le hv.2.le]
  exact ⟨⟨Real.arccos_nonneg v, by
    simpa [Real.arccos_neg_one] using Real.arccos_lt_arccos (le_refl (-1 : ℝ)) hv.1 hv.2.le⟩, rfl⟩

/-- Source discrepancy: `v = 2 ∈ (-π, π)` gives `exInfClass3 2 3 = -2π ∉ elecAngleDomain 1`. -/
theorem not_exInfClass3_mem_domain_of_pi_interval :
    (2 : ℝ) ∈ Set.Ioo (-Real.pi) Real.pi ∧ exInfClass3 2 3 ∉ elecAngleDomain 1 := by
  refine ⟨⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩, ?_⟩
  rw [elecAngleDomain_one, Set.mem_Ico, exInfClass3_apply]
  simp only [Matrix.cons_val]; intro h; linarith [Real.pi_pos]

/-- Class 1 at `v = 1/2` equals the uniform ambiguity for sensor pair `(0, 3)`. -/
theorem exInfClass1_half_eq_uniformPartAngle :
    exInfClass1 (1 / 2) = uniformPartAngle (fun m ↦ (r0134 m : ℝ)) 0 3 ![0, 1, 2, 3] := by
  funext m; fin_cases m <;> simp [exInfClass1_apply, uniformPartAngle_apply, r0134_apply] <;> ring

/-- Class 2 at `v = 1/2` coincides with Class 1 at `v = 1/2`. -/
theorem exInfClass2_half_eq_exInfClass1_half : exInfClass2 (1 / 2) = exInfClass1 (1 / 2) := by
  funext m; fin_cases m <;> simp [exInfClass1_apply, exInfClass2_apply]; ring

/-- Sorting Class 3 at `v = 0` via `Equiv.swap 2 3` yields `![-π, -π/3, 0, π/3]`. -/
theorem exInfClass3_zero_swap_eq :
    exInfClass3 0 ∘ Equiv.swap (2 : Fin 4) 3 = ![-Real.pi, -Real.pi / 3, 0, Real.pi / 3] := by
  funext m; fin_cases m <;> simp [exInfClass3_apply, Equiv.swap_apply_def] <;> ring

/-! ### 6. Eight unique ambiguities for partition `6 = 6` -/

/-- Integer numerators (over `15`) of the 8 unique partition-`6` ambiguities for `r0134`. -/
def r0134UniqueNum : Fin 8 → Fin 4 → ℤ :=
  ![![15, 14, 8, -3], ![15, 14, 2, -9], ![15, 9, 8, -4], ![15, 9, -2, -14],
    ![15, 4, -2, -3], ![15, 4, -8, -9], ![15, 3, 2, -4], ![15, 3, -8, -14]]
/-- Definitional unfolding of `r0134UniqueNum`. -/
theorem r0134UniqueNum_def : r0134UniqueNum =
    ![![15, 14, 8, -3], ![15, 14, 2, -9], ![15, 9, 8, -4], ![15, 9, -2, -14],
      ![15, 4, -2, -3], ![15, 4, -8, -9], ![15, 3, 2, -4], ![15, 3, -8, -14]] := by rfl

private def r0134UniqueShift : Fin 8 → ℕ := ![13, 19, 1, 11, 23, 29, 7, 17]
private def r0134UniquePermFun : Fin 8 → Fin 6 → Fin 6 :=
  ![![4, 5, 0, 1, 2, 3], ![3, 5, 0, 1, 2, 4], ![0, 2, 4, 3, 5, 1], ![1, 2, 4, 3, 5, 0],
    ![4, 5, 1, 0, 2, 3], ![3, 5, 1, 0, 2, 4], ![0, 2, 3, 4, 5, 1], ![1, 2, 3, 4, 5, 0]]
private noncomputable def r0134UniquePerm (idx : Fin 8) : Equiv.Perm (Fin 6) :=
  Equiv.ofBijective (r0134UniquePermFun idx) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨(by decide : ∀ k : Fin 8, Function.Injective (r0134UniquePermFun k)) idx, rfl⟩)

/-- The eight unique electrical-angle ambiguities for partition `6 = 6` of `r0134`. -/
noncomputable def r0134UniqueTable (idx : Fin 8) : Fin 4 → ℝ :=
  fun m ↦ -Real.pi * ((r0134UniqueNum idx m : ℝ) / 15)
/-- Definitional unfolding of `r0134UniqueTable`. -/
theorem r0134UniqueTable_def (idx : Fin 8) :
    r0134UniqueTable idx = fun m ↦ -Real.pi * ((r0134UniqueNum idx m : ℝ) / 15) := by rfl
/-- Entrywise evaluation of `r0134UniqueTable`. -/
@[simp] theorem r0134UniqueTable_apply (idx : Fin 8) (m : Fin 4) :
    r0134UniqueTable idx m = -Real.pi * ((r0134UniqueNum idx m : ℝ) / 15) := by rfl

/-- Explicit rational-fraction forms of all 8 rows of `r0134UniqueTable`. -/
theorem r0134UniqueTable_rows :
    r0134UniqueTable 0 = (fun m ↦ -Real.pi * ![1, 14 / 15, 8 / 15, -(3 / 15)] m) ∧
    r0134UniqueTable 1 = (fun m ↦ -Real.pi * ![1, 14 / 15, 2 / 15, -(9 / 15)] m) ∧
    r0134UniqueTable 2 = (fun m ↦ -Real.pi * ![1, 9 / 15, 8 / 15, -(4 / 15)] m) ∧
    r0134UniqueTable 3 = (fun m ↦ -Real.pi * ![1, 9 / 15, -(2 / 15), -(14 / 15)] m) ∧
    r0134UniqueTable 4 = (fun m ↦ -Real.pi * ![1, 4 / 15, -(2 / 15), -(3 / 15)] m) ∧
    r0134UniqueTable 5 = (fun m ↦ -Real.pi * ![1, 4 / 15, -(8 / 15), -(9 / 15)] m) ∧
    r0134UniqueTable 6 = (fun m ↦ -Real.pi * ![1, 3 / 15, 2 / 15, -(4 / 15)] m) ∧
    r0134UniqueTable 7 = (fun m ↦ -Real.pi * ![1, 3 / 15, -(8 / 15), -(14 / 15)] m) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (funext m; fin_cases m <;> simp [r0134UniqueTable_apply, r0134UniqueNum] <;> ring)

/-- Every entry of all 8 rows of `r0134UniqueTable` lies in `elecAngleDomain 1`. -/
theorem r0134UniqueTable_mem_elecAngleDomain (idx : Fin 8) (m : Fin 4) :
    r0134UniqueTable idx m ∈ elecAngleDomain 1 := by
  have hbd : ∀ k : Fin 8, ∀ j : Fin 4,
      (-15 : ℤ) < r0134UniqueNum k j ∧ r0134UniqueNum k j ≤ 15 := by decide
  have h1 : (-15 : ℝ) < (r0134UniqueNum idx m : ℝ) := by exact_mod_cast (hbd idx m).1
  have h2 : (r0134UniqueNum idx m : ℝ) ≤ 15 := by exact_mod_cast (hbd idx m).2
  rw [elecAngleDomain_one, Set.mem_Ico, r0134UniqueTable_apply]
  constructor <;> nlinarith [Real.pi_pos]

/-- Every row of `r0134UniqueTable` is strictly increasing. -/
theorem r0134UniqueTable_strictMono (idx : Fin 8) : StrictMono (r0134UniqueTable idx) := by
  have hdec : ∀ k : Fin 8, ∀ i : Fin 3,
      r0134UniqueNum k i.succ < r0134UniqueNum k i.castSucc := by decide
  refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
  have hlt : (r0134UniqueNum idx i.succ : ℝ) < (r0134UniqueNum idx i.castSucc : ℝ) := by
    exact_mod_cast hdec idx i
  rw [r0134UniqueTable_apply, r0134UniqueTable_apply]; nlinarith [Real.pi_pos]

private lemma cexp_neg_pi_div_15_eq_omega30 {n : ℤ} {k : ℕ} (hmod : (-n) % 30 = (k : ℤ) % 30) :
    Complex.exp (Complex.I * ↑(-Real.pi * ((n : ℝ) / 15))) = omega 30 ^ k := by
  rw [omega_apply, ← Complex.exp_nat_mul]
  obtain ⟨q, hq⟩ := Int.dvd_iff_emod_eq_zero.mpr (by omega : (-n - (k : ℤ)) % 30 = 0)
  refine Complex.exp_eq_exp_iff_exists_int.mpr ⟨q, ?_⟩
  have hqC : ((-n - (k : ℤ) : ℤ) : ℂ) = 30 * (q : ℂ) := by exact_mod_cast hq
  push_cast at hqC ⊢; linear_combination (Complex.I * ↑Real.pi / 15) * hqC

/-- Every row of `r0134UniqueTable` forms a single rotated length-6 minimal vanishing sum. -/
theorem r0134UniqueTable_mvs_block (idx : Fin 8) :
    IsRotatedMinimalVanishingDecomp (fun l : Fin (ssytCard r0134) ↦ Complex.exp (Complex.I *
      ↑(∑ m : Fin 4, (ssytWeightMatrix r0134 l m : ℝ) * r0134UniqueTable idx m))) := by
  refine r0134_mvDecomp_of_pairExp (r0134UniqueTable idx) ?_
  let s := r0134UniqueShift idx; let perm := r0134UniquePerm idx
  have hcongr : ∀ k : Fin 8, ∀ q : Fin 6,
      (-(r0134UniqueNum k (r0134Pairs q).1 + r0134UniqueNum k (r0134Pairs q).2)) % 30 =
        ((r0134UniqueShift k + nontrivialSixExp (r0134UniquePermFun k q) : ℕ) : ℤ) % 30 := by
    decide
  let eU : (Finset.univ : Finset (Fin 6)) ≃ Fin 6 :=
    (Equiv.subtypeUnivEquiv (fun _ : Fin 6 ↦ Finset.mem_univ _)).trans perm
  refine (isRotatedMinimalVanishingDecomp_iff _).mpr ⟨{Finset.univ}, ?_, by simp, by simp, ?_⟩
  · intro B hB; rw [Finset.mem_singleton.mp hB]; exact ⟨0, Finset.mem_univ 0⟩
  · intro B hB; rw [Finset.mem_singleton.mp hB]
    refine ⟨omega 30 ^ s, fun i ↦ nontrivialSixMVS (perm i.1),
      by rw [norm_pow, omega_norm_eq_one, one_pow],
      isMinimalVanishingSum_comp_equiv eU isMinimalVanishingSum_nontrivialSix, fun ⟨p, _⟩ ↦ ?_⟩
    dsimp only [r0134PairExp]
    rw [nontrivialSixMVS_eq_omega30, ← pow_add,
      show r0134UniqueTable idx (r0134Pairs p).1 + r0134UniqueTable idx (r0134Pairs p).2 =
        -Real.pi * (((r0134UniqueNum idx (r0134Pairs p).1 +
          r0134UniqueNum idx (r0134Pairs p).2 : ℤ) : ℝ) / 15) by
        simp only [r0134UniqueTable_apply]; push_cast; ring]
    exact cexp_neg_pi_div_15_eq_omega30 (hcongr idx p)

/-- Every row of `r0134UniqueTable` annihilates the Schur polynomial of `r0134`. -/
theorem r0134UniqueTable_eval_schur_eq_zero (idx : Fin 8) :
    MvPolynomial.eval (fun m ↦ Complex.exp (Complex.I * ↑(r0134UniqueTable idx m)))
        (TauCeti.diagramSchurPoly 4 ℂ (arrayShape r0134)) = 0 :=
  r0134_eval_schur_zero (r0134UniqueTable idx) (r0134UniqueTable_mvs_block idx)

/-- Every row of `r0134UniqueTable` is an ambiguous electrical-angle vector for `r0134`. -/
theorem r0134UniqueTable_isAmbiguousElec (idx : Fin 8) :
    IsAmbiguousElec (fun m ↦ (r0134 m : ℝ)) (r0134UniqueTable idx) :=
  r0134_ambigElec_of_schur (r0134UniqueTable idx) (r0134UniqueTable_eval_schur_eq_zero idx)

/-- Every row of `r0134UniqueTable` lifts to strictly increasing ambiguous DoAs. -/
theorem r0134UniqueTable_isAmbiguousDoA (idx : Fin 8) :
    ∃ Θ : Fin 4 → ℝ, (∀ m, Θ m ∈ doaAngleDomain 1) ∧ StrictMono Θ ∧
      (∀ m, electricalAngle 1 (Θ m) = r0134UniqueTable idx m) ∧
      IsAmbiguousDoA 1 (fun m ↦ (r0134 m : ℝ)) Θ :=
  exists_ambigDoA_of_elec (r0134UniqueTable_mem_elecAngleDomain idx)
    (r0134UniqueTable_strictMono idx) (r0134UniqueTable_isAmbiguousElec idx)

/-- Every row of `r0134UniqueTable` is realized by a full MIP solution for `r0134`. -/
theorem r0134UniqueTable_mipFeasible (idx : Fin 8) :
    MIPFeasible r0134 1 (r0134UniqueTable idx) := by
  have hfirst : ∀ k : Fin 8, r0134UniqueNum k 0 = 15 := by decide
  refine mipFeasible_of_mvDecomp_dom (r0134UniqueTable idx)
    (fun _ ↦ by change r0134UniqueTable idx 0 = -Real.pi * 1
                rw [r0134UniqueTable_apply, hfirst idx]; norm_num)
    (r0134UniqueTable_strictMono idx) (r0134UniqueTable_mem_elecAngleDomain idx)
    (r0134UniqueTable_mvs_block idx)

end Papers.arxiv_2110_10756
