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

public import Mathlib.Data.Fin.Tuple.Basic
public import Papers.arxiv_2110_10756.Defs
public import Papers.arxiv_2110_10756.LargeArrayBlocks
public import Papers.arxiv_2110_10756.MIPTheory
public import Papers.arxiv_2110_10756.VanishingSums
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Elementary

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Papers.arxiv_2110_10756.VandermondeSchur

/-!
# Large Linear-Array Ambiguity Classes and Uniform Repair (`ex:LargeArray`, Table IV)

This module formalizes all 14 ambiguity classes in Table IV (`tab:BigArrayAmbs`) and the uniform
ambiguity disproof/repair in Example 5.2 (`ex:LargeArray`, `TSP_identifiability.tex:1864-1964`) of
`arXiv:2110.10756v1`, under standard Lean axioms:

1. **Block-assembly engine**: `rLarge_mipFeasible_of_blocks` converts any 12-entry rotated minimal
   vanishing sum in `elecAngleDomain 1` attaining `-π` into Schur-polynomial vanishing and
   electrical ambiguity, and when injective produces a sorted full MIP solution and 12 strictly
   increasing ambiguous DoAs.
2. **All 14 ambiguity classes (Table IV, `tab:BigArrayAmbs`, `L1881-1933`)**: `row1Vec`–`row14Vec`,
   `not_eval_schur_large_of_f6Literal_five` (failure on printed `f_6^{(5)}` across
   Rows 10–14), unconditional injectivity and sorted ambiguity for Rows 1, 4, and 8
   (`row1_ambiguity`, `row4_ambiguity`, `row8_ambiguity`, plus Table III (`tab:fDef`) boundary
   sharpness `row8Vec_collision_at_one_fifth`), full parametric ambiguity plus explicit
   non-colliding witnesses for Rows 2, 3, 5, 6, 7, 9, 10, 11, 12, 13, 14, and counterexamples for
   raw concatenation non-monotonicity and interior collisions in all 11 colliding rows.
3. **Uniform ambiguity (`L1864-1878`)**: disproof `rLargeUniformPrinted11_missing_neg_pi`
   for the printed 11-entry vector, repaired 12-entry `rLargeUniformAngle` (`MIPFeasible`,
   `IsAmbiguousDoA`), permutation match `rLargeUniformAngle_eq_row1_perm` over `v_5 < 1`, and
   `not_rLargeUniformAngle_in_row1_half_box` over printed `v_5 < 1/2`.

## Formalization notes

* Table III (`tab:fDef`, `L1854`): literal `f_6^{(5)}` fails Schur vanishing on Rows 10–13 (`k = 5`,
  1-based) and Row 14 whenever `k₁ = 5` or `k₂ = 5` (`not_eval_schur_large_of_f6Literal_five`,
  `not_eval_schur_large_rows10_to_13_of_f6Literal_five`,
  `not_eval_schur_large_row14_of_f6Literal_five`); repaired via `f6Vec 4`.
* Uniform ambiguity (`L1867-1878`): printed `rLargeUniformPrinted11` omits `-π`; the 12-entry
  repair `rLargeUniformAngle` lies in Row 1 only over `v_5 < 1`, not printed `v_5 < 1/2`
  (`not_rLargeUniformAngle_in_row1_half_box`).
* Table IV (`tab:BigArrayAmbs`, `L1881-1933`): raw concatenations are non-monotone
  (`not_strictMono_row1Vec`); Rows 2, 3, 5, 6, 7, 9, 10, 11, 12, 13, and 14 admit interior
  cross-block collisions (`not_injective_row{2,3,5,6,7,9,10,11,12,13,14}_collision`, whereas
  Row 8 is unconditionally injective on `0 < v₁ < v₂ < 1/5` with boundary sharpness at `v₁ = 1/5`
  given by `row8Vec_collision_at_one_fifth`); Rows 6 (`0 < u < 1/3`) and 12 (`0 < v < 1/2`)
  mismatch Table III (`tab:fDef`); Rows 10, 12, 14 omit `w ∈ (0, f6Max k)`; Row 14 prints
  `f_6^{k_1}(0)`.
-/

public section

namespace Papers.arxiv_2110_10756

/-! ### 1. Block-assembly engine for `rLarge` -/

private lemma exists_eLarge :
    ∃ e : Fin (ssytCard rLarge) ≃ Fin 12,
      ∀ l m, ssytWeightMatrix rLarge l m = if m = e l then 1 else 0 := by
  have hmem00 : ∀ {a b : ℕ}, (a, b) ∈ arrayShape rLarge ↔ (a, b) = (0, 0) := fun {a b} ↦ by
    rw [arrayShape_rLarge, YoungDiagram.mem_iff_lt_rowLen]
    cases a with
    | zero =>
      have h0 : (YoungDiagram.ofRowLens [1] (by decide)).rowLen 0 = 1 :=
        YoungDiagram.rowLen_ofRowLens (w := [1]) (hw := by decide) ⟨0, by decide⟩
      simp [h0, Prod.mk.injEq]
    | succ k =>
      have hcol : (YoungDiagram.ofRowLens [1] (by decide)).colLen 0 = 1 := by
        rw [← YoungDiagram.length_rowLens, YoungDiagram.rowLens_length_ofRowLens (by decide)]; rfl
      rw [YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega :
        (YoungDiagram.ofRowLens [1] (by decide)).colLen 0 ≤ k + 1)]
      simp [Prod.mk.injEq]
  have hcells : (arrayShape rLarge).cells = {(0, 0)} := by
    ext ⟨a, b⟩; rw [YoungDiagram.mem_cells, Finset.mem_singleton]; exact hmem00
  let mkTab : Fin 12 → TauCeti.BoundedSSYT 12 (arrayShape rLarge) := fun k ↦
    ⟨{ entry := fun a b ↦ if (a, b) = (0, 0) then k.1 else 0
       row_weak' := fun _ hm ↦ by rcases hmem00.mp hm with ⟨rfl, rfl⟩; omega
       col_strict' := fun _ hm ↦ by rcases hmem00.mp hm with ⟨rfl, rfl⟩; omega
       zeros' := fun {a b} hnot ↦ ite_eq_right_iff.mpr fun h ↦ absurd (hmem00.mpr h) hnot },
     fun {a b} hm ↦ by
      rcases hmem00.mp hm with ⟨rfl, rfl⟩
      change (if ((0, 0) : ℕ × ℕ) = (0, 0) then k.1 else 0) < 12; simp⟩
  let e : Fin (ssytCard rLarge) ≃ Fin 12 :=
    Equiv.ofBijective (fun l ↦ ⟨(ssytEnum rLarge l).1 0 0,
      (ssytEnum rLarge l).entry_lt (hmem00.mpr rfl)⟩)
      ⟨fun l₁ l₂ h ↦ (ssytEnum rLarge).injective (Subtype.ext
        (SemistandardYoungTableau.ext fun a b ↦ by
          by_cases hab : (a, b) ∈ arrayShape rLarge
          · rcases hmem00.mp hab with ⟨rfl, rfl⟩; exact congrArg Fin.val h
          · rw [(ssytEnum rLarge l₁).1.zeros hab, (ssytEnum rLarge l₂).1.zeros hab])),
       fun k ↦ ⟨(ssytEnum rLarge).symm (mkTab k), Fin.ext (by
        change ((ssytEnum rLarge ((ssytEnum rLarge).symm (mkTab k))).1 0 0) = k.1
        rw [Equiv.apply_symm_apply]
        change (if ((0, 0) : ℕ × ℕ) = (0, 0) then k.1 else 0) = k.1; simp)⟩⟩
  refine ⟨e, fun l m ↦ ?_⟩
  have hT : ssytEnum rLarge l = mkTab (e l) :=
    Subtype.ext (SemistandardYoungTableau.ext fun a b ↦ by
      by_cases hab : (a, b) ∈ arrayShape rLarge
      · rcases hmem00.mp hab with ⟨rfl, rfl⟩
        change (ssytEnum rLarge l).1 0 0 = if ((0, 0) : ℕ × ℕ) = (0, 0) then (e l).1 else 0
        simp; rfl
      · rw [(ssytEnum rLarge l).1.zeros hab, (mkTab (e l)).1.zeros hab])
  rw [ssytWeightMatrix_apply, hT]
  simp only [TauCeti.BoundedSSYT.weight_apply, SemistandardYoungTableau.content_apply, hcells,
    Finset.filter_singleton]
  have h0 : (mkTab (e l)).1 0 0 = (e l).1 := by
    change (if ((0, 0) : ℕ × ℕ) = (0, 0) then (e l).1 else 0) = (e l).1; simp
  rw [h0]
  by_cases hm : m = e l
  · subst hm; simp
  · have hne : (e l).1 ≠ m.1 := fun h ↦ hm (Fin.ext h.symm)
    simp [hm, hne]

private lemma strictMono_doa_of_strictMono_elec {M : ℕ} {Φ Θ : Fin M → ℝ}
    (hΦ : StrictMono Φ) (hΘ_mem : ∀ m, Θ m ∈ doaAngleDomain 1)
    (hΘ_eq : ∀ m, electricalAngle 1 (Θ m) = Φ m) : StrictMono Θ := fun a b hab ↦ by
  by_contra hnot
  have hle : Θ b ≤ Θ a := not_lt.mp hnot
  have ha := doaAngleDomain_one ▸ hΘ_mem a
  have hb := doaAngleDomain_one ▸ hΘ_mem b
  have hcos : Real.cos (Θ a) ≤ Real.cos (Θ b) :=
    Real.strictAntiOn_cos.antitoneOn ⟨hb.1, hb.2.le⟩ ⟨ha.1, ha.2.le⟩ hle
  have hΦ_lt : Φ a < Φ b := hΦ hab
  rw [← hΘ_eq a, ← hΘ_eq b, electricalAngle_apply, electricalAngle_apply] at hΦ_lt
  nlinarith [Real.pi_pos]

private lemma mem_append_of_mem {a b : ℕ} {f : Fin a → ℝ} {g : Fin b → ℝ} {S : Set ℝ}
    (hf : ∀ i, f i ∈ S) (hg : ∀ j, g j ∈ S) : ∀ k, Fin.append f g k ∈ S :=
  Fin.addCases (fun i ↦ by simpa using hf i) (fun j ↦ by simpa using hg j)

private lemma ne_append_of {a b : ℕ} {x : ℝ} {f : Fin a → ℝ} {g : Fin b → ℝ}
    (hf : ∀ i, x ≠ f i) (hg : ∀ j, x ≠ g j) : ∀ k, x ≠ Fin.append f g k :=
  Fin.addCases (fun i ↦ by rw [Fin.append_left]; exact hf i)
    (fun j ↦ by rw [Fin.append_right]; exact hg j)

/-- **Block-assembly theorem for `rLarge`**: any `Φ : Fin 12 → ℝ` in `elecAngleDomain 1` whose
exponentials admit a rotated minimal vanishing decomposition and attain `-π` ALWAYS annihilates
the Schur polynomial and is electrically ambiguous; moreover, whenever `Φ` is injective, sorting
`Φ` yields a full feasible MIP solution `MIPFeasible rLarge 1 (Φ ∘ τ)` and 12 strictly increasing
(hence distinct) ambiguous DoAs in `doaAngleDomain 1`. -/
theorem rLarge_mipFeasible_of_blocks (Φ : Fin 12 → ℝ)
    (hdom : ∀ m, Φ m ∈ elecAngleDomain 1)
    (hdecomp : IsRotatedMinimalVanishingDecomp (fun m : Fin 12 ↦ Complex.exp (Complex.I * ↑(Φ m))))
    (hfirst : ∃ m₀ : Fin 12, Φ m₀ = -Real.pi) :
    (MvPolynomial.eval (fun m ↦ Complex.exp (Complex.I * ↑(Φ m)))
        (TauCeti.diagramSchurPoly 12 ℂ (arrayShape rLarge)) = 0 ∧
      IsAmbiguousElec (fun m ↦ (rLarge m : ℝ)) Φ) ∧
    (Function.Injective Φ →
      ∃ τ : Equiv.Perm (Fin 12),
        StrictMono (Φ ∘ τ) ∧ MIPFeasible rLarge 1 (Φ ∘ τ) ∧
        ∃ Θ : Fin 12 → ℝ,
          (∀ m, Θ m ∈ doaAngleDomain 1) ∧
          (∀ m, electricalAngle 1 (Θ m) = (Φ ∘ τ) m) ∧
          StrictMono Θ ∧ IsAmbiguousDoA 1 (fun m ↦ (rLarge m : ℝ)) Θ) := by
  have hschur : MvPolynomial.eval (fun m ↦ Complex.exp (Complex.I * ↑(Φ m)))
      (TauCeti.diagramSchurPoly 12 ℂ (arrayShape rLarge)) = 0 := by
    rw [eval_diagramSchurPoly_rLarge]; exact isRotatedMinimalVanishingDecomp_sum_eq_zero hdecomp
  have hamb : IsAmbiguousElec (fun m ↦ (rLarge m : ℝ)) Φ := by
    rw [isAmbiguousElec_square_iff_det_eq_zero,
      det_steeringMatrix_nat_eq_eval_diagramSchurPoly_mul_of_strictMono strictMono_rLarge,
      hschur, zero_mul]
  refine ⟨⟨hschur, hamb⟩, fun hinj ↦ ?_⟩
  obtain ⟨e, he⟩ := exists_eLarge
  have hcomp := hdecomp.comp_equiv e
  obtain ⟨parts, _, hdisj, hunion, hblocks⟩ := (isRotatedMinimalVanishingDecomp_iff _).mp hcomp
  choose ζ ν hζ hν hmatch using hblocks
  have hΦ_Icc : ∀ m, Φ m ∈ Set.Icc (-Real.pi * 1) (Real.pi * 1) := fun m ↦ by
    simpa [mul_one] using Set.Ico_subset_Icc_self (elecAngleDomain_one ▸ hdom m)
  obtain ⟨τ, hmono, hmip⟩ := doaIsFeasSoluMIP_sort (r := rLarge) (d := 1) Φ hinj
    (fun _ ↦ by simpa using hfirst) hΦ_Icc parts hdisj hunion
    (fun B ↦ if hB : B ∈ parts then ζ B hB else 1)
    (fun B hB ↦ by simp [hB, hζ B hB])
    (fun B b ↦ if hB : B ∈ parts then ν B hB b else 1)
    (fun B hB ↦ by simpa [hB] using hν B hB)
    (fun B hB b ↦ by
      have hsum : ∑ m : Fin 12, (ssytWeightMatrix rLarge b.1 m : ℝ) * Φ m = Φ (e b.1) := by
        rw [Finset.sum_eq_single (e b.1)]
        · simp [he]
        · exact fun m _ hm ↦ by simp [he, hm]
        · exact fun h ↦ absurd (Finset.mem_univ _) h
      rw [hsum]; simpa [hB] using hmatch B hB b)
  obtain ⟨X, _, hX_Φ⟩ := (mipFeasible_iff rLarge 1 (Φ ∘ τ)).mp hmip
  obtain ⟨Θ, hΘ_mem, hΘ_eq, hΘ_amb⟩ := feasSoluMIP_isAmbiguousDoA rLarge_ge rLarge_sub_mono
    (by norm_num : (0 : ℝ) < 1) le_rfl X (fun m ↦ by rw [hX_Φ]; exact hdom (τ m))
  rw [hX_Φ] at hΘ_eq
  exact ⟨τ, hmono, hmip, Θ, hΘ_mem, hΘ_eq, strictMono_doa_of_strictMono_elec hmono hΘ_mem hΘ_eq,
    hΘ_amb⟩

private lemma row_uncond_ambiguity_of_blocks (Φ : Fin 12 → ℝ)
    (hdom : ∀ m, Φ m ∈ elecAngleDomain 1)
    (hdec : IsRotatedMinimalVanishingDecomp (fun m : Fin 12 ↦ Complex.exp (Complex.I * ↑(Φ m))))
    (hfirst : ∃ m₀ : Fin 12, Φ m₀ = -Real.pi) (hinj : Function.Injective Φ) :
    (∀ m, Φ m ∈ elecAngleDomain 1) ∧
    MvPolynomial.eval (fun m ↦ Complex.exp (Complex.I * ↑(Φ m)))
      (TauCeti.diagramSchurPoly 12 ℂ (arrayShape rLarge)) = 0 ∧
    IsAmbiguousElec (fun m ↦ (rLarge m : ℝ)) Φ ∧
    Function.Injective Φ ∧
    ∃ τ : Equiv.Perm (Fin 12), StrictMono (Φ ∘ τ) ∧ MIPFeasible rLarge 1 (Φ ∘ τ) ∧
      ∃ Θ : Fin 12 → ℝ, (∀ m, Θ m ∈ doaAngleDomain 1) ∧
        (∀ m, electricalAngle 1 (Θ m) = (Φ ∘ τ) m) ∧
        StrictMono Θ ∧ IsAmbiguousDoA 1 (fun m ↦ (rLarge m : ℝ)) Θ :=
  let h := rLarge_mipFeasible_of_blocks Φ hdom hdec hfirst
  ⟨hdom, h.1.1, h.1.2, hinj, h.2 hinj⟩

private lemma row_ambiguity_of_blocks (Φ : Fin 12 → ℝ)
    (hdom : ∀ m, Φ m ∈ elecAngleDomain 1)
    (hdec : IsRotatedMinimalVanishingDecomp (fun m : Fin 12 ↦ Complex.exp (Complex.I * ↑(Φ m))))
    (hfirst : ∃ m₀ : Fin 12, Φ m₀ = -Real.pi) :
    (∀ m, Φ m ∈ elecAngleDomain 1) ∧
    (MvPolynomial.eval (fun m ↦ Complex.exp (Complex.I * ↑(Φ m)))
        (TauCeti.diagramSchurPoly 12 ℂ (arrayShape rLarge)) = 0 ∧
      IsAmbiguousElec (fun m ↦ (rLarge m : ℝ)) Φ) ∧
    (Function.Injective Φ →
      ∃ τ : Equiv.Perm (Fin 12), StrictMono (Φ ∘ τ) ∧ MIPFeasible rLarge 1 (Φ ∘ τ) ∧
        ∃ Θ : Fin 12 → ℝ, (∀ m, Θ m ∈ doaAngleDomain 1) ∧
          (∀ m, electricalAngle 1 (Θ m) = (Φ ∘ τ) m) ∧
          StrictMono Θ ∧ IsAmbiguousDoA 1 (fun m ↦ (rLarge m : ℝ)) Θ) :=
  ⟨hdom, rLarge_mipFeasible_of_blocks Φ hdom hdec hfirst⟩

/-! ### 2. Definitions of all 14 rows in Table IV (`tab:BigArrayAmbs`, `L1888-1930`) -/

/-- Row 1 (`2+2+2+2+2+2`, `L1890`): `[f_2(0), f_2(v_1), …, f_2(v_5)]`. -/
noncomputable def row1Vec (v₁ v₂ v₃ v₄ v₅ : ℝ) : Fin 12 → ℝ :=
  Fin.append (f2Vec 0) (Fin.append (f2Vec v₁) (Fin.append (f2Vec v₂)
    (Fin.append (f2Vec v₃) (Fin.append (f2Vec v₄) (f2Vec v₅)))))

/-- Definitional unfolding of `row1Vec`. -/
theorem row1Vec_def (v₁ v₂ v₃ v₄ v₅ : ℝ) :
    row1Vec v₁ v₂ v₃ v₄ v₅ = Fin.append (f2Vec 0) (Fin.append (f2Vec v₁) (Fin.append (f2Vec v₂)
      (Fin.append (f2Vec v₃) (Fin.append (f2Vec v₄) (f2Vec v₅))))) := by rfl

/-- Row 2 (`2+2+2+3+3 a`, `L1896`): `[f_2(0), f_2(v_1), f_2(v_2), f_3(w_1), f_3(w_2)]`. -/
noncomputable def row2Vec (v₁ v₂ w₁ w₂ : ℝ) : Fin 12 → ℝ :=
  Fin.append (f2Vec 0) (Fin.append (f2Vec v₁) (Fin.append (f2Vec v₂)
    (Fin.append (f3Vec w₁) (f3Vec w₂))))

/-- Definitional unfolding of `row2Vec`. -/
theorem row2Vec_def (v₁ v₂ w₁ w₂ : ℝ) :
    row2Vec v₁ v₂ w₁ w₂ = Fin.append (f2Vec 0) (Fin.append (f2Vec v₁) (Fin.append (f2Vec v₂)
      (Fin.append (f3Vec w₁) (f3Vec w₂)))) := by rfl

/-- Row 3 (`2+2+2+3+3 b`, `L1899`): `[f_3(0), f_2(v_1), f_2(v_2), f_2(v_3), f_3(w_1)]`. -/
noncomputable def row3Vec (v₁ v₂ v₃ w₁ : ℝ) : Fin 12 → ℝ :=
  Fin.append (f3Vec 0) (Fin.append (f2Vec v₁) (Fin.append (f2Vec v₂)
    (Fin.append (f2Vec v₃) (f3Vec w₁))))

/-- Definitional unfolding of `row3Vec`. -/
theorem row3Vec_def (v₁ v₂ v₃ w₁ : ℝ) :
    row3Vec v₁ v₂ v₃ w₁ = Fin.append (f3Vec 0) (Fin.append (f2Vec v₁) (Fin.append (f2Vec v₂)
      (Fin.append (f2Vec v₃) (f3Vec w₁)))) := by rfl

/-- Row 4 (`3+3+3+3`, `L1905`): `[f_3(0), f_3(v_1), f_3(v_2), f_3(v_3)]`. -/
noncomputable def row4Vec (v₁ v₂ v₃ : ℝ) : Fin 12 → ℝ :=
  Fin.append (f3Vec 0) (Fin.append (f3Vec v₁) (Fin.append (f3Vec v₂) (f3Vec v₃)))

/-- Definitional unfolding of `row4Vec`. -/
theorem row4Vec_def (v₁ v₂ v₃ : ℝ) :
    row4Vec v₁ v₂ v₃ =
      Fin.append (f3Vec 0) (Fin.append (f3Vec v₁) (Fin.append (f3Vec v₂) (f3Vec v₃))) := by rfl

/-- Row 5 (`2+2+3+5 a`, `L1909`): `[f_3(0), f_2(v_1), f_2(v_2), f_5(w)]`. -/
noncomputable def row5Vec (v₁ v₂ w : ℝ) : Fin 12 → ℝ :=
  Fin.append (f3Vec 0) (Fin.append (f2Vec v₁) (Fin.append (f2Vec v₂) (f5Vec w)))

/-- Definitional unfolding of `row5Vec`. -/
theorem row5Vec_def (v₁ v₂ w : ℝ) :
    row5Vec v₁ v₂ w =
      Fin.append (f3Vec 0) (Fin.append (f2Vec v₁) (Fin.append (f2Vec v₂) (f5Vec w))) := by rfl

/-- Row 6 (`2+2+3+5 b`, `L1910`): `[f_2(0), f_2(v), f_3(w), f_5(u)]`. -/
noncomputable def row6Vec (v w u : ℝ) : Fin 12 → ℝ :=
  Fin.append (f2Vec 0) (Fin.append (f2Vec v) (Fin.append (f3Vec w) (f5Vec u)))

/-- Definitional unfolding of `row6Vec`. -/
theorem row6Vec_def (v w u : ℝ) :
    row6Vec v w u =
      Fin.append (f2Vec 0) (Fin.append (f2Vec v) (Fin.append (f3Vec w) (f5Vec u))) := by rfl

/-- Row 7 (`2+2+3+5 c`, `L1911`): `[f_5(0), f_2(v_1), f_2(v_2), f_3(w)]`. -/
noncomputable def row7Vec (v₁ v₂ w : ℝ) : Fin 12 → ℝ :=
  Fin.append (f5Vec 0) (Fin.append (f2Vec v₁) (Fin.append (f2Vec v₂) (f3Vec w)))

/-- Definitional unfolding of `row7Vec`. -/
theorem row7Vec_def (v₁ v₂ w : ℝ) :
    row7Vec v₁ v₂ w =
      Fin.append (f5Vec 0) (Fin.append (f2Vec v₁) (Fin.append (f2Vec v₂) (f3Vec w))) := by rfl

/-- Row 8 (`2+5+5 a`, `L1915`): `[f_2(0), f_5(v_1), f_5(v_2)]`. -/
noncomputable def row8Vec (v₁ v₂ : ℝ) : Fin 12 → ℝ :=
  Fin.append (f2Vec 0) (Fin.append (f5Vec v₁) (f5Vec v₂))

/-- Definitional unfolding of `row8Vec`. -/
theorem row8Vec_def (v₁ v₂ : ℝ) :
    row8Vec v₁ v₂ = Fin.append (f2Vec 0) (Fin.append (f5Vec v₁) (f5Vec v₂)) := by rfl

/-- Row 9 (`2+5+5 b`, `L1916`): `[f_5(0), f_2(v), f_5(w)]`. -/
noncomputable def row9Vec (v w : ℝ) : Fin 12 → ℝ :=
  Fin.append (f5Vec 0) (Fin.append (f2Vec v) (f5Vec w))

/-- Definitional unfolding of `row9Vec`. -/
theorem row9Vec_def (v w : ℝ) :
    row9Vec v w = Fin.append (f5Vec 0) (Fin.append (f2Vec v) (f5Vec w)) := by rfl

/-- Row 10 (`2+2+2+6 a`, `L1920`): `[f_2(0), f_2(v_1), f_2(v_2), f_6^{(k)}(w)]`. -/
noncomputable def row10Vec (k : Fin 6) (v₁ v₂ w : ℝ) : Fin 12 → ℝ :=
  Fin.append (f2Vec 0) (Fin.append (f2Vec v₁) (Fin.append (f2Vec v₂) (f6Vec k w)))

/-- Definitional unfolding of `row10Vec`. -/
theorem row10Vec_def (k : Fin 6) (v₁ v₂ w : ℝ) :
    row10Vec k v₁ v₂ w =
      Fin.append (f2Vec 0) (Fin.append (f2Vec v₁) (Fin.append (f2Vec v₂) (f6Vec k w))) := by rfl

/-- Row 11 (`2+2+2+6 b`, `L1921`): `[f_6^{(k)}(0), f_2(v_1), f_2(v_2), f_2(v_3)]`. -/
noncomputable def row11Vec (k : Fin 6) (v₁ v₂ v₃ : ℝ) : Fin 12 → ℝ :=
  Fin.append (f6Vec k 0) (Fin.append (f2Vec v₁) (Fin.append (f2Vec v₂) (f2Vec v₃)))

/-- Definitional unfolding of `row11Vec`. -/
theorem row11Vec_def (k : Fin 6) (v₁ v₂ v₃ : ℝ) :
    row11Vec k v₁ v₂ v₃ =
      Fin.append (f6Vec k 0) (Fin.append (f2Vec v₁) (Fin.append (f2Vec v₂) (f2Vec v₃))) := by rfl

/-- Row 12 (`3+3+6 a`, `L1925`): `[f_3(0), f_3(v), f_6^{(k)}(w)]`. -/
noncomputable def row12Vec (k : Fin 6) (v w : ℝ) : Fin 12 → ℝ :=
  Fin.append (f3Vec 0) (Fin.append (f3Vec v) (f6Vec k w))

/-- Definitional unfolding of `row12Vec`. -/
theorem row12Vec_def (k : Fin 6) (v w : ℝ) :
    row12Vec k v w = Fin.append (f3Vec 0) (Fin.append (f3Vec v) (f6Vec k w)) := by rfl

/-- Row 13 (`3+3+6 b`, `L1926`): `[f_6^{(k)}(0), f_3(v_1), f_3(v_2)]`. -/
noncomputable def row13Vec (k : Fin 6) (v₁ v₂ : ℝ) : Fin 12 → ℝ :=
  Fin.append (f6Vec k 0) (Fin.append (f3Vec v₁) (f3Vec v₂))

/-- Definitional unfolding of `row13Vec`. -/
theorem row13Vec_def (k : Fin 6) (v₁ v₂ : ℝ) :
    row13Vec k v₁ v₂ = Fin.append (f6Vec k 0) (Fin.append (f3Vec v₁) (f3Vec v₂)) := by rfl

/-- Row 14 (`6+6`, `L1930`): `[f_6^{(k_1)}(0), f_6^{(k_2)}(w)]`. -/
noncomputable def row14Vec (k₁ k₂ : Fin 6) (w : ℝ) : Fin 12 → ℝ :=
  Fin.append (f6Vec k₁ 0) (f6Vec k₂ w)

/-- Definitional unfolding of `row14Vec`. -/
theorem row14Vec_def (k₁ k₂ : Fin 6) (w : ℝ) :
    row14Vec k₁ k₂ w = Fin.append (f6Vec k₁ 0) (f6Vec k₂ w) := by rfl

/-- **Disproof on Rows 10–13 using literal `f_6^{(5)}`**: for EVERY `v₁, v₂, v₃, v, w : ℝ`,
replacing `f6Vec 4` with printed `f6LiteralVec 4` makes the Schur polynomial nonzero on Row 10
(`2+2+2+6 a`, `k = 4`), Row 11 (`2+2+2+6 b`, `k = 4`), Row 12 (`3+3+6 a`, `k = 4`), and Row 13
(`3+3+6 b`, `k = 4`). -/
theorem not_eval_schur_large_rows10_to_13_of_f6Literal_five (v₁ v₂ v₃ v w : ℝ) :
    let Φ10 := Fin.append (f2Vec 0)
      (Fin.append (f2Vec v₁) (Fin.append (f2Vec v₂) (f6LiteralVec 4 w)))
    let Φ11 := Fin.append (f6LiteralVec 4 0)
      (Fin.append (f2Vec v₁) (Fin.append (f2Vec v₂) (f2Vec v₃)))
    let Φ12 := Fin.append (f3Vec 0) (Fin.append (f3Vec v) (f6LiteralVec 4 w))
    let Φ13 := Fin.append (f6LiteralVec 4 0) (Fin.append (f3Vec v₁) (f3Vec v₂))
    MvPolynomial.eval (fun m ↦ Complex.exp (Complex.I * ↑(Φ10 m)))
        (TauCeti.diagramSchurPoly 12 ℂ (arrayShape rLarge)) ≠ 0 ∧
      MvPolynomial.eval (fun m ↦ Complex.exp (Complex.I * ↑(Φ11 m)))
        (TauCeti.diagramSchurPoly 12 ℂ (arrayShape rLarge)) ≠ 0 ∧
      MvPolynomial.eval (fun m ↦ Complex.exp (Complex.I * ↑(Φ12 m)))
        (TauCeti.diagramSchurPoly 12 ℂ (arrayShape rLarge)) ≠ 0 ∧
      MvPolynomial.eval (fun m ↦ Complex.exp (Complex.I * ↑(Φ13 m)))
        (TauCeti.diagramSchurPoly 12 ℂ (arrayShape rLarge)) ≠ 0 := by
  have hsum_app : ∀ {a b : ℕ} (f : Fin a → ℝ) (g : Fin b → ℝ),
      ∑ k : Fin (a + b), Complex.exp (Complex.I * ↑(Fin.append f g k)) =
        (∑ i : Fin a, Complex.exp (Complex.I * ↑(f i))) +
          ∑ j : Fin b, Complex.exp (Complex.I * ↑(g j)) := fun f g ↦ by
    rw [Fin.sum_univ_add]; simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [eval_diagramSchurPoly_rLarge]
    change (∑ i : Fin (2 + (2 + (2 + 6))), _) ≠ 0
    rw [hsum_app, hsum_app, hsum_app,
      sum_cexp_f2Vec, sum_cexp_f2Vec, sum_cexp_f2Vec, zero_add, zero_add, zero_add]
    exact not_sum_cexp_f6Literal_five_eq_zero w
  · rw [eval_diagramSchurPoly_rLarge]
    change (∑ i : Fin (6 + (2 + (2 + 2))), _) ≠ 0
    rw [hsum_app, hsum_app, hsum_app,
      sum_cexp_f2Vec, sum_cexp_f2Vec, sum_cexp_f2Vec, add_zero, add_zero, add_zero]
    exact not_sum_cexp_f6Literal_five_eq_zero 0
  · rw [eval_diagramSchurPoly_rLarge]
    change (∑ i : Fin (3 + (3 + 6)), _) ≠ 0
    rw [hsum_app, hsum_app, sum_cexp_f3Vec, sum_cexp_f3Vec, zero_add, zero_add]
    exact not_sum_cexp_f6Literal_five_eq_zero w
  · rw [eval_diagramSchurPoly_rLarge]
    change (∑ i : Fin (6 + (3 + 3)), _) ≠ 0
    rw [hsum_app, hsum_app, sum_cexp_f3Vec, sum_cexp_f3Vec, add_zero, add_zero]
    exact not_sum_cexp_f6Literal_five_eq_zero 0

/-- **Disproof on Row 14 (`6+6`, `L1930`) using literal `f_6^{(5)}`**: whenever
`k₁ = 4 ∨ k₂ = 4` (`k₁ = 5` or `k₂ = 5` in 1-based indexing), the Schur polynomial of
`[f_6^{(k_1)}(0), f_6^{(k_2)}(w)]` with printed Table III (`tab:fDef`) blocks is nonzero for EVERY
`w ∈ (0, 1)` (covering all `w ∈ (0, f6Max k₂)`), and even for ALL `w : ℝ` when `k₁ ≠ k₂`. -/
theorem not_eval_schur_large_row14_of_f6Literal_five (k₁ k₂ : Fin 6)
    (hk : k₁ = 4 ∨ k₂ = 4) {w : ℝ} (hw : k₁ = k₂ → w ∈ Set.Ioo (0 : ℝ) 1) :
    let Φ14 := Fin.append (f6LiteralVec k₁ 0) (f6LiteralVec k₂ w)
    MvPolynomial.eval (fun m ↦ Complex.exp (Complex.I * ↑(Φ14 m)))
        (TauCeti.diagramSchurPoly 12 ℂ (arrayShape rLarge)) ≠ 0 := by
  have hsum_app : ∀ {a b : ℕ} (f : Fin a → ℝ) (g : Fin b → ℝ),
      ∑ k : Fin (a + b), Complex.exp (Complex.I * ↑(Fin.append f g k)) =
        (∑ i : Fin a, Complex.exp (Complex.I * ↑(f i))) +
          ∑ j : Fin b, Complex.exp (Complex.I * ↑(g j)) := fun f g ↦ by
    rw [Fin.sum_univ_add]; simp
  dsimp only
  rw [eval_diagramSchurPoly_rLarge]
  change (∑ i : Fin (6 + 6), _) ≠ 0
  rw [hsum_app]
  by_cases hk₁ : k₁ = 4 <;> by_cases hk₂ : k₂ = 4
  · obtain ⟨hw0, hw1⟩ := hw (by rw [hk₁, hk₂])
    subst hk₁; subst hk₂
    have hshift : ∑ i : Fin 6, Complex.exp (Complex.I * ↑(f6LiteralVec 4 w i)) =
        Complex.exp (Complex.I * ↑(Real.pi * w)) *
          ∑ i : Fin 6, Complex.exp (Complex.I * ↑(f6LiteralVec 4 0 i)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Complex.exp_add]; congr 1
      fin_cases i <;> simp [f6LiteralVec_def] <;> ring
    rw [hshift, show (∑ i : Fin 6, Complex.exp (Complex.I * ↑(f6LiteralVec 4 0 i))) +
        Complex.exp (Complex.I * ↑(Real.pi * w)) *
          ∑ i : Fin 6, Complex.exp (Complex.I * ↑(f6LiteralVec 4 0 i)) =
        (1 + Complex.exp (Complex.I * ↑(Real.pi * w))) *
          ∑ i : Fin 6, Complex.exp (Complex.I * ↑(f6LiteralVec 4 0 i)) by ring]
    refine mul_ne_zero (fun h1 ↦ ?_) (not_sum_cexp_f6Literal_five_eq_zero 0)
    have hneg :
        Complex.exp (Complex.I * ↑(Real.pi * w)) = Complex.exp (Complex.I * ↑(-Real.pi)) := by
      have hmp : Complex.exp (Complex.I * ↑(-Real.pi)) = -1 := by
        rw [show Complex.I * ↑(-Real.pi) = -(↑Real.pi * Complex.I) by push_cast; ring,
          Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
      rw [hmp]; linear_combination h1
    have hinj := injOn_cexp_I_mul_elecAngleDomain (by norm_num : (0 : ℝ) < 1) le_rfl
      (by rw [elecAngleDomain_one, Set.mem_Ico]; constructor <;> nlinarith [Real.pi_pos])
      (by rw [elecAngleDomain_one, Set.mem_Ico]; constructor <;> linarith [Real.pi_pos]) hneg
    nlinarith [Real.pi_pos]
  · subst hk₁
    rw [← f6Vec_eq_f6LiteralVec_of_ne_four hk₂, sum_cexp_f6Vec, add_zero]
    exact not_sum_cexp_f6Literal_five_eq_zero 0
  · subst hk₂
    rw [← f6Vec_eq_f6LiteralVec_of_ne_four hk₁, sum_cexp_f6Vec, zero_add]
    exact not_sum_cexp_f6Literal_five_eq_zero w
  · exact absurd hk (not_or.mpr ⟨hk₁, hk₂⟩)

/-- **Combined disproof across all `f_6^{(5)}` rows in Table IV (`tab:BigArrayAmbs`)**:
Rows 10 (`k = 4`), 11 (`k = 4`), 12 (`k = 4`), 13 (`k = 4`), and 14 (`k₁ = 4 ∨ k₂ = 4`) all fail
Schur-polynomial vanishing for every `w ∈ (0, 1)` (covering all `w ∈ (0, f6Max k₂)`) when
printed `f6LiteralVec` is used instead of repaired `f6Vec`. -/
theorem not_eval_schur_large_of_f6Literal_five (v₁ v₂ v₃ v w : ℝ)
    (k₁ k₂ : Fin 6) (hk : k₁ = 4 ∨ k₂ = 4) (hw0 : 0 < w) (hw1 : w < 1) :
    let Φ10 := Fin.append (f2Vec 0)
      (Fin.append (f2Vec v₁) (Fin.append (f2Vec v₂) (f6LiteralVec 4 w)))
    let Φ11 := Fin.append (f6LiteralVec 4 0)
      (Fin.append (f2Vec v₁) (Fin.append (f2Vec v₂) (f2Vec v₃)))
    let Φ12 := Fin.append (f3Vec 0) (Fin.append (f3Vec v) (f6LiteralVec 4 w))
    let Φ13 := Fin.append (f6LiteralVec 4 0) (Fin.append (f3Vec v₁) (f3Vec v₂))
    let Φ14 := Fin.append (f6LiteralVec k₁ 0) (f6LiteralVec k₂ w)
    MvPolynomial.eval (fun m ↦ Complex.exp (Complex.I * ↑(Φ10 m)))
        (TauCeti.diagramSchurPoly 12 ℂ (arrayShape rLarge)) ≠ 0 ∧
      MvPolynomial.eval (fun m ↦ Complex.exp (Complex.I * ↑(Φ11 m)))
        (TauCeti.diagramSchurPoly 12 ℂ (arrayShape rLarge)) ≠ 0 ∧
      MvPolynomial.eval (fun m ↦ Complex.exp (Complex.I * ↑(Φ12 m)))
        (TauCeti.diagramSchurPoly 12 ℂ (arrayShape rLarge)) ≠ 0 ∧
      MvPolynomial.eval (fun m ↦ Complex.exp (Complex.I * ↑(Φ13 m)))
        (TauCeti.diagramSchurPoly 12 ℂ (arrayShape rLarge)) ≠ 0 ∧
      MvPolynomial.eval (fun m ↦ Complex.exp (Complex.I * ↑(Φ14 m)))
        (TauCeti.diagramSchurPoly 12 ℂ (arrayShape rLarge)) ≠ 0 :=
  let h := not_eval_schur_large_rows10_to_13_of_f6Literal_five v₁ v₂ v₃ v w
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2,
    not_eval_schur_large_row14_of_f6Literal_five k₁ k₂ hk fun _ ↦ ⟨hw0, hw1⟩⟩

/-! ### 3. Unconditionally injective rows (Rows 1, 4, 8) -/

/-- **Row 1 (`2+2+2+2+2+2`, `L1890`)**: unconditionally injective on the full Table III
(`tab:fDef`) range
`0 < v₁ < v₂ < v₃ < v₄ < v₅ < 1` (covering both the printed `< 1/2` box and the full `< 1` box). -/
theorem row1Vec_injective {v₁ v₂ v₃ v₄ v₅ : ℝ}
    (h01 : 0 < v₁) (h12 : v₁ < v₂) (h23 : v₂ < v₃) (h34 : v₃ < v₄)
    (h45 : v₄ < v₅) (h5 : v₅ < 1) :
    Function.Injective (row1Vec v₁ v₂ v₃ v₄ v₅) := by
  have hd := fun {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b < 1) ↦ f2Vec_disjoint ha hab hb
  rw [row1Vec_def]
  refine Fin.append_injective_iff.mpr ⟨(strictMono_f2Vec 0).injective,
    Fin.append_injective_iff.mpr ⟨(strictMono_f2Vec v₁).injective,
      Fin.append_injective_iff.mpr ⟨(strictMono_f2Vec v₂).injective,
        Fin.append_injective_iff.mpr ⟨(strictMono_f2Vec v₃).injective,
          Fin.append_injective_iff.mpr ⟨(strictMono_f2Vec v₄).injective,
            (strictMono_f2Vec v₅).injective, hd (by linarith) h45 h5⟩,
          fun i ↦ ne_append_of (hd (by linarith) h34 (by linarith) i)
            (hd (by linarith) (by linarith) h5 i)⟩,
        fun i ↦ ne_append_of (hd (by linarith) h23 (by linarith) i)
          (ne_append_of (hd (by linarith) (by linarith) (by linarith) i)
            (hd (by linarith) (by linarith) h5 i))⟩,
      fun i ↦ ne_append_of (hd (by linarith) h12 (by linarith) i)
        (ne_append_of (hd (by linarith) (by linarith) (by linarith) i)
          (ne_append_of (hd (by linarith) (by linarith) (by linarith) i)
            (hd (by linarith) (by linarith) h5 i)))⟩,
    fun i ↦ ne_append_of (hd le_rfl h01 (by linarith) i)
      (ne_append_of (hd le_rfl (by linarith) (by linarith) i)
        (ne_append_of (hd le_rfl (by linarith) (by linarith) i)
          (ne_append_of (hd le_rfl (by linarith) (by linarith) i)
            (hd le_rfl (by linarith) h5 i))))⟩

/-- Full ambiguity theorem for **Row 1** (`2+2+2+2+2+2`, `L1890`) for all
`0 < v₁ < v₂ < v₃ < v₄ < v₅ < 1`: domain membership, Schur vanishing, electrical ambiguity,
injectivity, sorted `MIPFeasible`, and 12 distinct ambiguous DoAs. -/
theorem row1_ambiguity {v₁ v₂ v₃ v₄ v₅ : ℝ}
    (h01 : 0 < v₁) (h12 : v₁ < v₂) (h23 : v₂ < v₃) (h34 : v₃ < v₄)
    (h45 : v₄ < v₅) (h5 : v₅ < 1) :
    (∀ m, row1Vec v₁ v₂ v₃ v₄ v₅ m ∈ elecAngleDomain 1) ∧
    MvPolynomial.eval (fun m ↦ Complex.exp (Complex.I * ↑(row1Vec v₁ v₂ v₃ v₄ v₅ m)))
      (TauCeti.diagramSchurPoly 12 ℂ (arrayShape rLarge)) = 0 ∧
    IsAmbiguousElec (fun m ↦ (rLarge m : ℝ)) (row1Vec v₁ v₂ v₃ v₄ v₅) ∧
    Function.Injective (row1Vec v₁ v₂ v₃ v₄ v₅) ∧
    ∃ τ : Equiv.Perm (Fin 12), StrictMono (row1Vec v₁ v₂ v₃ v₄ v₅ ∘ τ) ∧
      MIPFeasible rLarge 1 (row1Vec v₁ v₂ v₃ v₄ v₅ ∘ τ) ∧
      ∃ Θ : Fin 12 → ℝ, (∀ m, Θ m ∈ doaAngleDomain 1) ∧
        (∀ m, electricalAngle 1 (Θ m) = (row1Vec v₁ v₂ v₃ v₄ v₅ ∘ τ) m) ∧
        StrictMono Θ ∧ IsAmbiguousDoA 1 (fun m ↦ (rLarge m : ℝ)) Θ :=
  row_uncond_ambiguity_of_blocks (row1Vec v₁ v₂ v₃ v₄ v₅)
    (mem_append_of_mem (f2Vec_mem_elecAngleDomain le_rfl zero_lt_one)
      (mem_append_of_mem (f2Vec_mem_elecAngleDomain h01.le (by linarith))
        (mem_append_of_mem (f2Vec_mem_elecAngleDomain (by linarith) (by linarith))
          (mem_append_of_mem (f2Vec_mem_elecAngleDomain (by linarith) (by linarith))
            (mem_append_of_mem (f2Vec_mem_elecAngleDomain (by linarith) (by linarith))
              (f2Vec_mem_elecAngleDomain (by linarith) h5))))))
    (isRotatedMVS_cexp_append (isRotatedMVS_f2Vec 0)
      (isRotatedMVS_cexp_append (isRotatedMVS_f2Vec v₁)
        (isRotatedMVS_cexp_append (isRotatedMVS_f2Vec v₂)
          (isRotatedMVS_cexp_append (isRotatedMVS_f2Vec v₃)
            (isRotatedMVS_cexp_append (isRotatedMVS_f2Vec v₄) (isRotatedMVS_f2Vec v₅))))))
    ⟨0, by rw [row1Vec_def]; exact (Fin.append_left _ _ 0).trans f2Vec_zero_first⟩
    (row1Vec_injective h01 h12 h23 h34 h45 h5)

/-- **Row 4 (`3+3+3+3`, `L1905`)**: unconditionally injective on `0 < v₁ < v₂ < v₃ < 2/3`. -/
theorem row4Vec_injective {v₁ v₂ v₃ : ℝ}
    (h01 : 0 < v₁) (h12 : v₁ < v₂) (h23 : v₂ < v₃) (h3 : v₃ < 2 / 3) :
    Function.Injective (row4Vec v₁ v₂ v₃) := by
  have hd := fun {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b < 2 / 3) ↦ f3Vec_disjoint ha hab hb
  rw [row4Vec_def]
  refine Fin.append_injective_iff.mpr ⟨(strictMono_f3Vec 0).injective,
    Fin.append_injective_iff.mpr ⟨(strictMono_f3Vec v₁).injective,
      Fin.append_injective_iff.mpr ⟨(strictMono_f3Vec v₂).injective,
        (strictMono_f3Vec v₃).injective, hd (by linarith) h23 h3⟩,
      fun i ↦ ne_append_of (hd (by linarith) h12 (by linarith) i)
        (hd (by linarith) (by linarith) h3 i)⟩,
    fun i ↦ ne_append_of (hd le_rfl h01 (by linarith) i)
      (ne_append_of (hd le_rfl (by linarith) (by linarith) i)
        (hd le_rfl (by linarith) h3 i))⟩

/-- Full ambiguity theorem for **Row 4** (`3+3+3+3`, `L1905`) for all `0 < v₁ < v₂ < v₃ < 2/3`. -/
theorem row4_ambiguity {v₁ v₂ v₃ : ℝ}
    (h01 : 0 < v₁) (h12 : v₁ < v₂) (h23 : v₂ < v₃) (h3 : v₃ < 2 / 3) :
    (∀ m, row4Vec v₁ v₂ v₃ m ∈ elecAngleDomain 1) ∧
    MvPolynomial.eval (fun m ↦ Complex.exp (Complex.I * ↑(row4Vec v₁ v₂ v₃ m)))
      (TauCeti.diagramSchurPoly 12 ℂ (arrayShape rLarge)) = 0 ∧
    IsAmbiguousElec (fun m ↦ (rLarge m : ℝ)) (row4Vec v₁ v₂ v₃) ∧
    Function.Injective (row4Vec v₁ v₂ v₃) ∧
    ∃ τ : Equiv.Perm (Fin 12), StrictMono (row4Vec v₁ v₂ v₃ ∘ τ) ∧
      MIPFeasible rLarge 1 (row4Vec v₁ v₂ v₃ ∘ τ) ∧
      ∃ Θ : Fin 12 → ℝ, (∀ m, Θ m ∈ doaAngleDomain 1) ∧
        (∀ m, electricalAngle 1 (Θ m) = (row4Vec v₁ v₂ v₃ ∘ τ) m) ∧
        StrictMono Θ ∧ IsAmbiguousDoA 1 (fun m ↦ (rLarge m : ℝ)) Θ :=
  row_uncond_ambiguity_of_blocks (row4Vec v₁ v₂ v₃)
    (mem_append_of_mem (f3Vec_mem_elecAngleDomain le_rfl (by norm_num))
      (mem_append_of_mem (f3Vec_mem_elecAngleDomain h01.le (by linarith))
        (mem_append_of_mem (f3Vec_mem_elecAngleDomain (by linarith) (by linarith))
          (f3Vec_mem_elecAngleDomain (by linarith) h3))))
    (isRotatedMVS_cexp_append (isRotatedMVS_f3Vec 0)
      (isRotatedMVS_cexp_append (isRotatedMVS_f3Vec v₁)
        (isRotatedMVS_cexp_append (isRotatedMVS_f3Vec v₂) (isRotatedMVS_f3Vec v₃))))
    ⟨0, by rw [row4Vec_def]; exact (Fin.append_left _ _ 0).trans f3Vec_zero_first⟩
    (row4Vec_injective h01 h12 h23 h3)

/-- **Row 8 (`2+5+5 a`, `L1915`)**: unconditionally injective on `0 < v₁ < v₂ < 1/5`. -/
theorem row8Vec_injective {v₁ v₂ : ℝ} (h01 : 0 < v₁) (h12 : v₁ < v₂) (h2 : v₂ < 1 / 5) :
    Function.Injective (row8Vec v₁ v₂) := by
  rw [row8Vec_def]
  refine Fin.append_injective_iff.mpr ⟨(strictMono_f2Vec 0).injective,
    Fin.append_injective_iff.mpr ⟨(strictMono_f5Vec v₁).injective,
      (strictMono_f5Vec v₂).injective, f5Vec_disjoint h01 h12 h2⟩,
    fun i ↦ ne_append_of (f2Vec_zero_disjoint_f5Vec h01 (by linarith) i)
      (f2Vec_zero_disjoint_f5Vec (by linarith) h2 i)⟩

/-- Full ambiguity theorem for **Row 8** (`2+5+5 a`, `L1915`) for all `0 < v₁ < v₂ < 1/5`. -/
theorem row8_ambiguity {v₁ v₂ : ℝ} (h01 : 0 < v₁) (h12 : v₁ < v₂) (h2 : v₂ < 1 / 5) :
    (∀ m, row8Vec v₁ v₂ m ∈ elecAngleDomain 1) ∧
    MvPolynomial.eval (fun m ↦ Complex.exp (Complex.I * ↑(row8Vec v₁ v₂ m)))
      (TauCeti.diagramSchurPoly 12 ℂ (arrayShape rLarge)) = 0 ∧
    IsAmbiguousElec (fun m ↦ (rLarge m : ℝ)) (row8Vec v₁ v₂) ∧
    Function.Injective (row8Vec v₁ v₂) ∧
    ∃ τ : Equiv.Perm (Fin 12), StrictMono (row8Vec v₁ v₂ ∘ τ) ∧
      MIPFeasible rLarge 1 (row8Vec v₁ v₂ ∘ τ) ∧
      ∃ Θ : Fin 12 → ℝ, (∀ m, Θ m ∈ doaAngleDomain 1) ∧
        (∀ m, electricalAngle 1 (Θ m) = (row8Vec v₁ v₂ ∘ τ) m) ∧
        StrictMono Θ ∧ IsAmbiguousDoA 1 (fun m ↦ (rLarge m : ℝ)) Θ :=
  row_uncond_ambiguity_of_blocks (row8Vec v₁ v₂)
    (mem_append_of_mem (f2Vec_mem_elecAngleDomain le_rfl zero_lt_one)
      (mem_append_of_mem (f5Vec_mem_elecAngleDomain h01.le (by linarith))
        (f5Vec_mem_elecAngleDomain (by linarith) (by linarith))))
    (isRotatedMVS_cexp_append (isRotatedMVS_f2Vec 0)
      (isRotatedMVS_cexp_append (isRotatedMVS_f5Vec v₁) (isRotatedMVS_f5Vec v₂)))
    ⟨0, by rw [row8Vec_def]; exact (Fin.append_left _ _ 0).trans f2Vec_zero_first⟩
    (row8Vec_injective h01 h12 h2)

/-- Sharpness of `< 1/5` in Row 8: at `v₁ = 1/5, v₂ = 3/10` (inside Table III's (`tab:fDef`)
`(0, 2/5)`),
`f5Vec (1/5) 2 = 0 = f2Vec 0 1`, so `row8Vec (1/5) (3/10)` is not injective. -/
theorem row8Vec_collision_at_one_fifth :
    ¬ Function.Injective (row8Vec (1 / 5) (3 / 10)) := fun hinj ↦ by
  have heq : row8Vec (1 / 5) (3 / 10) 1 = row8Vec (1 / 5) (3 / 10) 4 := by
    have h1 : (1 : Fin 12) = Fin.castAdd 10 (1 : Fin 2) := rfl
    have h4 : (4 : Fin 12) = Fin.natAdd 2 (Fin.castAdd 5 (2 : Fin 5)) := rfl
    rw [row8Vec_def, h1, h4, Fin.append_left, Fin.append_right, Fin.append_left]
    simp [f2Vec_apply, f5Vec_apply]
  exact absurd (hinj heq) (by decide)

/-! ### 4. Parametric theorems for Rows 2, 3, 5, 6, 7, 9, 10, 11, 12, 13, 14 -/

/-- Ambiguity statement for **Row 2** (`2+2+2+3+3 a`, `L1896`) over the full Table III
(`tab:fDef`) box
`v₁, v₂ ∈ (0, 1)`, `w₁, w₂ ∈ (0, 2/3)`. -/
theorem row2_ambiguity {v₁ v₂ w₁ w₂ : ℝ}
    (hv₁ : v₁ ∈ Set.Ioo (0 : ℝ) 1) (hv₂ : v₂ ∈ Set.Ioo (0 : ℝ) 1)
    (hw₁ : w₁ ∈ Set.Ioo (0 : ℝ) (2 / 3)) (hw₂ : w₂ ∈ Set.Ioo (0 : ℝ) (2 / 3)) :
    (∀ m, row2Vec v₁ v₂ w₁ w₂ m ∈ elecAngleDomain 1) ∧
    (MvPolynomial.eval (fun m ↦ Complex.exp (Complex.I * ↑(row2Vec v₁ v₂ w₁ w₂ m)))
        (TauCeti.diagramSchurPoly 12 ℂ (arrayShape rLarge)) = 0 ∧
      IsAmbiguousElec (fun m ↦ (rLarge m : ℝ)) (row2Vec v₁ v₂ w₁ w₂)) ∧
    (Function.Injective (row2Vec v₁ v₂ w₁ w₂) →
      ∃ τ : Equiv.Perm (Fin 12), StrictMono (row2Vec v₁ v₂ w₁ w₂ ∘ τ) ∧
        MIPFeasible rLarge 1 (row2Vec v₁ v₂ w₁ w₂ ∘ τ) ∧
        ∃ Θ : Fin 12 → ℝ, (∀ m, Θ m ∈ doaAngleDomain 1) ∧
          (∀ m, electricalAngle 1 (Θ m) = (row2Vec v₁ v₂ w₁ w₂ ∘ τ) m) ∧
          StrictMono Θ ∧ IsAmbiguousDoA 1 (fun m ↦ (rLarge m : ℝ)) Θ) :=
  row_ambiguity_of_blocks _
    (mem_append_of_mem (f2Vec_mem_elecAngleDomain le_rfl zero_lt_one)
      (mem_append_of_mem (f2Vec_mem_elecAngleDomain hv₁.1.le hv₁.2)
        (mem_append_of_mem (f2Vec_mem_elecAngleDomain hv₂.1.le hv₂.2)
          (mem_append_of_mem (f3Vec_mem_elecAngleDomain hw₁.1.le hw₁.2)
            (f3Vec_mem_elecAngleDomain hw₂.1.le hw₂.2)))))
    (isRotatedMVS_cexp_append (isRotatedMVS_f2Vec 0)
      (isRotatedMVS_cexp_append (isRotatedMVS_f2Vec v₁)
        (isRotatedMVS_cexp_append (isRotatedMVS_f2Vec v₂)
          (isRotatedMVS_cexp_append (isRotatedMVS_f3Vec w₁) (isRotatedMVS_f3Vec w₂)))))
    ⟨0, by rw [row2Vec_def]; exact (Fin.append_left _ _ 0).trans f2Vec_zero_first⟩

/-- Ambiguity statement for **Row 3** (`2+2+2+3+3 b`, `L1899`) over `v₁, v₂, v₃ ∈ (0, 1)`,
`w₁ ∈ (0, 2/3)`. -/
theorem row3_ambiguity {v₁ v₂ v₃ w₁ : ℝ}
    (hv₁ : v₁ ∈ Set.Ioo (0 : ℝ) 1) (hv₂ : v₂ ∈ Set.Ioo (0 : ℝ) 1)
    (hv₃ : v₃ ∈ Set.Ioo (0 : ℝ) 1) (hw₁ : w₁ ∈ Set.Ioo (0 : ℝ) (2 / 3)) :
    (∀ m, row3Vec v₁ v₂ v₃ w₁ m ∈ elecAngleDomain 1) ∧
    (MvPolynomial.eval (fun m ↦ Complex.exp (Complex.I * ↑(row3Vec v₁ v₂ v₃ w₁ m)))
        (TauCeti.diagramSchurPoly 12 ℂ (arrayShape rLarge)) = 0 ∧
      IsAmbiguousElec (fun m ↦ (rLarge m : ℝ)) (row3Vec v₁ v₂ v₃ w₁)) ∧
    (Function.Injective (row3Vec v₁ v₂ v₃ w₁) →
      ∃ τ : Equiv.Perm (Fin 12), StrictMono (row3Vec v₁ v₂ v₃ w₁ ∘ τ) ∧
        MIPFeasible rLarge 1 (row3Vec v₁ v₂ v₃ w₁ ∘ τ) ∧
        ∃ Θ : Fin 12 → ℝ, (∀ m, Θ m ∈ doaAngleDomain 1) ∧
          (∀ m, electricalAngle 1 (Θ m) = (row3Vec v₁ v₂ v₃ w₁ ∘ τ) m) ∧
          StrictMono Θ ∧ IsAmbiguousDoA 1 (fun m ↦ (rLarge m : ℝ)) Θ) :=
  row_ambiguity_of_blocks _
    (mem_append_of_mem (f3Vec_mem_elecAngleDomain le_rfl (by norm_num))
      (mem_append_of_mem (f2Vec_mem_elecAngleDomain hv₁.1.le hv₁.2)
        (mem_append_of_mem (f2Vec_mem_elecAngleDomain hv₂.1.le hv₂.2)
          (mem_append_of_mem (f2Vec_mem_elecAngleDomain hv₃.1.le hv₃.2)
            (f3Vec_mem_elecAngleDomain hw₁.1.le hw₁.2)))))
    (isRotatedMVS_cexp_append (isRotatedMVS_f3Vec 0)
      (isRotatedMVS_cexp_append (isRotatedMVS_f2Vec v₁)
        (isRotatedMVS_cexp_append (isRotatedMVS_f2Vec v₂)
          (isRotatedMVS_cexp_append (isRotatedMVS_f2Vec v₃) (isRotatedMVS_f3Vec w₁)))))
    ⟨0, by rw [row3Vec_def]; exact (Fin.append_left _ _ 0).trans f3Vec_zero_first⟩

/-- Ambiguity statement for **Row 5** (`2+2+3+5 a`, `L1909`) over `v₁, v₂ ∈ (0, 1)`,
`w ∈ (0, 2/5)`. -/
theorem row5_ambiguity {v₁ v₂ w : ℝ}
    (hv₁ : v₁ ∈ Set.Ioo (0 : ℝ) 1) (hv₂ : v₂ ∈ Set.Ioo (0 : ℝ) 1)
    (hw : w ∈ Set.Ioo (0 : ℝ) (2 / 5)) :
    (∀ m, row5Vec v₁ v₂ w m ∈ elecAngleDomain 1) ∧
    (MvPolynomial.eval (fun m ↦ Complex.exp (Complex.I * ↑(row5Vec v₁ v₂ w m)))
        (TauCeti.diagramSchurPoly 12 ℂ (arrayShape rLarge)) = 0 ∧
      IsAmbiguousElec (fun m ↦ (rLarge m : ℝ)) (row5Vec v₁ v₂ w)) ∧
    (Function.Injective (row5Vec v₁ v₂ w) →
      ∃ τ : Equiv.Perm (Fin 12), StrictMono (row5Vec v₁ v₂ w ∘ τ) ∧
        MIPFeasible rLarge 1 (row5Vec v₁ v₂ w ∘ τ) ∧
        ∃ Θ : Fin 12 → ℝ, (∀ m, Θ m ∈ doaAngleDomain 1) ∧
          (∀ m, electricalAngle 1 (Θ m) = (row5Vec v₁ v₂ w ∘ τ) m) ∧
          StrictMono Θ ∧ IsAmbiguousDoA 1 (fun m ↦ (rLarge m : ℝ)) Θ) :=
  row_ambiguity_of_blocks _
    (mem_append_of_mem (f3Vec_mem_elecAngleDomain le_rfl (by norm_num))
      (mem_append_of_mem (f2Vec_mem_elecAngleDomain hv₁.1.le hv₁.2)
        (mem_append_of_mem (f2Vec_mem_elecAngleDomain hv₂.1.le hv₂.2)
          (f5Vec_mem_elecAngleDomain hw.1.le hw.2))))
    (isRotatedMVS_cexp_append (isRotatedMVS_f3Vec 0)
      (isRotatedMVS_cexp_append (isRotatedMVS_f2Vec v₁)
        (isRotatedMVS_cexp_append (isRotatedMVS_f2Vec v₂) (isRotatedMVS_f5Vec w))))
    ⟨0, by rw [row5Vec_def]; exact (Fin.append_left _ _ 0).trans f3Vec_zero_first⟩

/-- Ambiguity statement for **Row 6** (`2+2+3+5 b`, `L1910`) over `v ∈ (0, 1)`, `w ∈ (0, 2/3)`,
`u ∈ (0, 2/5)` (covering both the printed `u < 1/3` and Table III's (`tab:fDef`) `< 2/5`). -/
theorem row6_ambiguity {v w u : ℝ}
    (hv : v ∈ Set.Ioo (0 : ℝ) 1) (hw : w ∈ Set.Ioo (0 : ℝ) (2 / 3))
    (hu : u ∈ Set.Ioo (0 : ℝ) (2 / 5)) :
    (∀ m, row6Vec v w u m ∈ elecAngleDomain 1) ∧
    (MvPolynomial.eval (fun m ↦ Complex.exp (Complex.I * ↑(row6Vec v w u m)))
        (TauCeti.diagramSchurPoly 12 ℂ (arrayShape rLarge)) = 0 ∧
      IsAmbiguousElec (fun m ↦ (rLarge m : ℝ)) (row6Vec v w u)) ∧
    (Function.Injective (row6Vec v w u) →
      ∃ τ : Equiv.Perm (Fin 12), StrictMono (row6Vec v w u ∘ τ) ∧
        MIPFeasible rLarge 1 (row6Vec v w u ∘ τ) ∧
        ∃ Θ : Fin 12 → ℝ, (∀ m, Θ m ∈ doaAngleDomain 1) ∧
          (∀ m, electricalAngle 1 (Θ m) = (row6Vec v w u ∘ τ) m) ∧
          StrictMono Θ ∧ IsAmbiguousDoA 1 (fun m ↦ (rLarge m : ℝ)) Θ) :=
  row_ambiguity_of_blocks _
    (mem_append_of_mem (f2Vec_mem_elecAngleDomain le_rfl zero_lt_one)
      (mem_append_of_mem (f2Vec_mem_elecAngleDomain hv.1.le hv.2)
        (mem_append_of_mem (f3Vec_mem_elecAngleDomain hw.1.le hw.2)
          (f5Vec_mem_elecAngleDomain hu.1.le hu.2))))
    (isRotatedMVS_cexp_append (isRotatedMVS_f2Vec 0)
      (isRotatedMVS_cexp_append (isRotatedMVS_f2Vec v)
        (isRotatedMVS_cexp_append (isRotatedMVS_f3Vec w) (isRotatedMVS_f5Vec u))))
    ⟨0, by rw [row6Vec_def]; exact (Fin.append_left _ _ 0).trans f2Vec_zero_first⟩

/-- Ambiguity statement for **Row 7** (`2+2+3+5 c`, `L1911`) over `v₁, v₂ ∈ (0, 1)`,
`w ∈ (0, 2/3)`. -/
theorem row7_ambiguity {v₁ v₂ w : ℝ}
    (hv₁ : v₁ ∈ Set.Ioo (0 : ℝ) 1) (hv₂ : v₂ ∈ Set.Ioo (0 : ℝ) 1)
    (hw : w ∈ Set.Ioo (0 : ℝ) (2 / 3)) :
    (∀ m, row7Vec v₁ v₂ w m ∈ elecAngleDomain 1) ∧
    (MvPolynomial.eval (fun m ↦ Complex.exp (Complex.I * ↑(row7Vec v₁ v₂ w m)))
        (TauCeti.diagramSchurPoly 12 ℂ (arrayShape rLarge)) = 0 ∧
      IsAmbiguousElec (fun m ↦ (rLarge m : ℝ)) (row7Vec v₁ v₂ w)) ∧
    (Function.Injective (row7Vec v₁ v₂ w) →
      ∃ τ : Equiv.Perm (Fin 12), StrictMono (row7Vec v₁ v₂ w ∘ τ) ∧
        MIPFeasible rLarge 1 (row7Vec v₁ v₂ w ∘ τ) ∧
        ∃ Θ : Fin 12 → ℝ, (∀ m, Θ m ∈ doaAngleDomain 1) ∧
          (∀ m, electricalAngle 1 (Θ m) = (row7Vec v₁ v₂ w ∘ τ) m) ∧
          StrictMono Θ ∧ IsAmbiguousDoA 1 (fun m ↦ (rLarge m : ℝ)) Θ) :=
  row_ambiguity_of_blocks _
    (mem_append_of_mem (f5Vec_mem_elecAngleDomain le_rfl (by norm_num))
      (mem_append_of_mem (f2Vec_mem_elecAngleDomain hv₁.1.le hv₁.2)
        (mem_append_of_mem (f2Vec_mem_elecAngleDomain hv₂.1.le hv₂.2)
          (f3Vec_mem_elecAngleDomain hw.1.le hw.2))))
    (isRotatedMVS_cexp_append (isRotatedMVS_f5Vec 0)
      (isRotatedMVS_cexp_append (isRotatedMVS_f2Vec v₁)
        (isRotatedMVS_cexp_append (isRotatedMVS_f2Vec v₂) (isRotatedMVS_f3Vec w))))
    ⟨0, by rw [row7Vec_def]; exact (Fin.append_left _ _ 0).trans f5Vec_zero_first⟩

/-- Ambiguity statement for **Row 9** (`2+5+5 b`, `L1916`) over `v ∈ (0, 1)`, `w ∈ (0, 2/5)`. -/
theorem row9_ambiguity {v w : ℝ}
    (hv : v ∈ Set.Ioo (0 : ℝ) 1) (hw : w ∈ Set.Ioo (0 : ℝ) (2 / 5)) :
    (∀ m, row9Vec v w m ∈ elecAngleDomain 1) ∧
    (MvPolynomial.eval (fun m ↦ Complex.exp (Complex.I * ↑(row9Vec v w m)))
        (TauCeti.diagramSchurPoly 12 ℂ (arrayShape rLarge)) = 0 ∧
      IsAmbiguousElec (fun m ↦ (rLarge m : ℝ)) (row9Vec v w)) ∧
    (Function.Injective (row9Vec v w) →
      ∃ τ : Equiv.Perm (Fin 12), StrictMono (row9Vec v w ∘ τ) ∧
        MIPFeasible rLarge 1 (row9Vec v w ∘ τ) ∧
        ∃ Θ : Fin 12 → ℝ, (∀ m, Θ m ∈ doaAngleDomain 1) ∧
          (∀ m, electricalAngle 1 (Θ m) = (row9Vec v w ∘ τ) m) ∧
          StrictMono Θ ∧ IsAmbiguousDoA 1 (fun m ↦ (rLarge m : ℝ)) Θ) :=
  row_ambiguity_of_blocks _
    (mem_append_of_mem (f5Vec_mem_elecAngleDomain le_rfl (by norm_num))
      (mem_append_of_mem (f2Vec_mem_elecAngleDomain hv.1.le hv.2)
        (f5Vec_mem_elecAngleDomain hw.1.le hw.2)))
    (isRotatedMVS_cexp_append (isRotatedMVS_f5Vec 0)
      (isRotatedMVS_cexp_append (isRotatedMVS_f2Vec v) (isRotatedMVS_f5Vec w)))
    ⟨0, by rw [row9Vec_def]; exact (Fin.append_left _ _ 0).trans f5Vec_zero_first⟩

/-- Ambiguity statement for **Row 10** (`2+2+2+6 a`, `L1920`, using repaired `f6Vec` and supplying
the omitted `w ∈ (0, f6Max k)`). -/
theorem row10_ambiguity (k : Fin 6) {v₁ v₂ w : ℝ}
    (hv₁ : v₁ ∈ Set.Ioo (0 : ℝ) 1) (hv₂ : v₂ ∈ Set.Ioo (0 : ℝ) 1)
    (hw : w ∈ Set.Ioo (0 : ℝ) (f6Max k)) :
    (∀ m, row10Vec k v₁ v₂ w m ∈ elecAngleDomain 1) ∧
    (MvPolynomial.eval (fun m ↦ Complex.exp (Complex.I * ↑(row10Vec k v₁ v₂ w m)))
        (TauCeti.diagramSchurPoly 12 ℂ (arrayShape rLarge)) = 0 ∧
      IsAmbiguousElec (fun m ↦ (rLarge m : ℝ)) (row10Vec k v₁ v₂ w)) ∧
    (Function.Injective (row10Vec k v₁ v₂ w) →
      ∃ τ : Equiv.Perm (Fin 12), StrictMono (row10Vec k v₁ v₂ w ∘ τ) ∧
        MIPFeasible rLarge 1 (row10Vec k v₁ v₂ w ∘ τ) ∧
        ∃ Θ : Fin 12 → ℝ, (∀ m, Θ m ∈ doaAngleDomain 1) ∧
          (∀ m, electricalAngle 1 (Θ m) = (row10Vec k v₁ v₂ w ∘ τ) m) ∧
          StrictMono Θ ∧ IsAmbiguousDoA 1 (fun m ↦ (rLarge m : ℝ)) Θ) :=
  row_ambiguity_of_blocks _
    (mem_append_of_mem (f2Vec_mem_elecAngleDomain le_rfl zero_lt_one)
      (mem_append_of_mem (f2Vec_mem_elecAngleDomain hv₁.1.le hv₁.2)
        (mem_append_of_mem (f2Vec_mem_elecAngleDomain hv₂.1.le hv₂.2)
          (f6Vec_mem_elecAngleDomain k hw.1.le hw.2))))
    (isRotatedMVS_cexp_append (isRotatedMVS_f2Vec 0)
      (isRotatedMVS_cexp_append (isRotatedMVS_f2Vec v₁)
        (isRotatedMVS_cexp_append (isRotatedMVS_f2Vec v₂) (isRotatedMVS_f6Vec k w))))
    ⟨0, by rw [row10Vec_def]; exact (Fin.append_left _ _ 0).trans f2Vec_zero_first⟩

/-- Ambiguity statement for **Row 11** (`2+2+2+6 b`, `L1921`, using repaired `f6Vec`). -/
theorem row11_ambiguity (k : Fin 6) {v₁ v₂ v₃ : ℝ}
    (hv₁ : v₁ ∈ Set.Ioo (0 : ℝ) 1) (hv₂ : v₂ ∈ Set.Ioo (0 : ℝ) 1)
    (hv₃ : v₃ ∈ Set.Ioo (0 : ℝ) 1) :
    (∀ m, row11Vec k v₁ v₂ v₃ m ∈ elecAngleDomain 1) ∧
    (MvPolynomial.eval (fun m ↦ Complex.exp (Complex.I * ↑(row11Vec k v₁ v₂ v₃ m)))
        (TauCeti.diagramSchurPoly 12 ℂ (arrayShape rLarge)) = 0 ∧
      IsAmbiguousElec (fun m ↦ (rLarge m : ℝ)) (row11Vec k v₁ v₂ v₃)) ∧
    (Function.Injective (row11Vec k v₁ v₂ v₃) →
      ∃ τ : Equiv.Perm (Fin 12), StrictMono (row11Vec k v₁ v₂ v₃ ∘ τ) ∧
        MIPFeasible rLarge 1 (row11Vec k v₁ v₂ v₃ ∘ τ) ∧
        ∃ Θ : Fin 12 → ℝ, (∀ m, Θ m ∈ doaAngleDomain 1) ∧
          (∀ m, electricalAngle 1 (Θ m) = (row11Vec k v₁ v₂ v₃ ∘ τ) m) ∧
          StrictMono Θ ∧ IsAmbiguousDoA 1 (fun m ↦ (rLarge m : ℝ)) Θ) :=
  row_ambiguity_of_blocks _
    (mem_append_of_mem
      (f6Vec_mem_elecAngleDomain k le_rfl (by fin_cases k <;> simp [f6Max_apply]))
      (mem_append_of_mem (f2Vec_mem_elecAngleDomain hv₁.1.le hv₁.2)
        (mem_append_of_mem (f2Vec_mem_elecAngleDomain hv₂.1.le hv₂.2)
          (f2Vec_mem_elecAngleDomain hv₃.1.le hv₃.2))))
    (isRotatedMVS_cexp_append (isRotatedMVS_f6Vec k 0)
      (isRotatedMVS_cexp_append (isRotatedMVS_f2Vec v₁)
        (isRotatedMVS_cexp_append (isRotatedMVS_f2Vec v₂) (isRotatedMVS_f2Vec v₃))))
    ⟨0, by rw [row11Vec_def]; exact (Fin.append_left _ _ 0).trans (f6Vec_zero_first k)⟩

/-- Ambiguity statement for **Row 12** (`3+3+6 a`, `L1925`, using repaired `f6Vec`, covering both
the printed `v < 1/2` and `f_3`'s `< 2/3`, and supplying the omitted `w ∈ (0, f6Max k)`). -/
theorem row12_ambiguity (k : Fin 6) {v w : ℝ}
    (hv : v ∈ Set.Ioo (0 : ℝ) (2 / 3)) (hw : w ∈ Set.Ioo (0 : ℝ) (f6Max k)) :
    (∀ m, row12Vec k v w m ∈ elecAngleDomain 1) ∧
    (MvPolynomial.eval (fun m ↦ Complex.exp (Complex.I * ↑(row12Vec k v w m)))
        (TauCeti.diagramSchurPoly 12 ℂ (arrayShape rLarge)) = 0 ∧
      IsAmbiguousElec (fun m ↦ (rLarge m : ℝ)) (row12Vec k v w)) ∧
    (Function.Injective (row12Vec k v w) →
      ∃ τ : Equiv.Perm (Fin 12), StrictMono (row12Vec k v w ∘ τ) ∧
        MIPFeasible rLarge 1 (row12Vec k v w ∘ τ) ∧
        ∃ Θ : Fin 12 → ℝ, (∀ m, Θ m ∈ doaAngleDomain 1) ∧
          (∀ m, electricalAngle 1 (Θ m) = (row12Vec k v w ∘ τ) m) ∧
          StrictMono Θ ∧ IsAmbiguousDoA 1 (fun m ↦ (rLarge m : ℝ)) Θ) :=
  row_ambiguity_of_blocks _
    (mem_append_of_mem (f3Vec_mem_elecAngleDomain le_rfl (by norm_num))
      (mem_append_of_mem (f3Vec_mem_elecAngleDomain hv.1.le hv.2)
        (f6Vec_mem_elecAngleDomain k hw.1.le hw.2)))
    (isRotatedMVS_cexp_append (isRotatedMVS_f3Vec 0)
      (isRotatedMVS_cexp_append (isRotatedMVS_f3Vec v) (isRotatedMVS_f6Vec k w)))
    ⟨0, by rw [row12Vec_def]; exact (Fin.append_left _ _ 0).trans f3Vec_zero_first⟩

/-- Ambiguity statement for **Row 13** (`3+3+6 b`, `L1926`, using repaired `f6Vec`). -/
theorem row13_ambiguity (k : Fin 6) {v₁ v₂ : ℝ}
    (hv₁ : v₁ ∈ Set.Ioo (0 : ℝ) (2 / 3)) (hv₂ : v₂ ∈ Set.Ioo (0 : ℝ) (2 / 3)) :
    (∀ m, row13Vec k v₁ v₂ m ∈ elecAngleDomain 1) ∧
    (MvPolynomial.eval (fun m ↦ Complex.exp (Complex.I * ↑(row13Vec k v₁ v₂ m)))
        (TauCeti.diagramSchurPoly 12 ℂ (arrayShape rLarge)) = 0 ∧
      IsAmbiguousElec (fun m ↦ (rLarge m : ℝ)) (row13Vec k v₁ v₂)) ∧
    (Function.Injective (row13Vec k v₁ v₂) →
      ∃ τ : Equiv.Perm (Fin 12), StrictMono (row13Vec k v₁ v₂ ∘ τ) ∧
        MIPFeasible rLarge 1 (row13Vec k v₁ v₂ ∘ τ) ∧
        ∃ Θ : Fin 12 → ℝ, (∀ m, Θ m ∈ doaAngleDomain 1) ∧
          (∀ m, electricalAngle 1 (Θ m) = (row13Vec k v₁ v₂ ∘ τ) m) ∧
          StrictMono Θ ∧ IsAmbiguousDoA 1 (fun m ↦ (rLarge m : ℝ)) Θ) :=
  row_ambiguity_of_blocks _
    (mem_append_of_mem
      (f6Vec_mem_elecAngleDomain k le_rfl (by fin_cases k <;> simp [f6Max_apply]))
      (mem_append_of_mem (f3Vec_mem_elecAngleDomain hv₁.1.le hv₁.2)
        (f3Vec_mem_elecAngleDomain hv₂.1.le hv₂.2)))
    (isRotatedMVS_cexp_append (isRotatedMVS_f6Vec k 0)
      (isRotatedMVS_cexp_append (isRotatedMVS_f3Vec v₁) (isRotatedMVS_f3Vec v₂)))
    ⟨0, by rw [row13Vec_def]; exact (Fin.append_left _ _ 0).trans (f6Vec_zero_first k)⟩

/-- Ambiguity statement for **Row 14** (`6+6`, `L1930`, using repaired `f6Vec` and supplying the
omitted `w ∈ (0, f6Max k₂)`). -/
theorem row14_ambiguity (k₁ k₂ : Fin 6) {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (f6Max k₂)) :
    (∀ m, row14Vec k₁ k₂ w m ∈ elecAngleDomain 1) ∧
    (MvPolynomial.eval (fun m ↦ Complex.exp (Complex.I * ↑(row14Vec k₁ k₂ w m)))
        (TauCeti.diagramSchurPoly 12 ℂ (arrayShape rLarge)) = 0 ∧
      IsAmbiguousElec (fun m ↦ (rLarge m : ℝ)) (row14Vec k₁ k₂ w)) ∧
    (Function.Injective (row14Vec k₁ k₂ w) →
      ∃ τ : Equiv.Perm (Fin 12), StrictMono (row14Vec k₁ k₂ w ∘ τ) ∧
        MIPFeasible rLarge 1 (row14Vec k₁ k₂ w ∘ τ) ∧
        ∃ Θ : Fin 12 → ℝ, (∀ m, Θ m ∈ doaAngleDomain 1) ∧
          (∀ m, electricalAngle 1 (Θ m) = (row14Vec k₁ k₂ w ∘ τ) m) ∧
          StrictMono Θ ∧ IsAmbiguousDoA 1 (fun m ↦ (rLarge m : ℝ)) Θ) :=
  row_ambiguity_of_blocks _
    (mem_append_of_mem
      (f6Vec_mem_elecAngleDomain k₁ le_rfl (by fin_cases k₁ <;> simp [f6Max_apply]))
      (f6Vec_mem_elecAngleDomain k₂ hw.1.le hw.2))
    (isRotatedMVS_cexp_append (isRotatedMVS_f6Vec k₁ 0) (isRotatedMVS_f6Vec k₂ w))
    ⟨0, by rw [row14Vec_def]; exact (Fin.append_left _ _ 0).trans (f6Vec_zero_first k₁)⟩

/-! ### 5. Explicit non-colliding witnesses for every row (all 14 classes, every `k`, `(k₁, k₂)`) -/

private lemma disj_sing_insert {a b : ℝ} {S : Set ℝ} (hab : a ≠ b) (hS : Disjoint ({a} : Set ℝ) S) :
    Disjoint ({a} : Set ℝ) ({b} ∪ S) :=
  Set.disjoint_union_right.mpr ⟨Set.disjoint_singleton.mpr hab, hS⟩

/-- Explicit non-colliding sorted `MIPFeasible` witnesses for **Rows 2, 3, 5, 6, 7, 9** at small
distinct rational shifts in `(0, 1/15)` strictly inside every printed parameter box. -/
theorem rows_2_3_5_6_7_9_noncolliding_witnesses :
    (∃ τ, StrictMono (row2Vec (1/60) (2/60) (3/60) (7/120) ∘ τ) ∧
      MIPFeasible rLarge 1 (row2Vec (1/60) (2/60) (3/60) (7/120) ∘ τ)) ∧
    (∃ τ, StrictMono (row3Vec (1/60) (2/60) (3/60) (7/120) ∘ τ) ∧
      MIPFeasible rLarge 1 (row3Vec (1/60) (2/60) (3/60) (7/120) ∘ τ)) ∧
    (∃ τ, StrictMono (row5Vec (1/60) (2/60) (3/60) ∘ τ) ∧
      MIPFeasible rLarge 1 (row5Vec (1/60) (2/60) (3/60) ∘ τ)) ∧
    (∃ τ, StrictMono (row6Vec (1/60) (2/60) (3/60) ∘ τ) ∧
      MIPFeasible rLarge 1 (row6Vec (1/60) (2/60) (3/60) ∘ τ)) ∧
    (∃ τ, StrictMono (row7Vec (1/60) (2/60) (3/60) ∘ τ) ∧
      MIPFeasible rLarge 1 (row7Vec (1/60) (2/60) (3/60) ∘ τ)) ∧
    (∃ τ, StrictMono (row9Vec (1/60) (2/60) ∘ τ) ∧
      MIPFeasible rLarge 1 (row9Vec (1/60) (2/60) ∘ τ)) := by
  have hd34 : Disjoint ({(3 : ℝ)/60} : Set ℝ) {7/120} := Set.disjoint_singleton.mpr (by norm_num)
  have hd234 : Disjoint ({(2 : ℝ)/60} : Set ℝ) ({3/60} ∪ {7/120}) :=
    disj_sing_insert (by norm_num) (Set.disjoint_singleton.mpr (by norm_num))
  have hd1234 : Disjoint ({(1 : ℝ)/60} : Set ℝ) ({2/60} ∪ ({3/60} ∪ {7/120})) :=
    disj_sing_insert (by norm_num) (disj_sing_insert (by norm_num)
      (Set.disjoint_singleton.mpr (by norm_num)))
  have hd01234 : Disjoint ({(0 : ℝ)} : Set ℝ) ({1/60} ∪ ({2/60} ∪ ({3/60} ∪ {7/120}))) :=
    disj_sing_insert (by norm_num) (disj_sing_insert (by norm_num)
      (disj_sing_insert (by norm_num) (Set.disjoint_singleton.mpr (by norm_num))))
  have hd23 : Disjoint ({(2 : ℝ)/60} : Set ℝ) {3/60} := Set.disjoint_singleton.mpr (by norm_num)
  have hd123 : Disjoint ({(1 : ℝ)/60} : Set ℝ) ({2/60} ∪ {3/60}) :=
    disj_sing_insert (by norm_num) (Set.disjoint_singleton.mpr (by norm_num))
  have hd0123 : Disjoint ({(0 : ℝ)} : Set ℝ) ({1/60} ∪ ({2/60} ∪ {3/60})) :=
    disj_sing_insert (by norm_num) (disj_sing_insert (by norm_num)
      (Set.disjoint_singleton.mpr (by norm_num)))
  have hd12 : Disjoint ({(1 : ℝ)/60} : Set ℝ) {2/60} := Set.disjoint_singleton.mpr (by norm_num)
  have hd012 : Disjoint ({(0 : ℝ)} : Set ℝ) ({1/60} ∪ {2/60}) :=
    disj_sing_insert (by norm_num) (Set.disjoint_singleton.mpr (by norm_num))
  have h2 := (row2_ambiguity (v₁ := 1/60) (v₂ := 2/60) (w₁ := 3/60) (w₂ := 7/120)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2
    ((mod15ShiftSeparated_f2 le_rfl (by norm_num)).append
      ((mod15ShiftSeparated_f2 (by norm_num) (by norm_num)).append
        ((mod15ShiftSeparated_f2 (by norm_num) (by norm_num)).append
          ((mod15ShiftSeparated_f3 (by norm_num) (by norm_num)).append
            (mod15ShiftSeparated_f3 (by norm_num) (by norm_num)) hd34) hd234) hd1234)
      hd01234).injective
  have h3 := (row3_ambiguity (v₁ := 1/60) (v₂ := 2/60) (v₃ := 3/60) (w₁ := 7/120)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2
    ((mod15ShiftSeparated_f3 le_rfl (by norm_num)).append
      ((mod15ShiftSeparated_f2 (by norm_num) (by norm_num)).append
        ((mod15ShiftSeparated_f2 (by norm_num) (by norm_num)).append
          ((mod15ShiftSeparated_f2 (by norm_num) (by norm_num)).append
            (mod15ShiftSeparated_f3 (by norm_num) (by norm_num)) hd34) hd234) hd1234)
      hd01234).injective
  have h5 := (row5_ambiguity (v₁ := 1/60) (v₂ := 2/60) (w := 3/60)
    (by norm_num) (by norm_num) (by norm_num)).2.2
    ((mod15ShiftSeparated_f3 le_rfl (by norm_num)).append
      ((mod15ShiftSeparated_f2 (by norm_num) (by norm_num)).append
        ((mod15ShiftSeparated_f2 (by norm_num) (by norm_num)).append
          (mod15ShiftSeparated_f5 (by norm_num) (by norm_num)) hd23) hd123) hd0123).injective
  have h6 := (row6_ambiguity (v := 1/60) (w := 2/60) (u := 3/60)
    (by norm_num) (by norm_num) (by norm_num)).2.2
    ((mod15ShiftSeparated_f2 le_rfl (by norm_num)).append
      ((mod15ShiftSeparated_f2 (by norm_num) (by norm_num)).append
        ((mod15ShiftSeparated_f3 (by norm_num) (by norm_num)).append
          (mod15ShiftSeparated_f5 (by norm_num) (by norm_num)) hd23) hd123) hd0123).injective
  have h7 := (row7_ambiguity (v₁ := 1/60) (v₂ := 2/60) (w := 3/60)
    (by norm_num) (by norm_num) (by norm_num)).2.2
    ((mod15ShiftSeparated_f5 le_rfl (by norm_num)).append
      ((mod15ShiftSeparated_f2 (by norm_num) (by norm_num)).append
        ((mod15ShiftSeparated_f2 (by norm_num) (by norm_num)).append
          (mod15ShiftSeparated_f3 (by norm_num) (by norm_num)) hd23) hd123) hd0123).injective
  have h9 := (row9_ambiguity (v := 1/60) (w := 2/60) (by norm_num) (by norm_num)).2.2
    ((mod15ShiftSeparated_f5 le_rfl (by norm_num)).append
      ((mod15ShiftSeparated_f2 (by norm_num) (by norm_num)).append
        (mod15ShiftSeparated_f5 (by norm_num) (by norm_num)) hd12) hd012).injective
  exact ⟨let ⟨τ, hm, hf, _⟩ := h2; ⟨τ, hm, hf⟩,
         let ⟨τ, hm, hf, _⟩ := h3; ⟨τ, hm, hf⟩,
         let ⟨τ, hm, hf, _⟩ := h5; ⟨τ, hm, hf⟩,
         let ⟨τ, hm, hf, _⟩ := h6; ⟨τ, hm, hf⟩,
         let ⟨τ, hm, hf, _⟩ := h7; ⟨τ, hm, hf⟩,
         let ⟨τ, hm, hf, _⟩ := h9; ⟨τ, hm, hf⟩⟩

/-- Uniform explicit non-colliding sorted `MIPFeasible` witnesses for **Rows 10, 11, 12, 13, 14**
for EVERY `k, k₁, k₂ : Fin 6` (covering all 12 + 12 + 36 = 60 classes involving `f_6^{(k)}`). -/
theorem rows_10_to_14_noncolliding_witnesses (k k₁ k₂ : Fin 6) :
    (∃ τ, StrictMono (row10Vec k (1/60) (2/60) (3/60) ∘ τ) ∧
      MIPFeasible rLarge 1 (row10Vec k (1/60) (2/60) (3/60) ∘ τ)) ∧
    (∃ τ, StrictMono (row11Vec k (1/60) (2/60) (3/60) ∘ τ) ∧
      MIPFeasible rLarge 1 (row11Vec k (1/60) (2/60) (3/60) ∘ τ)) ∧
    (∃ τ, StrictMono (row12Vec k (1/60) (2/60) ∘ τ) ∧
      MIPFeasible rLarge 1 (row12Vec k (1/60) (2/60) ∘ τ)) ∧
    (∃ τ, StrictMono (row13Vec k (1/60) (2/60) ∘ τ) ∧
      MIPFeasible rLarge 1 (row13Vec k (1/60) (2/60) ∘ τ)) ∧
    (∃ τ, StrictMono (row14Vec k₁ k₂ (1/60) ∘ τ) ∧
      MIPFeasible rLarge 1 (row14Vec k₁ k₂ (1/60) ∘ τ)) := by
  have hk_ge : ∀ j : Fin 6, (1 : ℝ) / 15 ≤ f6Max j := fun j ↦ by
    fin_cases j <;> simp [f6Max_apply] <;> norm_num
  have hd23 : Disjoint ({(2 : ℝ)/60} : Set ℝ) {3/60} := Set.disjoint_singleton.mpr (by norm_num)
  have hd123 : Disjoint ({(1 : ℝ)/60} : Set ℝ) ({2/60} ∪ {3/60}) :=
    disj_sing_insert (by norm_num) (Set.disjoint_singleton.mpr (by norm_num))
  have hd0123 : Disjoint ({(0 : ℝ)} : Set ℝ) ({1/60} ∪ ({2/60} ∪ {3/60})) :=
    disj_sing_insert (by norm_num) (disj_sing_insert (by norm_num)
      (Set.disjoint_singleton.mpr (by norm_num)))
  have hd12 : Disjoint ({(1 : ℝ)/60} : Set ℝ) {2/60} := Set.disjoint_singleton.mpr (by norm_num)
  have hd012 : Disjoint ({(0 : ℝ)} : Set ℝ) ({1/60} ∪ {2/60}) :=
    disj_sing_insert (by norm_num) (Set.disjoint_singleton.mpr (by norm_num))
  have hd01 : Disjoint ({(0 : ℝ)} : Set ℝ) {1/60} := Set.disjoint_singleton.mpr (by norm_num)
  have h10 := (row10_ambiguity k (v₁ := 1/60) (v₂ := 2/60) (w := 3/60)
    (by norm_num) (by norm_num) ⟨by norm_num, lt_of_lt_of_le (by norm_num) (hk_ge k)⟩).2.2
    ((mod15ShiftSeparated_f2 le_rfl (by norm_num)).append
      ((mod15ShiftSeparated_f2 (by norm_num) (by norm_num)).append
        ((mod15ShiftSeparated_f2 (by norm_num) (by norm_num)).append
          (mod15ShiftSeparated_f6 k (by norm_num) (by norm_num)) hd23) hd123) hd0123).injective
  have h11 := (row11_ambiguity k (v₁ := 1/60) (v₂ := 2/60) (v₃ := 3/60)
    (by norm_num) (by norm_num) (by norm_num)).2.2
    ((mod15ShiftSeparated_f6 k le_rfl (by norm_num)).append
      ((mod15ShiftSeparated_f2 (by norm_num) (by norm_num)).append
        ((mod15ShiftSeparated_f2 (by norm_num) (by norm_num)).append
          (mod15ShiftSeparated_f2 (by norm_num) (by norm_num)) hd23) hd123) hd0123).injective
  have h12 := (row12_ambiguity k (v := 1/60) (w := 2/60)
    (by norm_num) ⟨by norm_num, lt_of_lt_of_le (by norm_num) (hk_ge k)⟩).2.2
    ((mod15ShiftSeparated_f3 le_rfl (by norm_num)).append
      ((mod15ShiftSeparated_f3 (by norm_num) (by norm_num)).append
        (mod15ShiftSeparated_f6 k (by norm_num) (by norm_num)) hd12) hd012).injective
  have h13 := (row13_ambiguity k (v₁ := 1/60) (v₂ := 2/60) (by norm_num) (by norm_num)).2.2
    ((mod15ShiftSeparated_f6 k le_rfl (by norm_num)).append
      ((mod15ShiftSeparated_f3 (by norm_num) (by norm_num)).append
        (mod15ShiftSeparated_f3 (by norm_num) (by norm_num)) hd12) hd012).injective
  have h14 := (row14_ambiguity k₁ k₂ (w := 1/60)
    ⟨by norm_num, lt_of_lt_of_le (by norm_num) (hk_ge k₂)⟩).2.2
    ((mod15ShiftSeparated_f6 k₁ le_rfl (by norm_num)).append
      (mod15ShiftSeparated_f6 k₂ (by norm_num) (by norm_num)) hd01).injective
  exact ⟨let ⟨τ, hm, hf, _⟩ := h10; ⟨τ, hm, hf⟩,
         let ⟨τ, hm, hf, _⟩ := h11; ⟨τ, hm, hf⟩,
         let ⟨τ, hm, hf, _⟩ := h12; ⟨τ, hm, hf⟩,
         let ⟨τ, hm, hf, _⟩ := h13; ⟨τ, hm, hf⟩,
         let ⟨τ, hm, hf, _⟩ := h14; ⟨τ, hm, hf⟩⟩

/-! ### 6. Raw-ordering failure and interior-collision counterexamples (Table IV,
`tab:BigArrayAmbs`) -/

/-- Raw concatenation in `row1Vec` is NEVER strictly increasing (`entry 1 = 0 > π(v₁ - 1) =
entry 2`), illustrating why sorting by a permutation `τ ∈ S_12` is necessary. -/
theorem not_strictMono_row1Vec {v₁ v₂ v₃ v₄ v₅ : ℝ} (hv₁ : v₁ < 1) :
    ¬ StrictMono (row1Vec v₁ v₂ v₃ v₄ v₅) := fun hmono ↦ by
  have hlt := hmono (by decide : (1 : Fin 12) < 2)
  have h1 : (1 : Fin 12) = Fin.castAdd 10 (1 : Fin 2) := rfl
  have h2 : (2 : Fin 12) = Fin.natAdd 2 (Fin.castAdd 8 (0 : Fin 2)) := rfl
  rw [row1Vec_def, h1, h2, Fin.append_left, Fin.append_right, Fin.append_left] at hlt
  simp only [f2Vec_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero] at hlt
  nlinarith [Real.pi_pos]

/-- Interior collision in **Row 2** inside the paper's stated box (`v₁ = w₁ = 1/6`):
`f_2(1/6)[0] = f_3(1/6)[0]`, so `row2Vec` is not injective. -/
theorem not_injective_row2_collision :
    ¬ Function.Injective (row2Vec (1 / 6) (1 / 3) (1 / 6) (1 / 4)) := fun hinj ↦ by
  have heq : row2Vec (1 / 6) (1 / 3) (1 / 6) (1 / 4) 2 =
      row2Vec (1 / 6) (1 / 3) (1 / 6) (1 / 4) 6 := by
    have h2 : (2 : Fin 12) = Fin.natAdd 2 (Fin.castAdd 8 (0 : Fin 2)) := rfl
    have h6 : (6 : Fin 12) =
        Fin.natAdd 2 (Fin.natAdd 2 (Fin.natAdd 2 (Fin.castAdd 3 (0 : Fin 3)))) := rfl
    rw [row2Vec_def, h2, h6]
    simp only [Fin.append_left, Fin.append_right]
    simp [f2Vec_apply, f3Vec_apply]
  exact absurd (hinj heq) (by decide)

/-- Interior collision in **Row 3** (`L1899`) inside the printed box (`v₁ = w₁ = 1/6`):
`f_2(1/6)[0] = -5π/6 = f_3(1/6)[0]`, so `row3Vec` is not injective. -/
theorem not_injective_row3_collision :
    ¬ Function.Injective (row3Vec (1 / 6) (1 / 4) (1 / 3) (1 / 6)) := fun hinj ↦ by
  have heq : row3Vec (1 / 6) (1 / 4) (1 / 3) (1 / 6) 3 =
      row3Vec (1 / 6) (1 / 4) (1 / 3) (1 / 6) 9 := by
    have h3 : (3 : Fin 12) = Fin.natAdd 3 (Fin.castAdd 7 (0 : Fin 2)) := rfl
    have h9 : (9 : Fin 12) =
        Fin.natAdd 3 (Fin.natAdd 2 (Fin.natAdd 2 (Fin.natAdd 2 (0 : Fin 3)))) := rfl
    rw [row3Vec_def, h3, h9]
    simp only [Fin.append_left, Fin.append_right]
    simp [f2Vec_apply, f3Vec_apply]
  exact absurd (hinj heq) (by decide)

/-- Interior collision in **Row 5** (`L1909`) inside the printed box (`v₁ = w = 1/10`):
`f_2(1/10)[0] = -9π/10 = f_5(1/10)[0]`, so `row5Vec` is not injective. -/
theorem not_injective_row5_collision :
    ¬ Function.Injective (row5Vec (1 / 10) (1 / 4) (1 / 10)) := fun hinj ↦ by
  have heq : row5Vec (1 / 10) (1 / 4) (1 / 10) 3 = row5Vec (1 / 10) (1 / 4) (1 / 10) 7 := by
    have h3 : (3 : Fin 12) = Fin.natAdd 3 (Fin.castAdd 7 (0 : Fin 2)) := rfl
    have h7 : (7 : Fin 12) = Fin.natAdd 3 (Fin.natAdd 2 (Fin.natAdd 2 (0 : Fin 5))) := rfl
    rw [row5Vec_def, h3, h7]
    simp only [Fin.append_left, Fin.append_right]
    simp [f2Vec_apply, f5Vec_apply]
  exact absurd (hinj heq) (by decide)

/-- Interior collision in **Row 6** (`L1910`) at `u = 1/5` (inside the printed `0 < u < 1/3` and
Table III's (`tab:fDef`) `0 < u < 2/5`): `f_2(0)[1] = 0 = f_5(1/5)[2]`. -/
theorem not_injective_row6_collision :
    ¬ Function.Injective (row6Vec (1 / 4) (1 / 6) (1 / 5)) := fun hinj ↦ by
  have heq : row6Vec (1 / 4) (1 / 6) (1 / 5) 1 = row6Vec (1 / 4) (1 / 6) (1 / 5) 9 := by
    have h1 : (1 : Fin 12) = Fin.castAdd 10 (1 : Fin 2) := rfl
    have h9 : (9 : Fin 12) = Fin.natAdd 2 (Fin.natAdd 2 (Fin.natAdd 3 (2 : Fin 5))) := rfl
    rw [row6Vec_def, h1, h9]
    simp only [Fin.append_left, Fin.append_right]
    simp [f2Vec_apply, f5Vec_apply]
  exact absurd (hinj heq) (by decide)

/-- Interior collision in **Row 7** (`L1911`) inside the printed box (`v₁ = w = 1/6`):
`f_2(1/6)[0] = -5π/6 = f_3(1/6)[0]`, so `row7Vec` is not injective. -/
theorem not_injective_row7_collision :
    ¬ Function.Injective (row7Vec (1 / 6) (1 / 4) (1 / 6)) := fun hinj ↦ by
  have heq : row7Vec (1 / 6) (1 / 4) (1 / 6) 5 = row7Vec (1 / 6) (1 / 4) (1 / 6) 9 := by
    have h5 : (5 : Fin 12) = Fin.natAdd 5 (Fin.castAdd 5 (0 : Fin 2)) := rfl
    have h9 : (9 : Fin 12) = Fin.natAdd 5 (Fin.natAdd 2 (Fin.natAdd 2 (0 : Fin 3))) := rfl
    rw [row7Vec_def, h5, h9]
    simp only [Fin.append_left, Fin.append_right]
    simp [f2Vec_apply, f3Vec_apply]
  exact absurd (hinj heq) (by decide)

/-- Interior collision in **Row 9** (`L1916`) inside the printed box (`v = w = 1/10`):
`f_2(1/10)[0] = -9π/10 = f_5(1/10)[0]`, so `row9Vec` is not injective. -/
theorem not_injective_row9_collision :
    ¬ Function.Injective (row9Vec (1 / 10) (1 / 10)) := fun hinj ↦ by
  have heq : row9Vec (1 / 10) (1 / 10) 5 = row9Vec (1 / 10) (1 / 10) 7 := by
    have h5 : (5 : Fin 12) = Fin.natAdd 5 (Fin.castAdd 5 (0 : Fin 2)) := rfl
    have h7 : (7 : Fin 12) = Fin.natAdd 5 (Fin.natAdd 2 (0 : Fin 5)) := rfl
    rw [row9Vec_def, h5, h7]
    simp only [Fin.append_left, Fin.append_right]
    simp [f2Vec_apply, f5Vec_apply]
  exact absurd (hinj heq) (by decide)

/-- Interior collision in **Row 10** (`L1920`) for every `k : Fin 6` (`v₁ = w = 1/30`):
`1/30 ∈ (0, f6Max k)` and `f_2(1/30)[0] = -29π/30 = f_6^{(k)}(1/30)[0]`. -/
theorem not_injective_row10_collision (k : Fin 6) :
    ¬ Function.Injective (row10Vec k (1 / 30) (1 / 4) (1 / 30)) := fun hinj ↦ by
  have heq : row10Vec k (1 / 30) (1 / 4) (1 / 30) 2 =
      row10Vec k (1 / 30) (1 / 4) (1 / 30) 6 := by
    have h2 : (2 : Fin 12) = Fin.natAdd 2 (Fin.castAdd 8 (0 : Fin 2)) := rfl
    have h6 : (6 : Fin 12) = Fin.natAdd 2 (Fin.natAdd 2 (Fin.natAdd 2 (0 : Fin 6))) := rfl
    rw [row10Vec_def, h2, h6]
    simp only [Fin.append_left, Fin.append_right, f2Vec_apply, Matrix.cons_val_zero]
    fin_cases k <;> simp [f6Vec_def, f6LiteralVec_def]
  exact absurd (hinj heq) (by decide)

/-- Explicit interior collisions in **Row 11** (`L1921`) inside `0 < v₁ < v₂ < v₃ < 1/2`:
at `k = 0` (`f_6^{(1)}`) with `v₁ = 1/15` (`f_6^{(1)}(0)[1] = -14π/15 = f_2(1/15)[0]`), and at
repaired `k = 4` (`f_6^{(5)}`) with `v₁ = 2/15` (`f_6^{(5)}(0)[3] = 2π/15 = f_2(2/15)[1]`). -/
theorem not_injective_row11_collision :
    ¬ Function.Injective (row11Vec 0 (1 / 15) (1 / 4) (1 / 3)) ∧
    ¬ Function.Injective (row11Vec 4 (2 / 15) (1 / 4) (1 / 3)) := by
  refine ⟨fun hinj ↦ ?_, fun hinj ↦ ?_⟩
  · have heq : row11Vec 0 (1 / 15) (1 / 4) (1 / 3) 1 =
        row11Vec 0 (1 / 15) (1 / 4) (1 / 3) 6 := by
      have h1 : (1 : Fin 12) = Fin.castAdd 6 (1 : Fin 6) := rfl
      have h6 : (6 : Fin 12) = Fin.natAdd 6 (Fin.castAdd 4 (0 : Fin 2)) := rfl
      rw [row11Vec_def, h1, h6]
      simp only [Fin.append_left, Fin.append_right]
      simp [f6Vec_def, f6LiteralVec_def, f2Vec_apply]; ring
    exact absurd (hinj heq) (by decide)
  · have heq : row11Vec 4 (2 / 15) (1 / 4) (1 / 3) 3 =
        row11Vec 4 (2 / 15) (1 / 4) (1 / 3) 7 := by
      have h3 : (3 : Fin 12) = Fin.castAdd 6 (3 : Fin 6) := rfl
      have h7 : (7 : Fin 12) = Fin.natAdd 6 (Fin.castAdd 4 (1 : Fin 2)) := rfl
      rw [row11Vec_def, h3, h7]
      simp only [Fin.append_left, Fin.append_right]
      simp [f6Vec_def, f2Vec_apply]
    exact absurd (hinj heq) (by decide)

/-- Every choice `k : Fin 6` in **Row 11** (`L1921`) admits an interior collision strictly inside
`0 < v₁ < v₂ < v₃ < 1/2`. -/
theorem exists_not_injective_row11 (k : Fin 6) :
    ∃ v₁ v₂ v₃ : ℝ, 0 < v₁ ∧ v₁ < v₂ ∧ v₂ < v₃ ∧ v₃ < 1 / 2 ∧
      ¬ Function.Injective (row11Vec k v₁ v₂ v₃) := by
  fin_cases k
  · exact ⟨1 / 15, 1 / 4, 1 / 3, by norm_num, by norm_num, by norm_num, by norm_num,
      not_injective_row11_collision.1⟩
  · refine ⟨2 / 15, 1 / 4, 1 / 3, by norm_num, by norm_num, by norm_num, by norm_num, fun hinj ↦ ?_⟩
    have heq : row11Vec 1 (2 / 15) (1 / 4) (1 / 3) 3 =
        row11Vec 1 (2 / 15) (1 / 4) (1 / 3) 7 := by
      have h3 : (3 : Fin 12) = Fin.castAdd 6 (3 : Fin 6) := rfl
      have h7 : (7 : Fin 12) = Fin.natAdd 6 (Fin.castAdd 4 (1 : Fin 2)) := rfl
      rw [row11Vec_def, h3, h7]
      simp only [Fin.append_left, Fin.append_right]
      simp [f6Vec_def, f6LiteralVec_def, f2Vec_apply]
    exact absurd (hinj heq) (by decide)
  · refine ⟨1 / 10, 1 / 5, 2 / 5, by norm_num, by norm_num, by norm_num, by norm_num, fun hinj ↦ ?_⟩
    have heq : row11Vec 2 (1 / 10) (1 / 5) (2 / 5) 1 =
        row11Vec 2 (1 / 10) (1 / 5) (2 / 5) 10 := by
      have h1 : (1 : Fin 12) = Fin.castAdd 6 (1 : Fin 6) := rfl
      have h10 : (10 : Fin 12) =
          Fin.natAdd 6 (Fin.natAdd 2 (Fin.natAdd 2 (0 : Fin 2))) := rfl
      rw [row11Vec_def, h1, h10]
      simp only [Fin.append_left, Fin.append_right]
      simp [f6Vec_def, f6LiteralVec_def, f2Vec_apply]; ring
    exact absurd (hinj heq) (by decide)
  · refine ⟨1 / 5, 1 / 4, 1 / 3, by norm_num, by norm_num, by norm_num, by norm_num, fun hinj ↦ ?_⟩
    have heq : row11Vec 3 (1 / 5) (1 / 4) (1 / 3) 3 =
        row11Vec 3 (1 / 5) (1 / 4) (1 / 3) 7 := by
      have h3 : (3 : Fin 12) = Fin.castAdd 6 (3 : Fin 6) := rfl
      have h7 : (7 : Fin 12) = Fin.natAdd 6 (Fin.castAdd 4 (1 : Fin 2)) := rfl
      rw [row11Vec_def, h3, h7]
      simp only [Fin.append_left, Fin.append_right]
      simp [f6Vec_def, f6LiteralVec_def, f2Vec_apply]
    exact absurd (hinj heq) (by decide)
  · exact ⟨2 / 15, 1 / 4, 1 / 3, by norm_num, by norm_num, by norm_num, by norm_num,
      not_injective_row11_collision.2⟩
  · refine ⟨1 / 15, 1 / 4, 1 / 3, by norm_num, by norm_num, by norm_num, by norm_num, fun hinj ↦ ?_⟩
    have heq : row11Vec 5 (1 / 15) (1 / 4) (1 / 3) 1 =
        row11Vec 5 (1 / 15) (1 / 4) (1 / 3) 6 := by
      have h1 : (1 : Fin 12) = Fin.castAdd 6 (1 : Fin 6) := rfl
      have h6 : (6 : Fin 12) = Fin.natAdd 6 (Fin.castAdd 4 (0 : Fin 2)) := rfl
      rw [row11Vec_def, h1, h6]
      simp only [Fin.append_left, Fin.append_right]
      simp [f6Vec_def, f6LiteralVec_def, f2Vec_apply]; ring
    exact absurd (hinj heq) (by decide)

/-- Interior collision in **Row 12** (`L1925`) at `v = 1/3, w = 1/3, k = 0` (inside printed
`0 < v < 1/2` and Table III's (`tab:fDef`) `0 < w < 2/5`): `f_3(1/3)[0] = f_6^{(1)}(1/3)[0]`. -/
theorem not_injective_row12_collision :
    ¬ Function.Injective (row12Vec 0 (1 / 3) (1 / 3)) := fun hinj ↦ by
  have heq : row12Vec 0 (1 / 3) (1 / 3) 3 = row12Vec 0 (1 / 3) (1 / 3) 6 := by
    have h3 : (3 : Fin 12) = Fin.natAdd 3 (Fin.castAdd 6 (0 : Fin 3)) := rfl
    have h6 : (6 : Fin 12) = Fin.natAdd 3 (Fin.natAdd 3 (0 : Fin 6)) := rfl
    rw [row12Vec_def, h3, h6]
    simp only [Fin.append_left, Fin.append_right]
    simp [f3Vec_apply, f6Vec_def, f6LiteralVec_def]
  exact absurd (hinj heq) (by decide)

/-- Explicit interior collisions in **Row 13** (`L1926`) inside `0 < v₁ < v₂ < 1/3`:
at `k = 0` (`f_6^{(1)}`) with `v₁ = 1/15` (`f_6^{(1)}(0)[1] = -14π/15 = f_3(1/15)[0]`), and at
`k = 1` (`f_6^{(2)}`) with `v₂ = 4/15` (`f_6^{(2)}(0)[5] = 3π/5 = f_3(4/15)[2]`). -/
theorem not_injective_row13_collision :
    ¬ Function.Injective (row13Vec 0 (1 / 15) (1 / 4)) ∧
    ¬ Function.Injective (row13Vec 1 (1 / 6) (4 / 15)) := by
  refine ⟨fun hinj ↦ ?_, fun hinj ↦ ?_⟩
  · have heq : row13Vec 0 (1 / 15) (1 / 4) 1 = row13Vec 0 (1 / 15) (1 / 4) 6 := by
      have h1 : (1 : Fin 12) = Fin.castAdd 6 (1 : Fin 6) := rfl
      have h6 : (6 : Fin 12) = Fin.natAdd 6 (Fin.castAdd 3 (0 : Fin 3)) := rfl
      rw [row13Vec_def, h1, h6]
      simp only [Fin.append_left, Fin.append_right]
      simp [f6Vec_def, f6LiteralVec_def, f3Vec_apply]; ring
    exact absurd (hinj heq) (by decide)
  · have heq : row13Vec 1 (1 / 6) (4 / 15) 5 = row13Vec 1 (1 / 6) (4 / 15) 11 := by
      have h5 : (5 : Fin 12) = Fin.castAdd 6 (5 : Fin 6) := rfl
      have h11 : (11 : Fin 12) = Fin.natAdd 6 (Fin.natAdd 3 (2 : Fin 3)) := rfl
      rw [row13Vec_def, h5, h11]
      simp only [Fin.append_left, Fin.append_right]
      simp [f6Vec_def, f6LiteralVec_def, f3Vec_apply]; ring
    exact absurd (hinj heq) (by decide)

/-- Every choice `k : Fin 6` in **Row 13** (`L1926`) admits an interior collision strictly inside
`0 < v₁ < v₂ < 1/3`. -/
theorem exists_not_injective_row13 (k : Fin 6) :
    ∃ v₁ v₂ : ℝ, 0 < v₁ ∧ v₁ < v₂ ∧ v₂ < 1 / 3 ∧ ¬ Function.Injective (row13Vec k v₁ v₂) := by
  fin_cases k
  · exact ⟨1 / 15, 1 / 4, by norm_num, by norm_num, by norm_num, not_injective_row13_collision.1⟩
  · exact ⟨1 / 6, 4 / 15, by norm_num, by norm_num, by norm_num, not_injective_row13_collision.2⟩
  · refine ⟨2 / 15, 1 / 4, by norm_num, by norm_num, by norm_num, fun hinj ↦ ?_⟩
    have heq : row13Vec 2 (2 / 15) (1 / 4) 2 = row13Vec 2 (2 / 15) (1 / 4) 7 := by
      have h2 : (2 : Fin 12) = Fin.castAdd 6 (2 : Fin 6) := rfl
      have h7 : (7 : Fin 12) = Fin.natAdd 6 (Fin.castAdd 3 (1 : Fin 3)) := rfl
      rw [row13Vec_def, h2, h7]
      simp only [Fin.append_left, Fin.append_right]
      simp [f6Vec_def, f6LiteralVec_def, f3Vec_apply]; ring
    exact absurd (hinj heq) (by decide)
  · refine ⟨2 / 15, 1 / 4, by norm_num, by norm_num, by norm_num, fun hinj ↦ ?_⟩
    have heq : row13Vec 3 (2 / 15) (1 / 4) 2 = row13Vec 3 (2 / 15) (1 / 4) 7 := by
      have h2 : (2 : Fin 12) = Fin.castAdd 6 (2 : Fin 6) := rfl
      have h7 : (7 : Fin 12) = Fin.natAdd 6 (Fin.castAdd 3 (1 : Fin 3)) := rfl
      rw [row13Vec_def, h2, h7]
      simp only [Fin.append_left, Fin.append_right]
      simp [f6Vec_def, f6LiteralVec_def, f3Vec_apply]; ring
    exact absurd (hinj heq) (by decide)
  · refine ⟨1 / 15, 1 / 4, by norm_num, by norm_num, by norm_num, fun hinj ↦ ?_⟩
    have heq : row13Vec 4 (1 / 15) (1 / 4) 2 = row13Vec 4 (1 / 15) (1 / 4) 7 := by
      have h2 : (2 : Fin 12) = Fin.castAdd 6 (2 : Fin 6) := rfl
      have h7 : (7 : Fin 12) = Fin.natAdd 6 (Fin.castAdd 3 (1 : Fin 3)) := rfl
      rw [row13Vec_def, h2, h7]
      simp only [Fin.append_left, Fin.append_right]
      simp [f6Vec_def, f3Vec_apply]; ring
    exact absurd (hinj heq) (by decide)
  · refine ⟨1 / 15, 1 / 4, by norm_num, by norm_num, by norm_num, fun hinj ↦ ?_⟩
    have heq : row13Vec 5 (1 / 15) (1 / 4) 1 = row13Vec 5 (1 / 15) (1 / 4) 6 := by
      have h1 : (1 : Fin 12) = Fin.castAdd 6 (1 : Fin 6) := rfl
      have h6 : (6 : Fin 12) = Fin.natAdd 6 (Fin.castAdd 3 (0 : Fin 3)) := rfl
      rw [row13Vec_def, h1, h6]
      simp only [Fin.append_left, Fin.append_right]
      simp [f6Vec_def, f6LiteralVec_def, f3Vec_apply]; ring
    exact absurd (hinj heq) (by decide)

/-- Interior collision in **Row 14** (`L1930`) at `(k₁, k₂) = (0, 0), w = 1/15 ∈ (0, 2/5)`:
`f_6^{(1)}(0)[1] = -14π/15 = f_6^{(1)}(1/15)[0]`. -/
theorem not_injective_row14_collision :
    ¬ Function.Injective (row14Vec 0 0 (1 / 15)) := fun hinj ↦ by
  have heq : row14Vec 0 0 (1 / 15) 1 = row14Vec 0 0 (1 / 15) 6 := by
    have h1 : (1 : Fin 12) = Fin.castAdd 6 (1 : Fin 6) := rfl
    have h6 : (6 : Fin 12) = Fin.natAdd 6 (0 : Fin 6) := rfl
    rw [row14Vec_def, h1, h6, Fin.append_left, Fin.append_right]
    simp only [f6Vec_def, f6LiteralVec_def, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  exact absurd (hinj heq) (by decide)

/-! ### 7. Uniform ambiguity (`L1864-1878`): disproof and sharp repair -/

/-- The 11-entry uniform vector printed verbatim in `ex:LargeArray` (`L1867-1871`), which omits
the leading `-π` and has length `11 < 12`. -/
noncomputable def rLargeUniformPrinted11 : Fin 11 → ℝ :=
  fun i ↦ -Real.pi * ((5 - (i.1 : ℝ)) / 6)

/-- Definitional unfolding of `rLargeUniformPrinted11`. -/
theorem rLargeUniformPrinted11_def :
    rLargeUniformPrinted11 = fun i : Fin 11 ↦ -Real.pi * ((5 - (i.1 : ℝ)) / 6) := by rfl

/-- Evaluation of `rLargeUniformPrinted11`. -/
@[simp]
theorem rLargeUniformPrinted11_apply (i : Fin 11) :
    rLargeUniformPrinted11 i = -Real.pi * ((5 - (i.1 : ℝ)) / 6) := by rfl

/-- **Discrepancy on printed uniform vector (`L1867-1871`)**: `rLargeUniformPrinted11`
has length `11 < 12` and omits `-π` (none of its 11 entries equals `-π`). -/
theorem rLargeUniformPrinted11_missing_neg_pi :
    (11 : ℕ) < 12 ∧ ∀ i : Fin 11, rLargeUniformPrinted11 i ≠ -Real.pi := by
  refine ⟨by decide, fun i h ↦ ?_⟩
  rw [rLargeUniformPrinted11_apply] at h
  have h1 : (5 - (i.1 : ℝ)) / 6 = 1 :=
    mul_left_cancel₀ (neg_ne_zero.mpr Real.pi_ne_zero) (by linarith :
      -Real.pi * ((5 - (i.1 : ℝ)) / 6) = -Real.pi * 1)
  have hi : (0 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_nonneg i.1
  linarith

/-- Repaired 12-entry uniform electrical-angle ambiguity for `rLarge` (`findAllUniformAGS` at
`i = 0, j = 11, c m = m`): `Φ_m = -π (1 - m / 6)` for `m = 0, …, 11`. -/
noncomputable def rLargeUniformAngle : Fin 12 → ℝ :=
  fun m ↦ -Real.pi * (1 - (m.1 : ℝ) / 6)

/-- Definitional unfolding of `rLargeUniformAngle`. -/
theorem rLargeUniformAngle_def :
    rLargeUniformAngle = fun m : Fin 12 ↦ -Real.pi * (1 - (m.1 : ℝ) / 6) := by rfl

/-- Evaluation of `rLargeUniformAngle`. -/
@[simp]
theorem rLargeUniformAngle_apply (m : Fin 12) :
    rLargeUniformAngle m = -Real.pi * (1 - (m.1 : ℝ) / 6) := by rfl

/-- The trailing 11 entries of `rLargeUniformAngle` match `rLargeUniformPrinted11` verbatim. -/
theorem rLargeUniformAngle_succ_eq_printed (i : Fin 11) :
    rLargeUniformAngle i.succ = rLargeUniformPrinted11 i := by
  simp only [rLargeUniformAngle_apply, rLargeUniformPrinted11_apply, Fin.val_succ, Nat.cast_add,
    Nat.cast_one]
  ring

/-- `rLargeUniformAngle` coincides with `uniformPartAngle` at `i = 0, j = 11, c m = m`. -/
theorem rLargeUniformAngle_eq_uniformPartAngle :
    rLargeUniformAngle = uniformPartAngle (fun m ↦ (rLarge m : ℝ)) 0 11 (fun m ↦ m.1) := by
  ext m
  simp only [rLargeUniformAngle_apply, uniformPartAngle_apply, rLarge_apply, Matrix.cons_val_zero,
    Matrix.cons_val, Nat.cast_zero, zero_sub, abs_neg]
  have h12 : |(12 : ℝ)| = 12 := by norm_num
  rw [Nat.cast_ofNat, h12]; ring

/-- `rLargeUniformAngle` is strictly increasing. -/
theorem strictMono_rLargeUniformAngle : StrictMono rLargeUniformAngle := by
  rw [rLargeUniformAngle_eq_uniformPartAngle]
  exact uniformPartAngle_strictMono _ (by simp [rLarge_apply]) (fun _ _ h ↦ h)

/-- Every entry of `rLargeUniformAngle` lies in `elecAngleDomain 1 = [-π, π)`. -/
theorem rLargeUniformAngle_mem_elecAngleDomain (m : Fin 12) :
    rLargeUniformAngle m ∈ elecAngleDomain 1 := by
  rw [rLargeUniformAngle_eq_uniformPartAngle]
  exact uniformPartAngle_mem_elecAngleDomain _ (by simp [rLarge_apply]) _
    (fun l ↦ by simp [rLarge_apply]) m

/-- `rLargeUniformAngle` is electrically ambiguous for `rLarge`. -/
theorem rLargeUniformAngle_isAmbiguousElec :
    IsAmbiguousElec (fun m ↦ (rLarge m : ℝ)) rLargeUniformAngle := by
  rw [rLargeUniformAngle_eq_uniformPartAngle]
  exact (uniformPartAmb_isAmbiguousElec _ (by decide) (by simp [rLarge_apply]) _).1

/-- `rLargeUniformAngle` lifts to 12 strictly increasing ambiguous DoAs in `doaAngleDomain 1`. -/
theorem rLargeUniformAngle_isAmbiguousDoA :
    ∃ Θ : Fin 12 → ℝ,
      (∀ m, Θ m ∈ doaAngleDomain 1) ∧
      (∀ m, electricalAngle 1 (Θ m) = rLargeUniformAngle m) ∧
      StrictMono Θ ∧ IsAmbiguousDoA 1 (fun m ↦ (rLarge m : ℝ)) Θ := by
  obtain ⟨Θ, hmem, heq, hamb, _⟩ := uniformPartAmb_isAmbiguousDoA
    (fun m ↦ (rLarge m : ℝ)) (by decide : (0 : Fin 12) ≠ 11) (by simp [rLarge_apply])
    (fun m ↦ m.1) (fun l ↦ by simp [rLarge_apply])
  simp_rw [← rLargeUniformAngle_eq_uniformPartAngle] at heq
  exact ⟨Θ, hmem, heq, strictMono_doa_of_strictMono_elec strictMono_rLargeUniformAngle hmem heq,
    hamb⟩

/-- `rLargeUniformAngle` is realized by a full feasible MIP solution (`MIPFeasible rLarge 1`). -/
theorem rLargeUniformAngle_mipFeasible : MIPFeasible rLarge 1 rLargeUniformAngle := by
  have h := findAllUniformAGS (hM := by decide) rLarge_ge rLarge_sub_mono
    (by norm_num : (0 : ℝ) < 1) le_rfl (by decide : (0 : Fin 12) ≠ 11)
    (by simp [rLarge_apply] : rLarge 0 ≠ rLarge 11) (c := fun m : Fin 12 ↦ m.1) (fun _ _ h ↦ h)
    (fun l ↦ by simp [rLarge_apply])
  have hΦ : (fun l : Fin 12 ↦
      (1 : ℝ) *
        (-Real.pi * (1 - 2 * (l.1 : ℝ) / |(1 : ℝ) * (rLarge 0 : ℝ) - 1 * (rLarge 11 : ℝ)|)) -
        ((1 : ℝ) * (-Real.pi * (1 - 2 * ((⟨0, by decide⟩ : Fin 12).1 : ℝ) /
          |(1 : ℝ) * (rLarge 0 : ℝ) - 1 * (rLarge 11 : ℝ)|)) + Real.pi * 1)) =
      rLargeUniformAngle := by
    rw [h.2.2.2.1 rfl]
    ext m
    simp only [one_mul, rLargeUniformAngle_eq_uniformPartAngle, uniformPartAngle_apply]
  rw [← hΦ]; exact h.2.2.2.2.2.2

/-- **Sharp repair of uniform-ambiguity membership (`L1873-1878`)**: `rLargeUniformAngle` equals
a permutation of Row 1 at `(1/6, 2/6, 3/6, 4/6, 5/6)` (inside Table III's (`tab:fDef`) `(0, 1)`). -/
theorem rLargeUniformAngle_eq_row1_perm :
    ∃ τ : Equiv.Perm (Fin 12),
      rLargeUniformAngle = row1Vec (1 / 6) (2 / 6) (3 / 6) (4 / 6) (5 / 6) ∘ τ := by
  let f : Fin 12 → Fin 12 := fun m ↦ ⟨2 * (m.1 % 6) + m.1 / 6, by omega⟩
  let g : Fin 12 → Fin 12 := fun k ↦ ⟨k.1 / 2 + 6 * (k.1 % 2), by omega⟩
  let τ : Equiv.Perm (Fin 12) :=
    ⟨f, g, fun i ↦ Fin.ext (by dsimp [f, g]; omega), fun i ↦ Fin.ext (by dsimp [f, g]; omega)⟩
  have hinv : ∀ k : Fin (2 + (2 + (2 + (2 + (2 + 2))))),
      row1Vec (1 / 6) (2 / 6) (3 / 6) (4 / 6) (5 / 6) k = rLargeUniformAngle (τ.symm k) := by
    rw [row1Vec_def]
    refine Fin.addCases (fun j ↦ ?_) (Fin.addCases (fun j ↦ ?_) (Fin.addCases (fun j ↦ ?_)
      (Fin.addCases (fun j ↦ ?_) (Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_)))))
    all_goals
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
        simp only [Fin.append_left, Fin.append_right, f2Vec_apply, rLargeUniformAngle_apply] <;>
        dsimp only [τ, Equiv.coe_fn_symm_mk, g] <;>
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] <;>
        norm_num
  refine ⟨τ, funext fun m ↦ ?_⟩
  rw [Function.comp_apply, hinv (τ m), Equiv.symm_apply_apply]

/-- **Disproof of Row 1 half-scaled box (`L1892`)**: NO parameter tuple satisfying
`0 < v₁ < v₂ < v₃ < v₄ < v₅ < 1/2` realizes `rLargeUniformAngle` (even up to permutation),
because `rLargeUniformAngle 11 = 5π/6 ≥ π/2` while every entry of `row1Vec` is `< π/2`. -/
theorem not_rLargeUniformAngle_in_row1_half_box {v₁ v₂ v₃ v₄ v₅ : ℝ}
    (h01 : 0 < v₁) (h12 : v₁ < v₂) (h23 : v₂ < v₃) (h34 : v₃ < v₄)
    (h45 : v₄ < v₅) (h5 : v₅ < 1 / 2) :
    ¬ ∃ τ : Equiv.Perm (Fin 12), rLargeUniformAngle = row1Vec v₁ v₂ v₃ v₄ v₅ ∘ τ := by
  rintro ⟨τ, hτ⟩
  have hlt : ∀ m : Fin 12, row1Vec v₁ v₂ v₃ v₄ v₅ m < Real.pi / 2 := by
    have h2 : ∀ v : ℝ, v < 1 / 2 → ∀ i : Fin 2, f2Vec v i < Real.pi / 2 := fun v hv i ↦ by
      fin_cases i <;> simp [f2Vec_apply] <;> nlinarith [Real.pi_pos]
    exact mem_append_of_mem (S := Set.Iio (Real.pi / 2)) (h2 0 (by norm_num))
      (mem_append_of_mem (h2 v₁ (by linarith))
        (mem_append_of_mem (h2 v₂ (by linarith))
          (mem_append_of_mem (h2 v₃ (by linarith))
            (mem_append_of_mem (h2 v₄ (by linarith)) (h2 v₅ h5)))))
  have h11 : rLargeUniformAngle 11 = row1Vec v₁ v₂ v₃ v₄ v₅ (τ 11) := congrFun hτ 11
  have hlt11 := hlt (τ 11)
  rw [← h11, rLargeUniformAngle_apply] at hlt11
  have hval : ((11 : Fin 12).1 : ℝ) = 11 := by norm_num
  rw [hval] at hlt11
  linarith [Real.pi_pos]

end Papers.arxiv_2110_10756
