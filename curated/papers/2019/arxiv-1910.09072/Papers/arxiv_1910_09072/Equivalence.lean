module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vrunda Dave, Taylor Dohmen, Shankara
   Narayana Krishna, Ashutosh Trivedi, "Regular Model Checking with Regular Relations",
   arXiv:1910.09072, https://arxiv.org/abs/1910.09072. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1910_09072.Defs
import Papers.arxiv_1910_09072.BuchiMuller
import Papers.arxiv_1910_09072.Relabeling
import Papers.arxiv_1910_09072.NSSTToMSOT
import Papers.arxiv_1910_09072.Uniformize
import Papers.arxiv_1910_09072.Composition
import Papers.arxiv_1910_09072.MSOTToNSST

/-!
# Theorem 1: Equivalence of MSO and Streaming ω-String Transducers

This module combines the inclusions proved in `BuchiMuller`, `Relabeling`, `NSSTToMSOT`,
`Uniformize`, `Composition`, and `MSOTToNSST` to establish **Theorem 1 (`thm:mso_nsst_eq`)** and
composition closure for `NBT` and `NMT` transducers (`main.tex`, Section 3.2):

## Main results

* `isRegularRelation_iff_isNBTDefinable` and `isRegularRelation_iff_isNMTDefinable`:
  regular relations (`ω-NMSOT`) coincide with `NBT`-definable and `NMT`-definable relations.
* `isRegularFunction_iff_isFunctionalNMTDefinable` and
  `isRegularFunction_iff_isFunctionalNBTDefinable`: regular functions (`ω-DMSOT`) coincide with
  functional `NMT`-definable and functional `NBT`-definable relations.
* `IsNBTDefinable.comp` and `IsNMTDefinable.comp`: closure of `NBT`-definable and
  `NMT`-definable relations under relational composition.
-/

public section

open Set Cslib

namespace Papers.arxiv_1910_09072

universe u

section Theorem1

/-- Every regular function (`ω-DMSOT`-definable relation) over finite alphabets is
`NMT`-definable. -/
theorem isNMTDefinable_of_isRegularFunction {A B : Type u} [Finite A] [Finite B]
    {R : Set (ωSequence A × ωSequence B)} (hR : IsRegularFunction R) :
    IsNMTDefinable R :=
  (isNBTDefinable_iff_isNMTDefinable R).mp (isNBTDefinable_of_isRegularFunction hR)

/-- Every regular relation (`ω-NMSOT`-definable) over finite alphabets is `NMT`-definable. -/
theorem isNMTDefinable_of_isRegularRelation {A B : Type u} [Finite A] [Finite B]
    {R : Set (ωSequence A × ωSequence B)} (hR : IsRegularRelation R) :
    IsNMTDefinable R := by
  obtain ⟨C, hC, F, ρ, hF, hρ, rfl⟩ := (isRegularRelation_iff_dmsot_comp_relabeling R).mp hR
  have : Finite C := hC
  exact IsNMTDefinable.comp_relabeling (isNMTDefinable_of_isRegularFunction hF) hρ

/-- **Theorem 1 (`thm:mso_nsst_eq`, NBT form)**: A relation on ω-strings over finite alphabets is
regular (`ω-NMSOT`-definable) if and only if it is `NBT`-definable. -/
theorem isRegularRelation_iff_isNBTDefinable {A B : Type u} [Finite A] [Finite B]
    (R : Set (ωSequence A × ωSequence B)) :
    IsRegularRelation R ↔ IsNBTDefinable R :=
  ⟨fun h => (isNBTDefinable_iff_isNMTDefinable R).mpr (isNMTDefinable_of_isRegularRelation h),
   isRegularRelation_of_isNBTDefinable⟩

/-- **Theorem 1 (`thm:mso_nsst_eq`, NMT form)**: A relation on ω-strings over finite alphabets is
regular (`ω-NMSOT`-definable) if and only if it is `NMT`-definable. -/
theorem isRegularRelation_iff_isNMTDefinable {A B : Type u} [Finite A] [Finite B]
    (R : Set (ωSequence A × ωSequence B)) :
    IsRegularRelation R ↔ IsNMTDefinable R :=
  ⟨isNMTDefinable_of_isRegularRelation, isRegularRelation_of_isNMTDefinable⟩

/-- **Theorem 1 (`thm:mso_nsst_eq`, functional NMT form)**: A relation on ω-strings over finite
alphabets is a regular function (`ω-DMSOT`-definable) if and only if it is definable by a
functional `NMT`. -/
theorem isRegularFunction_iff_isFunctionalNMTDefinable {A B : Type u} [Finite A] [Finite B]
    (R : Set (ωSequence A × ωSequence B)) :
    IsRegularFunction R ↔ IsFunctionalNMTDefinable R :=
  ⟨fun h =>
      ⟨isNMTDefinable_of_isRegularFunction h, by rcases h with ⟨D, rfl⟩; exact D.isFunctional⟩,
   fun ⟨hNMT, hfunc⟩ => isRegularFunction_of_isFunctionalNMTDefinable hNMT hfunc⟩

/-- **Theorem 1 (`thm:mso_nsst_eq`, functional NBT form)**: A relation on ω-strings over finite
alphabets is a regular function (`ω-DMSOT`-definable) if and only if it is definable by a
functional `NBT`. -/
theorem isRegularFunction_iff_isFunctionalNBTDefinable {A B : Type u} [Finite A] [Finite B]
    (R : Set (ωSequence A × ωSequence B)) :
    IsRegularFunction R ↔ IsFunctionalNBTDefinable R :=
  ⟨fun h =>
      ⟨isNBTDefinable_of_isRegularFunction h, by rcases h with ⟨D, rfl⟩; exact D.isFunctional⟩,
   fun ⟨hNBT, hfunc⟩ => isRegularFunction_of_isFunctionalNBTDefinable hNBT hfunc⟩

/-- `NBT`-definable relations over finite alphabets are closed under relational composition. -/
theorem IsNBTDefinable.comp {A B C : Type u} [Finite A] [Finite B] [Finite C]
    {R₂ : Set (ωSequence B × ωSequence C)} {R₁ : Set (ωSequence A × ωSequence B)}
    (h₂ : IsNBTDefinable R₂) (h₁ : IsNBTDefinable R₁) :
    IsNBTDefinable (relComp R₂ R₁) :=
  (isRegularRelation_iff_isNBTDefinable _).mp
    (((isRegularRelation_iff_isNBTDefinable _).mpr h₂).comp
      ((isRegularRelation_iff_isNBTDefinable _).mpr h₁))

/-- `NMT`-definable relations over finite alphabets are closed under relational composition. -/
theorem IsNMTDefinable.comp {A B C : Type u} [Finite A] [Finite B] [Finite C]
    {R₂ : Set (ωSequence B × ωSequence C)} {R₁ : Set (ωSequence A × ωSequence B)}
    (h₂ : IsNMTDefinable R₂) (h₁ : IsNMTDefinable R₁) :
    IsNMTDefinable (relComp R₂ R₁) :=
  (isRegularRelation_iff_isNMTDefinable _).mp
    (((isRegularRelation_iff_isNMTDefinable _).mpr h₂).comp
      ((isRegularRelation_iff_isNMTDefinable _).mpr h₁))

end Theorem1

end Papers.arxiv_1910_09072
