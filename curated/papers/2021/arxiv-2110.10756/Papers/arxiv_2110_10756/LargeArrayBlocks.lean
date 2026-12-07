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
public import Papers.arxiv_2110_10756.VanishingSums
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Elementary

import PaperLib.RingTheory.RootsOfUnity.VanishingSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Papers.arxiv_2110_10756.Examples
import Papers.arxiv_2110_10756.VandermondeSchur

/-!
# Large Linear Array Setup and Block Families (`ex:LargeArray`, Table III)

This module formalizes the array setup, Schur polynomial, non-`{1, 4}` partitions, block
families Table III (`tab:fDef`), and disproof/repair of `f_6^{(5)}` for Example 5.2
(`ex:LargeArray`,
`TSP_identifiability.tex:1794-1859`) of `arXiv:2110.10756v1`, together with the block-concatenation
and shift-separation machinery used in `LargeArrayExamples`:

1. **Array setup and Schur polynomial (`L1795-1802`)**: `rLarge = ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9,
   10, 12]` has Young diagram `[1]`, `12` SSYTs, Schur polynomial `esymm (Fin 12) R 1`, and exact
   partition list `rLargeNon14Partitions` (`14` partitions of `12` into parts `≥ 2, ≠ 4`).
2. **Block families Table III (`tab:fDef`, `L1840-1859`)**: `f2Vec`, `f3Vec`, `f5Vec`, verbatim
   `f6LiteralVec`, and repaired `f6Vec`, with monotonicity, domain bounds, minimal-vanishing-sum
   decompositions (reusing `Examples.nontrivialSixMVS` and prime-order MVS results), and the
   disproof showing literal `f_6^{(5)}` never sums to zero (`not_sum_cexp_f6Literal_five_eq_zero`).
3. **Block-assembly helpers**: `isRotatedMVS_cexp_append` and `Mod15ShiftSeparated` separation
   lemmas for non-colliding concatenations.

## Formalization notes

* Table III (`tab:fDef`, `L1854`): literal `f_6^{(5)}` (`f6LiteralVec 4`) prints `v - 3/5` instead
  of `v - 1/3`, so its exponential sum never vanishes (`not_sum_cexp_f6Literal_five_eq_zero`);
  repaired in `f6Vec 4`.
-/

public section

namespace Papers.arxiv_2110_10756

/-! ### 1. Large array setup, Schur polynomial, and the 14 partitions of 12 -/

/-- The 12-sensor linear array `r = (0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12)` (`ex:LargeArray`). -/
def rLarge : Fin 12 → ℕ := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12]

/-- Definitional unfolding of `rLarge`. -/
theorem rLarge_def : rLarge = ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12] := by rfl

/-- Entrywise evaluation of `rLarge`. -/
@[simp]
theorem rLarge_apply (m : Fin 12) :
    rLarge m = ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12] m := by rfl

/-- `rLarge` is strictly increasing. -/
theorem strictMono_rLarge : StrictMono rLarge :=
  Fin.strictMono_iff_lt_succ.mpr (by decide)

/-- Every index `i : Fin 12` satisfies `i ≤ rLarge i`. -/
theorem rLarge_ge (i : Fin 12) : i.1 ≤ rLarge i := by
  fin_cases i <;> decide

/-- Differences `i ↦ rLarge i - i` are monotone on `Fin 12`. -/
theorem rLarge_sub_mono : Monotone (fun i : Fin 12 ↦ rLarge i - i.1) :=
  Fin.monotone_iff_le_succ.mpr (by decide)

/-- The Young diagram of `rLarge` is the single-box diagram `[1]`. -/
theorem arrayShape_rLarge : arrayShape rLarge = YoungDiagram.ofRowLens [1] (by decide) := by
  refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
  rcases lt_or_ge i 12 with hi | hi
  · change (arrayShape rLarge).rowLen (⟨i, hi⟩ : Fin 12).1 =
      (YoungDiagram.ofRowLens [1] (by decide)).rowLen (⟨i, hi⟩ : Fin 12).1
    rw [arrayShape_def, YoungDiagram.rowLen_diagramOfArray_of_monotone rLarge_sub_mono ⟨i, hi⟩]
    rcases i with _ | k
    · exact (YoungDiagram.rowLen_ofRowLens (w := [1]) (hw := by decide) ⟨0, by decide⟩).symm
    · have hcol : (YoungDiagram.ofRowLens [1] (by decide)).colLen 0 = 1 := by
        rw [← YoungDiagram.length_rowLens, YoungDiagram.rowLens_length_ofRowLens (by decide)]
        rfl
      have hle : (YoungDiagram.ofRowLens [1] (by decide)).colLen 0 ≤
          (⟨k + 1, hi⟩ : Fin 12).1 := by
        change (YoungDiagram.ofRowLens [1] (by decide)).colLen 0 ≤ k + 1
        rw [hcol]; omega
      rw [YoungDiagram.rowLen_eq_zero_of_colLen_le hle]
      have hk11 : k < 11 := by omega
      interval_cases k <;> rfl
  · rw [arrayShape_def, YoungDiagram.rowLen_diagramOfArray_eq_zero_of_le _ hi,
      YoungDiagram.rowLen_eq_zero_of_colLen_le]
    rw [← YoungDiagram.length_rowLens, YoungDiagram.rowLens_length_ofRowLens (by decide)]
    exact le_trans (by decide) hi

/-- `rLarge` has exactly `12` semistandard Young tableaux (`N = 12`). -/
theorem ssytCard_rLarge : ssytCard rLarge = 12 := by
  have hrow : (arrayShape rLarge).rowLen 0 ≤ 1 := by
    rw [arrayShape_def,
      YoungDiagram.rowLen_diagramOfArray_of_monotone rLarge_sub_mono ⟨0, by decide⟩]
    decide
  have hcol : (arrayShape rLarge).colLen 0 = 1 := by
    rw [arrayShape_rLarge, ← YoungDiagram.length_rowLens,
      YoungDiagram.rowLens_length_ofRowLens (by decide)]
    rfl
  rw [ssytCard_def, TauCeti.BoundedSSYT.card_of_rowLen_le_one 12 hrow, hcol, Nat.choose_one_right]

/-- The Schur polynomial of `rLarge` is the first elementary symmetric polynomial `e_1`. -/
theorem diagramSchurPoly_rLarge (R : Type*) [CommSemiring R] :
    TauCeti.diagramSchurPoly 12 R (arrayShape rLarge) = MvPolynomial.esymm (Fin 12) R 1 := by
  have hrow : (arrayShape rLarge).rowLen 0 ≤ 1 := by
    rw [arrayShape_def,
      YoungDiagram.rowLen_diagramOfArray_of_monotone rLarge_sub_mono ⟨0, by decide⟩]
    decide
  have hcard : (arrayShape rLarge).card = 1 := by
    rw [arrayShape_card_eq_sum rLarge_sub_mono]; decide
  rw [TauCeti.diagramSchurPoly_eq_esymm_of_rowLen_le_one hrow, hcard]

/-- Evaluating the Schur polynomial of `rLarge` at `z : Fin 12 → R` gives `∑ i, z i`. -/
theorem eval_diagramSchurPoly_rLarge {R : Type*} [CommRing R] (z : Fin 12 → R) :
    MvPolynomial.eval z (TauCeti.diagramSchurPoly 12 R (arrayShape rLarge)) =
      ∑ i : Fin 12, z i := by
  rw [diagramSchurPoly_rLarge, MvPolynomial.esymm_one]
  simp [map_sum]

/-- Explicit list of all 14 partitions of `12` into parts `≥ 2` and `≠ 4` (`L1799-1801`). -/
def rLargeNon14Partitions : List (List ℕ) :=
  [[2, 2, 2, 2, 2, 2], [2, 2, 2, 3, 3], [3, 3, 3, 3], [2, 2, 3, 5], [2, 5, 5],
   [2, 2, 2, 6], [3, 3, 6], [6, 6], [2, 3, 7], [5, 7], [2, 2, 8], [3, 9], [2, 10], [12]]

/-- Definitional unfolding of `rLargeNon14Partitions`. -/
theorem rLargeNon14Partitions_def :
    rLargeNon14Partitions =
      [[2, 2, 2, 2, 2, 2], [2, 2, 2, 3, 3], [3, 3, 3, 3], [2, 2, 3, 5], [2, 5, 5],
       [2, 2, 2, 6], [3, 3, 6], [6, 6], [2, 3, 7], [5, 7], [2, 2, 8], [3, 9], [2, 10], [12]] := by
  rfl

/-- `rLargeNon14Partitions` has length `14` and no duplicate entries. -/
theorem rLargeNon14Partitions_length_nodup :
    rLargeNon14Partitions.length = 14 ∧ rLargeNon14Partitions.Nodup := by
  decide

private def non14PartsFuel : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, _ => []
  | _ + 1, _, 0 => [[]]
  | fuel + 1, lo, rem + 1 =>
      ((List.range (rem + 2)).filter (fun a ↦ max 2 lo ≤ a ∧ a ≠ 4)).flatMap
        fun a ↦ (non14PartsFuel fuel a (rem + 1 - a)).map (a :: ·)

private lemma mem_non14PartsFuel :
    ∀ (fuel : ℕ) (L : List ℕ) (lo rem : ℕ),
      rem < fuel → L.Pairwise (· ≤ ·) → (∀ x ∈ L, max 2 lo ≤ x ∧ x ≠ 4) → L.sum = rem →
        L ∈ non14PartsFuel fuel lo rem
  | 0, _, _, _, hlt, _, _, _ => by omega
  | _ + 1, [], _, 0, _, _, _, _ => by simp [non14PartsFuel]
  | _ + 1, a :: _, lo, 0, _, _, hmem, hsum => by
      have ha := hmem a (by simp)
      simp only [List.sum_cons] at hsum; omega
  | fuel + 1, [], _, rem + 1, _, _, _, hsum => by simp at hsum
  | fuel + 1, a :: tl, lo, rem + 1, hlt, hpw, hmem, hsum => by
      have ha := hmem a (by simp)
      simp only [non14PartsFuel, List.mem_flatMap, List.mem_filter, List.mem_range,
        decide_eq_true_eq, List.mem_map]
      refine ⟨a, ⟨by simp only [List.sum_cons] at hsum; omega, ha.1, ha.2⟩, tl, ?_, rfl⟩
      rw [List.pairwise_cons] at hpw
      refine mem_non14PartsFuel fuel tl a (rem + 1 - a) (by omega) hpw.2 (fun x hx ↦ ?_) ?_
      · have hx1 := hpw.1 x hx; have hx2 := hmem x (List.mem_cons_of_mem a hx); omega
      · simp only [List.sum_cons] at hsum; omega

/-- Every sorted list of naturals `≥ 2` and `≠ 4` summing to `12` is one of the exact `14`
partitions listed in `ex:LargeArray` (`L1799-1801`). -/
theorem rLarge_non14_partitions (L : List ℕ) :
    (L.Pairwise (· ≤ ·) ∧ (∀ x ∈ L, 2 ≤ x ∧ x ≠ 4) ∧ L.sum = 12) ↔
      L ∈ rLargeNon14Partitions := by
  constructor
  · rintro ⟨hpw, hmem, hsum⟩
    have hsub : ∀ X ∈ non14PartsFuel 13 2 12, X ∈ rLargeNon14Partitions := by decide
    exact hsub L (mem_non14PartsFuel 13 L 2 12 (by decide) hpw
      (fun x hx ↦ by simpa using hmem x hx) hsum)
  · intro hL
    have hall : ∀ X ∈ rLargeNon14Partitions,
        X.Pairwise (· ≤ ·) ∧ (∀ x ∈ X, 2 ≤ x ∧ x ≠ 4) ∧ X.sum = 12 := by decide
    exact hall L hL

/-! ### 2. Block families (Table III, `tab:fDef`), minimality, and disproof/repair of `f_6^{(5)}` -/

/-- Two-element electrical-angle block `f_2(v) = π [v - 1, v]` (Table III, `tab:fDef`, `L1847`). -/
noncomputable def f2Vec (v : ℝ) : Fin 2 → ℝ :=
  ![Real.pi * (v - 1), Real.pi * v]

/-- Definitional unfolding of `f2Vec`. -/
theorem f2Vec_def : f2Vec = fun v ↦ ![Real.pi * (v - 1), Real.pi * v] := by rfl

/-- Evaluation of `f2Vec`. -/
@[simp]
theorem f2Vec_apply (v : ℝ) (i : Fin 2) :
    f2Vec v i = ![Real.pi * (v - 1), Real.pi * v] i := by rfl

/-- Three-element electrical-angle block `f_3(v) = π [v - 1, v - 1/3, v + 1/3]` (`L1848`). -/
noncomputable def f3Vec (v : ℝ) : Fin 3 → ℝ :=
  ![Real.pi * (v - 1), Real.pi * (v - 1 / 3), Real.pi * (v + 1 / 3)]

/-- Definitional unfolding of `f3Vec`. -/
theorem f3Vec_def :
    f3Vec = fun v ↦ ![Real.pi * (v - 1), Real.pi * (v - 1 / 3), Real.pi * (v + 1 / 3)] := by rfl

/-- Evaluation of `f3Vec`. -/
@[simp]
theorem f3Vec_apply (v : ℝ) (i : Fin 3) :
    f3Vec v i = ![Real.pi * (v - 1), Real.pi * (v - 1 / 3), Real.pi * (v + 1 / 3)] i := by rfl

/-- Five-element electrical-angle block `f_5(v)` (Table III, `tab:fDef`, `L1849`). -/
noncomputable def f5Vec (v : ℝ) : Fin 5 → ℝ :=
  ![Real.pi * (v - 1), Real.pi * (v - 3 / 5), Real.pi * (v - 1 / 5),
    Real.pi * (v + 1 / 5), Real.pi * (v + 3 / 5)]

/-- Definitional unfolding of `f5Vec`. -/
theorem f5Vec_def :
    f5Vec = fun v ↦ ![Real.pi * (v - 1), Real.pi * (v - 3 / 5), Real.pi * (v - 1 / 5),
      Real.pi * (v + 1 / 5), Real.pi * (v + 3 / 5)] := by rfl

/-- Evaluation of `f5Vec`. -/
@[simp]
theorem f5Vec_apply (v : ℝ) (i : Fin 5) :
    f5Vec v i = ![Real.pi * (v - 1), Real.pi * (v - 3 / 5), Real.pi * (v - 1 / 5),
      Real.pi * (v + 1 / 5), Real.pi * (v + 3 / 5)] i := by rfl

/-- Upper domain bounds for `f_6^{(1)}, …, f_6^{(6)}` in Table III (`tab:fDef`, `L1850-1855`). -/
noncomputable def f6Max : Fin 6 → ℝ := ![2 / 5, 2 / 5, 2 / 5, 1 / 15, 1 / 15, 2 / 3]

/-- Definitional unfolding of `f6Max`. -/
theorem f6Max_def : f6Max = ![2 / 5, 2 / 5, 2 / 5, 1 / 15, 1 / 15, 2 / 3] := by rfl

/-- Evaluation of `f6Max`. -/
@[simp]
theorem f6Max_apply (k : Fin 6) :
    f6Max k = ![2 / 5, 2 / 5, 2 / 5, 1 / 15, 1 / 15, 2 / 3] k := by rfl

/-- Verbatim printed six-element blocks `f_6^{(k)}(v)` from Table III (`tab:fDef`,
`L1850-1855`), with
0-indexed `k = 4` corresponding to printed `f_6^{(5)}` (which prints `v - 3/5` in entry 1). -/
noncomputable def f6LiteralVec (k : Fin 6) (v : ℝ) : Fin 6 → ℝ :=
  match k with
  | 0 => ![Real.pi * (v - 1), Real.pi * (v - 14 / 15), Real.pi * (v - 4 / 15),
           Real.pi * (v - 1 / 5), Real.pi * (v + 1 / 5), Real.pi * (v + 3 / 5)]
  | 1 => ![Real.pi * (v - 1), Real.pi * (v - 3 / 5), Real.pi * (v - 8 / 15),
           Real.pi * (v + 2 / 15), Real.pi * (v + 1 / 5), Real.pi * (v + 3 / 5)]
  | 2 => ![Real.pi * (v - 1), Real.pi * (v - 3 / 5), Real.pi * (v - 1 / 5),
           Real.pi * (v - 2 / 15), Real.pi * (v + 8 / 15), Real.pi * (v + 3 / 5)]
  | 3 => ![Real.pi * (v - 1), Real.pi * (v - 3 / 5), Real.pi * (v - 1 / 5),
           Real.pi * (v + 1 / 5), Real.pi * (v + 4 / 15), Real.pi * (v + 14 / 15)]
  | 4 => ![Real.pi * (v - 1), Real.pi * (v - 3 / 5), Real.pi * (v - 4 / 15),
           Real.pi * (v + 2 / 15), Real.pi * (v + 8 / 15), Real.pi * (v + 14 / 15)]
  | 5 => ![Real.pi * (v - 1), Real.pi * (v - 14 / 15), Real.pi * (v - 8 / 15),
           Real.pi * (v - 2 / 15), Real.pi * (v + 4 / 15), Real.pi * (v + 1 / 3)]

/-- Definitional unfolding of `f6LiteralVec`. -/
theorem f6LiteralVec_def (k : Fin 6) (v : ℝ) :
    f6LiteralVec k v =
      match k with
      | 0 => ![Real.pi * (v - 1), Real.pi * (v - 14 / 15), Real.pi * (v - 4 / 15),
               Real.pi * (v - 1 / 5), Real.pi * (v + 1 / 5), Real.pi * (v + 3 / 5)]
      | 1 => ![Real.pi * (v - 1), Real.pi * (v - 3 / 5), Real.pi * (v - 8 / 15),
               Real.pi * (v + 2 / 15), Real.pi * (v + 1 / 5), Real.pi * (v + 3 / 5)]
      | 2 => ![Real.pi * (v - 1), Real.pi * (v - 3 / 5), Real.pi * (v - 1 / 5),
               Real.pi * (v - 2 / 15), Real.pi * (v + 8 / 15), Real.pi * (v + 3 / 5)]
      | 3 => ![Real.pi * (v - 1), Real.pi * (v - 3 / 5), Real.pi * (v - 1 / 5),
               Real.pi * (v + 1 / 5), Real.pi * (v + 4 / 15), Real.pi * (v + 14 / 15)]
      | 4 => ![Real.pi * (v - 1), Real.pi * (v - 3 / 5), Real.pi * (v - 4 / 15),
               Real.pi * (v + 2 / 15), Real.pi * (v + 8 / 15), Real.pi * (v + 14 / 15)]
      | 5 => ![Real.pi * (v - 1), Real.pi * (v - 14 / 15), Real.pi * (v - 8 / 15),
               Real.pi * (v - 2 / 15), Real.pi * (v + 4 / 15), Real.pi * (v + 1 / 3)] := by rfl

/-- Repaired six-element blocks `f_6^{(k)}(v)`: agrees with `f6LiteralVec` for `k ≠ 4`, and
replaces the erroneous `v - 3/5` in `f_6^{(5)}` (`k = 4`) by the true cyclic offset `v - 1/3`. -/
noncomputable def f6Vec (k : Fin 6) (v : ℝ) : Fin 6 → ℝ :=
  if k = 4 then
    ![Real.pi * (v - 1), Real.pi * (v - 1 / 3), Real.pi * (v - 4 / 15),
      Real.pi * (v + 2 / 15), Real.pi * (v + 8 / 15), Real.pi * (v + 14 / 15)]
  else f6LiteralVec k v

/-- Definitional unfolding of `f6Vec`. -/
theorem f6Vec_def (k : Fin 6) (v : ℝ) :
    f6Vec k v =
      if k = 4 then
        ![Real.pi * (v - 1), Real.pi * (v - 1 / 3), Real.pi * (v - 4 / 15),
          Real.pi * (v + 2 / 15), Real.pi * (v + 8 / 15), Real.pi * (v + 14 / 15)]
      else f6LiteralVec k v := by rfl

/-- `f6Vec` agrees verbatim with `f6LiteralVec` for every `k ≠ 4`. -/
theorem f6Vec_eq_f6LiteralVec_of_ne_four {k : Fin 6} (hk : k ≠ 4) (v : ℝ) :
    f6Vec k v = f6LiteralVec k v := by
  simp [f6Vec_def, hk]

private lemma isRotatedMVS_singleton {k : ℕ} (f : Fin k → ℂ) (ζ : ℂ) (hζ : ‖ζ‖ = 1)
    (ν : Fin k → ℂ) (hmin : rootsOfUnity.IsMinimalVanishingSum ℂ (fun _ ↦ (1 : ℤ)) ν)
    (hmatch : ∀ i : Fin k, f i = ζ * ν i) :
    IsRotatedMinimalVanishingDecomp f := by
  classical
  rw [isRotatedMinimalVanishingDecomp_iff]
  have hne := ((rootsOfUnity.isMinimalVanishingSum_iff ℂ _ _).mp hmin).1
  refine ⟨{Finset.univ},
    fun B hB ↦ by rcases Finset.mem_singleton.mp hB with rfl; exact ⟨hne.some, Finset.mem_univ _⟩,
    by simp, by simp, fun B hB ↦ ?_⟩
  rcases Finset.mem_singleton.mp hB with rfl
  let e : (Finset.univ : Finset (Fin k)) ≃ Fin k := Equiv.subtypeUnivEquiv Finset.mem_univ
  refine ⟨ζ, ν ∘ e, hζ, ?_, fun i ↦ hmatch i.1⟩
  rw [rootsOfUnity.isMinimalVanishingSum_iff] at hmin ⊢
  obtain ⟨⟨x₀⟩, ha, hν, hsum, hsub⟩ := hmin
  refine ⟨⟨e.symm x₀⟩, fun _ ↦ ha x₀, fun i ↦ hν (e i),
    (e.sum_comp (fun x ↦ ((1 : ℤ) : ℂ) * ν x)).trans hsum, fun S hSne hSuniv ↦ ?_⟩
  have hS'_univ : S.image e ≠ Finset.univ := fun heq ↦ hSuniv <|
    Finset.eq_univ_of_forall fun b ↦ by
      have hm : e b ∈ S.image e := by rw [heq]; exact Finset.mem_univ _
      obtain ⟨b', hb', hbb'⟩ := Finset.mem_image.mp hm
      have hbeq : b' = b := e.injective hbb'
      rwa [← hbeq]
  have hsum_eq : ∑ b ∈ S, ((1 : ℤ) : ℂ) * (ν ∘ e) b = ∑ x ∈ S.image e, ((1 : ℤ) : ℂ) * ν x := by
    rw [Finset.sum_image (fun _ _ _ _ hxy ↦ e.injective hxy)]; rfl
  rw [hsum_eq]; exact hsub (S.image e) (hSne.image e) hS'_univ

private lemma norm_cexp_I_mul (x : ℝ) : ‖Complex.exp (Complex.I * ↑x)‖ = 1 := by
  rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I x

private lemma cexp_eq_of_diff_two_pi_int {a b : ℝ} (k : ℤ) (h : a - b = 2 * Real.pi * (k : ℝ)) :
    Complex.exp (Complex.I * ↑a) = Complex.exp (Complex.I * ↑b) := by
  refine Complex.exp_eq_exp_iff_exists_int.mpr ⟨k, ?_⟩
  have ha : a = b + 2 * Real.pi * (k : ℝ) := by linarith
  rw [ha]; push_cast; ring

/-- `f2Vec v` is strictly increasing for all `v : ℝ`. -/
theorem strictMono_f2Vec (v : ℝ) : StrictMono (f2Vec v) :=
  Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i; simp [f2Vec]; linarith [Real.pi_pos]

/-- `f2Vec v` lies in `elecAngleDomain 1 = [-π, π)` for `v ∈ [0, 1)`. -/
theorem f2Vec_mem_elecAngleDomain {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v < 1) (i : Fin 2) :
    f2Vec v i ∈ elecAngleDomain 1 := by
  rw [elecAngleDomain_one, Set.mem_Ico]
  fin_cases i <;> simp [f2Vec] <;> constructor <;> nlinarith [Real.pi_pos]

/-- `f2Vec v` lies in `(-π, π)` for `v ∈ (0, 1)`. -/
theorem f2Vec_mem_Ioo {v : ℝ} (hv0 : 0 < v) (hv1 : v < 1) (i : Fin 2) :
    f2Vec v i ∈ Set.Ioo (-Real.pi) Real.pi := by
  rw [Set.mem_Ioo]
  fin_cases i <;> simp [f2Vec] <;> constructor <;> nlinarith [Real.pi_pos]

/-- `f2Vec 0` attains `-π` at index `0`. -/
theorem f2Vec_zero_first : f2Vec 0 0 = -Real.pi := by simp [f2Vec]

/-- `f2Vec v` defines a rotated minimal vanishing sum of length `2`. -/
theorem isRotatedMVS_f2Vec (v : ℝ) :
    IsRotatedMinimalVanishingDecomp (fun i : Fin 2 ↦ Complex.exp (Complex.I * ↑(f2Vec v i))) := by
  refine isRotatedMVS_singleton _ (Complex.exp (Complex.I * ↑(Real.pi * (v - 1))))
    (norm_cexp_I_mul _) (fun k : Fin 2 ↦ omega 2 ^ k.1)
    (isMinimalVanishingSum_omega_prime Nat.prime_two) fun i ↦ ?_
  fin_cases i <;>
    simp only [f2Vec_apply, omega_apply, ← Complex.exp_nat_mul, ← Complex.exp_add] <;>
    congr 1 <;> push_cast <;> ring

/-- Exponential sum of `f2Vec v` vanishes identically. -/
theorem sum_cexp_f2Vec (v : ℝ) :
    ∑ i : Fin 2, Complex.exp (Complex.I * ↑(f2Vec v i)) = 0 :=
  isRotatedMinimalVanishingDecomp_sum_eq_zero (isRotatedMVS_f2Vec v)

/-- `f3Vec v` is strictly increasing for all `v : ℝ`. -/
theorem strictMono_f3Vec (v : ℝ) : StrictMono (f3Vec v) :=
  Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> simp [f3Vec] <;> linarith [Real.pi_pos]

/-- `f3Vec v` lies in `elecAngleDomain 1 = [-π, π)` for `v ∈ [0, 2/3)`. -/
theorem f3Vec_mem_elecAngleDomain {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v < 2 / 3) (i : Fin 3) :
    f3Vec v i ∈ elecAngleDomain 1 := by
  rw [elecAngleDomain_one, Set.mem_Ico]
  fin_cases i <;> simp [f3Vec] <;> constructor <;> nlinarith [Real.pi_pos]

/-- `f3Vec v` lies in `(-π, π)` for `v ∈ (0, 2/3)`. -/
theorem f3Vec_mem_Ioo {v : ℝ} (hv0 : 0 < v) (hv1 : v < 2 / 3) (i : Fin 3) :
    f3Vec v i ∈ Set.Ioo (-Real.pi) Real.pi := by
  rw [Set.mem_Ioo]
  fin_cases i <;> simp [f3Vec] <;> constructor <;> nlinarith [Real.pi_pos]

/-- `f3Vec 0` attains `-π` at index `0`. -/
theorem f3Vec_zero_first : f3Vec 0 0 = -Real.pi := by simp [f3Vec]

/-- `f3Vec v` defines a rotated minimal vanishing sum of length `3`. -/
theorem isRotatedMVS_f3Vec (v : ℝ) :
    IsRotatedMinimalVanishingDecomp (fun i : Fin 3 ↦ Complex.exp (Complex.I * ↑(f3Vec v i))) := by
  refine isRotatedMVS_singleton _ (Complex.exp (Complex.I * ↑(Real.pi * (v - 1))))
    (norm_cexp_I_mul _) (fun k : Fin 3 ↦ omega 3 ^ k.1)
    (isMinimalVanishingSum_omega_prime Nat.prime_three) fun i ↦ ?_
  fin_cases i <;>
    simp only [f3Vec_apply, omega_apply, ← Complex.exp_nat_mul, ← Complex.exp_add] <;>
    congr 1 <;> push_cast <;> ring

/-- Exponential sum of `f3Vec v` vanishes identically. -/
theorem sum_cexp_f3Vec (v : ℝ) :
    ∑ i : Fin 3, Complex.exp (Complex.I * ↑(f3Vec v i)) = 0 :=
  isRotatedMinimalVanishingDecomp_sum_eq_zero (isRotatedMVS_f3Vec v)

/-- `f5Vec v` is strictly increasing for all `v : ℝ`. -/
theorem strictMono_f5Vec (v : ℝ) : StrictMono (f5Vec v) :=
  Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> simp [f5Vec] <;> linarith [Real.pi_pos]

/-- `f5Vec v` lies in `elecAngleDomain 1 = [-π, π)` for `v ∈ [0, 2/5)`. -/
theorem f5Vec_mem_elecAngleDomain {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v < 2 / 5) (i : Fin 5) :
    f5Vec v i ∈ elecAngleDomain 1 := by
  rw [elecAngleDomain_one, Set.mem_Ico]
  fin_cases i <;> simp [f5Vec] <;> constructor <;> nlinarith [Real.pi_pos]

/-- `f5Vec v` lies in `(-π, π)` for `v ∈ (0, 2/5)`. -/
theorem f5Vec_mem_Ioo {v : ℝ} (hv0 : 0 < v) (hv1 : v < 2 / 5) (i : Fin 5) :
    f5Vec v i ∈ Set.Ioo (-Real.pi) Real.pi := by
  rw [Set.mem_Ioo]
  fin_cases i <;> simp [f5Vec] <;> constructor <;> nlinarith [Real.pi_pos]

/-- `f5Vec 0` attains `-π` at index `0`. -/
theorem f5Vec_zero_first : f5Vec 0 0 = -Real.pi := by simp [f5Vec]

/-- `f5Vec v` defines a rotated minimal vanishing sum of length `5`. -/
theorem isRotatedMVS_f5Vec (v : ℝ) :
    IsRotatedMinimalVanishingDecomp (fun i : Fin 5 ↦ Complex.exp (Complex.I * ↑(f5Vec v i))) := by
  refine isRotatedMVS_singleton _ (Complex.exp (Complex.I * ↑(Real.pi * (v - 1))))
    (norm_cexp_I_mul _) (fun k : Fin 5 ↦ omega 5 ^ k.1)
    (isMinimalVanishingSum_omega_prime Nat.prime_five) fun i ↦ ?_
  fin_cases i <;>
    simp only [f5Vec_apply, omega_apply, ← Complex.exp_nat_mul, ← Complex.exp_add] <;>
    congr 1 <;> push_cast <;> ring

/-- Exponential sum of `f5Vec v` vanishes identically. -/
theorem sum_cexp_f5Vec (v : ℝ) :
    ∑ i : Fin 5, Complex.exp (Complex.I * ↑(f5Vec v i)) = 0 :=
  isRotatedMinimalVanishingDecomp_sum_eq_zero (isRotatedMVS_f5Vec v)

private def f6OffsetNum (k : Fin 6) : Fin 6 → ℤ :=
  match k with
  | 0 => ![-15, -14, -4, -3, 3, 9]
  | 1 => ![-15, -9, -8, 2, 3, 9]
  | 2 => ![-15, -9, -3, -2, 8, 9]
  | 3 => ![-15, -9, -3, 3, 4, 14]
  | 4 => ![-15, -5, -4, 2, 8, 14]
  | 5 => ![-15, -14, -8, -2, 4, 5]

private lemma f6Vec_eq_offsetNum (k : Fin 6) (v : ℝ) (i : Fin 6) :
    f6Vec k v i = Real.pi * (v + (f6OffsetNum k i : ℝ) / 15) := by
  fin_cases k <;> fin_cases i <;>
    simp only [f6Vec_def, f6LiteralVec_def, f6OffsetNum, Fin.isValue] <;>
    push_cast <;> ring

private lemma f6OffsetNum_strictMono (k : Fin 6) : StrictMono (f6OffsetNum k) := by
  fin_cases k <;> exact Fin.strictMono_iff_lt_succ.mpr (by decide)

private lemma f6OffsetNum_bounds (k : Fin 6) (i : Fin 6) :
    -15 ≤ f6OffsetNum k i ∧ (f6OffsetNum k i : ℝ) / 15 ≤ 1 - f6Max k := by
  fin_cases k <;> fin_cases i <;> simp [f6OffsetNum, f6Max] <;> norm_num

/-- Every repaired six-element block `f6Vec k v` is strictly increasing for all `v : ℝ`. -/
theorem strictMono_f6Vec (k : Fin 6) (v : ℝ) : StrictMono (f6Vec k v) := fun a b hab ↦ by
  rw [f6Vec_eq_offsetNum, f6Vec_eq_offsetNum]
  have hlt : (f6OffsetNum k a : ℝ) < (f6OffsetNum k b : ℝ) :=
    Int.cast_lt.mpr (f6OffsetNum_strictMono k hab)
  nlinarith [Real.pi_pos]

/-- Every repaired `f6Vec k v` lies in `elecAngleDomain 1 = [-π, π)` for `v ∈ [0, f6Max k)`. -/
theorem f6Vec_mem_elecAngleDomain (k : Fin 6) {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v < f6Max k)
    (i : Fin 6) : f6Vec k v i ∈ elecAngleDomain 1 := by
  rw [elecAngleDomain_one, Set.mem_Ico, f6Vec_eq_offsetNum]
  have hb := f6OffsetNum_bounds k i
  have hlo : (-1 : ℝ) ≤ (f6OffsetNum k i : ℝ) / 15 := by
    have : (-15 : ℝ) ≤ (f6OffsetNum k i : ℝ) := by exact_mod_cast hb.1
    linarith
  exact ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos, hb.2]⟩

/-- Every repaired `f6Vec k v` lies in `(-π, π)` for `v ∈ (0, f6Max k)`. -/
theorem f6Vec_mem_Ioo (k : Fin 6) {v : ℝ} (hv0 : 0 < v) (hv1 : v < f6Max k) (i : Fin 6) :
    f6Vec k v i ∈ Set.Ioo (-Real.pi) Real.pi := by
  rw [Set.mem_Ioo, f6Vec_eq_offsetNum]
  have hb := f6OffsetNum_bounds k i
  have hlo : (-1 : ℝ) ≤ (f6OffsetNum k i : ℝ) / 15 := by
    have : (-15 : ℝ) ≤ (f6OffsetNum k i : ℝ) := by exact_mod_cast hb.1
    linarith
  exact ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos, hb.2]⟩

/-- Every repaired `f6Vec k 0` attains `-π` at index `0`. -/
@[simp]
theorem f6Vec_zero_first (k : Fin 6) : f6Vec k 0 0 = -Real.pi := by
  rw [f6Vec_eq_offsetNum]; fin_cases k <;> simp [f6OffsetNum]

private def reorder6 : Fin 6 ≃ Fin 6 :=
  ⟨![0, 2, 3, 4, 5, 1], ![0, 5, 1, 2, 3, 4],
   fun i ↦ by fin_cases i <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩

private lemma nontrivialSixMVS_reorder6_eq_omega30 (i : Fin 6) :
    nontrivialSixMVS (reorder6 i) = omega 30 ^ (![5, 6, 12, 18, 24, 25] i) := by
  fin_cases i <;>
    simp only [reorder6, Equiv.coe_fn_mk, nontrivialSixMVS_apply, omega_apply,
      ← Complex.exp_nat_mul] <;>
    refine congrArg Complex.exp ?_ <;> push_cast <;> field_simp <;> ring

/-- Every repaired six-element block `f6Vec k v` defines a rotated minimal vanishing sum
(a cyclic rotation of `nontrivialSixMVS`). -/
theorem isRotatedMVS_f6Vec (k : Fin 6) (v : ℝ) :
    IsRotatedMinimalVanishingDecomp (fun i : Fin 6 ↦ Complex.exp (Complex.I * ↑(f6Vec k v i))) := by
  let shiftIdx : Fin 6 → Fin 6 := ![4, 3, 2, 1, 5, 0]
  let phaseNum : Fin 6 → ℤ := ![-9, -3, 3, 9, -10, 10]
  let e : Fin 6 ≃ Fin 6 := (Equiv.addRight (shiftIdx k)).trans reorder6
  let ζ : ℂ := Complex.exp (Complex.I * ↑(Real.pi * (v + (phaseNum k : ℝ) / 15)))
  have hmin : rootsOfUnity.IsMinimalVanishingSum ℂ (fun _ : Fin 6 ↦ (1 : ℤ))
      (nontrivialSixMVS ∘ e) := by
    have h0 := isMinimalVanishingSum_nontrivialSix
    rw [rootsOfUnity.isMinimalVanishingSum_iff] at h0 ⊢
    obtain ⟨⟨x₀⟩, ha, hν, hsum, hsub⟩ := h0
    refine ⟨⟨e.symm x₀⟩, fun _ ↦ ha x₀, fun i ↦ hν (e i),
      (e.sum_comp (fun x ↦ ((1 : ℤ) : ℂ) * nontrivialSixMVS x)).trans hsum,
      fun S hSne hSuniv ↦ ?_⟩
    have hS'_univ : S.image e ≠ Finset.univ := fun heq ↦ hSuniv <|
      Finset.eq_univ_of_forall fun b ↦ by
        have hm : e b ∈ S.image e := by rw [heq]; exact Finset.mem_univ _
        obtain ⟨b', hb', hbb'⟩ := Finset.mem_image.mp hm
        have hbeq : b' = b := e.injective hbb'
        rwa [← hbeq]
    have hsum_eq : ∑ b ∈ S, ((1 : ℤ) : ℂ) * (nontrivialSixMVS ∘ e) b =
        ∑ x ∈ S.image e, ((1 : ℤ) : ℂ) * nontrivialSixMVS x := by
      rw [Finset.sum_image (fun _ _ _ _ hxy ↦ e.injective hxy)]; rfl
    rw [hsum_eq]; exact hsub (S.image e) (hSne.image e) hS'_univ
  refine isRotatedMVS_singleton _ ζ (norm_cexp_I_mul _) (nontrivialSixMVS ∘ e) hmin fun i ↦ ?_
  have hrot : ζ * (nontrivialSixMVS ∘ e) i =
      Complex.exp (Complex.I * ↑(Real.pi *
        (v + ((phaseNum k : ℝ) +
          ((![5, 6, 12, 18, 24, 25] (i + shiftIdx k) : ℕ) : ℝ)) / 15))) := by
    simp only [Function.comp_apply, e, Equiv.trans_apply, Equiv.coe_addRight,
      nontrivialSixMVS_reorder6_eq_omega30, omega_apply, ζ, ← Complex.exp_nat_mul,
      ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [hrot, f6Vec_eq_offsetNum]
  have hdiff_mod : ∃ m : ℤ, f6OffsetNum k i -
      (phaseNum k + ((![5, 6, 12, 18, 24, 25] (i + shiftIdx k) : ℕ) : ℤ)) = 30 * m := by
    have hall : ∀ k' i' : Fin 6,
        (f6OffsetNum k' i' -
          (phaseNum k' + ((![5, 6, 12, 18, 24, 25] (i' + shiftIdx k') : ℕ) : ℤ))) % 30 = 0 := by
      decide
    exact dvd_iff_exists_eq_mul_right.mp (Int.dvd_of_emod_eq_zero (hall k i))
  obtain ⟨m, hm⟩ := hdiff_mod
  refine cexp_eq_of_diff_two_pi_int m ?_
  have hmR : (f6OffsetNum k i : ℝ) -
      ((phaseNum k : ℝ) + ((![5, 6, 12, 18, 24, 25] (i + shiftIdx k) : ℕ) : ℝ)) =
      30 * (m : ℝ) := by
    exact_mod_cast hm
  linear_combination (Real.pi / 15) * hmR

/-- Exponential sum of every repaired `f6Vec k v` vanishes identically (including `k = 4`). -/
theorem sum_cexp_f6Vec (k : Fin 6) (v : ℝ) :
    ∑ i : Fin 6, Complex.exp (Complex.I * ↑(f6Vec k v i)) = 0 :=
  isRotatedMinimalVanishingDecomp_sum_eq_zero (isRotatedMVS_f6Vec k v)

/-- **Disproof of literal `f_6^{(5)}` (Table III, `tab:fDef`, `L1854`)**: replacing the true entry
`v - 1/3` by the printed `v - 3/5` makes the six-term exponential sum nonzero for every `v : ℝ`. -/
theorem not_sum_cexp_f6Literal_five_eq_zero (v : ℝ) :
    ∑ i : Fin 6, Complex.exp (Complex.I * ↑(f6LiteralVec 4 v i)) ≠ 0 := by
  have hdiff : ∑ i : Fin 6, Complex.exp (Complex.I * ↑(f6LiteralVec 4 v i)) =
      Complex.exp (Complex.I * ↑(Real.pi * v)) *
        (Complex.exp (Complex.I * ↑(-3 * Real.pi / 5)) -
          Complex.exp (Complex.I * ↑(-Real.pi / 3))) := by
    have h0 := sum_cexp_f6Vec 4 v
    have hsub : ∑ i : Fin 6, Complex.exp (Complex.I * ↑(f6LiteralVec 4 v i)) -
        ∑ i : Fin 6, Complex.exp (Complex.I * ↑(f6Vec 4 v i)) =
        Complex.exp (Complex.I * ↑(Real.pi * (v - 3 / 5))) -
          Complex.exp (Complex.I * ↑(Real.pi * (v - 1 / 3))) := by
      simp only [Fin.sum_univ_six, f6LiteralVec_def, f6Vec_def, ↓reduceIte, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      ring
    rw [h0, sub_zero] at hsub
    rw [hsub, mul_sub (Complex.exp _), ← Complex.exp_add, ← Complex.exp_add]
    refine congrArg₂ (· - ·) (congrArg Complex.exp ?_) (congrArg Complex.exp ?_) <;>
      push_cast <;> ring
  rw [hdiff]
  refine mul_ne_zero (Complex.exp_ne_zero _) (sub_ne_zero.mpr fun heq ↦ ?_)
  have hinj := injOn_cexp_I_mul_elecAngleDomain (by norm_num : (0 : ℝ) < 1) le_rfl
    (by rw [elecAngleDomain_one, Set.mem_Ico]; constructor <;> linarith [Real.pi_pos])
    (by rw [elecAngleDomain_one, Set.mem_Ico]; constructor <;> linarith [Real.pi_pos]) heq
  linarith [Real.pi_pos]

/-! ### 3. Block concatenation and shift-separation helpers -/

private lemma isRotatedMVS_append {a b : ℕ} {f : Fin a → ℂ} {g : Fin b → ℂ}
    (hf : IsRotatedMinimalVanishingDecomp f) (hg : IsRotatedMinimalVanishingDecomp g) :
    IsRotatedMinimalVanishingDecomp (Fin.append f g) := by
  classical
  rw [isRotatedMinimalVanishingDecomp_iff] at hf hg ⊢
  obtain ⟨pf, hfne, hfdisj, hfunion, hfblk⟩ := hf
  obtain ⟨pg, hgne, hgdisj, hgunion, hgblk⟩ := hg
  let embL : Fin a ↪ Fin (a + b) := ⟨Fin.castAdd b, Fin.castAdd_injective a b⟩
  let embR : Fin b ↪ Fin (a + b) := ⟨Fin.natAdd a, Fin.natAdd_injective b a⟩
  let mapL : Finset (Fin a) → Finset (Fin (a + b)) := fun B ↦ B.map embL
  let mapR : Finset (Fin b) → Finset (Fin (a + b)) := fun B ↦ B.map embR
  have hLR_disj : ∀ (B₁ : Finset (Fin a)) (B₂ : Finset (Fin b)),
      Disjoint (mapL B₁) (mapR B₂) := fun B₁ B₂ ↦ by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx1
    obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hx2
    have hv := congrArg Fin.val hj
    simp only [embL, embR, Function.Embedding.coeFn_mk, Fin.val_castAdd, Fin.val_natAdd] at hv
    omega
  refine ⟨pf.image mapL ∪ pg.image mapR, ?_, ?_, ?_, ?_⟩
  · intro B hB
    rcases Finset.mem_union.mp hB with hL | hR
    · obtain ⟨B₀, hB₀, rfl⟩ := Finset.mem_image.mp hL; exact (hfne B₀ hB₀).map
    · obtain ⟨B₀, hB₀, rfl⟩ := Finset.mem_image.mp hR; exact (hgne B₀ hB₀).map
  · intro B₁ h₁ B₂ h₂ hne
    simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_image] at h₁ h₂
    rcases h₁ with ⟨A₁, hA₁, rfl⟩ | ⟨A₁, hA₁, rfl⟩ <;>
      rcases h₂ with ⟨A₂, hA₂, rfl⟩ | ⟨A₂, hA₂, rfl⟩
    · exact Finset.disjoint_map embL |>.mpr (hfdisj hA₁ hA₂ fun h ↦ hne (by rw [h]))
    · exact hLR_disj A₁ A₂
    · exact (hLR_disj A₂ A₁).symm
    · exact Finset.disjoint_map embR |>.mpr (hgdisj hA₁ hA₂ fun h ↦ hne (by rw [h]))
  · ext x; simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_image, id_eq,
      Finset.mem_univ, iff_true]
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) x
    · obtain ⟨B₀, hB₀, hi⟩ := Finset.mem_biUnion.mp (hfunion.symm ▸ Finset.mem_univ i)
      exact ⟨mapL B₀, Or.inl ⟨B₀, hB₀, rfl⟩, Finset.mem_map.mpr ⟨i, hi, rfl⟩⟩
    · obtain ⟨B₀, hB₀, hj⟩ := Finset.mem_biUnion.mp (hgunion.symm ▸ Finset.mem_univ j)
      exact ⟨mapR B₀, Or.inr ⟨B₀, hB₀, rfl⟩, Finset.mem_map.mpr ⟨j, hj, rfl⟩⟩
  · intro B hB
    rcases Finset.mem_union.mp hB with hL | hR
    · obtain ⟨B₀, hB₀, rfl⟩ := Finset.mem_image.mp hL
      obtain ⟨ζ, ν, hζ, hmin, hmatch⟩ := hfblk B₀ hB₀
      let eB : mapL B₀ ≃ B₀ :=
        { toFun := fun x ↦ ⟨(Finset.mem_map.mp x.2).choose, (Finset.mem_map.mp x.2).choose_spec.1⟩
          invFun := fun y ↦ ⟨embL y.1, Finset.mem_map.mpr ⟨y.1, y.2, rfl⟩⟩
          left_inv := fun x ↦ Subtype.ext (Finset.mem_map.mp x.2).choose_spec.2
          right_inv := fun y ↦ Subtype.ext (embL.injective (Finset.mem_map.mp
            (Finset.mem_map.mpr ⟨y.1, y.2, rfl⟩)).choose_spec.2) }
      refine ⟨ζ, ν ∘ eB, hζ, ?_, fun x ↦ ?_⟩
      · rw [rootsOfUnity.isMinimalVanishingSum_iff] at hmin ⊢
        obtain ⟨⟨x₀⟩, ha, hν, hsum, hsub⟩ := hmin
        refine ⟨⟨eB.symm x₀⟩, fun _ ↦ ha x₀, fun i ↦ hν (eB i),
          (eB.sum_comp (fun x ↦ ((1 : ℤ) : ℂ) * ν x)).trans hsum, fun S hSne hSuniv ↦ ?_⟩
        have hS'_univ : S.image eB ≠ Finset.univ := fun heq ↦ hSuniv <|
          Finset.eq_univ_of_forall fun b ↦ by
            have hm : eB b ∈ S.image eB := by rw [heq]; exact Finset.mem_univ _
            obtain ⟨b', hb', hbb'⟩ := Finset.mem_image.mp hm
            have hbeq : b' = b := eB.injective hbb'
            rwa [← hbeq]
        rw [show ∑ b ∈ S, ((1 : ℤ) : ℂ) * (ν ∘ eB) b =
            ∑ x ∈ S.image eB, ((1 : ℤ) : ℂ) * ν x from by
          rw [Finset.sum_image (fun _ _ _ _ hxy ↦ eB.injective hxy)]; rfl]
        exact hsub (S.image eB) (hSne.image eB) hS'_univ
      · have hx : x.1 = Fin.castAdd b (eB x).1 := (Finset.mem_map.mp x.2).choose_spec.2.symm
        rw [hx, Fin.append_left]; exact hmatch (eB x)
    · obtain ⟨B₀, hB₀, rfl⟩ := Finset.mem_image.mp hR
      obtain ⟨ζ, ν, hζ, hmin, hmatch⟩ := hgblk B₀ hB₀
      let eB : mapR B₀ ≃ B₀ :=
        { toFun := fun x ↦ ⟨(Finset.mem_map.mp x.2).choose, (Finset.mem_map.mp x.2).choose_spec.1⟩
          invFun := fun y ↦ ⟨embR y.1, Finset.mem_map.mpr ⟨y.1, y.2, rfl⟩⟩
          left_inv := fun x ↦ Subtype.ext (Finset.mem_map.mp x.2).choose_spec.2
          right_inv := fun y ↦ Subtype.ext (embR.injective (Finset.mem_map.mp
            (Finset.mem_map.mpr ⟨y.1, y.2, rfl⟩)).choose_spec.2) }
      refine ⟨ζ, ν ∘ eB, hζ, ?_, fun x ↦ ?_⟩
      · rw [rootsOfUnity.isMinimalVanishingSum_iff] at hmin ⊢
        obtain ⟨⟨x₀⟩, ha, hν, hsum, hsub⟩ := hmin
        refine ⟨⟨eB.symm x₀⟩, fun _ ↦ ha x₀, fun i ↦ hν (eB i),
          (eB.sum_comp (fun x ↦ ((1 : ℤ) : ℂ) * ν x)).trans hsum, fun S hSne hSuniv ↦ ?_⟩
        have hS'_univ : S.image eB ≠ Finset.univ := fun heq ↦ hSuniv <|
          Finset.eq_univ_of_forall fun b ↦ by
            have hm : eB b ∈ S.image eB := by rw [heq]; exact Finset.mem_univ _
            obtain ⟨b', hb', hbb'⟩ := Finset.mem_image.mp hm
            have hbeq : b' = b := eB.injective hbb'
            rwa [← hbeq]
        rw [show ∑ b ∈ S, ((1 : ℤ) : ℂ) * (ν ∘ eB) b =
            ∑ x ∈ S.image eB, ((1 : ℤ) : ℂ) * ν x from by
          rw [Finset.sum_image (fun _ _ _ _ hxy ↦ eB.injective hxy)]; rfl]
        exact hsub (S.image eB) (hSne.image eB) hS'_univ
      · have hx : x.1 = Fin.natAdd a (eB x).1 := (Finset.mem_map.mp x.2).choose_spec.2.symm
        rw [hx, Fin.append_right]; exact hmatch (eB x)

/-- Concatenation of two electrical-angle vectors whose exponentials admit rotated minimal
vanishing decompositions again admits a rotated minimal vanishing decomposition. -/
theorem isRotatedMVS_cexp_append {a b : ℕ} {f : Fin a → ℝ} {g : Fin b → ℝ}
    (hf : IsRotatedMinimalVanishingDecomp (fun i ↦ Complex.exp (Complex.I * ↑(f i))))
    (hg : IsRotatedMinimalVanishingDecomp (fun j ↦ Complex.exp (Complex.I * ↑(g j)))) :
    IsRotatedMinimalVanishingDecomp
      (fun k : Fin (a + b) ↦ Complex.exp (Complex.I * ↑(Fin.append f g k))) := by
  have heq : (fun k : Fin (a + b) ↦ Complex.exp (Complex.I * ↑(Fin.append f g k))) =
      Fin.append (fun i ↦ Complex.exp (Complex.I * ↑(f i)))
        (fun j ↦ Complex.exp (Complex.I * ↑(g j))) := by
    ext k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp
  rw [heq]; exact isRotatedMVS_append hf hg

/-- Injectivity certificate for vectors whose entries lie in `π(s + c / 15)` for shifts `s ∈ S`
inside `[0, 1/15)`. -/
def Mod15ShiftSeparated {n : ℕ} (S : Set ℝ) (f : Fin n → ℝ) : Prop :=
  Function.Injective f ∧ (∀ s ∈ S, 0 ≤ s ∧ s < 1 / 15) ∧
    ∀ i : Fin n, ∃ s ∈ S, ∃ c : ℤ, f i = Real.pi * (s + (c : ℝ) / 15)

/-- Injectivity extracted from `Mod15ShiftSeparated`. -/
theorem Mod15ShiftSeparated.injective {n : ℕ} {S : Set ℝ} {f : Fin n → ℝ}
    (h : Mod15ShiftSeparated S f) : Function.Injective f := h.1

/-- Disjoint shift sets yield `Mod15ShiftSeparated` on `Fin.append f g`. -/
theorem Mod15ShiftSeparated.append {a b : ℕ} {S₁ S₂ : Set ℝ} {f : Fin a → ℝ} {g : Fin b → ℝ}
    (hf : Mod15ShiftSeparated S₁ f) (hg : Mod15ShiftSeparated S₂ g) (hdisj : Disjoint S₁ S₂) :
    Mod15ShiftSeparated (S₁ ∪ S₂) (Fin.append f g) := by
  refine ⟨Fin.append_injective_iff.mpr ⟨hf.1, hg.1, fun i j heq ↦ ?_⟩,
    fun s hs ↦ hs.elim (hf.2.1 s) (hg.2.1 s), Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_)⟩
  · obtain ⟨s₁, hs₁, c₁, h1⟩ := hf.2.2 i
    obtain ⟨s₂, hs₂, c₂, h2⟩ := hg.2.2 j
    rw [h1, h2] at heq
    have hcancel := mul_left_cancel₀ Real.pi_ne_zero heq
    have h15 : 15 * (s₁ - s₂) = ((c₂ - c₁ : ℤ) : ℝ) := by push_cast; linarith
    have hb1 := hf.2.1 s₁ hs₁; have hb2 := hg.2.1 s₂ hs₂
    have hlo : (-1 : ℤ) < c₂ - c₁ := by
      exact_mod_cast (by linarith : (-1 : ℝ) < ((c₂ - c₁ : ℤ) : ℝ))
    have hhi : c₂ - c₁ < (1 : ℤ) := by
      exact_mod_cast (by linarith : ((c₂ - c₁ : ℤ) : ℝ) < 1)
    have hceq : c₂ - c₁ = 0 := by omega
    rw [hceq, Int.cast_zero] at h15
    have hseq : s₁ = s₂ := by linarith
    exact Set.disjoint_left.mp hdisj hs₁ (hseq ▸ hs₂)
  · obtain ⟨s, hs, c, h⟩ := hf.2.2 i; exact ⟨s, Or.inl hs, c, by simpa using h⟩
  · obtain ⟨s, hs, c, h⟩ := hg.2.2 j; exact ⟨s, Or.inr hs, c, by simpa using h⟩

/-- `Mod15ShiftSeparated` certificate for `f2Vec v` when `v ∈ [0, 1/15)`. -/
theorem mod15ShiftSeparated_f2 {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v < 1 / 15) :
    Mod15ShiftSeparated {v} (f2Vec v) :=
  ⟨(strictMono_f2Vec v).injective, fun s hs ↦ by rcases hs with rfl; exact ⟨hv0, hv1⟩, fun i ↦ by
    fin_cases i
    · exact ⟨v, rfl, -15, by simp [f2Vec]; ring⟩
    · exact ⟨v, rfl, 0, by simp [f2Vec]⟩⟩

/-- `Mod15ShiftSeparated` certificate for `f3Vec v` when `v ∈ [0, 1/15)`. -/
theorem mod15ShiftSeparated_f3 {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v < 1 / 15) :
    Mod15ShiftSeparated {v} (f3Vec v) :=
  ⟨(strictMono_f3Vec v).injective, fun s hs ↦ by rcases hs with rfl; exact ⟨hv0, hv1⟩, fun i ↦ by
    fin_cases i
    · exact ⟨v, rfl, -15, by simp [f3Vec]; ring⟩
    · exact ⟨v, rfl, -5, by simp [f3Vec]; ring⟩
    · exact ⟨v, rfl, 5, by simp [f3Vec]; ring⟩⟩

/-- `Mod15ShiftSeparated` certificate for `f5Vec v` when `v ∈ [0, 1/15)`. -/
theorem mod15ShiftSeparated_f5 {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v < 1 / 15) :
    Mod15ShiftSeparated {v} (f5Vec v) :=
  ⟨(strictMono_f5Vec v).injective, fun s hs ↦ by rcases hs with rfl; exact ⟨hv0, hv1⟩, fun i ↦ by
    fin_cases i
    · exact ⟨v, rfl, -15, by simp [f5Vec]; ring⟩
    · exact ⟨v, rfl, -9, by simp [f5Vec]; ring⟩
    · exact ⟨v, rfl, -3, by simp [f5Vec]; ring⟩
    · exact ⟨v, rfl, 3, by simp [f5Vec]; ring⟩
    · exact ⟨v, rfl, 9, by simp [f5Vec]; ring⟩⟩

/-- `Mod15ShiftSeparated` certificate for `f6Vec k v` when `v ∈ [0, 1/15)`. -/
theorem mod15ShiftSeparated_f6 (k : Fin 6) {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v < 1 / 15) :
    Mod15ShiftSeparated {v} (f6Vec k v) :=
  ⟨(strictMono_f6Vec k v).injective, fun s hs ↦ by rcases hs with rfl; exact ⟨hv0, hv1⟩,
    fun i ↦ ⟨v, rfl, f6OffsetNum k i, f6Vec_eq_offsetNum k v i⟩⟩

/-- Disjointness of two `f2Vec` blocks with `0 ≤ a < b < 1`. -/
theorem f2Vec_disjoint {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b < 1)
    (i j : Fin 2) : f2Vec a i ≠ f2Vec b j := by
  fin_cases i <;> fin_cases j <;> simp [f2Vec] <;> nlinarith [Real.pi_pos]

/-- Disjointness of two `f3Vec` blocks with `0 ≤ a < b < 2/3`. -/
theorem f3Vec_disjoint {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b < 2 / 3)
    (i j : Fin 3) : f3Vec a i ≠ f3Vec b j := by
  fin_cases i <;> fin_cases j <;> simp [f3Vec] <;> nlinarith [Real.pi_pos]

/-- Disjointness of `f2Vec 0` and `f5Vec v` for `v ∈ (0, 1/5)`. -/
theorem f2Vec_zero_disjoint_f5Vec {v : ℝ} (hv0 : 0 < v) (hv1 : v < 1 / 5)
    (i : Fin 2) (j : Fin 5) : f2Vec 0 i ≠ f5Vec v j := by
  fin_cases i <;> fin_cases j <;> simp [f2Vec, f5Vec] <;> nlinarith [Real.pi_pos]

/-- Disjointness of two `f5Vec` blocks with `0 < a < b < 1/5`. -/
theorem f5Vec_disjoint {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1 / 5)
    (i j : Fin 5) : f5Vec a i ≠ f5Vec b j := by
  fin_cases i <;> fin_cases j <;> simp [f5Vec] <;> nlinarith [Real.pi_pos]

end Papers.arxiv_2110_10756
