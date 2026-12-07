module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sidharth S. Menon, Ameya D. Jagtap, "FEKAN:
   Feature-Enriched Kolmogorov-Arnold Networks", arXiv:2602.16530 (v1),
   https://arxiv.org/abs/2602.16530. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.KolmogorovSuperposition
public import Papers.arxiv_2602_16530.Defs
import Papers.arxiv_2602_16530.FunctionClasses

import Mathlib.Tactic.Linarith

/-!
# Representation Capacity Gains via Feature Enrichment (Lemmas 1–2 and Theorem 2)

Formalization of Lemma 1 (`App. B.3`), Lemma 2
(`App. B.4`), and Theorem 2 (`App. B.5`)
from Menon and Jagtap (*FEKAN: Feature-Enriched Kolmogorov-Arnold Networks*,
`arXiv:2602.16530v1`) under standard Lean axioms, built on `Papers.arxiv_2602_16530.Defs`,
`Papers.arxiv_2602_16530.FunctionClasses`, and
`KolmogorovSuperposition.sup_abs_sum_single_outer_sub_bilinear_ge`:

1. **Bilinear Witness & Single-Outer Lower Bound (`App. B.1`, `2 ≤ n`)**:
   `bilinearWitnessFun`, `bilinearWitness_norm_eq`, `bilinearWitness_sub_norm_ge_one_eighth`,
   `bilinearWitness_not_mem_kanClass_one`, `bilinearWitness_not_mem_literalKanFamily`,
   `bilinearWitness_mem_kanClass_two`.
2. **Repaired Lemma 1 (`App. B.3`)**:
   `allSameFeature`, `lemma1_enlargement_of_not_mem_kanClass`,
   `lemma1_enlargement_of_not_mem_kanClass_one`, `lemma1_enlargement_explicit`, together with
   `literal_lemma1_coord_counterexample` showing why `∃ j, u j ∉ kanClass n K` replaces mere
   nonconstancy.
3. **Repaired Lemma 2 (`App. B.2`, `App. B.4`)**:
   `lemma2_complexity_reduction_exact_values` (`fekanApproxComplexity u F ε = 1 < 2 =
   kanApproxComplexity n F ε` and `literalFekanApproxComplexity u F ε = 1 < ⊤ =
   literalKanApproxComplexity n F ε`) and `lemma2_complexity_reduction`.
4. **Repaired Theorem 2 (`App. B.5`) & Joint Non-Vacuity Witness**:
   `theorem2_complementary_capacity_gains` and `exists_theorem2_capacity_gains_witness`.
-/

public section

namespace Papers.arxiv_2602_16530

open scoped BigOperators

/-! ### 1. Bilinear Witness Target and Single-Outer Lower Bound (`App. B.1`, `2 ≤ n`) -/

section BilinearWitness

/-- Explicit centered bilinear target `(x₀ - 1 / 2) * (x₁ - 1 / 2)` on `unitCube n` (`2 ≤ n`). -/
noncomputable def bilinearWitnessFun (n : ℕ) (hn : 2 ≤ n) : C(unitCube n, ℝ) :=
  ⟨fun x ↦ ((x ⟨0, by omega⟩ : ℝ) - 1 / 2) * ((x ⟨1, by omega⟩ : ℝ) - 1 / 2), by fun_prop⟩

lemma bilinearWitnessFun_def (n : ℕ) (hn : 2 ≤ n) :
    bilinearWitnessFun n hn =
      ⟨fun x ↦ ((x ⟨0, by omega⟩ : ℝ) - 1 / 2) * ((x ⟨1, by omega⟩ : ℝ) - 1 / 2),
        by fun_prop⟩ := by
  rfl

@[simp, grind =] lemma bilinearWitnessFun_apply (n : ℕ) (hn : 2 ≤ n) (x : unitCube n) :
    bilinearWitnessFun n hn x =
      ((x ⟨0, by omega⟩ : ℝ) - 1 / 2) * ((x ⟨1, by omega⟩ : ℝ) - 1 / 2) := by
  rfl

/-- Sup-norm of `bilinearWitnessFun n hn` on `unitCube n` equals `1 / 4`. -/
theorem bilinearWitness_norm_eq (n : ℕ) (hn : 2 ≤ n) :
    ‖bilinearWitnessFun n hn‖ = 1 / 4 := by
  apply le_antisymm
  · rw [ContinuousMap.norm_le _ (by norm_num)]
    intro x
    rw [Real.norm_eq_abs, bilinearWitnessFun_apply, abs_mul]
    have hcoord (q : Fin n) : |(x q : ℝ) - 1 / 2| ≤ 1 / 2 :=
      abs_sub_le_iff.mpr ⟨by linarith [(x q).2.2], by linarith [(x q).2.1]⟩
    calc
      |(x ⟨0, by omega⟩ : ℝ) - 1 / 2| * |(x ⟨1, by omega⟩ : ℝ) - 1 / 2|
        ≤ (1 / 2) * (1 / 2) :=
          mul_le_mul (hcoord _) (hcoord _) (abs_nonneg _) (by norm_num)
      _ = 1 / 4 := by norm_num
  · let x₀ : unitCube n := fun _ ↦ ⟨0, le_rfl, zero_le_one⟩
    have hval : ‖bilinearWitnessFun n hn x₀‖ = 1 / 4 := by
      simp only [Real.norm_eq_abs, bilinearWitnessFun_apply, x₀]
      norm_num
    exact hval.symm.le.trans (ContinuousMap.norm_coe_le_norm (bilinearWitnessFun n hn) x₀)

/-- `bilinearWitnessFun n hn` is nonconstant on `unitCube n`. -/
theorem bilinearWitness_not_const (n : ℕ) (hn : 2 ≤ n) :
    ∃ x y : unitCube n, bilinearWitnessFun n hn x ≠ bilinearWitnessFun n hn y := by
  refine ⟨fun _ ↦ ⟨0, le_rfl, zero_le_one⟩,
    fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩, ?_⟩
  simp only [bilinearWitnessFun_apply]
  norm_num

/-- Every single-outer classical Kolmogorov function `G ∈ kanClass n 1` (`App. B.1`) has uniform
distance at least `1 / 8` from `bilinearWitnessFun n hn`. -/
theorem bilinearWitness_sub_norm_ge_one_eighth (n : ℕ) (hn : 2 ≤ n)
    {G : C(unitCube n, ℝ)} (hG : G ∈ kanClass n 1) :
    1 / 8 ≤ ‖bilinearWitnessFun n hn - G‖ := by
  rw [mem_kanClass_iff] at hG
  obtain ⟨φ, ψ, hGeq⟩ := hG
  obtain ⟨x, hx⟩ :=
    KolmogorovSuperposition.sup_abs_sum_single_outer_sub_bilinear_ge hn (φ 0) (ψ 0)
  have hGx : G x = φ 0 (∑ q : Fin n, ψ 0 q (x q : ℝ)) := by
    rw [hGeq x, kanEval_apply, Fin.sum_univ_one]
  have hpt : (1 / 8 : ℝ) ≤ ‖(bilinearWitnessFun n hn - G) x‖ := by
    rw [Real.norm_eq_abs, ContinuousMap.coe_sub, Pi.sub_apply, bilinearWitnessFun_apply,
      abs_sub_comm, hGx]
    exact hx
  exact hpt.trans (ContinuousMap.norm_coe_le_norm (bilinearWitnessFun n hn - G) x)

/-- Every function `G ∈ literalKanFamily n` (`App. B.1`) has uniform distance at least `1 / 8`
from `bilinearWitnessFun n hn`. -/
theorem bilinearWitness_sub_norm_ge_one_eighth_literal (n : ℕ) (hn : 2 ≤ n)
    {G : C(unitCube n, ℝ)} (hG : G ∈ literalKanFamily n) :
    1 / 8 ≤ ‖bilinearWitnessFun n hn - G‖ := by
  rw [literalKanFamily_eq_one] at hG
  exact bilinearWitness_sub_norm_ge_one_eighth n hn (literalKanClass_subset_kanClass n 1 hG)

/-- `bilinearWitnessFun n hn` does not lie in `kanClass n 1` (`App. B.1`). -/
theorem bilinearWitness_not_mem_kanClass_one (n : ℕ) (hn : 2 ≤ n) :
    bilinearWitnessFun n hn ∉ kanClass n 1 := by
  intro hmem
  have hle := bilinearWitness_sub_norm_ge_one_eighth n hn hmem
  rw [sub_self, norm_zero] at hle
  norm_num at hle

/-- `bilinearWitnessFun n hn` does not lie in `literalKanFamily n` (`App. B.1`). -/
theorem bilinearWitness_not_mem_literalKanFamily (n : ℕ) (hn : 2 ≤ n) :
    bilinearWitnessFun n hn ∉ literalKanFamily n := by
  intro hmem
  rw [literalKanFamily_eq_one] at hmem
  exact bilinearWitness_not_mem_kanClass_one n hn (literalKanClass_subset_kanClass n 1 hmem)

private def twoTermInner (n : ℕ) (c₀ c₁ : C(ℝ, ℝ)) : Fin n → C(ℝ, ℝ) :=
  fun q ↦ if q.1 = 0 then c₀ else if q.1 = 1 then c₁ else 0

private lemma sum_twoTermInner (n : ℕ) (hn : 2 ≤ n) (c₀ c₁ : C(ℝ, ℝ)) (x : unitCube n) :
    (∑ q : Fin n, twoTermInner n c₀ c₁ q (x q : ℝ)) =
      c₀ (x ⟨0, by omega⟩ : ℝ) + c₁ (x ⟨1, by omega⟩ : ℝ) := by
  let q₀ : Fin n := ⟨0, by omega⟩
  let q₁ : Fin n := ⟨1, by omega⟩
  have hq01 : q₀ ≠ q₁ := by
    intro h
    have hv := congrArg Fin.val h
    simp [q₀, q₁] at hv
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ q₀),
    ← Finset.add_sum_erase (Finset.univ.erase q₀) _
      (Finset.mem_erase.mpr ⟨hq01.symm, Finset.mem_univ q₁⟩)]
  have htail : ∑ q ∈ (Finset.univ.erase q₀).erase q₁, twoTermInner n c₀ c₁ q (x q : ℝ) = 0 := by
    refine Finset.sum_eq_zero fun q hq ↦ ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hq
    have h0 : q.1 ≠ 0 := fun h ↦ hq.2.1 (Fin.ext h)
    have h1 : q.1 ≠ 1 := fun h ↦ hq.1 (Fin.ext h)
    simp [twoTermInner, h0, h1]
  have h0val : twoTermInner n c₀ c₁ q₀ (x q₀ : ℝ) = c₀ (x q₀ : ℝ) := by
    simp [twoTermInner, q₀]
  have h1val : twoTermInner n c₀ c₁ q₁ (x q₁ : ℝ) = c₁ (x q₁ : ℝ) := by
    simp [twoTermInner, q₁]
  rw [h0val, h1val, htail, add_zero]

/-- Polarization places `bilinearWitnessFun n hn` inside `kanClass n 2` (`App. B.1`). -/
theorem bilinearWitness_mem_kanClass_two (n : ℕ) (hn : 2 ≤ n) :
    bilinearWitnessFun n hn ∈ kanClass n 2 := by
  let φ₀ : C(ℝ, ℝ) := ⟨fun s ↦ s ^ 2 / 4, by fun_prop⟩
  let φ₁ : C(ℝ, ℝ) := ⟨fun s ↦ -(s ^ 2) / 4, by fun_prop⟩
  let shift : C(ℝ, ℝ) := ⟨fun t ↦ t - 1 / 2, by fun_prop⟩
  let negShift : C(ℝ, ℝ) := ⟨fun t ↦ -(t - 1 / 2), by fun_prop⟩
  let φ : Fin 2 → C(ℝ, ℝ) := ![φ₀, φ₁]
  let ψ : Fin 2 → Fin n → C(ℝ, ℝ) :=
    ![twoTermInner n shift shift, twoTermInner n shift negShift]
  refine (mem_kanClass_iff).mpr ⟨φ, ψ, fun x ↦ ?_⟩
  rw [kanEval_apply, Fin.sum_univ_two]
  simp only [φ, ψ, Matrix.cons_val_zero, Matrix.cons_val_one, sum_twoTermInner n hn]
  simp only [bilinearWitnessFun_apply, φ₀, φ₁, shift, negShift, ContinuousMap.coe_mk]
  ring

end BilinearWitness

/-! ### 2. Repaired Lemma 1 (`App. B.3`) and Counterexample -/

section RepairedLemma1

/-- Feature family embedding `f : C(unitCube n, ℝ)` in slot `0` and `0` elsewhere. -/
def singleFeature (n m : ℕ) (_hm : 1 ≤ m) (f : C(unitCube n, ℝ)) :
    Fin m → C(unitCube n, ℝ) :=
  fun j ↦ if j.1 = 0 then f else 0

lemma singleFeature_def (n m : ℕ) (hm : 1 ≤ m) (f : C(unitCube n, ℝ)) :
    singleFeature n m hm f = fun j ↦ if j.1 = 0 then f else 0 := by
  rfl

@[simp, grind =] lemma singleFeature_apply (n m : ℕ) (hm : 1 ≤ m) (f : C(unitCube n, ℝ))
    (j : Fin m) : singleFeature n m hm f j = if j.1 = 0 then f else 0 := by
  rfl

lemma singleFeature_zero (n m : ℕ) (hm : 1 ≤ m) (f : C(unitCube n, ℝ)) :
    singleFeature n m hm f ⟨0, by omega⟩ = f := by
  simp [singleFeature_apply]

/-- Constant-across-slots feature family `u j = f` for every `j : Fin m`. -/
def allSameFeature (n m : ℕ) (f : C(unitCube n, ℝ)) : Fin m → C(unitCube n, ℝ) :=
  fun _ ↦ f

lemma allSameFeature_def (n m : ℕ) (f : C(unitCube n, ℝ)) :
    allSameFeature n m f = fun _ ↦ f := by
  rfl

@[simp, grind =] lemma allSameFeature_apply (n m : ℕ) (f : C(unitCube n, ℝ)) (j : Fin m) :
    allSameFeature n m f j = f := by
  rfl

/-- Every enriched feature `u j` belongs to `literalFekanClass u 1` (`App. B.1`, `App. B.3`). -/
theorem mem_literalFekanClass_one_of_feature {n m : ℕ} (u : Fin m → C(unitCube n, ℝ))
    (j : Fin m) : u j ∈ literalFekanClass u 1 := by
  rw [mem_literalFekanClass_iff]
  refine ⟨fun _ ↦ ContinuousMap.id ℝ,
    Fin.addCases (fun _ ↦ 0) (fun k ↦ if k = j then ContinuousMap.id ℝ else 0), fun x ↦ ?_⟩
  rw [literalFekanEval_apply, Fin.sum_univ_one]
  simp only [ContinuousMap.coe_id, id_eq]
  rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [hk])
    (fun hm ↦ False.elim (hm (Finset.mem_univ _)))]
  simp

/-- Every enriched feature `u j` belongs to `fekanClass u 1` (`App. B.1`, `App. B.3`). -/
theorem mem_fekanClass_one_of_feature {n m : ℕ} (u : Fin m → C(unitCube n, ℝ))
    (j : Fin m) : u j ∈ fekanClass u 1 :=
  literalFekanClass_subset_fekanClass u 1 (mem_literalFekanClass_one_of_feature u j)

/-- **Repaired Lemma 1 (General Width `K ≥ 1`, `App. B.3`)**:
for any `1 ≤ K`, if at least one feature `u j` lies outside `kanClass n K`, then
`kanClass n K ⊂ fekanClass u K` is a strict inclusion. -/
theorem lemma1_enlargement_of_not_mem_kanClass {n m K : ℕ} (hK : 1 ≤ K)
    (u : Fin m → C(unitCube n, ℝ)) (hu : ∃ j : Fin m, u j ∉ kanClass n K) :
    kanClass n K ⊂ fekanClass u K := by
  obtain ⟨j, hj⟩ := hu
  refine ⟨kanClass_subset_fekanClass u, fun hsub ↦ ?_⟩
  exact hj (hsub (fekanClass_mono hK (mem_fekanClass_one_of_feature u j)))

/-- **Repaired Lemma 1 (`App. B.3`)**: if at least one feature `u j`
lies outside `kanClass n 1`, then both `kanClass n 1 ⊂ fekanClass u 1` and
`literalKanFamily n ⊂ literalFekanFamily u` are strict inclusions. -/
theorem lemma1_enlargement_of_not_mem_kanClass_one {n m : ℕ}
    (u : Fin m → C(unitCube n, ℝ)) (hu : ∃ j : Fin m, u j ∉ kanClass n 1) :
    kanClass n 1 ⊂ fekanClass u 1 ∧ literalKanFamily n ⊂ literalFekanFamily u := by
  obtain ⟨j, hj⟩ := hu
  refine ⟨lemma1_enlargement_of_not_mem_kanClass le_rfl u ⟨j, hj⟩,
    ⟨literalKanFamily_subset_literalFekanFamily u, ?_⟩⟩
  intro hsub
  have hmem : u j ∈ literalFekanFamily u :=
    mem_literalFekanFamily_iff.mpr ⟨1, mem_literalFekanClass_one_of_feature u j⟩
  have hkan : u j ∈ literalKanFamily n := hsub hmem
  rw [literalKanFamily_eq_one] at hkan
  exact hj (literalKanClass_subset_kanClass n 1 hkan)

/-- Explicit feature-enrichment witness for Lemma 1 (`App. B.3`) for
every `2 ≤ n` and `1 ≤ m`, with every feature `u j` nonconstant. -/
theorem lemma1_enlargement_explicit (n m : ℕ) (hn : 2 ≤ n) (hm : 1 ≤ m) :
    ∃ u : Fin m → C(unitCube n, ℝ),
      (∀ j : Fin m, ∃ x y : unitCube n, u j x ≠ u j y) ∧
      kanClass n 1 ⊂ fekanClass u 1 ∧ literalKanFamily n ⊂ literalFekanFamily u := by
  let u := allSameFeature n m (bilinearWitnessFun n hn)
  have hu (j : Fin m) : u j = bilinearWitnessFun n hn := allSameFeature_apply n m _ j
  obtain ⟨h1, h2⟩ := lemma1_enlargement_of_not_mem_kanClass_one u
    ⟨⟨0, by omega⟩, by rw [hu]; exact bilinearWitness_not_mem_kanClass_one n hn⟩
  obtain ⟨x, y, hxy⟩ := bilinearWitness_not_const n hn
  exact ⟨u, fun j ↦ ⟨x, y, by rw [hu j]; exact hxy⟩, h1, h2⟩

private lemma sum_absorb_coord0 {n : ℕ} (hn : 1 ≤ n) (ψ : Fin (n + 1) → C(ℝ, ℝ))
    (x : unitCube n) :
    (∑ q : Fin n,
        (if q.1 = 0 then ψ (Fin.castAdd 1 q) + ψ (Fin.natAdd n 0)
         else ψ (Fin.castAdd 1 q)) (x q : ℝ)) =
      (∑ q : Fin n, ψ (Fin.castAdd 1 q) (x q : ℝ)) +
        ψ (Fin.natAdd n 0) (x ⟨0, by omega⟩ : ℝ) := by
  let q₀ : Fin n := ⟨0, by omega⟩
  let a : Fin n → ℝ := fun q ↦ ψ (Fin.castAdd 1 q) (x q : ℝ)
  let b : ℝ := ψ (Fin.natAdd n 0) (x q₀ : ℝ)
  have hL : (∑ q : Fin n,
      (if q.1 = 0 then ψ (Fin.castAdd 1 q) + ψ (Fin.natAdd n 0)
       else ψ (Fin.castAdd 1 q)) (x q : ℝ)) =
      ∑ q : Fin n, if q.1 = 0 then a q + b else a q := by
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    split_ifs with hq0
    · have hq : q = q₀ := Fin.ext hq0
      simp [a, b, hq]
    · simp [a]
  rw [hL, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ q₀),
    ← Finset.add_sum_erase (Finset.univ : Finset (Fin n)) a (Finset.mem_univ q₀)]
  have htail :
      (∑ q ∈ Finset.univ.erase q₀, if q.1 = 0 then a q + b else a q) =
        ∑ q ∈ Finset.univ.erase q₀, a q := by
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hne : q.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hq).1 (Fin.ext h)
    simp [hne]
  have h0 : (if q₀.1 = 0 then a q₀ + b else a q₀) = a q₀ + b := by simp [q₀]
  rw [h0, htail]
  change (a q₀ + b) + ∑ q ∈ Finset.univ.erase q₀, a q =
    (a q₀ + ∑ q ∈ Finset.univ.erase q₀, a q) + b
  ring

/-- **Counterexample to Literal Lemma 1 (`App. B.3`)**: for any
`1 ≤ n`, the continuous nonconstant coordinate feature `u 0 x = (x 0 : ℝ)` causes complete
collapse `literalFekanFamily u = literalKanFamily n` and `fekanClass u K = kanClass n K` for
every `K`. -/
theorem literal_lemma1_coord_counterexample (n : ℕ) (hn : 1 ≤ n) :
    ∃ u : Fin 1 → C(unitCube n, ℝ),
      (∃ x y : unitCube n, u 0 x ≠ u 0 y) ∧
      literalFekanFamily u = literalKanFamily n ∧
      ∀ K : ℕ, fekanClass u K = kanClass n K := by
  let coord0 : C(unitCube n, ℝ) := ⟨fun x ↦ (x ⟨0, by omega⟩ : ℝ), by fun_prop⟩
  let u : Fin 1 → C(unitCube n, ℝ) := fun _ ↦ coord0
  refine ⟨u, ?_, ?_, ?_⟩
  · refine ⟨fun _ ↦ ⟨0, le_rfl, zero_le_one⟩, fun _ ↦ ⟨1, zero_le_one, le_rfl⟩, ?_⟩
    simp [u, coord0]
  · refine le_antisymm ?_ (literalKanFamily_subset_literalFekanFamily u)
    intro F hF
    rw [literalFekanFamily_eq_one, mem_literalFekanClass_iff] at hF
    obtain ⟨φ, ψ, hFeq⟩ := hF
    let ψ' : Fin n → C(ℝ, ℝ) :=
      fun q ↦ if q.1 = 0 then ψ (Fin.castAdd 1 q) + ψ (Fin.natAdd n 0) else ψ (Fin.castAdd 1 q)
    rw [literalKanFamily_eq_one, mem_literalKanClass_iff]
    refine ⟨φ, ψ', fun x ↦ ?_⟩
    rw [hFeq x, literalFekanEval_apply, literalKanEval_apply]
    refine Finset.sum_congr rfl fun i _ ↦ congrArg (φ i) ?_
    rw [Fin.sum_univ_one]
    exact (sum_absorb_coord0 hn ψ x).symm
  · intro K
    refine le_antisymm ?_ (kanClass_subset_fekanClass u)
    intro F hF
    rw [mem_fekanClass_iff] at hF
    obtain ⟨φ, ψ, hFeq⟩ := hF
    let ψ' : Fin K → Fin n → C(ℝ, ℝ) := fun i q ↦
      if q.1 = 0 then ψ i (Fin.castAdd 1 q) + ψ i (Fin.natAdd n 0) else ψ i (Fin.castAdd 1 q)
    rw [mem_kanClass_iff]
    refine ⟨φ, ψ', fun x ↦ ?_⟩
    rw [hFeq x, fekanEval_apply, kanEval_apply]
    refine Finset.sum_congr rfl fun i _ ↦ congrArg (φ i) ?_
    rw [Fin.sum_univ_one]
    exact (sum_absorb_coord0 hn (ψ i) x).symm

end RepairedLemma1

/-! ### 3. Repaired Lemma 2 (`App. B.4`) and Exact Gap -/

section RepairedLemma2

/-- **Repaired Lemma 2 (`App. B.2`, `App. B.4`, Exact
Values)**: whenever `u` contains `bilinearWitnessFun n hn` (`2 ≤ n`, `1 ≤ m`), for
`F = bilinearWitnessFun n hn` and any `0 < ε < 1 / 8`,
`fekanApproxComplexity u F ε = 1 < 2 = kanApproxComplexity n F ε`, while the literal
outer-index-free complexities satisfy
`literalFekanApproxComplexity u F ε = 1 < ⊤ = literalKanApproxComplexity n F ε`. -/
theorem lemma2_complexity_reduction_exact_values (n m : ℕ) (hn : 2 ≤ n) (hm : 1 ≤ m)
    (u : Fin m → C(unitCube n, ℝ)) (hu : u ⟨0, by omega⟩ = bilinearWitnessFun n hn)
    {ε : ℝ} (hε0 : 0 < ε) (hε8 : ε < 1 / 8) :
    let F := bilinearWitnessFun n hn
    fekanApproxComplexity u F ε = 1 ∧
      kanApproxComplexity n F ε = 2 ∧
      fekanApproxComplexity u F ε < kanApproxComplexity n F ε ∧
      literalFekanApproxComplexity u F ε = 1 ∧
      literalKanApproxComplexity n F ε = ⊤ ∧
      literalFekanApproxComplexity u F ε < literalKanApproxComplexity n F ε := by
  dsimp only
  let F := bilinearWitnessFun n hn
  have hF0 : ∀ H ∈ fekanClass u 0, ε < ‖F - H‖ := by
    intro H hH
    rw [mem_fekanClass_zero_iff.mp hH, sub_zero, bilinearWitness_norm_eq]
    linarith
  have hF_fekan1 : F ∈ fekanClass u 1 := by
    simpa [F, hu] using mem_fekanClass_one_of_feature u ⟨0, by omega⟩
  have hfekan : fekanApproxComplexity u F ε = 1 :=
    fekanApproxComplexity_eq_of_mem hF_fekan1 hε0.le fun j hj H hH ↦ by
      obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
      exact hF0 H hH
  have hkan : kanApproxComplexity n F ε = 2 := by
    refine kanApproxComplexity_eq_of_mem (bilinearWitness_mem_kanClass_two n hn) hε0.le ?_
    intro j hj H hH
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj0 | rfl
    · obtain rfl : j = 0 := Nat.lt_one_iff.mp hj0
      rw [mem_kanClass_zero_iff.mp hH, sub_zero, bilinearWitness_norm_eq]
      linarith
    · exact lt_of_lt_of_le hε8 (bilinearWitness_sub_norm_ge_one_eighth n hn hH)
  have hlit_fekan : literalFekanApproxComplexity u F ε = 1 := by
    apply le_antisymm
    · rw [← Nat.cast_one, literalFekanApproxComplexity_le_iff]
      refine ⟨F, ?_, by simpa using hε0.le⟩
      simpa [F, hu] using mem_literalFekanClass_one_of_feature u ⟨0, by omega⟩
    · rw [literalFekanApproxComplexity_def]
      refine le_sInf ?_
      rintro K ⟨k, rfl, G, hG, hnorm⟩
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · rw [mem_literalFekanClass_zero_iff.mp hG, sub_zero, bilinearWitness_norm_eq] at hnorm
        linarith
      · exact Nat.cast_le.mpr hk
  have hlit_kan : literalKanApproxComplexity n F ε = ⊤ := by
    rw [literalKanApproxComplexity_def, sInf_eq_top]
    rintro K ⟨k, rfl, G, hG, hnorm⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [mem_literalKanClass_zero_iff.mp hG, sub_zero, bilinearWitness_norm_eq] at hnorm
      linarith
    · rw [literalKanClass_eq_one hk] at hG
      have hge :=
        bilinearWitness_sub_norm_ge_one_eighth n hn (literalKanClass_subset_kanClass n 1 hG)
      linarith
  refine ⟨hfekan, hkan, ?_, hlit_fekan, hlit_kan, ?_⟩
  · rw [hfekan, hkan]; exact_mod_cast one_lt_two
  · rw [hlit_fekan, hlit_kan]; exact ENat.one_lt_top

/-- **Repaired Lemma 2 (`App. B.2`, `App. B.4`)**: for every
`2 ≤ n` and `1 ≤ m`, there exist continuous features `u`, a continuous target `F`, and `ε > 0`
with strictly smaller FEKAN approximation complexity than classical KAN approximation
complexity. -/
theorem lemma2_complexity_reduction (n m : ℕ) (hn : 2 ≤ n) (hm : 1 ≤ m) :
    ∃ (u : Fin m → C(unitCube n, ℝ)) (F : C(unitCube n, ℝ)) (ε : ℝ),
      0 < ε ∧
      fekanApproxComplexity u F ε < kanApproxComplexity n F ε ∧
      literalFekanApproxComplexity u F ε < literalKanApproxComplexity n F ε := by
  let u := singleFeature n m hm (bilinearWitnessFun n hn)
  obtain ⟨_, _, h1, _, _, h2⟩ := lemma2_complexity_reduction_exact_values n m hn hm u
    (singleFeature_zero n m hm _) (by norm_num : (0 : ℝ) < 1 / 16) (by norm_num)
  exact ⟨u, bilinearWitnessFun n hn, 1 / 16, by norm_num, h1, h2⟩

end RepairedLemma2

/-! ### 4. Repaired Theorem 2 (`App. B.5`) and Non-Vacuity Witness -/

section RepairedTheorem2

/-- **Repaired Theorem 2 (`App. B.5`, Complementary Gains in Representation
Capacity)**: for every `2 ≤ n` and `1 ≤ m`, there exist continuous features `u` (each
nonconstant), a target `F : C(unitCube n, ℝ)`, and `ε > 0` achieving both strict structural
enlargement (`kanClass n 1 ⊂ fekanClass u 1` and `literalKanFamily n ⊂ literalFekanFamily u`)
and strict approximation complexity reduction. -/
theorem theorem2_complementary_capacity_gains (n m : ℕ) (hn : 2 ≤ n) (hm : 1 ≤ m) :
    ∃ (u : Fin m → C(unitCube n, ℝ)) (F : C(unitCube n, ℝ)) (ε : ℝ),
      0 < ε ∧
      (∀ j : Fin m, ∃ x y : unitCube n, u j x ≠ u j y) ∧
      kanClass n 1 ⊂ fekanClass u 1 ∧
      literalKanFamily n ⊂ literalFekanFamily u ∧
      fekanApproxComplexity u F ε < kanApproxComplexity n F ε ∧
      literalFekanApproxComplexity u F ε < literalKanApproxComplexity n F ε := by
  let u := allSameFeature n m (bilinearWitnessFun n hn)
  have hu (j : Fin m) : u j = bilinearWitnessFun n hn := allSameFeature_apply n m _ j
  obtain ⟨hsub1, hsub2⟩ := lemma1_enlargement_of_not_mem_kanClass_one u
    ⟨⟨0, by omega⟩, by rw [hu]; exact bilinearWitness_not_mem_kanClass_one n hn⟩
  obtain ⟨x, y, hxy⟩ := bilinearWitness_not_const n hn
  obtain ⟨_, _, hlt1, _, _, hlt2⟩ :=
    lemma2_complexity_reduction_exact_values n m hn hm u (hu ⟨0, by omega⟩)
      (by norm_num : (0 : ℝ) < 1 / 16) (by norm_num)
  exact ⟨u, bilinearWitnessFun n hn, 1 / 16, by norm_num,
    fun j ↦ ⟨x, y, by rw [hu j]; exact hxy⟩, hsub1, hsub2, hlt1, hlt2⟩

/-- **Joint Non-Vacuity Witness (`App. B.5`, `n = 2, m = 1, ε = 1 / 16`)**: verifies
simultaneously on concrete `unitCube 2` objects that feature enrichment strictly enlarges both
function classes and strictly reduces both outer-indexed (`1 < 2`) and literal (`1 < ⊤`)
complexities. -/
theorem exists_theorem2_capacity_gains_witness :
    let u := singleFeature 2 1 (by omega) (bilinearWitnessFun 2 (by omega))
    let F := bilinearWitnessFun 2 (by omega)
    let ε : ℝ := 1 / 16
    0 < ε ∧
      (∃ x y : unitCube 2, u 0 x ≠ u 0 y) ∧
      kanClass 2 1 ⊂ fekanClass u 1 ∧
      literalKanFamily 2 ⊂ literalFekanFamily u ∧
      fekanApproxComplexity u F ε = 1 ∧
      kanApproxComplexity 2 F ε = 2 ∧
      fekanApproxComplexity u F ε < kanApproxComplexity 2 F ε ∧
      literalFekanApproxComplexity u F ε = 1 ∧
      literalKanApproxComplexity 2 F ε = ⊤ ∧
      literalFekanApproxComplexity u F ε < literalKanApproxComplexity 2 F ε := by
  let u := singleFeature 2 1 (by omega) (bilinearWitnessFun 2 (by omega))
  have hu0 : u ⟨0, by omega⟩ = bilinearWitnessFun 2 (by omega) := singleFeature_zero 2 1 _ _
  obtain ⟨hsub1, hsub2⟩ := lemma1_enlargement_of_not_mem_kanClass_one u
    ⟨⟨0, by omega⟩, hu0 ▸ bilinearWitness_not_mem_kanClass_one 2 (by omega)⟩
  obtain ⟨x, y, hxy⟩ := bilinearWitness_not_const 2 (by omega)
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := lemma2_complexity_reduction_exact_values 2 1 (by omega)
    (by omega) u hu0 (by norm_num : (0 : ℝ) < 1 / 16) (by norm_num)
  exact ⟨by norm_num, ⟨x, y, by simpa [hu0] using hxy⟩, hsub1, hsub2, h1, h2, h3, h4, h5, h6⟩

end RepairedTheorem2

end Papers.arxiv_2602_16530
