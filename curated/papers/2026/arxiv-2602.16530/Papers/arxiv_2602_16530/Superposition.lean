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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2602_16530.Defs

import PaperLib.Analysis.Approximation.KolmogorovSuperposition
import Papers.arxiv_2602_16530.FunctionClasses

/-!
# Feature-Enriched Kolmogorov Superposition Theorem (Theorem 1)

Formalization of Theorem 1 (`\label{th1:main}`, Appendix A `\label{AppenA}`), the remark
feature examples (`L133`, `L1568`), and the full-width universality and complexity bounds (`App.
B.1–B.2`) from Menon and Jagtap (*FEKAN: Feature-Enriched Kolmogorov-Arnold Networks*,
`arXiv:2602.16530v1`) under standard Lean axioms:

1. **Repaired Feature-Enriched Kolmogorov Superposition (`Theorem 1`, `App. A`)**:
   * `feature_enriched_kolmogorov_superposition_common_outer`: universal inner functions `ψ`
     (depending only on the feature family `u`) and a single shared continuous outer function `φ`.
   * `feature_enriched_kolmogorov_superposition`: `HasFekanKolmogorovRep f (fun j y ↦ u j y)` for
     bundled `f : C(unitCube n × (Fin m → ℝ), ℝ)` and `u : Fin m → C(unitCube n, ℝ)`.
   * `feature_enriched_kolmogorov_superposition_fun`: unbundled `Continuous` version.
   (As documented under `## Formalization Notes` in `Papers/arxiv_2602_16530/README.md`, the literal
   outer-index-free formulation `HasLiteralFekanRep` is repaired to outer-indexed `ψ_{i,r}` via
   `HasFekanKolmogorovRep`, and continuous feature values `u_j([0, 1]^n)` are rescaled over
   compact ranges `[a_j, b_j]` before applying
   `KolmogorovSuperposition.exists_kolmogorov_superposition_piIcc_common_outer`.)
2. **Remark Examples (`L133`, `L1568`)**:
   * `hasFekanKolmogorovRep_sin`, `hasFekanKolmogorovRep_cos`, `hasFekanKolmogorovRep_pow`,
     `hasFekanKolmogorovRep_sin_cos_pow`, and `hasFekanKolmogorovRep_fourierEnrichLayer1D`.
3. **Full-Width Class Universality & Complexity Upper Bounds (`App. B.1–B.2`)**:
   * `continuous_mem_kanClass_two_mul_add_one` and `kanClass_two_mul_add_one_eq_univ`.
   * `continuous_mem_fekanClass_two_mul_add_one`, `fekanClass_two_mul_add_one_eq_univ`, and
     `fekanClass_enriched_two_mul_add_one_eq_univ` (combining with `kanClass_subset_fekanClass`).
   * `kanApproxComplexity_le_two_mul_add_one` and `fekanApproxComplexity_le_two_mul_add_one`.
-/

public section

namespace Papers.arxiv_2602_16530

/-! ### 1. Feature-Enriched Kolmogorov Superposition Theorem (`Theorem 1`, `App. A`) -/

section Theorem1

/-- **Sharpened Feature-Enriched Kolmogorov Superposition Theorem (`Theorem 1`, `App. A`)**:
given continuous features `u : Fin m → C(unitCube n, ℝ)`, there exist inner maps
`ψ : Fin (2 * (n + m) + 1) → Fin (n + m) → C(ℝ, ℝ)` depending only on `u` such that every
`f : C(unitCube n × (Fin m → ℝ), ℝ)` admits a single shared continuous outer function `φ : C(ℝ, ℝ)`
with `f (x, fun j ↦ u j x) = fekanEval n m (2 * (n + m) + 1) (fun j y ↦ u j y) (fun _ ↦ φ)
(fun i r ↦ ψ i r) x` for all `x : unitCube n`. -/
theorem feature_enriched_kolmogorov_superposition_common_outer {n m : ℕ}
    (u : Fin m → C(unitCube n, ℝ)) :
    ∃ ψ : Fin (2 * (n + m) + 1) → Fin (n + m) → C(ℝ, ℝ),
      ∀ f : C(unitCube n × (Fin m → ℝ), ℝ), ∃ φ : C(ℝ, ℝ), ∀ x : unitCube n,
        f (x, fun j ↦ u j x) =
          fekanEval n m (2 * (n + m) + 1) (fun j y ↦ u j y) (fun _ ↦ φ)
            (fun i r ↦ ψ i r) x := by
  have hne : (Set.univ : Set (unitCube n)).Nonempty :=
    ⟨fun _ ↦ ⟨0, le_rfl, zero_le_one⟩, Set.mem_univ _⟩
  have hmin_exists : ∀ j : Fin m,
      ∃ xMin ∈ (Set.univ : Set (unitCube n)), IsMinOn (u j) Set.univ xMin := fun j ↦
    isCompact_univ.exists_isMinOn hne (u j).continuous.continuousOn
  have hmax_exists : ∀ j : Fin m,
      ∃ xMax ∈ (Set.univ : Set (unitCube n)), IsMaxOn (u j) Set.univ xMax := fun j ↦
    isCompact_univ.exists_isMaxOn hne (u j).continuous.continuousOn
  choose xMin _ hxMin using hmin_exists
  choose xMax _ hxMax using hmax_exists
  let a : Fin m → ℝ := fun j ↦ u j (xMin j)
  let b : Fin m → ℝ := fun j ↦ u j (xMax j)
  have hab : ∀ j : Fin m, a j ≤ b j := fun j ↦ hxMin j (Set.mem_univ (xMax j))
  have hu_mem : ∀ j : Fin m, ∀ x : unitCube n, u j x ∈ Set.Icc (a j) (b j) :=
    fun j x ↦ ⟨hxMin j (Set.mem_univ x), hxMax j (Set.mem_univ x)⟩
  let boxA : Fin (n + m) → ℝ := Fin.addCases (fun _ ↦ 0) a
  let boxB : Fin (n + m) → ℝ := Fin.addCases (fun _ ↦ 1) b
  have hbox : ∀ r : Fin (n + m), boxA r ≤ boxB r :=
    Fin.addCases (motive := fun r ↦ boxA r ≤ boxB r)
      (fun q ↦ by simp [boxA, boxB, zero_le_one])
      (fun j ↦ by simp [boxA, boxB, hab j])
  let boxToDomain : ((r : Fin (n + m)) → Set.Icc (boxA r) (boxB r)) →
      unitCube n × (Fin m → ℝ) := fun z ↦
    (fun q ↦ ⟨(z (Fin.castAdd m q) : ℝ), by
      have hz := (z (Fin.castAdd m q)).2
      simpa [boxA, boxB] using hz⟩,
     fun j ↦ (z (Fin.natAdd n j) : ℝ))
  have hboxToDomain_cont : Continuous boxToDomain := by
    refine continuous_prodMk.mpr ⟨continuous_pi fun q ↦ ?_, continuous_pi fun j ↦ ?_⟩
    · exact Continuous.subtype_mk
        (continuous_subtype_val.comp (continuous_apply (Fin.castAdd m q))) _
    · exact continuous_subtype_val.comp (continuous_apply (Fin.natAdd n j))
  obtain ⟨ψ, hψ⟩ :=
    KolmogorovSuperposition.exists_kolmogorov_superposition_piIcc_common_outer boxA boxB hbox
  refine ⟨ψ, fun f ↦ ?_⟩
  let F : C((r : Fin (n + m)) → Set.Icc (boxA r) (boxB r), ℝ) :=
    f.comp ⟨boxToDomain, hboxToDomain_cont⟩
  obtain ⟨φ, hφ⟩ := hψ F
  refine ⟨φ, fun x ↦ ?_⟩
  let z : (r : Fin (n + m)) → Set.Icc (boxA r) (boxB r) := fun r ↦
    ⟨featureEnrichCube (fun j y ↦ u j y) x r, by
      refine Fin.addCases (motive := fun r ↦
          featureEnrichCube (fun j y ↦ u j y) x r ∈ Set.Icc (boxA r) (boxB r))
        (fun q ↦ ?_) (fun j ↦ ?_) r
      · simp only [featureEnrichCube_castAdd, boxA, boxB, Fin.addCases_left]
        exact (x q).2
      · simp only [featureEnrichCube_natAdd, boxA, boxB, Fin.addCases_right]
        exact hu_mem j x⟩
  have hdom : boxToDomain z = (x, fun j ↦ u j x) := by
    refine Prod.ext (funext fun q ↦ Subtype.ext ?_) (funext fun j ↦ ?_)
    · simp [boxToDomain, z]
    · simp [boxToDomain, z]
  have hFz : F z = f (x, fun j ↦ u j x) := congrArg f hdom
  have heval := hφ z
  rw [hFz] at heval
  exact heval.trans (fekanEval_eq_sum_featureEnrichCube n m (2 * (n + m) + 1)
    (fun j y ↦ u j y) (fun _ ↦ φ) (fun i r ↦ ψ i r) x).symm

/-- **Repaired Feature-Enriched Kolmogorov Superposition Theorem (`Theorem 1`)**: for every
continuous `f : C(unitCube n × (Fin m → ℝ), ℝ)` and continuous
feature family `u : Fin m → C(unitCube n, ℝ)`, `f(x, u(x))` admits an exact FEKAN representation
of outer width `2 * (n + m) + 1`. -/
theorem feature_enriched_kolmogorov_superposition {n m : ℕ}
    (f : C(unitCube n × (Fin m → ℝ), ℝ)) (u : Fin m → C(unitCube n, ℝ)) :
    HasFekanKolmogorovRep f (fun j y ↦ u j y) := by
  obtain ⟨ψ, hψ⟩ := feature_enriched_kolmogorov_superposition_common_outer u
  obtain ⟨φ, hφ⟩ := hψ f
  exact (hasFekanKolmogorovRep_def f (fun j y ↦ u j y)).mpr ⟨fun _ ↦ φ, ψ, hφ⟩

/-- **Unbundled `Continuous` Feature-Enriched Kolmogorov Superposition Theorem (`Theorem 1`)**:
every unbundled continuous function `f : unitCube n × (Fin m → ℝ) → ℝ` evaluated along continuous
features `u : Fin m → unitCube n → ℝ` admits a FEKAN Kolmogorov representation. -/
theorem feature_enriched_kolmogorov_superposition_fun {n m : ℕ}
    {f : unitCube n × (Fin m → ℝ) → ℝ} {u : Fin m → unitCube n → ℝ}
    (hf : Continuous f) (hu : ∀ j, Continuous (u j)) :
    HasFekanKolmogorovRep f u := by
  let fC : C(unitCube n × (Fin m → ℝ), ℝ) := ⟨f, hf⟩
  let uC : Fin m → C(unitCube n, ℝ) := fun j ↦ ⟨u j, hu j⟩
  exact feature_enriched_kolmogorov_superposition fC uC

end Theorem1

/-! ### 2. Remark Feature Examples (`main.tex` L133, L1568) -/

section RemarkExamples

/-- Sine coordinate feature `u(x) = sin(x_q)` satisfies the FEKAN superposition theorem. -/
theorem hasFekanKolmogorovRep_sin {n : ℕ} (q : Fin n)
    (f : C(unitCube n × (Fin 1 → ℝ), ℝ)) :
    HasFekanKolmogorovRep f (fun _ x ↦ Real.sin (x q : ℝ)) := by
  refine feature_enriched_kolmogorov_superposition_fun f.continuous fun _ ↦ ?_
  exact Real.continuous_sin.comp (continuous_subtype_val.comp (continuous_apply q))

/-- Cosine coordinate feature `u(x) = cos(x_q)` satisfies the FEKAN superposition theorem. -/
theorem hasFekanKolmogorovRep_cos {n : ℕ} (q : Fin n)
    (f : C(unitCube n × (Fin 1 → ℝ), ℝ)) :
    HasFekanKolmogorovRep f (fun _ x ↦ Real.cos (x q : ℝ)) := by
  refine feature_enriched_kolmogorov_superposition_fun f.continuous fun _ ↦ ?_
  exact Real.continuous_cos.comp (continuous_subtype_val.comp (continuous_apply q))

/-- Polynomial power feature `u(x) = (x_q)^p` satisfies the FEKAN superposition theorem. -/
theorem hasFekanKolmogorovRep_pow {n : ℕ} (q : Fin n) (p : ℕ)
    (f : C(unitCube n × (Fin 1 → ℝ), ℝ)) :
    HasFekanKolmogorovRep f (fun _ x ↦ (x q : ℝ) ^ p) := by
  refine feature_enriched_kolmogorov_superposition_fun f.continuous fun _ ↦ ?_
  exact (continuous_pow p).comp (continuous_subtype_val.comp (continuous_apply q))

/-- Combined trigonometric and power feature tuple `(sin(x_q), cos(x_q), x_q ^ p)` (`Remark`,
`main.tex` L133, L1568) satisfies the FEKAN superposition theorem. -/
theorem hasFekanKolmogorovRep_sin_cos_pow {n : ℕ} (q : Fin n) (p : ℕ)
    (f : C(unitCube n × (Fin 3 → ℝ), ℝ)) :
    HasFekanKolmogorovRep f
      ![fun x ↦ Real.sin (x q : ℝ), fun x ↦ Real.cos (x q : ℝ), fun x ↦ (x q : ℝ) ^ p] := by
  refine feature_enriched_kolmogorov_superposition_fun f.continuous fun j ↦ ?_
  fin_cases j
  · exact Real.continuous_sin.comp (continuous_subtype_val.comp (continuous_apply q))
  · exact Real.continuous_cos.comp (continuous_subtype_val.comp (continuous_apply q))
  · exact (continuous_pow p).comp (continuous_subtype_val.comp (continuous_apply q))

/-- Coordinates of the 1D Fourier enrichment layer `fourierEnrichLayer1D a (x q)` (`§2`,
`Defs.lean`) yield continuous features satisfying the FEKAN superposition theorem. -/
theorem hasFekanKolmogorovRep_fourierEnrichLayer1D {n m : ℕ} (q : Fin n) (a : Fin m → ℝ)
    (f : C(unitCube n × (Fin (2 * m + 1) → ℝ), ℝ)) :
    HasFekanKolmogorovRep f (fun j x ↦ fourierEnrichLayer1D a (x q : ℝ) j) := by
  refine feature_enriched_kolmogorov_superposition_fun f.continuous fun j ↦ ?_
  exact (continuous_apply j).comp
    ((continuous_fourierEnrichLayer1D a).comp (continuous_subtype_val.comp (continuous_apply q)))

end RemarkExamples

/-! ### 3. Full-Width Class Universality and Complexity Upper Bounds (`App. B.1–B.2`) -/

section FullWidthUniversality

/-- **Full-width KAN universality (`App. B.1`)**: every continuous function `F : C(unitCube n, ℝ)`
belongs to `kanClass n (2 * n + 1)`. -/
theorem continuous_mem_kanClass_two_mul_add_one {n : ℕ} (F : C(unitCube n, ℝ)) :
    F ∈ kanClass n (2 * n + 1) := by
  obtain ⟨ψ, hψ⟩ := KolmogorovSuperposition.exists_kolmogorov_superposition_unitCube n
  obtain ⟨φ, hφ⟩ := hψ F
  refine mem_kanClass_iff.mpr ⟨fun _ ↦ φ, ψ, fun x ↦ ?_⟩
  rw [kanEval_apply]
  exact hφ x

/-- `kanClass n (2 * n + 1) = Set.univ`. -/
theorem kanClass_two_mul_add_one_eq_univ (n : ℕ) :
    kanClass n (2 * n + 1) = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun F ↦ continuous_mem_kanClass_two_mul_add_one F

/-- Every continuous function `F : C(unitCube n, ℝ)` belongs to `fekanClass u (2 * (n + m) + 1)`
for any feature family `u : Fin m → C(unitCube n, ℝ)`. -/
theorem continuous_mem_fekanClass_two_mul_add_one {n m : ℕ}
    (u : Fin m → C(unitCube n, ℝ)) (F : C(unitCube n, ℝ)) :
    F ∈ fekanClass u (2 * (n + m) + 1) := by
  have hbase : F ∈ fekanClass u (2 * n + 1) :=
    kanClass_subset_fekanClass u (continuous_mem_kanClass_two_mul_add_one F)
  exact fekanClass_mono (by omega : 2 * n + 1 ≤ 2 * (n + m) + 1) hbase

/-- `fekanClass u (2 * n + 1) = Set.univ` for every feature family `u`. -/
theorem fekanClass_two_mul_add_one_eq_univ {n m : ℕ} (u : Fin m → C(unitCube n, ℝ)) :
    fekanClass u (2 * n + 1) = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun F ↦
    kanClass_subset_fekanClass u (continuous_mem_kanClass_two_mul_add_one F)

/-- `fekanClass u (2 * (n + m) + 1) = Set.univ` for every feature family `u`. -/
theorem fekanClass_enriched_two_mul_add_one_eq_univ {n m : ℕ} (u : Fin m → C(unitCube n, ℝ)) :
    fekanClass u (2 * (n + m) + 1) = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun F ↦ continuous_mem_fekanClass_two_mul_add_one u F

/-- Universal width bound `kanApproxComplexity n F ε ≤ 2 * n + 1` for every continuous `F` and
nonnegative tolerance `ε`. -/
theorem kanApproxComplexity_le_two_mul_add_one {n : ℕ} (F : C(unitCube n, ℝ))
    {ε : ℝ} (hε : 0 ≤ ε) :
    kanApproxComplexity n F ε ≤ ((2 * n + 1 : ℕ) : ℕ∞) :=
  kanApproxComplexity_le_iff.mpr ⟨F, continuous_mem_kanClass_two_mul_add_one F, by simpa using hε⟩

/-- Universal width bound `fekanApproxComplexity u F ε ≤ 2 * n + 1` for every continuous `F`,
feature family `u`, and nonnegative tolerance `ε`. -/
theorem fekanApproxComplexity_le_two_mul_add_one {n m : ℕ}
    (u : Fin m → C(unitCube n, ℝ)) (F : C(unitCube n, ℝ)) {ε : ℝ} (hε : 0 ≤ ε) :
    fekanApproxComplexity u F ε ≤ ((2 * n + 1 : ℕ) : ℕ∞) :=
  (fekanApproxComplexity_le_kanApproxComplexity u F ε).trans
    (kanApproxComplexity_le_two_mul_add_one F hε)

end FullWidthUniversality

end Papers.arxiv_2602_16530
