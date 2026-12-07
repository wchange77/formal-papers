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

public import Papers.arxiv_2602_16530.Defs

import PaperLib.Analysis.Approximation.KolmogorovSuperposition
import Papers.arxiv_2602_16530.FunctionClasses

/-!
# Statement Discrepancy Counterexamples for FEKAN (`arXiv:2602.16530v1`)

Machine-checked counterexamples and disproofs under standard Lean axioms for four mathematical
statement discrepancies in Menon and Jagtap (*FEKAN: Feature-Enriched Kolmogorov-Arnold Networks*,
`arXiv:2602.16530v1`), documented collegially under `## Formalization Notes` in
`Papers/arxiv_2602_16530/README.md`:

1. **Theorem 1 (`Eq. (eq:kolmogorov-features-explicit)`, `main.tex:124–154`, `App. A`)**:
   - In the literal statement where inner transforms `ψ_q` lack an outer-summand index `i`,
     `HasLiteralFekanRep` fails for `n = 2`, `m = 1`, the continuous bilinear target
     `f(x, y) = (x₀ - 1 / 2) * (x₁ - 1 / 2)`, and the continuous nonconstant feature
     `u₀(x) = Real.sin x₀` (`erratum_thm1_literal_false`, generalized to arbitrary
     single-coordinate continuous features in `erratum_thm1_literal_single_coord_false`).
   - In Appendix A's proof (`main.tex:1587`), the augmented input vector
     `v = (x, u₁(x), ..., u_m(x))` need not land in `[0, 1]^{n+m}` for arbitrary continuous
     features `u_j : [0, 1]^n → ℝ` (`erratum_thm1_range_escapes_unitCube`).
2. **Lemma 1 (`\label{lem:enlargement}`, `main.tex:1790–1810`, `App. B.1`, `B.3`, `B.5`)**:
   Strict enlargement `R_n ⊂neq R_{n,m}` (and item 1 of Appendix B.5's Theorem 2) fails in
   four ways:
   - at dimension `n = 1` for every continuous feature collection `u` (`erratum_lem1_dim_one_false`,
     with explicit nonconstant witness `u₀(x) = Real.sin x₀` in
     `erratum_lem1_dim_one_sin_witness`);
   - at every dimension `n ≥ 1` for coordinate features `u₀(x) = x₀`
     (`erratum_lem1_coord_feature_false`), for `m ≥ 1` nonconstant coordinate features
     (`erratum_lem1_all_nonconst_coord_collapse`), and more generally for arbitrary
     single-coordinate continuous features (`erratum_lem1_single_coord_collapse`);
   - at `m = 0` (`u : Fin 0 → C(unitCube n, ℝ)`), where all classes, families, and approximation
     complexities coincide with the classical KAN definitions (`erratum_zero_features_collapse`);
   - under outer-indexed `kanClass` / `fekanClass` whenever `K ≥ 2 * n + 1`
     (`erratum_lem1_full_width_false`).
   Moreover, Appendix B.3's proof claim that `x ↦ (x, u(x))` separates strictly more points than
   `x ↦ x` is false (`erratum_lem1_featureEnrichCube_injective`).
3. **Lemma 2 proof (`\label{lem:complexity-reduction}`, `main.tex:1825–1896`, `App. B.4`)**:
   Appendix B.4's oscillatory example `F(x) = Real.sin (N * ∑ q, x_q)` lies in
   `literalKanClass n 1 ⊆ kanClass n 1`, so `kanApproxComplexity n F ε ≤ 1` (and equals `1` when
   `∃ x, ε < |F x|`, refuting `Comp_n(F, ε) > 1`): `erratum_lem2_sin_sum_in_kanClass_one`,
   `erratum_lem2_sin_sum_complexity_eq_one`, `erratum_lem2_sin_sum_explicit_witness`.
4. **Lemma 2 & Theorem 2 at `n = 1` (`main.tex:208–232`, `main.tex:1814–1926`, `App. B.4–B.5`)**:
   Strict complexity reduction `< kanApproxComplexity 1 F ε` and both items of Theorem 2 fail at
   dimension `n = 1` for every `m`, `u`, `F`, and `ε` (`erratum_lem2_dim_one_false`,
   `erratum_thm2_dim_one_false`).
-/

public section

namespace Papers.arxiv_2602_16530

open scoped BigOperators

private lemma sum_ite_coord_apply {n m : ℕ} (coord : Fin m → Fin n)
    (F : Fin m → C(ℝ, ℝ)) (x : unitCube n) :
    (∑ q : Fin n, (∑ j : Fin m, if coord j = q then F j else 0) (x q : ℝ)) =
      ∑ j : Fin m, F j (x (coord j) : ℝ) := by
  simp only [ContinuousMap.coe_sum, Finset.sum_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single (coord j)]
  · simp
  · intro q _ hq; simp [hq.symm]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-! ### 1. Erratum 1: Literal Theorem 1 Counterexamples (`App. A`) -/

section Erratum1

/-- Continuous bilinear target `((x, _) ↦ (x 0 - 1 / 2) * (x 1 - 1 / 2))` on
`unitCube n × (Fin m → ℝ)` for `2 ≤ n`. -/
noncomputable def bilinearCoordTarget (n m : ℕ) (hn : 2 ≤ n) :
    C(unitCube n × (Fin m → ℝ), ℝ) :=
  ⟨fun p ↦ ((p.1 ⟨0, by omega⟩ : ℝ) - 1 / 2) * ((p.1 ⟨1, by omega⟩ : ℝ) - 1 / 2), by
    fun_prop⟩

lemma bilinearCoordTarget_def (n m : ℕ) (hn : 2 ≤ n) :
    bilinearCoordTarget n m hn =
      ⟨fun p ↦ ((p.1 ⟨0, by omega⟩ : ℝ) - 1 / 2) * ((p.1 ⟨1, by omega⟩ : ℝ) - 1 / 2), by
        fun_prop⟩ := by rfl

@[simp, grind =] lemma bilinearCoordTarget_apply (n m : ℕ) (hn : 2 ≤ n)
    (p : unitCube n × (Fin m → ℝ)) :
    bilinearCoordTarget n m hn p =
      ((p.1 ⟨0, by omega⟩ : ℝ) - 1 / 2) * ((p.1 ⟨1, by omega⟩ : ℝ) - 1 / 2) := by rfl

/-- Single-coordinate sinusoidal feature `u₀(x) = Real.sin (x 0)` on `unitCube 2`. -/
noncomputable def sinFirstFeature : Fin 1 → C(unitCube 2, ℝ) :=
  fun _ ↦ ⟨fun x ↦ Real.sin (x 0 : ℝ), by fun_prop⟩

lemma sinFirstFeature_def :
    sinFirstFeature = fun _ ↦ ⟨fun x ↦ Real.sin (x 0 : ℝ), by fun_prop⟩ := by rfl

@[simp, grind =] lemma sinFirstFeature_apply (j : Fin 1) (x : unitCube 2) :
    sinFirstFeature j x = Real.sin (x 0 : ℝ) := by rfl

/-- `sinFirstFeature 0` is nonconstant on `unitCube 2`. -/
theorem sinFirstFeature_nonconst :
    ∃ x y : unitCube 2, sinFirstFeature 0 x ≠ sinFirstFeature 0 y := by
  let x₀ : unitCube 2 := fun _ ↦ ⟨0, le_rfl, zero_le_one⟩
  let x₁ : unitCube 2 := fun _ ↦ ⟨1, zero_le_one, le_rfl⟩
  refine ⟨x₀, x₁, ?_⟩
  simp only [sinFirstFeature_apply, x₀, x₁, Real.sin_zero]
  have h1 : (1 : ℝ) < Real.pi := lt_of_lt_of_le one_lt_two Real.two_le_pi
  exact (Real.sin_pos_of_pos_of_lt_pi zero_lt_one h1).ne

/-- General disproof of `HasLiteralFekanRep`: for any `n ≥ 2`, `m : ℕ`, and any collection of
single-coordinate continuous features `u j x = g j (x (coord j))`, the continuous bilinear target
`bilinearCoordTarget n m hn` fails `HasLiteralFekanRep` (`Theorem 1`,
`Eq. (eq:kolmogorov-features-explicit)`, `App. A`). -/
theorem erratum_thm1_literal_single_coord_false {n m : ℕ} (hn : 2 ≤ n)
    (coord : Fin m → Fin n) (g : Fin m → C(ℝ, ℝ)) :
    ¬ HasLiteralFekanRep (bilinearCoordTarget n m hn : unitCube n × (Fin m → ℝ) → ℝ)
      (fun j x ↦ g j (x (coord j) : ℝ)) := by
  rw [hasLiteralFekanRep_def]
  rintro ⟨φ, ψ, hrep⟩
  let Φ : C(ℝ, ℝ) := ∑ i : Fin (2 * (n + m) + 1), φ i
  let ψ' : Fin n → C(ℝ, ℝ) := fun q ↦
    ψ (Fin.castAdd m q) + ∑ j : Fin m, if coord j = q then (ψ (Fin.natAdd n j)).comp (g j) else 0
  have hinner : ∀ x : unitCube n, ∑ q : Fin n, ψ' q (x q : ℝ) =
      (∑ q : Fin n, ψ (Fin.castAdd m q) (x q : ℝ)) +
        ∑ j : Fin m, ψ (Fin.natAdd n j) (g j (x (coord j) : ℝ)) := by
    intro x
    simp only [ψ', ContinuousMap.add_apply, Finset.sum_add_distrib]
    congr 1
    simpa using sum_ite_coord_apply coord (fun j ↦ (ψ (Fin.natAdd n j)).comp (g j)) x
  obtain ⟨x, hx⟩ := KolmogorovSuperposition.sup_abs_sum_single_outer_sub_bilinear_ge hn Φ ψ'
  have hfx := hrep x
  simp only [bilinearCoordTarget_apply, literalFekanEval_apply] at hfx
  have hΦ : Φ (∑ q : Fin n, ψ' q (x q : ℝ)) =
      ((x ⟨0, by omega⟩ : ℝ) - 1 / 2) * ((x ⟨1, by omega⟩ : ℝ) - 1 / 2) := by
    rw [hinner x]
    simpa [Φ, ContinuousMap.coe_sum, Finset.sum_apply] using hfx.symm
  rw [hΦ, sub_self, abs_zero] at hx
  norm_num at hx

/-- **Erratum 1a**: Literal Theorem 1 (`HasLiteralFekanRep` without outer-summand indexing on `ψ`)
fails for `n = 2`, `m = 1`, the continuous bilinear target `bilinearCoordTarget 2 1`, and the
continuous nonconstant feature `u₀(x) = Real.sin (x 0)` (`Theorem 1`,
`Eq. (eq:kolmogorov-features-explicit)`, `App. A`). -/
theorem erratum_thm1_literal_false :
    ¬ HasLiteralFekanRep (bilinearCoordTarget 2 1 (le_refl 2) : unitCube 2 × (Fin 1 → ℝ) → ℝ)
      (fun j x ↦ sinFirstFeature j x) := by
  have hsin : (fun j x ↦ sinFirstFeature j x) =
      fun (_ : Fin 1) (x : unitCube 2) ↦ (⟨Real.sin, Real.continuous_sin⟩ : C(ℝ, ℝ)) (x 0 : ℝ) :=
    rfl
  rw [hsin]
  exact erratum_thm1_literal_single_coord_false (le_refl 2) (fun _ : Fin 1 ↦ (0 : Fin 2))
    (fun _ ↦ ⟨Real.sin, Real.continuous_sin⟩)

/-- **Erratum 1b**: For arbitrary continuous features `u_j : [0, 1]^n → ℝ`, the augmented vector
`featureEnrichCube u x = (x, u₁(x), ..., u_m(x))` need not lie in `[0, 1]^{n+m}`, refuting the
domain claim in Appendix A's proof of Theorem 1 (`App. A`). -/
theorem erratum_thm1_range_escapes_unitCube :
    let u : Fin 1 → C(unitCube 1, ℝ) := fun _ ↦ ⟨fun x ↦ (x 0 : ℝ) + 1, by fun_prop⟩
    ∃ (x : unitCube 1) (r : Fin (1 + 1)),
      featureEnrichCube (fun j y ↦ u j y) x r ∉ Set.Icc (0 : ℝ) 1 := by
  intro u
  let x₀ : unitCube 1 := fun _ ↦ ⟨1, zero_le_one, le_rfl⟩
  refine ⟨x₀, Fin.natAdd 1 0, ?_⟩
  simp only [featureEnrichCube_natAdd, u, ContinuousMap.coe_mk, x₀, Set.mem_Icc, not_and_or,
    not_le]
  right
  norm_num

end Erratum1

/-! ### 2. Erratum 2: Lemma 1 Counterexamples (`App. B.1`, `App. B.3`, `App. B.5`) -/

section Erratum2

private noncomputable def clampUnit : C(ℝ, Set.Icc (0 : ℝ) 1) :=
  ⟨Set.projIcc 0 1 zero_le_one, continuous_projIcc⟩

private lemma mem_literalKanClass_one_of_dim_one (F : C(unitCube 1, ℝ)) :
    F ∈ literalKanClass 1 1 := by
  rw [mem_literalKanClass_iff]
  let φ₀ : C(ℝ, ℝ) := ⟨fun t ↦ F (fun _ ↦ clampUnit t),
    F.continuous.comp (continuous_pi fun _ ↦ clampUnit.continuous)⟩
  refine ⟨fun _ ↦ φ₀, fun _ ↦ ContinuousMap.id ℝ, fun x ↦ ?_⟩
  rw [literalKanEval_apply, Fin.sum_univ_one, Fin.sum_univ_one]
  change F x = φ₀ ((x 0 : ℝ))
  have hx : (fun _ : Fin 1 ↦ clampUnit (x 0 : ℝ)) = x := by
    ext q
    rw [Fin.eq_zero q]
    exact congrArg Subtype.val (Set.projIcc_val zero_le_one (x 0))
  dsimp [φ₀]
  rw [hx]

private lemma literalKanClass_dim_one_eq_univ {K : ℕ} (hK : 1 ≤ K) :
    literalKanClass 1 K = Set.univ := by
  rw [literalKanClass_eq_one hK]
  exact Set.eq_univ_iff_forall.mpr mem_literalKanClass_one_of_dim_one

/-- **Erratum 2a**: At dimension `n = 1`, every function class `literalKanClass 1 K`,
`kanClass 1 K`, `literalFekanClass u K`, and `fekanClass u K` (`K ≥ 1`) collapses to `Set.univ`,
so `kanClass 1 K = fekanClass u K` and `literalKanFamily 1 = literalFekanFamily u` for every `m`
and every collection of continuous features `u : Fin m → C(unitCube 1, ℝ)`
(`Lemma 1`, `App. B.1`, `App. B.3`, `App. B.5`). -/
theorem erratum_lem1_dim_one_false {m K : ℕ} (u : Fin m → C(unitCube 1, ℝ)) (hK : 1 ≤ K) :
    kanClass 1 K = fekanClass u K ∧
      literalKanClass 1 K = literalFekanClass u K ∧
      literalKanFamily 1 = literalFekanFamily u := by
  have hlit : literalKanClass 1 K = Set.univ := literalKanClass_dim_one_eq_univ hK
  have hkan : kanClass 1 K = Set.univ :=
    Set.eq_univ_of_univ_subset (hlit ▸ literalKanClass_subset_kanClass 1 K)
  have hfek : fekanClass u K = Set.univ :=
    Set.eq_univ_of_univ_subset (hkan ▸ kanClass_subset_fekanClass u)
  have hlfek : literalFekanClass u K = Set.univ :=
    Set.eq_univ_of_univ_subset (hlit ▸ literalKanClass_subset_literalFekanClass u K)
  have hfam : literalKanFamily 1 = Set.univ := by
    rw [literalKanFamily_eq_one]
    exact literalKanClass_dim_one_eq_univ le_rfl
  have hffam : literalFekanFamily u = Set.univ :=
    Set.eq_univ_of_univ_subset (hfam ▸ literalKanFamily_subset_literalFekanFamily u)
  exact ⟨hkan.trans hfek.symm, hlit.trans hlfek.symm, hfam.trans hffam.symm⟩

/-- Explicit nonconstant continuous feature witness `u₀(x) = Real.sin (x 0)` refuting Lemma 1 at
dimension `n = 1`, `m = 1` (`Lemma 1`, `App. B.3`, `App. B.5`). -/
theorem erratum_lem1_dim_one_sin_witness :
    let u : Fin 1 → C(unitCube 1, ℝ) := fun _ ↦ ⟨fun x ↦ Real.sin (x 0 : ℝ), by fun_prop⟩
    (∃ x y : unitCube 1, u 0 x ≠ u 0 y) ∧
      (∀ K : ℕ, 1 ≤ K → kanClass 1 K = fekanClass u K) ∧
      literalKanFamily 1 = literalFekanFamily u := by
  intro u
  refine ⟨?_, fun K hK ↦ (erratum_lem1_dim_one_false u hK).1,
    (erratum_lem1_dim_one_false u le_rfl).2.2⟩
  let x₀ : unitCube 1 := fun _ ↦ ⟨0, le_rfl, zero_le_one⟩
  let x₁ : unitCube 1 := fun _ ↦ ⟨1, zero_le_one, le_rfl⟩
  refine ⟨x₀, x₁, ?_⟩
  simp only [u, ContinuousMap.coe_mk, x₀, x₁, Real.sin_zero]
  have h1 : (1 : ℝ) < Real.pi := lt_of_lt_of_le one_lt_two Real.two_le_pi
  exact (Real.sin_pos_of_pos_of_lt_pi zero_lt_one h1).ne

/-- Collapse of both `fekanClass` and `literalFekanClass` to their classical counterparts for any
`n m K : ℕ` whenever every enriched feature `u j` factors through a single input coordinate
`x ↦ g j (x (coord j))` (`Lemma 1`, `App. B.1`, `App. B.3`, `App. B.5`). -/
theorem erratum_lem1_single_coord_collapse {n m : ℕ} (coord : Fin m → Fin n)
    (g : Fin m → C(ℝ, ℝ)) :
    let u : Fin m → C(unitCube n, ℝ) := fun j ↦ ⟨fun x ↦ g j (x (coord j) : ℝ), by fun_prop⟩
    (∀ K : ℕ, kanClass n K = fekanClass u K) ∧
      (∀ K : ℕ, literalKanClass n K = literalFekanClass u K) ∧
      literalKanFamily n = literalFekanFamily u := by
  intro u
  have houter : ∀ K : ℕ, kanClass n K = fekanClass u K := by
    intro K
    refine Set.Subset.antisymm (kanClass_subset_fekanClass u) ?_
    intro F hF
    rw [mem_fekanClass_iff] at hF
    rw [mem_kanClass_iff]
    obtain ⟨φ, ψ, hF⟩ := hF
    refine ⟨φ, fun i q ↦ ψ i (Fin.castAdd m q) +
      ∑ j : Fin m, if coord j = q then (ψ i (Fin.natAdd n j)).comp (g j) else 0, fun x ↦ ?_⟩
    rw [hF x, fekanEval_apply, kanEval_apply]
    refine Finset.sum_congr rfl fun i _ ↦ congrArg (φ i) ?_
    simp only [ContinuousMap.add_apply, Finset.sum_add_distrib]
    congr 1
    simpa [u] using
      (sum_ite_coord_apply coord (fun j ↦ (ψ i (Fin.natAdd n j)).comp (g j)) x).symm
  have hlit : ∀ K : ℕ, literalKanClass n K = literalFekanClass u K := by
    intro K
    refine Set.Subset.antisymm (literalKanClass_subset_literalFekanClass u K) ?_
    intro F hF
    rw [mem_literalFekanClass_iff] at hF
    rw [mem_literalKanClass_iff]
    obtain ⟨φ, ψ, hF⟩ := hF
    refine ⟨φ, fun q ↦ ψ (Fin.castAdd m q) +
      ∑ j : Fin m, if coord j = q then (ψ (Fin.natAdd n j)).comp (g j) else 0, fun x ↦ ?_⟩
    rw [hF x, literalFekanEval_apply, literalKanEval_apply]
    refine Finset.sum_congr rfl fun i _ ↦ congrArg (φ i) ?_
    simp only [ContinuousMap.add_apply, Finset.sum_add_distrib]
    congr 1
    simpa [u] using
      (sum_ite_coord_apply coord (fun j ↦ (ψ (Fin.natAdd n j)).comp (g j)) x).symm
  refine ⟨houter, hlit, ?_⟩
  rw [literalKanFamily_def, literalFekanFamily_def]
  exact Set.iUnion_congr hlit

/-- **Erratum 2b**: At every dimension `n ≥ 1`, taking `m = 1` and the continuous nonconstant
coordinate feature `u₀(x) = x₀` yields `kanClass n K = fekanClass u K` for all `K` and
`literalKanFamily n = literalFekanFamily u` (`Lemma 1`, `App. B.3`, `App. B.5`). -/
theorem erratum_lem1_coord_feature_false {n : ℕ} (hn : 1 ≤ n) :
    let u : Fin 1 → C(unitCube n, ℝ) := fun _ ↦ ⟨fun x ↦ (x ⟨0, hn⟩ : ℝ), by fun_prop⟩
    (∃ x y : unitCube n, u 0 x ≠ u 0 y) ∧
      (∀ K : ℕ, kanClass n K = fekanClass u K) ∧
      literalKanFamily n = literalFekanFamily u := by
  intro u
  have hcoll := erratum_lem1_single_coord_collapse (fun _ : Fin 1 ↦ ⟨0, hn⟩)
    (fun _ ↦ ContinuousMap.id ℝ)
  have hu : u = fun j ↦ ⟨fun x ↦ ContinuousMap.id ℝ (x ⟨0, hn⟩ : ℝ), by fun_prop⟩ := rfl
  refine ⟨?_, fun K ↦ ?_, ?_⟩
  · let x₀ : unitCube n := fun _ ↦ ⟨0, le_rfl, zero_le_one⟩
    let x₁ : unitCube n := fun _ ↦ ⟨1, zero_le_one, le_rfl⟩
    refine ⟨x₀, x₁, ?_⟩
    simp [u, x₀, x₁]
  · simpa [hu] using hcoll.1 K
  · simpa [hu] using hcoll.2.2

/-- **Erratum 2b (Arbitrary Feature Count `m ≥ 1`)**: For all `n m : ℕ` with `1 ≤ n` and `1 ≤ m`,
taking `m` copies of the continuous nonconstant coordinate feature `u_j(x) = x₀` gives every
feature nonconstant while `kanClass n K = fekanClass u K` for all `K` and
`literalKanFamily n = literalFekanFamily u` (`Lemma 1`, `App. B.1`, `App. B.3`, `App. B.5`). -/
theorem erratum_lem1_all_nonconst_coord_collapse {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    let u : Fin m → C(unitCube n, ℝ) := fun _ ↦ ⟨fun x ↦ (x ⟨0, hn⟩ : ℝ), by fun_prop⟩
    (∀ j : Fin m, ∃ x y : unitCube n, u j x ≠ u j y) ∧
      (∀ K : ℕ, kanClass n K = fekanClass u K) ∧
      literalKanFamily n = literalFekanFamily u := by
  intro u
  have hcoll := erratum_lem1_single_coord_collapse (fun _ : Fin m ↦ ⟨0, hn⟩)
    (fun _ ↦ ContinuousMap.id ℝ)
  have hu : u = fun j ↦ ⟨fun x ↦ ContinuousMap.id ℝ (x ⟨0, hn⟩ : ℝ), by fun_prop⟩ := rfl
  let j₀ : Fin m := ⟨0, hm⟩
  have h0 : ∃ x y : unitCube n, u j₀ x ≠ u j₀ y := by
    let x₀ : unitCube n := fun _ ↦ ⟨0, le_rfl, zero_le_one⟩
    let x₁ : unitCube n := fun _ ↦ ⟨1, zero_le_one, le_rfl⟩
    refine ⟨x₀, x₁, ?_⟩
    simp [u, j₀, x₀, x₁]
  refine ⟨fun _ ↦ h0, fun K ↦ ?_, ?_⟩
  · simpa [hu] using hcoll.1 K
  · simpa [hu] using hcoll.2.2

/-- **Erratum 2d (`m = 0` Boundary Case)**: When `m = 0` (`u : Fin 0 → C(unitCube n, ℝ)`), every
FEKAN function class, representable family, and approximation complexity collapses identically to
its classical KAN counterpart (`App. B.1–B.5`). -/
theorem erratum_zero_features_collapse (n : ℕ) (u : Fin 0 → C(unitCube n, ℝ)) :
    (∀ K : ℕ, fekanClass u K = kanClass n K) ∧
      literalFekanFamily u = literalKanFamily n ∧
      (∀ F ε, fekanApproxComplexity u F ε = kanApproxComplexity n F ε) ∧
      (∀ F ε, literalFekanApproxComplexity u F ε = literalKanApproxComplexity n F ε) := by
  have hcoll := erratum_lem1_single_coord_collapse (n := n) (fun j : Fin 0 ↦ Fin.elim0 j)
    (fun _ ↦ ContinuousMap.id ℝ)
  have hu : u = fun j ↦ ⟨fun x ↦ ContinuousMap.id ℝ (x (Fin.elim0 j) : ℝ), by fun_prop⟩ :=
    funext fun j ↦ Fin.elim0 j
  have hclass : ∀ K : ℕ, fekanClass u K = kanClass n K := fun K ↦ by
    rw [hu]; exact (hcoll.1 K).symm
  have hlitClass : ∀ K : ℕ, literalFekanClass u K = literalKanClass n K := fun K ↦ by
    rw [hu]; exact (hcoll.2.1 K).symm
  have hfam : literalFekanFamily u = literalKanFamily n := by
    rw [hu]; exact hcoll.2.2.symm
  refine ⟨hclass, hfam, fun F ε ↦ ?_, fun F ε ↦ ?_⟩
  · rw [fekanApproxComplexity_def, kanApproxComplexity_def]
    simp only [hclass]
  · rw [literalFekanApproxComplexity_def, literalKanApproxComplexity_def]
    simp only [hlitClass]

private lemma mem_kanClass_two_mul_add_one (n : ℕ) (F : C(unitCube n, ℝ)) :
    F ∈ kanClass n (2 * n + 1) := by
  obtain ⟨ψ, hψ⟩ := KolmogorovSuperposition.exists_kolmogorov_superposition_unitCube n
  obtain ⟨φ, hφ⟩ := hψ F
  rw [mem_kanClass_iff]
  exact ⟨fun _ ↦ φ, ψ, fun x ↦ by rw [kanEval_apply]; exact hφ x⟩

/-- **Erratum 2c**: Under outer-indexed `kanClass` and `fekanClass`, for all `n m : ℕ`, every
`K ≥ 2 * n + 1`, and ANY continuous features `u`, both classes equal `Set.univ` (hence are
equal) (`Lemma 1`, `App. B.1`, `App. B.3`). -/
theorem erratum_lem1_full_width_false {n m K : ℕ} (hK : 2 * n + 1 ≤ K)
    (u : Fin m → C(unitCube n, ℝ)) :
    kanClass n K = Set.univ ∧ fekanClass u K = Set.univ := by
  have huniv : kanClass n K = Set.univ := Set.eq_univ_iff_forall.mpr fun F ↦
    kanClass_mono hK (mem_kanClass_two_mul_add_one n F)
  refine ⟨huniv, Set.eq_univ_iff_forall.mpr fun F ↦ ?_⟩
  exact kanClass_subset_fekanClass u (huniv.symm ▸ Set.mem_univ F)

/-- Disproof of the point-separation argument in Lemma 1's proof: since `x ↦ x` is already
injective, `featureEnrichCube u` separates the exact same pairs of points as `id`
(`Lemma 1` proof, `App. B.3`). -/
theorem erratum_lem1_featureEnrichCube_injective {n m : ℕ} (u : Fin m → unitCube n → ℝ) :
    Function.Injective (featureEnrichCube u) ∧
      ∀ x y : unitCube n, featureEnrichCube u x = featureEnrichCube u y ↔ x = y := by
  have hinj : Function.Injective (featureEnrichCube u) := by
    intro x y hxy
    ext q
    have hq := congrArg (fun v ↦ v (Fin.castAdd m q)) hxy
    simpa [featureEnrichCube_castAdd] using hq
  exact ⟨hinj, fun x y ↦ hinj.eq_iff⟩

end Erratum2

/-! ### 3. Errata 3 & 4: Lemma 2 Counterexamples (`App. B.2`, `App. B.4`, `App. B.5`) -/

section Erratum3And4

/-- Oscillatory target `F(x) = Real.sin (N * ∑ q : Fin n, (x q : ℝ))` from Appendix B.4's proof
of Lemma 2 (`Lemma 2` proof, `App. B.4`). -/
noncomputable def oscillatorySinTarget (n : ℕ) (N : ℝ) : C(unitCube n, ℝ) :=
  ⟨fun x ↦ Real.sin (N * ∑ q : Fin n, (x q : ℝ)), by fun_prop⟩

lemma oscillatorySinTarget_def (n : ℕ) (N : ℝ) :
    oscillatorySinTarget n N = ⟨fun x ↦ Real.sin (N * ∑ q : Fin n, (x q : ℝ)), by fun_prop⟩ := by
  rfl

@[simp, grind =] lemma oscillatorySinTarget_apply (n : ℕ) (N : ℝ) (x : unitCube n) :
    oscillatorySinTarget n N x = Real.sin (N * ∑ q : Fin n, (x q : ℝ)) := by rfl

private lemma enat_eq_one_of_le_one_ne_zero {c : ℕ∞} (hle : c ≤ 1) (hne : c ≠ 0) : c = 1 := by
  obtain ⟨k, rfl⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top ENat.one_ne_top hle)
  have hk_le : k ≤ 1 := Nat.cast_le.mp hle
  have hk_ne : k ≠ 0 := fun h0 ↦ hne (by simp [h0])
  have hk : k = 1 := by omega
  subst hk
  rfl

/-- Even for an arbitrary continuous outer transform `g`, `x ↦ g (Real.sin (N * ∑ q, x_q))`
already lies in `literalKanClass n 1` (`Lemma 2` proof, `App. B.1`, `App. B.4`). -/
theorem erratum_lem2_comp_sin_sum_in_literalKanClass_one (n : ℕ) (N : ℝ) (g : C(ℝ, ℝ)) :
    (⟨fun x ↦ g (Real.sin (N * ∑ q : Fin n, (x q : ℝ))), by fun_prop⟩ : C(unitCube n, ℝ)) ∈
      literalKanClass n 1 := by
  rw [mem_literalKanClass_iff]
  let ψ : Fin n → C(ℝ, ℝ) := fun _ ↦ ⟨fun t ↦ N * t, by fun_prop⟩
  let φ : Fin 1 → C(ℝ, ℝ) := fun _ ↦ g.comp ⟨Real.sin, Real.continuous_sin⟩
  refine ⟨φ, ψ, fun x ↦ ?_⟩
  rw [literalKanEval_apply, Fin.sum_univ_one]
  simp [φ, ψ, Finset.mul_sum]

/-- **Erratum 3 (Membership & Complexity Bound)**: For every `n : ℕ`, `N : ℝ`, and `ε ≥ 0`,
`F(x) = Real.sin (N * ∑ q, x_q)` lies in `literalKanClass n 1 ⊆ kanClass n 1`, so
`kanApproxComplexity n F ε ≤ 1` and `literalKanApproxComplexity n F ε ≤ 1`
(`Lemma 2` proof, `App. B.2`, `App. B.4`). -/
theorem erratum_lem2_sin_sum_in_kanClass_one (n : ℕ) (N : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    oscillatorySinTarget n N ∈ literalKanClass n 1 ∧
      oscillatorySinTarget n N ∈ kanClass n 1 ∧
      literalKanApproxComplexity n (oscillatorySinTarget n N) ε ≤ 1 ∧
      kanApproxComplexity n (oscillatorySinTarget n N) ε ≤ 1 := by
  have hlit : oscillatorySinTarget n N ∈ literalKanClass n 1 := by
    simpa [oscillatorySinTarget_def] using
      erratum_lem2_comp_sin_sum_in_literalKanClass_one n N (ContinuousMap.id ℝ)
  have hkan : oscillatorySinTarget n N ∈ kanClass n 1 := literalKanClass_subset_kanClass n 1 hlit
  exact ⟨hlit, hkan, literalKanApproxComplexity_le_of_mem hlit hε,
    kanApproxComplexity_le_of_mem hkan hε⟩

/-- **Erratum 3 (Exact Complexity `= 1`)**: Whenever `∃ x, ε < |F x|`, both
`kanApproxComplexity n F ε` and `fekanApproxComplexity u F ε` equal `1`, refuting Appendix B.4's
proof claim `Comp_n(F, ε) > 1` (`Lemma 2` proof, `App. B.2`, `App. B.4`). -/
theorem erratum_lem2_sin_sum_complexity_eq_one {n m : ℕ} (N : ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) (u : Fin m → C(unitCube n, ℝ))
    (hx : ∃ x : unitCube n, ε < |oscillatorySinTarget n N x|) :
    kanApproxComplexity n (oscillatorySinTarget n N) ε = 1 ∧
      fekanApproxComplexity u (oscillatorySinTarget n N) ε = 1 := by
  let F := oscillatorySinTarget n N
  have hle : kanApproxComplexity n F ε ≤ 1 :=
    (erratum_lem2_sin_sum_in_kanClass_one n N hε).2.2.2
  have hfek_le : fekanApproxComplexity u F ε ≤ 1 :=
    (fekanApproxComplexity_le_kanApproxComplexity u F ε).trans hle
  obtain ⟨x, hxlt⟩ := hx
  have hnorm_lt : ε < ‖F‖ := hxlt.trans_le (ContinuousMap.norm_coe_le_norm F x)
  have hnot_le : ¬ ‖F‖ ≤ ε := not_le.mpr hnorm_lt
  have hkan_ne : kanApproxComplexity n F ε ≠ 0 :=
    mt kanApproxComplexity_eq_zero_iff.mp hnot_le
  have hfek_ne : fekanApproxComplexity u F ε ≠ 0 :=
    mt fekanApproxComplexity_eq_zero_iff.mp hnot_le
  exact ⟨enat_eq_one_of_le_one_ne_zero hle hkan_ne,
    enat_eq_one_of_le_one_ne_zero hfek_le hfek_ne⟩

/-- Explicit numeric witness for Erratum 3 (`n = 2`, `m = 1`, `N = Real.pi / 2`, `ε = 1 / 2`,
`u₀ = F`): `Comp_2(F, 1 / 2) = 1 = Comp_{2,1}(u, F, 1 / 2)` (`Lemma 2` proof, `App. B.4`). -/
theorem erratum_lem2_sin_sum_explicit_witness :
    let F := oscillatorySinTarget 2 (Real.pi / 2)
    let u : Fin 1 → C(unitCube 2, ℝ) := fun _ ↦ F
    kanApproxComplexity 2 F (1 / 2) = 1 ∧ fekanApproxComplexity u F (1 / 2) = 1 := by
  intro F u
  refine erratum_lem2_sin_sum_complexity_eq_one (Real.pi / 2) (by norm_num) u ?_
  let x₀ : unitCube 2 := fun q ↦
    if q = 0 then ⟨1, zero_le_one, le_rfl⟩ else ⟨0, le_rfl, zero_le_one⟩
  refine ⟨x₀, ?_⟩
  have hsum : (∑ q : Fin 2, (x₀ q : ℝ)) = 1 := by simp [Fin.sum_univ_two, x₀]
  simp only [oscillatorySinTarget_apply, hsum, mul_one, Real.sin_pi_div_two]
  norm_num

/-- **Erratum 4**: At dimension `n = 1`, for every `m : ℕ`, every `u : Fin m → C(unitCube 1, ℝ)`,
every `F : C(unitCube 1, ℝ)`, and every `ε : ℝ`, feature enrichment cannot strictly reduce
complexity: `fekanApproxComplexity u F ε = kanApproxComplexity 1 F ε`,
`literalFekanApproxComplexity u F ε = literalKanApproxComplexity 1 F ε`, and for `0 ≤ ε`,
`kanApproxComplexity 1 F ε ≤ 1` (`Lemma 2`, `App. B.2`, `App. B.4`, `App. B.5`). -/
theorem erratum_lem2_dim_one_false {m : ℕ} (u : Fin m → C(unitCube 1, ℝ))
    (F : C(unitCube 1, ℝ)) (ε : ℝ) :
    fekanApproxComplexity u F ε = kanApproxComplexity 1 F ε ∧
      literalFekanApproxComplexity u F ε = literalKanApproxComplexity 1 F ε ∧
      (0 ≤ ε → kanApproxComplexity 1 F ε ≤ 1) := by
  have hlit_mem : F ∈ literalKanClass 1 1 := mem_literalKanClass_one_of_dim_one F
  have hkan_mem : F ∈ kanClass 1 1 := literalKanClass_subset_kanClass 1 1 hlit_mem
  have hbound : 0 ≤ ε → kanApproxComplexity 1 F ε ≤ 1 := fun hε ↦
    kanApproxComplexity_le_of_mem hkan_mem hε
  rcases lt_or_ge ε 0 with hneg | hε
  · refine ⟨?_, ?_, hbound⟩
    · rw [fekanApproxComplexity_eq_top_of_neg hneg, kanApproxComplexity_eq_top_of_neg hneg]
    · rw [literalFekanApproxComplexity_eq_top_of_neg hneg,
        literalKanApproxComplexity_eq_top_of_neg hneg]
  rcases le_or_gt ‖F‖ ε with hsmall | hlarge
  · refine ⟨?_, ?_, hbound⟩
    · rw [fekanApproxComplexity_eq_zero_iff.mpr hsmall, kanApproxComplexity_eq_zero_iff.mpr hsmall]
    · rw [literalFekanApproxComplexity_eq_zero_iff.mpr hsmall,
        literalKanApproxComplexity_eq_zero_iff.mpr hsmall]
  have hnot : ¬ ‖F‖ ≤ ε := not_le.mpr hlarge
  have hkan1 : kanApproxComplexity 1 F ε = 1 :=
    enat_eq_one_of_le_one_ne_zero (hbound hε) (mt kanApproxComplexity_eq_zero_iff.mp hnot)
  have hfek1 : fekanApproxComplexity u F ε = 1 :=
    enat_eq_one_of_le_one_ne_zero
      ((fekanApproxComplexity_le_kanApproxComplexity u F ε).trans (hbound hε))
      (mt fekanApproxComplexity_eq_zero_iff.mp hnot)
  have hlit_le : literalKanApproxComplexity 1 F ε ≤ 1 :=
    literalKanApproxComplexity_le_of_mem hlit_mem hε
  have hlit1 : literalKanApproxComplexity 1 F ε = 1 :=
    enat_eq_one_of_le_one_ne_zero hlit_le (mt literalKanApproxComplexity_eq_zero_iff.mp hnot)
  have hlfek1 : literalFekanApproxComplexity u F ε = 1 :=
    enat_eq_one_of_le_one_ne_zero
      ((literalFekanApproxComplexity_le_literalKanApproxComplexity u F ε).trans hlit_le)
      (mt literalFekanApproxComplexity_eq_zero_iff.mp hnot)
  exact ⟨hfek1.trans hkan1.symm, hlfek1.trans hlit1.symm, hbound⟩

/-- **Theorem 2 at `n = 1` (`main.tex:208–232`, `App. B.5`)**: at input dimension `n = 1`,
neither item of Theorem 2 can hold strictly for any `m : ℕ`, any continuous features `u`, any
width `K ≥ 1`, any target `F`, or any `ε : ℝ` — both function classes and both approximation
complexities coincide with their classical KAN counterparts. -/
theorem erratum_thm2_dim_one_false {m : ℕ} (u : Fin m → C(unitCube 1, ℝ)) :
    (∀ K : ℕ, 1 ≤ K → kanClass 1 K = fekanClass u K) ∧
      literalKanFamily 1 = literalFekanFamily u ∧
      (∀ F ε, fekanApproxComplexity u F ε = kanApproxComplexity 1 F ε) ∧
      (∀ F ε, literalFekanApproxComplexity u F ε = literalKanApproxComplexity 1 F ε) :=
  ⟨fun _ hK ↦ (erratum_lem1_dim_one_false u hK).1,
    (erratum_lem1_dim_one_false u le_rfl).2.2,
    fun F ε ↦ (erratum_lem2_dim_one_false u F ε).1,
    fun F ε ↦ (erratum_lem2_dim_one_false u F ε).2.1⟩

end Erratum3And4

end Papers.arxiv_2602_16530
