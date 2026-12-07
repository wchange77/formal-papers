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

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Regularity, Function Class Structure, and Approximation Complexity for FEKAN

Regularity, bridge, function-class inclusion, width-collapse, and `ℕ∞` approximation complexity
properties for Menon and Jagtap (*FEKAN: Feature-Enriched Kolmogorov-Arnold Networks*,
`arXiv:2602.16530v1`) under standard Lean axioms:

1. **Feature Enrichment, Fourier Layer, SPI-FEKAN & PI-FEKAN (`§2`, `§3.2`, `App. C–F`)**:
   `continuous_featureEnrich`, `contDiff_featureEnrich`, `continuous_featureEnrichCube`,
   `sum_sq_fourierEnrichLayer1D`, `contDiff_fourierEnrichLayer1D`,
   `continuous_fourierEnrichLayer1D`, `separableFekanEval_eq_sum_prod`,
   `contDiff_separableFekanEval`, `continuous_separableFekanEval`, `pinnFekanLoss_nonneg`,
   `pinnFekanLoss_eq_zero_iff`, `isMinOn_pinnFekanLoss_of_exact`.
2. **Superposition Continuity & Literal-to-General Bridges (`Theorem 1`, `App. A`, `App. B.1`)**:
   `continuous_kanEval`, `fekanEval_eq_sum_featureEnrichCube`, `continuous_fekanEval`,
   `literalKanEval_eq_kanEval`, `continuous_literalKanEval`, `literalFekanEval_eq_fekanEval`,
   `continuous_literalFekanEval`, `hasFekanKolmogorovRep_of_hasLiteralFekanRep`.
3. **Function Class Inclusions, Zero-Width & Literal Width Collapse (`App. B.1`, `App. B.3`)**:
   `mem_kanClass_zero_iff`, `mem_fekanClass_zero_iff`, `mem_literalKanClass_zero_iff`,
   `mem_literalFekanClass_zero_iff`, `kanClass_mono`, `fekanClass_mono`,
   `kanClass_subset_fekanClass`, `literalKanClass_subset_kanClass`,
   `literalFekanClass_subset_fekanClass`, `literalKanClass_subset_literalFekanClass`,
   `literalKanFamily_subset_literalFekanFamily`, `literalKanClass_eq_one`,
   `literalFekanClass_eq_one`, `literalKanClass_mono`, `literalFekanClass_mono`,
   `literalKanFamily_eq_one`, `literalFekanFamily_eq_one`.
4. **Approximation Complexity Characterizations & Ordering (`App. B.2`, `App. B.4`)**:
   `kanApproxComplexity_*`, `fekanApproxComplexity_*`, `literalKanApproxComplexity_*`,
   `literalFekanApproxComplexity_*`.
-/

public section

namespace Papers.arxiv_2602_16530

open scoped BigOperators

/-! ### 1. Regularity and Bridges for Feature Enrichment, SPI-FEKAN, and PI-FEKAN -/

section EnrichmentAndPinn

/-- Continuity of `featureEnrich u` when every feature map `u j` is continuous. -/
theorem continuous_featureEnrich {n m : ℕ} {u : Fin m → (Fin n → ℝ) → ℝ}
    (hu : ∀ j, Continuous (u j)) : Continuous (featureEnrich u) := by
  rw [featureEnrich_def]
  refine continuous_pi fun i ↦ Fin.addCases (fun q ↦ ?_) (fun j ↦ ?_) i
  · simp only [Fin.append_left]; exact continuous_apply q
  · simp only [Fin.append_right]; exact hu j

/-- `ContDiff ℝ k` regularity of `featureEnrich u` when every `u j` is `ContDiff ℝ k`. -/
theorem contDiff_featureEnrich {n m : ℕ} {k : WithTop ℕ∞} {u : Fin m → (Fin n → ℝ) → ℝ}
    (hu : ∀ j, ContDiff ℝ k (u j)) : ContDiff ℝ k (featureEnrich u) := by
  rw [featureEnrich_def]
  refine contDiff_pi.mpr fun i ↦ Fin.addCases (fun q ↦ ?_) (fun j ↦ ?_) i
  · simp only [Fin.append_left]; exact contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) q
  · simp only [Fin.append_right]; exact hu j

/-- Continuity of `featureEnrichCube u` when every feature map `u j` is continuous. -/
theorem continuous_featureEnrichCube {n m : ℕ} {u : Fin m → unitCube n → ℝ}
    (hu : ∀ j, Continuous (u j)) : Continuous (featureEnrichCube u) := by
  rw [featureEnrichCube_def]
  refine continuous_pi fun i ↦ Fin.addCases (fun q ↦ ?_) (fun j ↦ ?_) i
  · simp only [Fin.append_left]; exact continuous_subtype_val.comp (continuous_apply q)
  · simp only [Fin.append_right]; exact hu j

/-- Squared Euclidean norm identity for `fourierEnrichLayer1D a x` (`§3.2`, `App. C–E`). -/
@[simp] theorem sum_sq_fourierEnrichLayer1D {m : ℕ} (a : Fin m → ℝ) (x : ℝ) :
    (∑ i : Fin (2 * m + 1), (fourierEnrichLayer1D a x i) ^ 2) = 1 + (m : ℝ) := by
  rw [Fin.sum_univ_succ, fourierEnrichLayer1D_zero, one_pow]
  simp_rw [fourierEnrichLayer1D_succ, NeuralNetwork.sum_sq_fourierFeatureMap]

/-- `ContDiff ℝ k` smoothness of `fourierEnrichLayer1D a` for every regularity order `k`. -/
theorem contDiff_fourierEnrichLayer1D {m : ℕ} (a : Fin m → ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (fourierEnrichLayer1D a) := by
  rw [fourierEnrichLayer1D_def]
  refine contDiff_pi.mpr fun i ↦ Fin.cases ?_ (fun j ↦ ?_) i
  · simp only [Fin.cons_zero]; exact contDiff_const
  · simp only [Fin.cons_succ]
    exact (contDiff_apply ℝ (fun _ : Fin (2 * m) ↦ ℝ) j).comp
      ((NeuralNetwork.contDiff_fourierFeatureMap (fourierEnrichFreqMatrix a)).comp
        (contDiff_pi.mpr fun _ ↦ contDiff_id))

/-- Continuity of `fourierEnrichLayer1D a`. -/
theorem continuous_fourierEnrichLayer1D {m : ℕ} (a : Fin m → ℝ) :
    Continuous (fourierEnrichLayer1D a) :=
  (contDiff_fourierEnrichLayer1D a (k := 0)).continuous

/-- Rank-`r` tensor-product expansion separating original coordinates from enriched features
(`§3.2`, `App. F`). -/
theorem separableFekanEval_eq_sum_prod {n m r : ℕ} (a : ℝ → ℝ)
    (S : NeuralNetwork.SeparableANN (n + m) r) (u : Fin m → (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) : separableFekanEval a S u x = ∑ j : Fin r,
      (∏ q : Fin n, S.coordEval a (Fin.castAdd m q) j (x q)) *
        (∏ k : Fin m, S.coordEval a (Fin.natAdd n k) j (u k x)) := by
  rw [separableFekanEval_apply, S.eval_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fin.prod_univ_add]; simp only [featureEnrich_castAdd, featureEnrich_natAdd]

/-- `ContDiff ℝ k` regularity of `separableFekanEval a S u` (`§3.2`, `App. F`). -/
theorem contDiff_separableFekanEval {n m r : ℕ} {k : WithTop ℕ∞} {a : ℝ → ℝ}
    (ha : ContDiff ℝ k a) (S : NeuralNetwork.SeparableANN (n + m) r)
    {u : Fin m → (Fin n → ℝ) → ℝ} (hu : ∀ j, ContDiff ℝ k (u j)) :
    ContDiff ℝ k (separableFekanEval a S u) := by
  rw [separableFekanEval_def]; exact (S.contDiff_eval ha).comp (contDiff_featureEnrich hu)

/-- Continuity of `separableFekanEval a S u` (`§3.2`, `App. F`). -/
theorem continuous_separableFekanEval {n m r : ℕ} {a : ℝ → ℝ} (ha : Continuous a)
    (S : NeuralNetwork.SeparableANN (n + m) r) {u : Fin m → (Fin n → ℝ) → ℝ}
    (hu : ∀ j, Continuous (u j)) : Continuous (separableFekanEval a S u) :=
  (contDiff_separableFekanEval (contDiff_zero.mpr ha) S
    (fun j ↦ contDiff_zero.mpr (hu j))).continuous

section PinnFekan

variable {ι_p ι_b Y : Type*} [Fintype ι_p] [Fintype ι_b] {n m : ℕ}

/-- Nonnegativity of `pinnFekanLoss` under nonnegative weights `w_p, w_b` (`§3.2`, `App. D–E`). -/
theorem pinnFekanLoss_nonneg {W B : Type*} [SeminormedAddCommGroup W]
    [SeminormedAddCommGroup B] {w_p w_b : ℝ} (hwp : 0 ≤ w_p) (hwb : 0 ≤ w_b)
    (D : ((Fin n → ℝ) → Y) → (Fin n → ℝ) → W) (f : (Fin n → ℝ) → W)
    (B_op : ((Fin n → ℝ) → Y) → (Fin n → ℝ) → B) (φ : (Fin n → ℝ) → B)
    (pts_p : ι_p → Fin n → ℝ) (pts_b : ι_b → Fin n → ℝ)
    (u : Fin m → (Fin n → ℝ) → ℝ) (net : (Fin (n + m) → ℝ) → Y) :
    0 ≤ pinnFekanLoss w_p w_b D f B_op φ pts_p pts_b u net := by
  rw [pinnFekanLoss_def]
  exact NeuralNetwork.pinnLoss_nonneg hwp hwb D f B_op φ pts_p pts_b _

/-- Exact-zero characterization of `pinnFekanLoss` on nonempty collocation/boundary grids
(`§3.2`, `App. D–E`). -/
theorem pinnFekanLoss_eq_zero_iff {W' B' : Type*} [NormedAddCommGroup W']
    [NormedAddCommGroup B'] [Nonempty ι_p] [Nonempty ι_b] {w_p w_b : ℝ}
    (hwp : 0 < w_p) (hwb : 0 < w_b) (D : ((Fin n → ℝ) → Y) → (Fin n → ℝ) → W')
    (f : (Fin n → ℝ) → W') (B_op : ((Fin n → ℝ) → Y) → (Fin n → ℝ) → B')
    (φ : (Fin n → ℝ) → B') (pts_p : ι_p → Fin n → ℝ) (pts_b : ι_b → Fin n → ℝ)
    (u : Fin m → (Fin n → ℝ) → ℝ) (net : (Fin (n + m) → ℝ) → Y) :
    pinnFekanLoss w_p w_b D f B_op φ pts_p pts_b u net = 0 ↔
      (∀ i, D (fun x ↦ net (featureEnrich u x)) (pts_p i) = f (pts_p i)) ∧
        (∀ j, B_op (fun x ↦ net (featureEnrich u x)) (pts_b j) = φ (pts_b j)) := by
  rw [pinnFekanLoss_def]
  exact NeuralNetwork.pinnLoss_eq_zero_iff hwp hwb D f B_op φ pts_p pts_b _

/-- Global optimality of exact enriched surrogates for `pinnFekanLoss` (`§3.2`, `App. D–E`). -/
theorem isMinOn_pinnFekanLoss_of_exact {W B : Type*} [SeminormedAddCommGroup W]
    [SeminormedAddCommGroup B] {w_p w_b : ℝ} (hwp : 0 ≤ w_p) (hwb : 0 ≤ w_b)
    (D : ((Fin n → ℝ) → Y) → (Fin n → ℝ) → W) (f : (Fin n → ℝ) → W)
    (B_op : ((Fin n → ℝ) → Y) → (Fin n → ℝ) → B) (φ : (Fin n → ℝ) → B)
    (pts_p : ι_p → Fin n → ℝ) (pts_b : ι_b → Fin n → ℝ)
    (u : Fin m → (Fin n → ℝ) → ℝ) {net : (Fin (n + m) → ℝ) → Y}
    (hp : ∀ i, D (fun x ↦ net (featureEnrich u x)) (pts_p i) = f (pts_p i))
    (hb : ∀ j, B_op (fun x ↦ net (featureEnrich u x)) (pts_b j) = φ (pts_b j)) :
    IsMinOn (pinnFekanLoss w_p w_b D f B_op φ pts_p pts_b u) Set.univ net := by
  intro net' _
  change pinnFekanLoss w_p w_b D f B_op φ pts_p pts_b u net ≤
    pinnFekanLoss w_p w_b D f B_op φ pts_p pts_b u net'
  rw [pinnFekanLoss_def, pinnFekanLoss_def]
  exact NeuralNetwork.isMinOn_pinnLoss_of_exact hwp hwb D f B_op φ pts_p pts_b hp hb
    (Set.mem_univ (fun x ↦ net' (featureEnrich u x)))

end PinnFekan

end EnrichmentAndPinn

/-! ### 2. Superposition Continuity and Literal-to-General Bridges (`Theorem 1`, `App. A`,
  `App. B.1`) -/

section SuperpositionBridges

/-- Continuity of `kanEval` (`App. B.1`). -/
theorem continuous_kanEval {n K : ℕ} {φ : Fin K → ℝ → ℝ} {ψ : Fin K → Fin n → ℝ → ℝ}
    (hφ : ∀ i, Continuous (φ i)) (hψ : ∀ i q, Continuous (ψ i q)) :
    Continuous (kanEval n K φ ψ) := by rw [kanEval_def]; fun_prop

/-- Equivalence between `fekanEval` and a single inner sum over `featureEnrichCube u x`
(`Theorem 1`, `App. A`). -/
theorem fekanEval_eq_sum_featureEnrichCube (n m K : ℕ) (u : Fin m → unitCube n → ℝ)
    (φ : Fin K → ℝ → ℝ) (ψ : Fin K → Fin (n + m) → ℝ → ℝ) (x : unitCube n) :
    fekanEval n m K u φ ψ x =
      ∑ i : Fin K, φ i (∑ r : Fin (n + m), ψ i r (featureEnrichCube u x r)) := by
  rw [fekanEval_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_univ_add]; simp only [featureEnrichCube_castAdd, featureEnrichCube_natAdd]

/-- Continuity of `fekanEval` (`Theorem 1`, `App. A`, `App. B.1`). -/
theorem continuous_fekanEval {n m K : ℕ} {u : Fin m → unitCube n → ℝ}
    {φ : Fin K → ℝ → ℝ} {ψ : Fin K → Fin (n + m) → ℝ → ℝ}
    (hu : ∀ j, Continuous (u j)) (hφ : ∀ i, Continuous (φ i))
    (hψ : ∀ i r, Continuous (ψ i r)) : Continuous (fekanEval n m K u φ ψ) := by
  rw [fekanEval_def]; fun_prop

/-- `literalKanEval` as the `i`-independent special case of `kanEval` (`App. B.1`). -/
theorem literalKanEval_eq_kanEval (n K : ℕ) (φ : Fin K → ℝ → ℝ) (ψ : Fin n → ℝ → ℝ)
    (x : unitCube n) : literalKanEval n K φ ψ x = kanEval n K φ (fun _ ↦ ψ) x := by
  rw [literalKanEval_apply, kanEval_apply]

/-- Continuity of `literalKanEval` (`App. B.1`). -/
theorem continuous_literalKanEval {n K : ℕ} {φ : Fin K → ℝ → ℝ} {ψ : Fin n → ℝ → ℝ}
    (hφ : ∀ i, Continuous (φ i)) (hψ : ∀ q, Continuous (ψ q)) :
    Continuous (literalKanEval n K φ ψ) := by
  have heq : literalKanEval n K φ ψ = kanEval n K φ (fun _ ↦ ψ) :=
    funext fun x ↦ literalKanEval_eq_kanEval n K φ ψ x
  rw [heq]
  exact continuous_kanEval hφ fun _ ↦ hψ

/-- `literalFekanEval` as the `i`-independent special case of `fekanEval` (`Theorem 1`,
`App. B.1`). -/
theorem literalFekanEval_eq_fekanEval (n m K : ℕ) (u : Fin m → unitCube n → ℝ)
    (φ : Fin K → ℝ → ℝ) (ψ : Fin (n + m) → ℝ → ℝ) (x : unitCube n) :
    literalFekanEval n m K u φ ψ x = fekanEval n m K u φ (fun _ ↦ ψ) x := by
  rw [literalFekanEval_apply, fekanEval_apply]

/-- Continuity of `literalFekanEval` (`Theorem 1`, `App. B.1`). -/
theorem continuous_literalFekanEval {n m K : ℕ} {u : Fin m → unitCube n → ℝ}
    {φ : Fin K → ℝ → ℝ} {ψ : Fin (n + m) → ℝ → ℝ}
    (hu : ∀ j, Continuous (u j)) (hφ : ∀ i, Continuous (φ i))
    (hψ : ∀ r, Continuous (ψ r)) : Continuous (literalFekanEval n m K u φ ψ) := by
  have heq : literalFekanEval n m K u φ ψ = fekanEval n m K u φ (fun _ ↦ ψ) :=
    funext fun x ↦ literalFekanEval_eq_fekanEval n m K u φ ψ x
  rw [heq]
  exact continuous_fekanEval hu hφ fun _ ↦ hψ

/-- Every literal FEKAN representation yields a repaired outer-indexed FEKAN representation
(`Theorem 1`, `App. A`). -/
theorem hasFekanKolmogorovRep_of_hasLiteralFekanRep {n m : ℕ}
    {f : unitCube n × (Fin m → ℝ) → ℝ} {u : Fin m → unitCube n → ℝ}
    (h : HasLiteralFekanRep f u) : HasFekanKolmogorovRep f u := by
  rw [hasLiteralFekanRep_def] at h
  rw [hasFekanKolmogorovRep_def]
  obtain ⟨φ, ψ, hrep⟩ := h
  exact ⟨φ, fun _ ↦ ψ, fun x ↦ (hrep x).trans (literalFekanEval_eq_fekanEval _ _ _ _ _ _ x)⟩

end SuperpositionBridges

/-! ### 3. Function Class Inclusions, Zero-Width, and Literal Width Collapse (`App. B.1`,
  `App. B.3`) -/

section FunctionClassStructure

lemma mem_kanClass_zero_iff {n : ℕ} {F : C(unitCube n, ℝ)} : F ∈ kanClass n 0 ↔ F = 0 := by
  rw [mem_kanClass_iff]
  exact ⟨fun ⟨_, _, hF⟩ ↦ by ext x; simpa [kanEval_apply] using hF x,
    fun h ↦ h ▸ ⟨0, 0, fun x ↦ by simp [kanEval_apply]⟩⟩

lemma mem_fekanClass_zero_iff {n m : ℕ} {u : Fin m → C(unitCube n, ℝ)}
    {F : C(unitCube n, ℝ)} : F ∈ fekanClass u 0 ↔ F = 0 := by
  rw [mem_fekanClass_iff]
  exact ⟨fun ⟨_, _, hF⟩ ↦ by ext x; simpa [fekanEval_apply] using hF x,
    fun h ↦ h ▸ ⟨0, 0, fun x ↦ by simp [fekanEval_apply]⟩⟩

lemma mem_literalKanClass_zero_iff {n : ℕ} {F : C(unitCube n, ℝ)} :
    F ∈ literalKanClass n 0 ↔ F = 0 := by
  rw [mem_literalKanClass_iff]
  exact ⟨fun ⟨_, _, hF⟩ ↦ by ext x; simpa [literalKanEval_apply] using hF x,
    fun h ↦ h ▸ ⟨0, 0, fun x ↦ by simp [literalKanEval_apply]⟩⟩

lemma mem_literalFekanClass_zero_iff {n m : ℕ} {u : Fin m → C(unitCube n, ℝ)}
    {F : C(unitCube n, ℝ)} : F ∈ literalFekanClass u 0 ↔ F = 0 := by
  rw [mem_literalFekanClass_iff]
  exact ⟨fun ⟨_, _, hF⟩ ↦ by ext x; simpa [literalFekanEval_apply] using hF x,
    fun h ↦ h ▸ ⟨0, 0, fun x ↦ by simp [literalFekanEval_apply]⟩⟩

/-- Monotonicity of `kanClass n K` in outer width `K` (`App. B.1`). -/
theorem kanClass_mono {n K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) : kanClass n K₁ ⊆ kanClass n K₂ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hK
  intro F hF; rw [mem_kanClass_iff] at hF ⊢; obtain ⟨φ, ψ, hF⟩ := hF
  refine ⟨Fin.addCases φ (fun _ ↦ 0), Fin.addCases ψ (fun _ _ ↦ 0), fun x ↦ ?_⟩
  rw [hF x, kanEval_apply, kanEval_apply, Fin.sum_univ_add]; simp

/-- Monotonicity of `fekanClass u K` in outer width `K` (`App. B.1`). -/
theorem fekanClass_mono {n m K₁ K₂ : ℕ} {u : Fin m → C(unitCube n, ℝ)} (hK : K₁ ≤ K₂) :
    fekanClass u K₁ ⊆ fekanClass u K₂ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hK
  intro F hF; rw [mem_fekanClass_iff] at hF ⊢; obtain ⟨φ, ψ, hF⟩ := hF
  refine ⟨Fin.addCases φ (fun _ ↦ 0), Fin.addCases ψ (fun _ _ ↦ 0), fun x ↦ ?_⟩
  rw [hF x, fekanEval_apply, fekanEval_apply, Fin.sum_univ_add]; simp

/-- Inclusion `kanClass n K ⊆ fekanClass u K` obtained by zeroing feature transforms (`App. B.1`,
`App. B.3`). -/
theorem kanClass_subset_fekanClass {n m K : ℕ} (u : Fin m → C(unitCube n, ℝ)) :
    kanClass n K ⊆ fekanClass u K := by
  intro F hF; rw [mem_kanClass_iff] at hF; rw [mem_fekanClass_iff]; obtain ⟨φ, ψ, hF⟩ := hF
  refine ⟨φ, fun i ↦ Fin.addCases (ψ i) (fun _ ↦ 0), fun x ↦ ?_⟩
  rw [hF x, kanEval_apply, fekanEval_apply]; exact Finset.sum_congr rfl fun i _ ↦ by simp

/-- Inclusion `literalKanClass n K ⊆ kanClass n K` (`App. B.1`). -/
theorem literalKanClass_subset_kanClass (n K : ℕ) : literalKanClass n K ⊆ kanClass n K := by
  intro F hF; rw [mem_literalKanClass_iff] at hF; rw [mem_kanClass_iff]
  obtain ⟨φ, ψ, hF⟩ := hF
  exact ⟨φ, fun _ ↦ ψ, fun x ↦ (hF x).trans (literalKanEval_eq_kanEval _ _ _ _ x)⟩

/-- Inclusion `literalFekanClass u K ⊆ fekanClass u K` (`App. B.1`). -/
theorem literalFekanClass_subset_fekanClass {n m : ℕ} (u : Fin m → C(unitCube n, ℝ))
    (K : ℕ) : literalFekanClass u K ⊆ fekanClass u K := by
  intro F hF; rw [mem_literalFekanClass_iff] at hF; rw [mem_fekanClass_iff]
  obtain ⟨φ, ψ, hF⟩ := hF
  exact ⟨φ, fun _ ↦ ψ, fun x ↦ (hF x).trans (literalFekanEval_eq_fekanEval _ _ _ _ _ _ x)⟩

/-- Inclusion `literalKanClass n K ⊆ literalFekanClass u K` (`App. B.1`, `App. B.3`). -/
theorem literalKanClass_subset_literalFekanClass {n m : ℕ} (u : Fin m → C(unitCube n, ℝ))
    (K : ℕ) : literalKanClass n K ⊆ literalFekanClass u K := by
  intro F hF; rw [mem_literalKanClass_iff] at hF; rw [mem_literalFekanClass_iff]
  obtain ⟨φ, ψ, hF⟩ := hF; refine ⟨φ, Fin.addCases ψ (fun _ ↦ 0), fun x ↦ ?_⟩
  rw [hF x, literalKanEval_apply, literalFekanEval_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by simp

/-- Inclusion `literalKanFamily n ⊆ literalFekanFamily u` (`App. B.1`, `App. B.3`). -/
theorem literalKanFamily_subset_literalFekanFamily {n m : ℕ} (u : Fin m → C(unitCube n, ℝ)) :
    literalKanFamily n ⊆ literalFekanFamily u := by
  rw [literalKanFamily_def, literalFekanFamily_def]
  exact Set.iUnion_mono fun K ↦ literalKanClass_subset_literalFekanClass u K

private lemma sum_ite_zero_apply {K : ℕ} (hK : 1 ≤ K) (φ₀ : C(ℝ, ℝ)) (t : ℝ) :
    (∑ i : Fin K, (if i.1 = 0 then φ₀ else 0) t) = φ₀ t := by
  rw [Finset.sum_eq_single ⟨0, Nat.succ_le_iff.mp hK⟩]
  · simp
  · intro i _ hi; have hne : i.1 ≠ 0 := fun h0 ↦ hi (Fin.ext h0); simp [hne]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- Collapse of outer-index-free classical forms for `1 ≤ K`:
`literalKanClass n K = literalKanClass n 1` (`App. B.1`). -/
theorem literalKanClass_eq_one {n K : ℕ} (hK : 1 ≤ K) :
    literalKanClass n K = literalKanClass n 1 := by
  ext F; simp only [mem_literalKanClass_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨φ, ψ, hF⟩; refine ⟨fun _ ↦ ∑ i : Fin K, φ i, ψ, fun x ↦ ?_⟩
    rw [hF x, literalKanEval_apply, literalKanEval_apply, Fin.sum_univ_one]; simp
  · rintro ⟨φ, ψ, hF⟩; refine ⟨fun i ↦ if i.1 = 0 then φ 0 else 0, ψ, fun x ↦ ?_⟩
    rw [hF x, literalKanEval_apply, literalKanEval_apply, Fin.sum_univ_one]
    exact (sum_ite_zero_apply hK (φ 0) _).symm

/-- Collapse of outer-index-free FEKAN forms for `1 ≤ K`:
`literalFekanClass u K = literalFekanClass u 1` (`App. B.1`). -/
theorem literalFekanClass_eq_one {n m K : ℕ} (u : Fin m → C(unitCube n, ℝ)) (hK : 1 ≤ K) :
    literalFekanClass u K = literalFekanClass u 1 := by
  ext F; simp only [mem_literalFekanClass_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨φ, ψ, hF⟩; refine ⟨fun _ ↦ ∑ i : Fin K, φ i, ψ, fun x ↦ ?_⟩
    rw [hF x, literalFekanEval_apply, literalFekanEval_apply, Fin.sum_univ_one]; simp
  · rintro ⟨φ, ψ, hF⟩; refine ⟨fun i ↦ if i.1 = 0 then φ 0 else 0, ψ, fun x ↦ ?_⟩
    rw [hF x, literalFekanEval_apply, literalFekanEval_apply, Fin.sum_univ_one]
    exact (sum_ite_zero_apply hK (φ 0) _).symm

/-- Monotonicity of `literalKanClass n K` in `K` (`App. B.1`). -/
theorem literalKanClass_mono {n K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    literalKanClass n K₁ ⊆ literalKanClass n K₂ := by
  rcases Nat.eq_zero_or_pos K₁ with rfl | h1
  · intro F hF; rw [mem_literalKanClass_zero_iff] at hF; subst hF
    rw [mem_literalKanClass_iff]; exact ⟨0, 0, fun x ↦ by simp [literalKanEval_apply]⟩
  · rw [literalKanClass_eq_one h1, literalKanClass_eq_one (lt_of_lt_of_le h1 hK)]

/-- Monotonicity of `literalFekanClass u K` in `K` (`App. B.1`). -/
theorem literalFekanClass_mono {n m K₁ K₂ : ℕ} {u : Fin m → C(unitCube n, ℝ)}
    (hK : K₁ ≤ K₂) : literalFekanClass u K₁ ⊆ literalFekanClass u K₂ := by
  rcases Nat.eq_zero_or_pos K₁ with rfl | h1
  · intro F hF; rw [mem_literalFekanClass_zero_iff] at hF; subst hF
    rw [mem_literalFekanClass_iff]; exact ⟨0, 0, fun x ↦ by simp [literalFekanEval_apply]⟩
  · rw [literalFekanClass_eq_one u h1, literalFekanClass_eq_one u (lt_of_lt_of_le h1 hK)]

/-- `literalKanFamily n` equals its width-1 slice `literalKanClass n 1` (`App. B.1`). -/
theorem literalKanFamily_eq_one (n : ℕ) : literalKanFamily n = literalKanClass n 1 := by
  ext F; rw [mem_literalKanFamily_iff]; refine ⟨fun ⟨K, hK⟩ ↦ ?_, fun h1 ↦ ⟨1, h1⟩⟩
  rcases Nat.eq_zero_or_pos K with rfl | hpos
  · exact literalKanClass_mono (Nat.zero_le 1) hK
  · rwa [literalKanClass_eq_one hpos] at hK

/-- `literalFekanFamily u` equals its width-1 slice `literalFekanClass u 1` (`App. B.1`). -/
theorem literalFekanFamily_eq_one {n m : ℕ} (u : Fin m → C(unitCube n, ℝ)) :
    literalFekanFamily u = literalFekanClass u 1 := by
  ext F; rw [mem_literalFekanFamily_iff]; refine ⟨fun ⟨K, hK⟩ ↦ ?_, fun h1 ↦ ⟨1, h1⟩⟩
  rcases Nat.eq_zero_or_pos K with rfl | hpos
  · exact literalFekanClass_mono (Nat.zero_le 1) hK
  · rwa [literalFekanClass_eq_one u hpos] at hK

end FunctionClassStructure

/-! ### 4. Approximation Complexity Characterizations and Ordering (`App. B.2`, `App. B.4`) -/

section ApproximationComplexity

private lemma natCast_sInf_le_iff {P : ℕ → Prop} (hmono : ∀ {a b}, a ≤ b → P a → P b)
    (k : ℕ) : sInf {K : ℕ∞ | ∃ j : ℕ, (j : ℕ∞) = K ∧ P j} ≤ (k : ℕ∞) ↔ P k := by
  let S : Set ℕ∞ := {K : ℕ∞ | ∃ j : ℕ, (j : ℕ∞) = K ∧ P j}
  change sInf S ≤ (k : ℕ∞) ↔ P k
  refine ⟨fun h ↦ ?_, fun hk ↦ sInf_le ⟨k, rfl, hk⟩⟩
  by_cases hne : S.Nonempty
  · obtain ⟨j, hj_eq, hjP⟩ := csInf_mem hne
    rw [← hj_eq] at h
    exact hmono (Nat.cast_le.mp h) hjP
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, sInf_empty] at h
    exact False.elim ((ENat.natCast_lt_top k).not_ge h)

private lemma natCast_sInf_eq_iff {P : ℕ → Prop} (hmono : ∀ {a b}, a ≤ b → P a → P b)
    (k : ℕ) : sInf {K : ℕ∞ | ∃ j : ℕ, (j : ℕ∞) = K ∧ P j} = (k : ℕ∞) ↔
      P k ∧ ∀ j < k, ¬ P j := by
  let S : Set ℕ∞ := {K : ℕ∞ | ∃ j : ℕ, (j : ℕ∞) = K ∧ P j}
  change sInf S = (k : ℕ∞) ↔ P k ∧ ∀ j < k, ¬ P j
  refine ⟨fun heq ↦ ⟨(natCast_sInf_le_iff hmono k).mp heq.le, fun j hjk hj ↦ ?_⟩, ?_⟩
  · have hle := (natCast_sInf_le_iff hmono j).mpr hj; rw [heq] at hle
    exact hjk.not_ge (Nat.cast_le.mp hle)
  · rintro ⟨hk, hmin⟩
    apply le_antisymm ((natCast_sInf_le_iff hmono k).mpr hk)
    by_contra! hlt
    obtain ⟨j, hj⟩ := ENat.ne_top_iff_exists.mp (hlt.trans (ENat.natCast_lt_top k)).ne
    rw [← hj] at hlt
    exact hmin j (Nat.cast_lt.mp hlt) ((natCast_sInf_le_iff hmono j).mp hj.ge)

/-- Characterization of `kanApproxComplexity n F ε ≤ k` (`App. B.2`). -/
theorem kanApproxComplexity_le_iff {n : ℕ} {F : C(unitCube n, ℝ)} {ε : ℝ} {k : ℕ} :
    kanApproxComplexity n F ε ≤ (k : ℕ∞) ↔ ∃ G ∈ kanClass n k, ‖F - G‖ ≤ ε := by
  rw [kanApproxComplexity_def]
  exact natCast_sInf_le_iff (fun h ⟨G, hG, hnorm⟩ ↦ ⟨G, kanClass_mono h hG, hnorm⟩) k

/-- Exact-value characterization of `kanApproxComplexity n F ε = k` (`App. B.2`). -/
theorem kanApproxComplexity_eq_iff {n : ℕ} {F : C(unitCube n, ℝ)} {ε : ℝ} {k : ℕ} :
    kanApproxComplexity n F ε = (k : ℕ∞) ↔
      (∃ G ∈ kanClass n k, ‖F - G‖ ≤ ε) ∧ (∀ j < k, ∀ H ∈ kanClass n j, ε < ‖F - H‖) := by
  rw [kanApproxComplexity_def,
    natCast_sInf_eq_iff (fun h ⟨G, hG, hnorm⟩ ↦ ⟨G, kanClass_mono h hG, hnorm⟩) k]
  simp only [not_exists, not_and, not_le]

/-- Characterization of `fekanApproxComplexity u F ε ≤ k` (`App. B.2`). -/
theorem fekanApproxComplexity_le_iff {n m : ℕ} {u : Fin m → C(unitCube n, ℝ)}
    {F : C(unitCube n, ℝ)} {ε : ℝ} {k : ℕ} :
    fekanApproxComplexity u F ε ≤ (k : ℕ∞) ↔ ∃ G ∈ fekanClass u k, ‖F - G‖ ≤ ε := by
  rw [fekanApproxComplexity_def]
  exact natCast_sInf_le_iff (fun h ⟨G, hG, hnorm⟩ ↦ ⟨G, fekanClass_mono h hG, hnorm⟩) k

/-- Exact-value characterization of `fekanApproxComplexity u F ε = k` (`App. B.2`). -/
theorem fekanApproxComplexity_eq_iff {n m : ℕ} {u : Fin m → C(unitCube n, ℝ)}
    {F : C(unitCube n, ℝ)} {ε : ℝ} {k : ℕ} :
    fekanApproxComplexity u F ε = (k : ℕ∞) ↔
      (∃ G ∈ fekanClass u k, ‖F - G‖ ≤ ε) ∧
        (∀ j < k, ∀ H ∈ fekanClass u j, ε < ‖F - H‖) := by
  rw [fekanApproxComplexity_def,
    natCast_sInf_eq_iff (fun h ⟨G, hG, hnorm⟩ ↦ ⟨G, fekanClass_mono h hG, hnorm⟩) k]
  simp only [not_exists, not_and, not_le]

/-- Characterization of `literalKanApproxComplexity n F ε ≤ k` (`App. B.2`). -/
theorem literalKanApproxComplexity_le_iff {n : ℕ} {F : C(unitCube n, ℝ)} {ε : ℝ} {k : ℕ} :
    literalKanApproxComplexity n F ε ≤ (k : ℕ∞) ↔
      ∃ G ∈ literalKanClass n k, ‖F - G‖ ≤ ε := by
  rw [literalKanApproxComplexity_def]
  exact natCast_sInf_le_iff (fun h ⟨G, hG, hnorm⟩ ↦ ⟨G, literalKanClass_mono h hG, hnorm⟩) k

/-- Characterization of `literalFekanApproxComplexity u F ε ≤ k` (`App. B.2`). -/
theorem literalFekanApproxComplexity_le_iff {n m : ℕ} {u : Fin m → C(unitCube n, ℝ)}
    {F : C(unitCube n, ℝ)} {ε : ℝ} {k : ℕ} :
    literalFekanApproxComplexity u F ε ≤ (k : ℕ∞) ↔
      ∃ G ∈ literalFekanClass u k, ‖F - G‖ ≤ ε := by
  rw [literalFekanApproxComplexity_def]
  exact natCast_sInf_le_iff (fun h ⟨G, hG, hnorm⟩ ↦ ⟨G, literalFekanClass_mono h hG, hnorm⟩) k

/-- Upper bound on `kanApproxComplexity` for elements of `kanClass n k` (`App. B.2`). -/
theorem kanApproxComplexity_le_of_mem {n k : ℕ} {F : C(unitCube n, ℝ)} {ε : ℝ}
    (hF : F ∈ kanClass n k) (hε : 0 ≤ ε) : kanApproxComplexity n F ε ≤ (k : ℕ∞) :=
  kanApproxComplexity_le_iff.mpr ⟨F, hF, by simpa using hε⟩

/-- Exact value of `kanApproxComplexity` for a minimal-width member of `kanClass n k`
(`App. B.2`). -/
theorem kanApproxComplexity_eq_of_mem {n k : ℕ} {F : C(unitCube n, ℝ)} {ε : ℝ}
    (hF : F ∈ kanClass n k) (hε : 0 ≤ ε)
    (hmin : ∀ j < k, ∀ H ∈ kanClass n j, ε < ‖F - H‖) :
    kanApproxComplexity n F ε = (k : ℕ∞) :=
  kanApproxComplexity_eq_iff.mpr ⟨⟨F, hF, by simpa using hε⟩, hmin⟩

/-- Exact value of `fekanApproxComplexity` for a minimal-width member of `fekanClass u k`
(`App. B.2`). -/
theorem fekanApproxComplexity_eq_of_mem {n m k : ℕ} {u : Fin m → C(unitCube n, ℝ)}
    {F : C(unitCube n, ℝ)} {ε : ℝ} (hF : F ∈ fekanClass u k) (hε : 0 ≤ ε)
    (hmin : ∀ j < k, ∀ H ∈ fekanClass u j, ε < ‖F - H‖) :
    fekanApproxComplexity u F ε = (k : ℕ∞) :=
  fekanApproxComplexity_eq_iff.mpr ⟨⟨F, hF, by simpa using hε⟩, hmin⟩

/-- Upper bound on `literalKanApproxComplexity` for elements of `literalKanClass n k`
(`App. B.2`). -/
theorem literalKanApproxComplexity_le_of_mem {n k : ℕ} {F : C(unitCube n, ℝ)} {ε : ℝ}
    (hF : F ∈ literalKanClass n k) (hε : 0 ≤ ε) :
    literalKanApproxComplexity n F ε ≤ (k : ℕ∞) :=
  literalKanApproxComplexity_le_iff.mpr ⟨F, hF, by simpa using hε⟩

/-- Upper bound on `literalFekanApproxComplexity` for elements of `literalFekanClass u k`
(`App. B.2`). -/
theorem literalFekanApproxComplexity_le_of_mem {n m k : ℕ} {u : Fin m → C(unitCube n, ℝ)}
    {F : C(unitCube n, ℝ)} {ε : ℝ} (hF : F ∈ literalFekanClass u k) (hε : 0 ≤ ε) :
    literalFekanApproxComplexity u F ε ≤ (k : ℕ∞) :=
  literalFekanApproxComplexity_le_iff.mpr ⟨F, hF, by simpa using hε⟩

/-- `kanApproxComplexity n F ε = 0` iff `‖F‖ ≤ ε` (`App. B.2`). -/
theorem kanApproxComplexity_eq_zero_iff {n : ℕ} {F : C(unitCube n, ℝ)} {ε : ℝ} :
    kanApproxComplexity n F ε = 0 ↔ ‖F‖ ≤ ε := by
  rw [← le_zero_iff, ← Nat.cast_zero, kanApproxComplexity_le_iff]; simp [mem_kanClass_zero_iff]

/-- `fekanApproxComplexity u F ε = 0` iff `‖F‖ ≤ ε` (`App. B.2`). -/
theorem fekanApproxComplexity_eq_zero_iff {n m : ℕ} {u : Fin m → C(unitCube n, ℝ)}
    {F : C(unitCube n, ℝ)} {ε : ℝ} : fekanApproxComplexity u F ε = 0 ↔ ‖F‖ ≤ ε := by
  rw [← le_zero_iff, ← Nat.cast_zero, fekanApproxComplexity_le_iff]
  simp [mem_fekanClass_zero_iff]

/-- `literalKanApproxComplexity n F ε = 0` iff `‖F‖ ≤ ε` (`App. B.2`). -/
theorem literalKanApproxComplexity_eq_zero_iff {n : ℕ} {F : C(unitCube n, ℝ)} {ε : ℝ} :
    literalKanApproxComplexity n F ε = 0 ↔ ‖F‖ ≤ ε := by
  rw [← le_zero_iff, ← Nat.cast_zero, literalKanApproxComplexity_le_iff]
  simp [mem_literalKanClass_zero_iff]

/-- `literalFekanApproxComplexity u F ε = 0` iff `‖F‖ ≤ ε` (`App. B.2`). -/
theorem literalFekanApproxComplexity_eq_zero_iff {n m : ℕ} {u : Fin m → C(unitCube n, ℝ)}
    {F : C(unitCube n, ℝ)} {ε : ℝ} :
    literalFekanApproxComplexity u F ε = 0 ↔ ‖F‖ ≤ ε := by
  rw [← le_zero_iff, ← Nat.cast_zero, literalFekanApproxComplexity_le_iff]
  simp [mem_literalFekanClass_zero_iff]

/-- Feature enrichment never increases approximation complexity (`App. B.2`, `App. B.4`). -/
theorem fekanApproxComplexity_le_kanApproxComplexity {n m : ℕ}
    (u : Fin m → C(unitCube n, ℝ)) (F : C(unitCube n, ℝ)) (ε : ℝ) :
    fekanApproxComplexity u F ε ≤ kanApproxComplexity n F ε := by
  rw [fekanApproxComplexity_def, kanApproxComplexity_def]
  exact sInf_le_sInf fun K ⟨k, hk, G, hG, hn⟩ ↦ ⟨k, hk, G, kanClass_subset_fekanClass u hG, hn⟩

/-- Feature enrichment never increases literal approximation complexity (`App. B.2`, `App. B.4`). -/
theorem literalFekanApproxComplexity_le_literalKanApproxComplexity {n m : ℕ}
    (u : Fin m → C(unitCube n, ℝ)) (F : C(unitCube n, ℝ)) (ε : ℝ) :
    literalFekanApproxComplexity u F ε ≤ literalKanApproxComplexity n F ε := by
  rw [literalFekanApproxComplexity_def, literalKanApproxComplexity_def]
  exact sInf_le_sInf fun K ⟨k, hk, G, hG, hn⟩ ↦
    ⟨k, hk, G, literalKanClass_subset_literalFekanClass u k hG, hn⟩

/-- Outer-indexed complexity never exceeds literal complexity for classical KANs (`App. B.2`). -/
theorem kanApproxComplexity_le_literalKanApproxComplexity {n : ℕ} (F : C(unitCube n, ℝ))
    (ε : ℝ) : kanApproxComplexity n F ε ≤ literalKanApproxComplexity n F ε := by
  rw [kanApproxComplexity_def, literalKanApproxComplexity_def]
  exact sInf_le_sInf fun K ⟨k, hk, G, hG, hn⟩ ↦
    ⟨k, hk, G, literalKanClass_subset_kanClass n k hG, hn⟩

/-- Outer-indexed complexity never exceeds literal complexity for FEKANs (`App. B.2`). -/
theorem fekanApproxComplexity_le_literalFekanApproxComplexity {n m : ℕ}
    (u : Fin m → C(unitCube n, ℝ)) (F : C(unitCube n, ℝ)) (ε : ℝ) :
    fekanApproxComplexity u F ε ≤ literalFekanApproxComplexity u F ε := by
  rw [fekanApproxComplexity_def, literalFekanApproxComplexity_def]
  exact sInf_le_sInf fun K ⟨k, hk, G, hG, hn⟩ ↦
    ⟨k, hk, G, literalFekanClass_subset_fekanClass u k hG, hn⟩

/-- For negative tolerance `ε < 0`, `kanApproxComplexity` totalizes to `⊤` (`App. B.2`). -/
theorem kanApproxComplexity_eq_top_of_neg {n : ℕ} {F : C(unitCube n, ℝ)} {ε : ℝ}
    (hε : ε < 0) : kanApproxComplexity n F ε = ⊤ := by
  rw [kanApproxComplexity_def, sInf_eq_top]; rintro K ⟨k, rfl, G, _, hnorm⟩
  exact False.elim (hε.not_ge ((norm_nonneg (F - G)).trans hnorm))

/-- For negative tolerance `ε < 0`, `fekanApproxComplexity` totalizes to `⊤` (`App. B.2`). -/
theorem fekanApproxComplexity_eq_top_of_neg {n m : ℕ} {u : Fin m → C(unitCube n, ℝ)}
    {F : C(unitCube n, ℝ)} {ε : ℝ} (hε : ε < 0) : fekanApproxComplexity u F ε = ⊤ := by
  rw [fekanApproxComplexity_def, sInf_eq_top]; rintro K ⟨k, rfl, G, _, hnorm⟩
  exact False.elim (hε.not_ge ((norm_nonneg (F - G)).trans hnorm))

/-- For negative tolerance `ε < 0`, `literalKanApproxComplexity` totalizes to `⊤` (`App. B.2`). -/
theorem literalKanApproxComplexity_eq_top_of_neg {n : ℕ} {F : C(unitCube n, ℝ)} {ε : ℝ}
    (hε : ε < 0) : literalKanApproxComplexity n F ε = ⊤ := by
  rw [literalKanApproxComplexity_def, sInf_eq_top]
  rintro K ⟨k, rfl, G, _, hnorm⟩
  exact False.elim (hε.not_ge ((norm_nonneg (F - G)).trans hnorm))

/-- For negative tolerance `ε < 0`, `literalFekanApproxComplexity` totalizes to `⊤` (`App. B.2`). -/
theorem literalFekanApproxComplexity_eq_top_of_neg {n m : ℕ} {u : Fin m → C(unitCube n, ℝ)}
    {F : C(unitCube n, ℝ)} {ε : ℝ} (hε : ε < 0) :
    literalFekanApproxComplexity u F ε = ⊤ := by
  rw [literalFekanApproxComplexity_def, sInf_eq_top]
  rintro K ⟨k, rfl, G, _, hnorm⟩
  exact False.elim (hε.not_ge ((norm_nonneg (F - G)).trans hnorm))

end ApproximationComplexity

end Papers.arxiv_2602_16530
