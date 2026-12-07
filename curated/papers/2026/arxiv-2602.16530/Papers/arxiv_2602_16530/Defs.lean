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

public import PaperLib.NumericalAnalysis.NeuralNetwork.FourierFeature
public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import PaperLib.NumericalAnalysis.NeuralNetwork.SigmoidUniversal
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Data.ENat.Lattice
import Mathlib.Topology.UnitInterval

/-!
# Core Definitions for Feature-Enriched Kolmogorov–Arnold Networks (FEKAN)

Core definitions and basic API for Menon and Jagtap (*FEKAN: Feature-Enriched Kolmogorov-Arnold
Networks*, `arXiv:2602.16530v1`) under standard Lean axioms (`§2`, `§3.2`, `Theorem 1`, `Theorem 3`,
`App. A`, `App. B.1–B.2`, `App. B.6`, `App. C–F`).
-/

public section

namespace Papers.arxiv_2602_16530

open scoped BigOperators

/-! ### 1. Unit Cube, Feature Enrichment Maps, and PI-FEKAN / SPI-FEKAN Bridges -/

/-- Canonical `n`-dimensional closed unit cube `[0, 1]^n`. -/
abbrev unitCube (n : ℕ) : Type := Fin n → Set.Icc (0 : ℝ) 1

section
variable {n m : ℕ} (u : Fin m → (Fin n → ℝ) → ℝ)
/-- Feature enrichment map `γ(x) = [x, u₁(x), ..., u_m(x)]` on `Fin n → ℝ`. -/
def featureEnrich (x : Fin n → ℝ) : Fin (n + m) → ℝ := Fin.append x (fun j ↦ u j x)
lemma featureEnrich_def : featureEnrich u = fun x ↦ Fin.append x (fun j ↦ u j x) := by rfl
@[simp, grind =] lemma featureEnrich_castAdd (x : Fin n → ℝ) (q : Fin n) :
    featureEnrich u x (Fin.castAdd m q) = x q := Fin.append_left _ _ _
@[simp, grind =] lemma featureEnrich_natAdd (x : Fin n → ℝ) (j : Fin m) :
    featureEnrich u x (Fin.natAdd n j) = u j x := Fin.append_right _ _ _
end

section
variable {n m : ℕ} (u : Fin m → unitCube n → ℝ)
/-- Feature enrichment map `[x, u₁(x), ..., u_m(x)]` on `unitCube n`. -/
def featureEnrichCube (x : unitCube n) : Fin (n + m) → ℝ :=
  Fin.append (fun q ↦ (x q : ℝ)) (fun j ↦ u j x)
lemma featureEnrichCube_def :
    featureEnrichCube u = fun x ↦ Fin.append (fun q ↦ (x q : ℝ)) (fun j ↦ u j x) := by rfl
@[simp, grind =] lemma featureEnrichCube_castAdd (x : unitCube n) (q : Fin n) :
    featureEnrichCube u x (Fin.castAdd m q) = (x q : ℝ) := Fin.append_left _ _ _
@[simp, grind =] lemma featureEnrichCube_natAdd (x : unitCube n) (j : Fin m) :
    featureEnrichCube u x (Fin.natAdd n j) = u j x := Fin.append_right _ _ _
end

section
variable {m : ℕ} (a : Fin m → ℝ)
/-- Frequency matrix `B ∈ ℝ^{m × 1}` for 1D Fourier enrichment frequencies `a : Fin m → ℝ`. -/
def fourierEnrichFreqMatrix : Matrix (Fin m) (Fin 1) ℝ := Matrix.of fun i _ ↦ a i
lemma fourierEnrichFreqMatrix_def : fourierEnrichFreqMatrix a = Matrix.of fun i _ ↦ a i := by rfl
@[simp, grind =] lemma fourierEnrichFreqMatrix_apply (i : Fin m) (j : Fin 1) :
    fourierEnrichFreqMatrix a i j = a i := by rfl
lemma fourierEnrichFreqMatrix_mulVec (x : ℝ) (i : Fin m) :
    ((fourierEnrichFreqMatrix a).mulVec (fun _ ↦ x)) i = a i * x := by
  simp [Matrix.mulVec, dotProduct]

/-- One-dimensional Fourier enrichment layer `[1, γ_B(x)]` (`§3.2`, `Eq. (eq:feature_enrich)`). -/
noncomputable def fourierEnrichLayer1D (x : ℝ) : Fin (2 * m + 1) → ℝ :=
  Fin.cons 1 (NeuralNetwork.fourierFeatureMap (fourierEnrichFreqMatrix a) (fun _ ↦ x))
lemma fourierEnrichLayer1D_def : fourierEnrichLayer1D a = fun x ↦
    Fin.cons 1 (NeuralNetwork.fourierFeatureMap (fourierEnrichFreqMatrix a) (fun _ ↦ x)) := by rfl
@[simp, grind =] lemma fourierEnrichLayer1D_zero (x : ℝ) : fourierEnrichLayer1D a x 0 = 1 :=
  Fin.cons_zero _ _
@[simp, grind =] lemma fourierEnrichLayer1D_succ (x : ℝ) (i : Fin (2 * m)) :
    fourierEnrichLayer1D a x i.succ =
      NeuralNetwork.fourierFeatureMap (fourierEnrichFreqMatrix a) (fun _ ↦ x) i :=
  Fin.cons_succ _ _ _
lemma fourierEnrichLayer1D_cos (x : ℝ) (i : Fin m) :
    fourierEnrichLayer1D a x ((Fin.castAdd m i).cast (Nat.two_mul m).symm).succ =
      Real.cos (a i * x) := by simp [fourierEnrichFreqMatrix_mulVec]
lemma fourierEnrichLayer1D_sin (x : ℝ) (i : Fin m) :
    fourierEnrichLayer1D a x ((i.addNat m).cast (Nat.two_mul m).symm).succ =
      Real.sin (a i * x) := by simp [fourierEnrichFreqMatrix_mulVec]
end

/-- Separable FEKAN (SPI-FEKAN) evaluation (`§3.2`, `App. F`). -/
def separableFekanEval {n m r : ℕ} (a : ℝ → ℝ) (S : NeuralNetwork.SeparableANN (n + m) r)
    (u : Fin m → (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ := S.eval a (featureEnrich u x)
lemma separableFekanEval_def {n m r : ℕ} (a : ℝ → ℝ)
    (S : NeuralNetwork.SeparableANN (n + m) r) (u : Fin m → (Fin n → ℝ) → ℝ) :
    separableFekanEval a S u = fun x ↦ S.eval a (featureEnrich u x) := by rfl
@[simp, grind =] lemma separableFekanEval_apply {n m r : ℕ} (a : ℝ → ℝ)
    (S : NeuralNetwork.SeparableANN (n + m) r) (u : Fin m → (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    separableFekanEval a S u x = S.eval a (featureEnrich u x) := by rfl

section PinnFekan
variable {ι_p ι_b Y : Type*} [Fintype ι_p] [Fintype ι_b] {n m : ℕ}
variable {W B : Type*} [SeminormedAddCommGroup W] [SeminormedAddCommGroup B]
variable (w_p w_b : ℝ) (D : ((Fin n → ℝ) → Y) → (Fin n → ℝ) → W) (f : (Fin n → ℝ) → W)
  (B_op : ((Fin n → ℝ) → Y) → (Fin n → ℝ) → B) (φ : (Fin n → ℝ) → B) (pts_p : ι_p → Fin n → ℝ)
  (pts_b : ι_b → Fin n → ℝ) (u : Fin m → (Fin n → ℝ) → ℝ) (net : (Fin (n + m) → ℝ) → Y)
/-- Physics-informed FEKAN (PI-FEKAN) collocation loss (`§3.2`, `App. D–E`). -/
noncomputable def pinnFekanLoss : ℝ :=
  NeuralNetwork.pinnLoss w_p w_b D f B_op φ pts_p pts_b (fun x ↦ net (featureEnrich u x))
lemma pinnFekanLoss_def : pinnFekanLoss w_p w_b D f B_op φ pts_p pts_b u net =
    NeuralNetwork.pinnLoss w_p w_b D f B_op φ pts_p pts_b (fun x ↦ net (featureEnrich u x)) := by
  rfl
end PinnFekan

/-! ### 2. Kolmogorov and FEKAN Superposition Forms (`Theorem 1`, `App. A`, `App. B.1`) -/

/-- Classical Kolmogorov superposition sum `∑ i : Fin K, φ i (∑ q : Fin n, ψ i q (x q))`. -/
def kanEval (n K : ℕ) (φ : Fin K → ℝ → ℝ) (ψ : Fin K → Fin n → ℝ → ℝ) (x : unitCube n) : ℝ :=
  ∑ i : Fin K, φ i (∑ q : Fin n, ψ i q (x q : ℝ))
lemma kanEval_def (n K : ℕ) (φ : Fin K → ℝ → ℝ) (ψ : Fin K → Fin n → ℝ → ℝ) :
    kanEval n K φ ψ = fun x ↦ ∑ i : Fin K, φ i (∑ q : Fin n, ψ i q (x q : ℝ)) := by rfl
@[simp, grind =] lemma kanEval_apply (n K : ℕ) (φ : Fin K → ℝ → ℝ) (ψ : Fin K → Fin n → ℝ → ℝ)
    (x : unitCube n) : kanEval n K φ ψ x = ∑ i : Fin K, φ i (∑ q : Fin n, ψ i q (x q : ℝ)) := by rfl

section
variable (n m K : ℕ) (u : Fin m → unitCube n → ℝ) (φ : Fin K → ℝ → ℝ)
  (ψ : Fin K → Fin (n + m) → ℝ → ℝ)
/-- Feature-enriched Kolmogorov superposition sum on `unitCube n`. -/
def fekanEval (x : unitCube n) : ℝ := ∑ i : Fin K, φ i
  ((∑ q : Fin n, ψ i (Fin.castAdd m q) (x q : ℝ)) + ∑ j : Fin m, ψ i (Fin.natAdd n j) (u j x))
lemma fekanEval_def : fekanEval n m K u φ ψ = fun x ↦ ∑ i : Fin K, φ i
  ((∑ q : Fin n, ψ i (Fin.castAdd m q) (x q : ℝ)) + ∑ j : Fin m, ψ i (Fin.natAdd n j) (u j x)) :=
  by rfl
@[simp, grind =] lemma fekanEval_apply (x : unitCube n) : fekanEval n m K u φ ψ x =
  ∑ i : Fin K, φ i ((∑ q : Fin n, ψ i (Fin.castAdd m q) (x q : ℝ)) +
    ∑ j : Fin m, ψ i (Fin.natAdd n j) (u j x)) := by rfl
end

/-- Literal classical Kolmogorov form (`App. B.1`) without outer-index dependence on `ψ`. -/
def literalKanEval (n K : ℕ) (φ : Fin K → ℝ → ℝ) (ψ : Fin n → ℝ → ℝ) (x : unitCube n) : ℝ :=
  ∑ i : Fin K, φ i (∑ q : Fin n, ψ q (x q : ℝ))
lemma literalKanEval_def (n K : ℕ) (φ : Fin K → ℝ → ℝ) (ψ : Fin n → ℝ → ℝ) :
    literalKanEval n K φ ψ = fun x ↦ ∑ i : Fin K, φ i (∑ q : Fin n, ψ q (x q : ℝ)) := by rfl
@[simp, grind =] lemma literalKanEval_apply (n K : ℕ) (φ : Fin K → ℝ → ℝ) (ψ : Fin n → ℝ → ℝ)
    (x : unitCube n) :
    literalKanEval n K φ ψ x = ∑ i : Fin K, φ i (∑ q : Fin n, ψ q (x q : ℝ)) := by rfl

section
variable (n m K : ℕ) (u : Fin m → unitCube n → ℝ) (φ : Fin K → ℝ → ℝ) (ψ : Fin (n + m) → ℝ → ℝ)
/-- Literal feature-enriched Kolmogorov form (`Theorem 1`, `App. B.1`). -/
def literalFekanEval (x : unitCube n) : ℝ := ∑ i : Fin K,
  φ i ((∑ q : Fin n, ψ (Fin.castAdd m q) (x q : ℝ)) + ∑ j : Fin m, ψ (Fin.natAdd n j) (u j x))
lemma literalFekanEval_def : literalFekanEval n m K u φ ψ = fun x ↦ ∑ i : Fin K, φ i
  ((∑ q : Fin n, ψ (Fin.castAdd m q) (x q : ℝ)) + ∑ j : Fin m, ψ (Fin.natAdd n j) (u j x)) := by
  rfl
@[simp, grind =] lemma literalFekanEval_apply (x : unitCube n) :
    literalFekanEval n m K u φ ψ x = ∑ i : Fin K, φ i
      ((∑ q : Fin n, ψ (Fin.castAdd m q) (x q : ℝ)) + ∑ j : Fin m, ψ (Fin.natAdd n j) (u j x)) :=
  by rfl
end

/-- Repaired Feature-Enriched Kolmogorov Superposition (`Theorem 1`). -/
def HasFekanKolmogorovRep {n m : ℕ} (f : unitCube n × (Fin m → ℝ) → ℝ)
    (u : Fin m → unitCube n → ℝ) : Prop := ∃ (φ : Fin (2 * (n + m) + 1) → C(ℝ, ℝ))
  (ψ : Fin (2 * (n + m) + 1) → Fin (n + m) → C(ℝ, ℝ)), ∀ x, f (x, fun j ↦ u j x) =
    fekanEval n m (2 * (n + m) + 1) u (fun i ↦ φ i) (fun i r ↦ ψ i r) x
lemma hasFekanKolmogorovRep_def {n m : ℕ} (f : unitCube n × (Fin m → ℝ) → ℝ)
    (u : Fin m → unitCube n → ℝ) : HasFekanKolmogorovRep f u ↔
      ∃ (φ : Fin (2 * (n + m) + 1) → C(ℝ, ℝ)) (ψ : Fin (2 * (n + m) + 1) → Fin (n + m) → C(ℝ, ℝ)),
        ∀ x, f (x, fun j ↦ u j x) =
          fekanEval n m (2 * (n + m) + 1) u (fun i ↦ φ i) (fun i r ↦ ψ i r) x := by rfl

/-- Literal Feature-Enriched Kolmogorov property (`Eq. (eq:kolmogorov-features-explicit)`). -/
def HasLiteralFekanRep {n m : ℕ} (f : unitCube n × (Fin m → ℝ) → ℝ)
    (u : Fin m → unitCube n → ℝ) : Prop :=
  ∃ (φ : Fin (2 * (n + m) + 1) → C(ℝ, ℝ)) (ψ : Fin (n + m) → C(ℝ, ℝ)), ∀ x,
    f (x, fun j ↦ u j x) =
      literalFekanEval n m (2 * (n + m) + 1) u (fun i ↦ φ i) (fun r ↦ ψ r) x
lemma hasLiteralFekanRep_def {n m : ℕ} (f : unitCube n × (Fin m → ℝ) → ℝ)
    (u : Fin m → unitCube n → ℝ) : HasLiteralFekanRep f u ↔
      ∃ (φ : Fin (2 * (n + m) + 1) → C(ℝ, ℝ)) (ψ : Fin (n + m) → C(ℝ, ℝ)), ∀ x,
        f (x, fun j ↦ u j x) =
          literalFekanEval n m (2 * (n + m) + 1) u (fun i ↦ φ i) (fun r ↦ ψ r) x := by rfl

/-! ### 3. Function Classes and Approximation Complexity (`App. B.1–B.2`) -/

/-- Continuous functions on `unitCube n` representable by `kanEval n K`. -/
def kanClass (n K : ℕ) : Set C(unitCube n, ℝ) := {F | ∃ (φ : Fin K → C(ℝ, ℝ))
  (ψ : Fin K → Fin n → C(ℝ, ℝ)), ∀ x, F x = kanEval n K (fun i ↦ φ i) (fun i q ↦ ψ i q) x}
lemma kanClass_def (n K : ℕ) : kanClass n K = {F | ∃ (φ : Fin K → C(ℝ, ℝ))
  (ψ : Fin K → Fin n → C(ℝ, ℝ)), ∀ x, F x = kanEval n K (fun i ↦ φ i) (fun i q ↦ ψ i q) x} := by rfl
lemma mem_kanClass_iff {n K : ℕ} {F : C(unitCube n, ℝ)} : F ∈ kanClass n K ↔ ∃ (φ : Fin K → C(ℝ, ℝ))
  (ψ : Fin K → Fin n → C(ℝ, ℝ)), ∀ x, F x = kanEval n K (fun i ↦ φ i) (fun i q ↦ ψ i q) x := by rfl

/-- Continuous functions on `unitCube n` representable by `fekanEval n m K u`. -/
def fekanClass {n m : ℕ} (u : Fin m → C(unitCube n, ℝ)) (K : ℕ) : Set C(unitCube n, ℝ) :=
  {F | ∃ (φ : Fin K → C(ℝ, ℝ)) (ψ : Fin K → Fin (n + m) → C(ℝ, ℝ)),
    ∀ x, F x = fekanEval n m K (fun j ↦ u j) (fun i ↦ φ i) (fun i r ↦ ψ i r) x}
lemma fekanClass_def {n m : ℕ} (u : Fin m → C(unitCube n, ℝ)) (K : ℕ) : fekanClass u K =
    {F | ∃ (φ : Fin K → C(ℝ, ℝ)) (ψ : Fin K → Fin (n + m) → C(ℝ, ℝ)),
      ∀ x, F x = fekanEval n m K (fun j ↦ u j) (fun i ↦ φ i) (fun i r ↦ ψ i r) x} := by rfl
lemma mem_fekanClass_iff {n m K : ℕ} {u : Fin m → C(unitCube n, ℝ)} {F : C(unitCube n, ℝ)} :
    F ∈ fekanClass u K ↔ ∃ (φ : Fin K → C(ℝ, ℝ)) (ψ : Fin K → Fin (n + m) → C(ℝ, ℝ)),
      ∀ x, F x = fekanEval n m K (fun j ↦ u j) (fun i ↦ φ i) (fun i r ↦ ψ i r) x := by rfl

/-- Continuous functions on `unitCube n` representable by `literalKanEval n K` (`App. B.1`). -/
def literalKanClass (n K : ℕ) : Set C(unitCube n, ℝ) := {F | ∃ (φ : Fin K → C(ℝ, ℝ))
  (ψ : Fin n → C(ℝ, ℝ)), ∀ x, F x = literalKanEval n K (fun i ↦ φ i) (fun q ↦ ψ q) x}
lemma literalKanClass_def (n K : ℕ) : literalKanClass n K = {F | ∃ (φ : Fin K → C(ℝ, ℝ))
  (ψ : Fin n → C(ℝ, ℝ)), ∀ x, F x = literalKanEval n K (fun i ↦ φ i) (fun q ↦ ψ q) x} := by rfl
lemma mem_literalKanClass_iff {n K : ℕ} {F : C(unitCube n, ℝ)} : F ∈ literalKanClass n K ↔
  ∃ (φ : Fin K → C(ℝ, ℝ)) (ψ : Fin n → C(ℝ, ℝ)),
    ∀ x, F x = literalKanEval n K (fun i ↦ φ i) (fun q ↦ ψ q) x := by rfl

/-- Continuous functions on `unitCube n` in `literalFekanEval n m K u` form (`App. B.1`). -/
def literalFekanClass {n m : ℕ} (u : Fin m → C(unitCube n, ℝ)) (K : ℕ) : Set C(unitCube n, ℝ) :=
  {F | ∃ (φ : Fin K → C(ℝ, ℝ)) (ψ : Fin (n + m) → C(ℝ, ℝ)),
    ∀ x, F x = literalFekanEval n m K (fun j ↦ u j) (fun i ↦ φ i) (fun r ↦ ψ r) x}
lemma literalFekanClass_def {n m : ℕ} (u : Fin m → C(unitCube n, ℝ)) (K : ℕ) :
    literalFekanClass u K = {F | ∃ (φ : Fin K → C(ℝ, ℝ)) (ψ : Fin (n + m) → C(ℝ, ℝ)),
      ∀ x, F x = literalFekanEval n m K (fun j ↦ u j) (fun i ↦ φ i) (fun r ↦ ψ r) x} := by rfl
lemma mem_literalFekanClass_iff {n m K : ℕ} {u : Fin m → C(unitCube n, ℝ)}
    {F : C(unitCube n, ℝ)} : F ∈ literalFekanClass u K ↔
      ∃ (φ : Fin K → C(ℝ, ℝ)) (ψ : Fin (n + m) → C(ℝ, ℝ)),
        ∀ x, F x = literalFekanEval n m K (fun j ↦ u j) (fun i ↦ φ i) (fun r ↦ ψ r) x := by rfl

/-- Union family `⋃ K, literalKanClass n K` (`\mathcal{R}_n` in `App. B.1`). -/
def literalKanFamily (n : ℕ) : Set C(unitCube n, ℝ) := ⋃ K : ℕ, literalKanClass n K
lemma literalKanFamily_def (n : ℕ) : literalKanFamily n = ⋃ K : ℕ, literalKanClass n K := by rfl
lemma mem_literalKanFamily_iff {n : ℕ} {F : C(unitCube n, ℝ)} :
    F ∈ literalKanFamily n ↔ ∃ K : ℕ, F ∈ literalKanClass n K := Set.mem_iUnion

/-- Union family `⋃ K, literalFekanClass u K` (`\mathcal{R}_{n,m}` in `App. B.1`). -/
def literalFekanFamily {n m : ℕ} (u : Fin m → C(unitCube n, ℝ)) : Set C(unitCube n, ℝ) :=
  ⋃ K : ℕ, literalFekanClass u K
lemma literalFekanFamily_def {n m : ℕ} (u : Fin m → C(unitCube n, ℝ)) :
    literalFekanFamily u = ⋃ K : ℕ, literalFekanClass u K := by rfl
lemma mem_literalFekanFamily_iff {n m : ℕ} {u : Fin m → C(unitCube n, ℝ)} {F : C(unitCube n, ℝ)} :
    F ∈ literalFekanFamily u ↔ ∃ K : ℕ, F ∈ literalFekanClass u K := Set.mem_iUnion

/-- Classical Kolmogorov approximation complexity `Comp_n(F, ε)` in `ℕ∞` (`App. B.2`). -/
noncomputable def kanApproxComplexity (n : ℕ) (F : C(unitCube n, ℝ)) (ε : ℝ) : ℕ∞ :=
  sInf {K : ℕ∞ | ∃ k : ℕ, (k : ℕ∞) = K ∧ ∃ G ∈ kanClass n k, ‖F - G‖ ≤ ε}
lemma kanApproxComplexity_def (n : ℕ) (F : C(unitCube n, ℝ)) (ε : ℝ) : kanApproxComplexity n F ε =
    sInf {K : ℕ∞ | ∃ k : ℕ, (k : ℕ∞) = K ∧ ∃ G ∈ kanClass n k, ‖F - G‖ ≤ ε} := by rfl

/-- Feature-enriched Kolmogorov approximation complexity `Comp_{n,m}(u, F, ε)` (`App. B.2`). -/
noncomputable def fekanApproxComplexity {n m : ℕ} (u : Fin m → C(unitCube n, ℝ))
    (F : C(unitCube n, ℝ)) (ε : ℝ) : ℕ∞ :=
  sInf {K : ℕ∞ | ∃ k : ℕ, (k : ℕ∞) = K ∧ ∃ G ∈ fekanClass u k, ‖F - G‖ ≤ ε}
lemma fekanApproxComplexity_def {n m : ℕ} (u : Fin m → C(unitCube n, ℝ))
    (F : C(unitCube n, ℝ)) (ε : ℝ) : fekanApproxComplexity u F ε =
      sInf {K : ℕ∞ | ∃ k : ℕ, (k : ℕ∞) = K ∧ ∃ G ∈ fekanClass u k, ‖F - G‖ ≤ ε} := by rfl

/-- Literal classical Kolmogorov approximation complexity in `ℕ∞` (`App. B.2`). -/
noncomputable def literalKanApproxComplexity (n : ℕ) (F : C(unitCube n, ℝ)) (ε : ℝ) : ℕ∞ :=
  sInf {K : ℕ∞ | ∃ k : ℕ, (k : ℕ∞) = K ∧ ∃ G ∈ literalKanClass n k, ‖F - G‖ ≤ ε}
lemma literalKanApproxComplexity_def (n : ℕ) (F : C(unitCube n, ℝ)) (ε : ℝ) :
    literalKanApproxComplexity n F ε =
      sInf {K : ℕ∞ | ∃ k : ℕ, (k : ℕ∞) = K ∧ ∃ G ∈ literalKanClass n k, ‖F - G‖ ≤ ε} := by rfl

/-- Literal FEKAN approximation complexity in `ℕ∞` (`App. B.2`). -/
noncomputable def literalFekanApproxComplexity {n m : ℕ} (u : Fin m → C(unitCube n, ℝ))
    (F : C(unitCube n, ℝ)) (ε : ℝ) : ℕ∞ :=
  sInf {K : ℕ∞ | ∃ k : ℕ, (k : ℕ∞) = K ∧ ∃ G ∈ literalFekanClass u k, ‖F - G‖ ≤ ε}
lemma literalFekanApproxComplexity_def {n m : ℕ} (u : Fin m → C(unitCube n, ℝ))
    (F : C(unitCube n, ℝ)) (ε : ℝ) : literalFekanApproxComplexity u F ε = sInf
      {K : ℕ∞ | ∃ k : ℕ, (k : ℕ∞) = K ∧ ∃ G ∈ literalFekanClass u k, ‖F - G‖ ≤ ε} := by rfl

/-! ### 4. Feature Augmentation Classes for Rademacher Complexity (`Theorem 3`, `App. B.6`) -/

section
variable {α β : Type*}
/-- Lift of a function class `ℱ : Set (α → ℝ)` to `α × β`. -/
def baseLift (ℱ : Set (α → ℝ)) : Set (α × β → ℝ) := {f | ∃ g ∈ ℱ, f = fun p ↦ g p.1}
lemma baseLift_def (ℱ : Set (α → ℝ)) :
    baseLift (β := β) ℱ = {f | ∃ g ∈ ℱ, f = fun p ↦ g p.1} := by rfl
@[simp, grind =] theorem mem_baseLift_iff {ℱ : Set (α → ℝ)} {f : α × β → ℝ} :
    f ∈ baseLift ℱ ↔ ∃ g ∈ ℱ, f = fun p ↦ g p.1 := by rfl
/-- Construction of a member of `baseLift ℱ` from `g ∈ ℱ`. -/
theorem mem_baseLift_of_mem {ℱ : Set (α → ℝ)} {g : α → ℝ} (hg : g ∈ ℱ) :
    (fun p : α × β ↦ g p.1) ∈ baseLift ℱ := ⟨g, hg, rfl⟩

/-- Additive feature-augmented class `{g(x) + h(x') | g ∈ ℱ, h ∈ ℋ}` (`Theorem 3`, `App. B.6`). -/
def augmentedClass (ℱ : Set (α → ℝ)) (ℋ : Set (β → ℝ)) : Set (α × β → ℝ) :=
  {f | ∃ g ∈ ℱ, ∃ h ∈ ℋ, f = fun p ↦ g p.1 + h p.2}
lemma augmentedClass_def (ℱ : Set (α → ℝ)) (ℋ : Set (β → ℝ)) :
    augmentedClass ℱ ℋ = {f | ∃ g ∈ ℱ, ∃ h ∈ ℋ, f = fun p ↦ g p.1 + h p.2} := by rfl
@[simp, grind =] theorem mem_augmentedClass_iff {ℱ : Set (α → ℝ)} {ℋ : Set (β → ℝ)}
    {f : α × β → ℝ} : f ∈ augmentedClass ℱ ℋ ↔ ∃ g ∈ ℱ, ∃ h ∈ ℋ, f = fun p ↦ g p.1 + h p.2 := by rfl
/-- Construction of a member of `augmentedClass ℱ ℋ` from `g ∈ ℱ` and `h ∈ ℋ`. -/
theorem mem_augmentedClass_of_mem {ℱ : Set (α → ℝ)} {ℋ : Set (β → ℝ)} {g : α → ℝ} {h : β → ℝ}
    (hg : g ∈ ℱ) (hh : h ∈ ℋ) : (fun p : α × β ↦ g p.1 + h p.2) ∈ augmentedClass ℱ ℋ :=
  ⟨g, hg, h, hh, rfl⟩
/-- Inclusion `baseLift ℱ ⊆ augmentedClass ℱ ℋ` when `(0 : β → ℝ) ∈ ℋ`. -/
theorem baseLift_subset_augmentedClass {ℱ : Set (α → ℝ)} {ℋ : Set (β → ℝ)} (h0 : (0 : β → ℝ) ∈ ℋ) :
    baseLift ℱ ⊆ augmentedClass ℱ ℋ := by
  rintro _ ⟨g, hg, rfl⟩; exact ⟨g, hg, 0, h0, funext fun _ ↦ (add_zero _).symm⟩
end

end Papers.arxiv_2602_16530
