module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcin Łoś, Tomasz Służalec, Paweł Maczuga,
   Askold Vilkha, Carlos Uriarte, Maciej Paszyński, "Collocation-based Robust Variational
   Physics-Informed Neural Networks (CRVPINN)", arXiv:2401.02300 (v1),
   https://arxiv.org/abs/2401.02300. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_02300.Grid
public import Papers.arxiv_2401_02300.DiscreteCalculus

import Mathlib.Tactic

/-!
# Discrete Stokes Function Spaces, First-Order Operator, and Graph Inner Product

This module formalizes the discrete Stokes function spaces, first-order operator, adjoint, IBP, and
graph inner product of *Collocation-based Robust Variational Physics-Informed Neural Networks
(CRVPINN)* (`arXiv:2401.02300v1`, `main.tex` lines 1045–1125 and 1346–1364) under standard Lean
axioms (manufactured Stokes PDE solution lives in `StokesManufactured.lean`, and block Gram
matrices and positive definiteness live in `StokesBlocks.lean`):

1. **Discrete Stokes function spaces** (`main.tex:1053–1090, 1346–1364`): boundary predicates
   `isSigma1Bdry`, `isSigma2Bdry`, `isPressureBdry`, submodules `dsigma1Submodule`,
   `dsigma2Submodule`, `dpTildeSubmodule`, `dpSubmodule`, ambient raw space `StokesRaw`, discrete
   Stokes space `StokesTilde`, zero-mean subspace `stokesUSubmodule`, Kronecker delta basis
   `stokesTildeBasis`, and dimension formulas `finrank_stokesTilde` and `finrank_stokesUSubmodule`.
2. **Discrete first-order operator, adjoint, and IBP** (`main.tex:1045–1125`): `stokesOp`,
   `stokesAdjointOp`, `stokesBilin`, `stokesBilin_eq_expanded`, `stokesBilin_eq_adjoint`,
   `stokesL2Inner`, `stokesL2Norm`, `stokesGraphInner`, `stokesGraphNorm`, and
   `stokesGraphInner_eq_expanded`.
-/

namespace Papers.arxiv_2401_02300

open scoped BigOperators

public section

/-! ### 1. Discrete Stokes Function Spaces and Kronecker Delta Basis -/

/-- Boundary predicate for `Γ_σ^1 = {(0, jh) : 0 ≤ j ≤ N}` (`main.tex:1070`). -/
def isSigma1Bdry (N : ℕ) (p : GridPt N) : Prop := p.1.1 = 0

@[simp] lemma isSigma1Bdry_iff (N : ℕ) (p : GridPt N) : isSigma1Bdry N p ↔ p.1.1 = 0 := by rfl

instance instDecidablePredIsSigma1Bdry (N : ℕ) : DecidablePred (isSigma1Bdry N) :=
  fun p ↦ decidable_of_iff (p.1.1 = 0) (isSigma1Bdry_iff N p).symm

/-- Boundary predicate for `Γ_σ^2 = {(ih, 0) : 0 ≤ i ≤ N}` (`main.tex:1072`). -/
def isSigma2Bdry (N : ℕ) (p : GridPt N) : Prop := p.2.1 = 0

@[simp] lemma isSigma2Bdry_iff (N : ℕ) (p : GridPt N) : isSigma2Bdry N p ↔ p.2.1 = 0 := by rfl

instance instDecidablePredIsSigma2Bdry (N : ℕ) : DecidablePred (isSigma2Bdry N) :=
  fun p ↦ decidable_of_iff (p.2.1 = 0) (isSigma2Bdry_iff N p).symm

/-- Pressure boundary predicate for `Γ_p = Γ_σ^1 ∪ Γ_σ^2 ∪ {(1, 1)}` (`main.tex:1066–1068`). -/
def isPressureBdry (N : ℕ) (p : GridPt N) : Prop :=
  p.1.1 = 0 ∨ p.2.1 = 0 ∨ (p.1.1 = N ∧ p.2.1 = N)

@[simp]
lemma isPressureBdry_iff (N : ℕ) (p : GridPt N) :
    isPressureBdry N p ↔ p.1.1 = 0 ∨ p.2.1 = 0 ∨ (p.1.1 = N ∧ p.2.1 = N) := by rfl

instance instDecidablePredIsPressureBdry (N : ℕ) : DecidablePred (isPressureBdry N) :=
  fun p ↦ decidable_of_iff (p.1.1 = 0 ∨ p.2.1 = 0 ∨ (p.1.1 = N ∧ p.2.1 = N))
    (isPressureBdry_iff N p).symm

/-- Submodule of `Dh N` vanishing on `Γ_σ^1`. -/
def dsigma1Submodule (N : ℕ) : Submodule ℝ (Dh N) where
  carrier := {u : Dh N | ∀ p : GridPt N, isSigma1Bdry N p → u p = 0}
  zero_mem' _ _ := rfl
  add_mem' hu hv p hp := by simp [hu p hp, hv p hp]
  smul_mem' c u hu p hp := by simp [hu p hp]

@[simp]
lemma mem_dsigma1Submodule_iff {N : ℕ} {u : Dh N} :
    u ∈ dsigma1Submodule N ↔ ∀ p : GridPt N, isSigma1Bdry N p → u p = 0 := by rfl

/-- Submodule of `Dh N` vanishing on `Γ_σ^2`. -/
def dsigma2Submodule (N : ℕ) : Submodule ℝ (Dh N) where
  carrier := {u : Dh N | ∀ p : GridPt N, isSigma2Bdry N p → u p = 0}
  zero_mem' _ _ := rfl
  add_mem' hu hv p hp := by simp [hu p hp, hv p hp]
  smul_mem' c u hu p hp := by simp [hu p hp]

@[simp]
lemma mem_dsigma2Submodule_iff {N : ℕ} {u : Dh N} :
    u ∈ dsigma2Submodule N ↔ ∀ p : GridPt N, isSigma2Bdry N p → u p = 0 := by rfl

/-- Submodule `D̃^p_h` of `Dh N` vanishing on `Γ_p` (`main.tex:1350`). -/
def dpTildeSubmodule (N : ℕ) : Submodule ℝ (Dh N) where
  carrier := {p : Dh N | ∀ q : GridPt N, isPressureBdry N q → p q = 0}
  zero_mem' _ _ := rfl
  add_mem' hu hv q hq := by simp [hu q hq, hv q hq]
  smul_mem' c u hu q hq := by simp [hu q hq]

@[simp]
lemma mem_dpTildeSubmodule_iff {N : ℕ} {p : Dh N} :
    p ∈ dpTildeSubmodule N ↔ ∀ q : GridPt N, isPressureBdry N q → p q = 0 := by rfl

/-- Constant grid function in `Dh N`. -/
def constDh (N : ℕ) (c : ℝ) : Dh N := ⟨fun _ ↦ c⟩

theorem constDh_def (N : ℕ) (c : ℝ) : constDh N c = ⟨fun _ ↦ c⟩ := by rfl

@[simp] lemma constDh_apply (N : ℕ) (c : ℝ) (p : GridPt N) : constDh N c p = c := by rfl

/-- Zero-mean pressure subspace `D^p_h = {p ∈ D̃^p_h : (p, 1)_h = 0}` (`main.tex:1057`). -/
def dpSubmodule (N : ℕ) : Submodule ℝ (Dh N) where
  carrier := {p : Dh N | p ∈ dpTildeSubmodule N ∧ l2Inner N p (constDh N 1) = 0}
  zero_mem' := ⟨(dpTildeSubmodule N).zero_mem, l2Inner_zero_left N _⟩
  add_mem' hu hv := ⟨(dpTildeSubmodule N).add_mem hu.1 hv.1, by
    rw [l2Inner_add_left, hu.2, hv.2, add_zero]⟩
  smul_mem' c u hu := ⟨(dpTildeSubmodule N).smul_mem c hu.1, by
    rw [l2Inner_smul_left, hu.2, mul_zero]⟩

@[simp]
lemma mem_dpSubmodule_iff {N : ℕ} {p : Dh N} :
    p ∈ dpSubmodule N ↔ p ∈ dpTildeSubmodule N ∧ l2Inner N p (constDh N 1) = 0 := by rfl

/-- Ambient unconstrained tuple `(σ₁₁, σ₁₂, σ₂₁, σ₂₂, u₁, u₂, p)` in `Dh N ^ 7`. -/
@[ext]
structure StokesRaw (N : ℕ) where
  /-- Stress component `σ₁₁`. -/ s11 : Dh N
  /-- Stress component `σ₁₂`. -/ s12 : Dh N
  /-- Stress component `σ₂₁`. -/ s21 : Dh N
  /-- Stress component `σ₂₂`. -/ s22 : Dh N
  /-- Velocity component `u₁`. -/ u1 : Dh N
  /-- Velocity component `u₂`. -/ u2 : Dh N
  /-- Pressure `p`. -/ p : Dh N

namespace StokesRaw

variable {N : ℕ}

noncomputable instance instZero : Zero (StokesRaw N) := ⟨⟨0, 0, 0, 0, 0, 0, 0⟩⟩
noncomputable instance instAdd : Add (StokesRaw N) :=
  ⟨fun u v ↦ ⟨u.s11 + v.s11, u.s12 + v.s12, u.s21 + v.s21, u.s22 + v.s22,
    u.u1 + v.u1, u.u2 + v.u2, u.p + v.p⟩⟩
noncomputable instance instNeg : Neg (StokesRaw N) :=
  ⟨fun u ↦ ⟨-u.s11, -u.s12, -u.s21, -u.s22, -u.u1, -u.u2, -u.p⟩⟩
noncomputable instance instSub : Sub (StokesRaw N) :=
  ⟨fun u v ↦ ⟨u.s11 - v.s11, u.s12 - v.s12, u.s21 - v.s21, u.s22 - v.s22,
    u.u1 - v.u1, u.u2 - v.u2, u.p - v.p⟩⟩
noncomputable instance instSMulNat : SMul ℕ (StokesRaw N) :=
  ⟨fun n u ↦ ⟨n • u.s11, n • u.s12, n • u.s21, n • u.s22, n • u.u1, n • u.u2, n • u.p⟩⟩
noncomputable instance instSMulInt : SMul ℤ (StokesRaw N) :=
  ⟨fun n u ↦ ⟨n • u.s11, n • u.s12, n • u.s21, n • u.s22, n • u.u1, n • u.u2, n • u.p⟩⟩
noncomputable instance instSMulReal : SMul ℝ (StokesRaw N) :=
  ⟨fun r u ↦ ⟨r • u.s11, r • u.s12, r • u.s21, r • u.s22, r • u.u1, r • u.u2, r • u.p⟩⟩

@[simp] theorem zero_s11 : (0 : StokesRaw N).s11 = 0 := by rfl
@[simp] theorem zero_s12 : (0 : StokesRaw N).s12 = 0 := by rfl
@[simp] theorem zero_s21 : (0 : StokesRaw N).s21 = 0 := by rfl
@[simp] theorem zero_s22 : (0 : StokesRaw N).s22 = 0 := by rfl
@[simp] theorem zero_u1 : (0 : StokesRaw N).u1 = 0 := by rfl
@[simp] theorem zero_u2 : (0 : StokesRaw N).u2 = 0 := by rfl
@[simp] theorem zero_p : (0 : StokesRaw N).p = 0 := by rfl
@[simp] theorem add_s11 (u v : StokesRaw N) : (u + v).s11 = u.s11 + v.s11 := by rfl
@[simp] theorem add_s12 (u v : StokesRaw N) : (u + v).s12 = u.s12 + v.s12 := by rfl
@[simp] theorem add_s21 (u v : StokesRaw N) : (u + v).s21 = u.s21 + v.s21 := by rfl
@[simp] theorem add_s22 (u v : StokesRaw N) : (u + v).s22 = u.s22 + v.s22 := by rfl
@[simp] theorem add_u1 (u v : StokesRaw N) : (u + v).u1 = u.u1 + v.u1 := by rfl
@[simp] theorem add_u2 (u v : StokesRaw N) : (u + v).u2 = u.u2 + v.u2 := by rfl
@[simp] theorem add_p (u v : StokesRaw N) : (u + v).p = u.p + v.p := by rfl
@[simp] theorem smul_s11 (r : ℝ) (u : StokesRaw N) : (r • u).s11 = r • u.s11 := by rfl
@[simp] theorem smul_s12 (r : ℝ) (u : StokesRaw N) : (r • u).s12 = r • u.s12 := by rfl
@[simp] theorem smul_s21 (r : ℝ) (u : StokesRaw N) : (r • u).s21 = r • u.s21 := by rfl
@[simp] theorem smul_s22 (r : ℝ) (u : StokesRaw N) : (r • u).s22 = r • u.s22 := by rfl
@[simp] theorem smul_u1 (r : ℝ) (u : StokesRaw N) : (r • u).u1 = r • u.u1 := by rfl
@[simp] theorem smul_u2 (r : ℝ) (u : StokesRaw N) : (r • u).u2 = r • u.u2 := by rfl
@[simp] theorem smul_p (r : ℝ) (u : StokesRaw N) : (r • u).p = r • u.p := by rfl

noncomputable instance instAddCommGroup : AddCommGroup (StokesRaw N) :=
  Function.Injective.addCommGroup
    (fun u : StokesRaw N ↦ (u.s11, u.s12, u.s21, u.s22, u.u1, u.u2, u.p))
    (fun a b h ↦ by
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨h1, h2, h3, h4, h5, h6, h7⟩
      exact StokesRaw.ext h1 h2 h3 h4 h5 h6 h7)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

noncomputable instance instModule : Module ℝ (StokesRaw N) :=
  Function.Injective.module ℝ
    (AddMonoidHom.mk' (fun u : StokesRaw N ↦
      (u.s11, u.s12, u.s21, u.s22, u.u1, u.u2, u.p)) fun _ _ ↦ rfl)
    (fun a b h ↦ by
      change (a.s11, a.s12, a.s21, a.s22, a.u1, a.u2, a.p) =
        (b.s11, b.s12, b.s21, b.s22, b.u1, b.u2, b.p) at h
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨h1, h2, h3, h4, h5, h6, h7⟩
      exact StokesRaw.ext h1 h2 h3 h4 h5 h6 h7)
    (fun _ _ ↦ rfl)

end StokesRaw

/-- Product `L^2_h` inner product on `StokesRaw N`. -/
noncomputable def stokesRawL2Inner (N : ℕ) (u v : StokesRaw N) : ℝ :=
  l2Inner N u.s11 v.s11 + l2Inner N u.s12 v.s12 + l2Inner N u.s21 v.s21 +
    l2Inner N u.s22 v.s22 + l2Inner N u.u1 v.u1 + l2Inner N u.u2 v.u2 + l2Inner N u.p v.p

theorem stokesRawL2Inner_def (N : ℕ) (u v : StokesRaw N) :
    stokesRawL2Inner N u v =
      l2Inner N u.s11 v.s11 + l2Inner N u.s12 v.s12 + l2Inner N u.s21 v.s21 +
        l2Inner N u.s22 v.s22 + l2Inner N u.u1 v.u1 + l2Inner N u.u2 v.u2 +
        l2Inner N u.p v.p := by rfl

/-- Induced product `L^2_h` norm on `StokesRaw N`. -/
noncomputable def stokesRawL2Norm (N : ℕ) (u : StokesRaw N) : ℝ :=
  Real.sqrt (stokesRawL2Inner N u u)

theorem stokesRawL2Norm_def (N : ℕ) (u : StokesRaw N) :
    stokesRawL2Norm N u = Real.sqrt (stokesRawL2Inner N u u) := by rfl

lemma stokesRawL2Inner_comm (N : ℕ) (u v : StokesRaw N) :
    stokesRawL2Inner N u v = stokesRawL2Inner N v u := by
  simp only [stokesRawL2Inner_def, l2Inner_comm]

@[simp]
lemma stokesRawL2Inner_zero_left (N : ℕ) (v : StokesRaw N) : stokesRawL2Inner N 0 v = 0 := by
  simp [stokesRawL2Inner_def]

@[simp]
lemma stokesRawL2Inner_zero_right (N : ℕ) (u : StokesRaw N) : stokesRawL2Inner N u 0 = 0 := by
  simp [stokesRawL2Inner_def]

lemma stokesRawL2Inner_add_left (N : ℕ) (u₁ u₂ v : StokesRaw N) :
    stokesRawL2Inner N (u₁ + u₂) v = stokesRawL2Inner N u₁ v + stokesRawL2Inner N u₂ v := by
  simp only [stokesRawL2Inner_def, StokesRaw.add_s11, StokesRaw.add_s12, StokesRaw.add_s21,
    StokesRaw.add_s22, StokesRaw.add_u1, StokesRaw.add_u2, StokesRaw.add_p, l2Inner_add_left]
  ring

lemma stokesRawL2Inner_add_right (N : ℕ) (u v₁ v₂ : StokesRaw N) :
    stokesRawL2Inner N u (v₁ + v₂) = stokesRawL2Inner N u v₁ + stokesRawL2Inner N u v₂ := by
  rw [stokesRawL2Inner_comm, stokesRawL2Inner_add_left, stokesRawL2Inner_comm N v₁,
    stokesRawL2Inner_comm N v₂]

lemma stokesRawL2Inner_smul_left (N : ℕ) (c : ℝ) (u v : StokesRaw N) :
    stokesRawL2Inner N (c • u) v = c * stokesRawL2Inner N u v := by
  simp only [stokesRawL2Inner_def, StokesRaw.smul_s11, StokesRaw.smul_s12, StokesRaw.smul_s21,
    StokesRaw.smul_s22, StokesRaw.smul_u1, StokesRaw.smul_u2, StokesRaw.smul_p, l2Inner_smul_left]
  ring

lemma stokesRawL2Inner_smul_right (N : ℕ) (c : ℝ) (u v : StokesRaw N) :
    stokesRawL2Inner N u (c • v) = c * stokesRawL2Inner N u v := by
  rw [stokesRawL2Inner_comm, stokesRawL2Inner_smul_left, stokesRawL2Inner_comm]

lemma stokesRawL2Inner_sum_left {ι : Type*} (N : ℕ) (s : Finset ι) (f : ι → StokesRaw N)
    (v : StokesRaw N) :
    stokesRawL2Inner N (∑ i ∈ s, f i) v = ∑ i ∈ s, stokesRawL2Inner N (f i) v := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, stokesRawL2Inner_add_left, Finset.sum_insert ha, ih]

lemma stokesRawL2Inner_sum_right {ι : Type*} (N : ℕ) (u : StokesRaw N) (s : Finset ι)
    (g : ι → StokesRaw N) :
    stokesRawL2Inner N u (∑ j ∈ s, g j) = ∑ j ∈ s, stokesRawL2Inner N u (g j) := by
  simp_rw [stokesRawL2Inner_comm N u, stokesRawL2Inner_sum_left]

lemma stokesRawL2Inner_self_nonneg (N : ℕ) (u : StokesRaw N) : 0 ≤ stokesRawL2Inner N u u := by
  simp only [stokesRawL2Inner_def]
  linarith [l2Inner_self_nonneg N u.s11, l2Inner_self_nonneg N u.s12,
    l2Inner_self_nonneg N u.s21, l2Inner_self_nonneg N u.s22,
    l2Inner_self_nonneg N u.u1, l2Inner_self_nonneg N u.u2, l2Inner_self_nonneg N u.p]

private lemma l2Inner_self_eq_zero_iff {N : ℕ} [NeZero N] (w : Dh N) :
    l2Inner N w w = 0 ↔ w = 0 := by
  refine ⟨fun hw ↦ ?_, fun h ↦ h ▸ l2Inner_zero_left N 0⟩
  rw [l2Inner_def, mul_eq_zero] at hw
  rcases hw with h0 | hsum
  · exact absurd h0 (stepSize_sq_pos N).ne'
  · ext p
    exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦
      mul_self_nonneg (w q)).mp hsum p (Finset.mem_univ p))

lemma stokesRawL2Inner_self_eq_zero_iff {N : ℕ} [NeZero N] (u : StokesRaw N) :
    stokesRawL2Inner N u u = 0 ↔ u = 0 := by
  refine ⟨fun hu ↦ ?_, fun h ↦ h ▸ stokesRawL2Inner_zero_left N 0⟩
  have h1 := l2Inner_self_nonneg N u.s11; have h2 := l2Inner_self_nonneg N u.s12
  have h3 := l2Inner_self_nonneg N u.s21; have h4 := l2Inner_self_nonneg N u.s22
  have h5 := l2Inner_self_nonneg N u.u1; have h6 := l2Inner_self_nonneg N u.u2
  have h7 := l2Inner_self_nonneg N u.p
  rw [stokesRawL2Inner_def] at hu
  exact StokesRaw.ext
    ((l2Inner_self_eq_zero_iff u.s11).mp (by linarith))
    ((l2Inner_self_eq_zero_iff u.s12).mp (by linarith))
    ((l2Inner_self_eq_zero_iff u.s21).mp (by linarith))
    ((l2Inner_self_eq_zero_iff u.s22).mp (by linarith))
    ((l2Inner_self_eq_zero_iff u.u1).mp (by linarith))
    ((l2Inner_self_eq_zero_iff u.u2).mp (by linarith))
    ((l2Inner_self_eq_zero_iff u.p).mp (by linarith))

/-- Extended discrete Stokes space `Ũ = D_h^σ × D_{0,h}^2 × D̃^p_h` (`main.tex:1347`). -/
@[ext]
structure StokesTilde (N : ℕ) where
  /-- Stress component `σ₁₁ ∈ D_h^{σ,1}`. -/ s11 : Dh N
  /-- Stress component `σ₁₂ ∈ D_h^{σ,2}`. -/ s12 : Dh N
  /-- Stress component `σ₂₁ ∈ D_h^{σ,1}`. -/ s21 : Dh N
  /-- Stress component `σ₂₂ ∈ D_h^{σ,2}`. -/ s22 : Dh N
  /-- Velocity component `u₁ ∈ D_{0,h}`. -/ u1 : D0h N
  /-- Velocity component `u₂ ∈ D_{0,h}`. -/ u2 : D0h N
  /-- Pressure `p ∈ D̃^p_h`. -/ p : Dh N
  /-- Boundary vanishing `σ₁₁|_{Γ_σ^1} = 0`. -/ s11_mem : s11 ∈ dsigma1Submodule N
  /-- Boundary vanishing `σ₁₂|_{Γ_σ^2} = 0`. -/ s12_mem : s12 ∈ dsigma2Submodule N
  /-- Boundary vanishing `σ₂₁|_{Γ_σ^1} = 0`. -/ s21_mem : s21 ∈ dsigma1Submodule N
  /-- Boundary vanishing `σ₂₂|_{Γ_σ^2} = 0`. -/ s22_mem : s22 ∈ dsigma2Submodule N
  /-- Boundary vanishing `p|_{Γ_p} = 0`. -/ p_mem : p ∈ dpTildeSubmodule N

namespace StokesTilde

variable {N : ℕ}

noncomputable instance instZero : Zero (StokesTilde N) :=
  ⟨⟨0, 0, 0, 0, 0, 0, 0, (dsigma1Submodule N).zero_mem, (dsigma2Submodule N).zero_mem,
    (dsigma1Submodule N).zero_mem, (dsigma2Submodule N).zero_mem, (dpTildeSubmodule N).zero_mem⟩⟩

noncomputable instance instAdd : Add (StokesTilde N) :=
  ⟨fun u v ↦ ⟨u.s11 + v.s11, u.s12 + v.s12, u.s21 + v.s21, u.s22 + v.s22,
    u.u1 + v.u1, u.u2 + v.u2, u.p + v.p,
    (dsigma1Submodule N).add_mem u.s11_mem v.s11_mem,
    (dsigma2Submodule N).add_mem u.s12_mem v.s12_mem,
    (dsigma1Submodule N).add_mem u.s21_mem v.s21_mem,
    (dsigma2Submodule N).add_mem u.s22_mem v.s22_mem,
    (dpTildeSubmodule N).add_mem u.p_mem v.p_mem⟩⟩

noncomputable instance instNeg : Neg (StokesTilde N) :=
  ⟨fun u ↦ ⟨-u.s11, -u.s12, -u.s21, -u.s22, -u.u1, -u.u2, -u.p,
    (dsigma1Submodule N).neg_mem u.s11_mem, (dsigma2Submodule N).neg_mem u.s12_mem,
    (dsigma1Submodule N).neg_mem u.s21_mem, (dsigma2Submodule N).neg_mem u.s22_mem,
    (dpTildeSubmodule N).neg_mem u.p_mem⟩⟩

noncomputable instance instSub : Sub (StokesTilde N) :=
  ⟨fun u v ↦ ⟨u.s11 - v.s11, u.s12 - v.s12, u.s21 - v.s21, u.s22 - v.s22,
    u.u1 - v.u1, u.u2 - v.u2, u.p - v.p,
    (dsigma1Submodule N).sub_mem u.s11_mem v.s11_mem,
    (dsigma2Submodule N).sub_mem u.s12_mem v.s12_mem,
    (dsigma1Submodule N).sub_mem u.s21_mem v.s21_mem,
    (dsigma2Submodule N).sub_mem u.s22_mem v.s22_mem,
    (dpTildeSubmodule N).sub_mem u.p_mem v.p_mem⟩⟩

noncomputable instance instSMulNat : SMul ℕ (StokesTilde N) :=
  ⟨fun n u ↦ ⟨n • u.s11, n • u.s12, n • u.s21, n • u.s22, n • u.u1, n • u.u2, n • u.p,
    (dsigma1Submodule N).smul_of_tower_mem n u.s11_mem,
    (dsigma2Submodule N).smul_of_tower_mem n u.s12_mem,
    (dsigma1Submodule N).smul_of_tower_mem n u.s21_mem,
    (dsigma2Submodule N).smul_of_tower_mem n u.s22_mem,
    (dpTildeSubmodule N).smul_of_tower_mem n u.p_mem⟩⟩

noncomputable instance instSMulInt : SMul ℤ (StokesTilde N) :=
  ⟨fun n u ↦ ⟨n • u.s11, n • u.s12, n • u.s21, n • u.s22, n • u.u1, n • u.u2, n • u.p,
    (dsigma1Submodule N).smul_of_tower_mem n u.s11_mem,
    (dsigma2Submodule N).smul_of_tower_mem n u.s12_mem,
    (dsigma1Submodule N).smul_of_tower_mem n u.s21_mem,
    (dsigma2Submodule N).smul_of_tower_mem n u.s22_mem,
    (dpTildeSubmodule N).smul_of_tower_mem n u.p_mem⟩⟩

noncomputable instance instSMulReal : SMul ℝ (StokesTilde N) :=
  ⟨fun r u ↦ ⟨r • u.s11, r • u.s12, r • u.s21, r • u.s22, r • u.u1, r • u.u2, r • u.p,
    (dsigma1Submodule N).smul_mem r u.s11_mem, (dsigma2Submodule N).smul_mem r u.s12_mem,
    (dsigma1Submodule N).smul_mem r u.s21_mem, (dsigma2Submodule N).smul_mem r u.s22_mem,
    (dpTildeSubmodule N).smul_mem r u.p_mem⟩⟩

@[simp] theorem zero_s11 : (0 : StokesTilde N).s11 = 0 := by rfl
@[simp] theorem zero_s12 : (0 : StokesTilde N).s12 = 0 := by rfl
@[simp] theorem zero_s21 : (0 : StokesTilde N).s21 = 0 := by rfl
@[simp] theorem zero_s22 : (0 : StokesTilde N).s22 = 0 := by rfl
@[simp] theorem zero_u1 : (0 : StokesTilde N).u1 = 0 := by rfl
@[simp] theorem zero_u2 : (0 : StokesTilde N).u2 = 0 := by rfl
@[simp] theorem zero_p : (0 : StokesTilde N).p = 0 := by rfl
@[simp] theorem add_s11 (u v : StokesTilde N) : (u + v).s11 = u.s11 + v.s11 := by rfl
@[simp] theorem add_s12 (u v : StokesTilde N) : (u + v).s12 = u.s12 + v.s12 := by rfl
@[simp] theorem add_s21 (u v : StokesTilde N) : (u + v).s21 = u.s21 + v.s21 := by rfl
@[simp] theorem add_s22 (u v : StokesTilde N) : (u + v).s22 = u.s22 + v.s22 := by rfl
@[simp] theorem add_u1 (u v : StokesTilde N) : (u + v).u1 = u.u1 + v.u1 := by rfl
@[simp] theorem add_u2 (u v : StokesTilde N) : (u + v).u2 = u.u2 + v.u2 := by rfl
@[simp] theorem add_p (u v : StokesTilde N) : (u + v).p = u.p + v.p := by rfl
@[simp] theorem smul_s11 (r : ℝ) (u : StokesTilde N) : (r • u).s11 = r • u.s11 := by rfl
@[simp] theorem smul_s12 (r : ℝ) (u : StokesTilde N) : (r • u).s12 = r • u.s12 := by rfl
@[simp] theorem smul_s21 (r : ℝ) (u : StokesTilde N) : (r • u).s21 = r • u.s21 := by rfl
@[simp] theorem smul_s22 (r : ℝ) (u : StokesTilde N) : (r • u).s22 = r • u.s22 := by rfl
@[simp] theorem smul_u1 (r : ℝ) (u : StokesTilde N) : (r • u).u1 = r • u.u1 := by rfl
@[simp] theorem smul_u2 (r : ℝ) (u : StokesTilde N) : (r • u).u2 = r • u.u2 := by rfl
@[simp] theorem smul_p (r : ℝ) (u : StokesTilde N) : (r • u).p = r • u.p := by rfl

noncomputable instance instAddCommGroup : AddCommGroup (StokesTilde N) :=
  Function.Injective.addCommGroup
    (fun u : StokesTilde N ↦ (u.s11, u.s12, u.s21, u.s22, u.u1, u.u2, u.p))
    (fun a b h ↦ by
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨h1, h2, h3, h4, h5, h6, h7⟩
      exact StokesTilde.ext h1 h2 h3 h4 h5 h6 h7)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

noncomputable instance instModule : Module ℝ (StokesTilde N) :=
  Function.Injective.module ℝ
    (AddMonoidHom.mk' (fun u : StokesTilde N ↦
      (u.s11, u.s12, u.s21, u.s22, u.u1, u.u2, u.p)) fun _ _ ↦ rfl)
    (fun a b h ↦ by
      change (a.s11, a.s12, a.s21, a.s22, a.u1, a.u2, a.p) =
        (b.s11, b.s12, b.s21, b.s22, b.u1, b.u2, b.p) at h
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨h1, h2, h3, h4, h5, h6, h7⟩
      exact StokesTilde.ext h1 h2 h3 h4 h5 h6 h7)
    (fun _ _ ↦ rfl)

/-- Canonical `ℝ`-linear inclusion `StokesTilde N →ₗ[ℝ] StokesRaw N`. -/
noncomputable def toRaw : StokesTilde N →ₗ[ℝ] StokesRaw N where
  toFun u := ⟨u.s11, u.s12, u.s21, u.s22, u.u1.toDh, u.u2.toDh, u.p⟩
  map_add' u v := by
    refine StokesRaw.ext rfl rfl rfl rfl ?_ ?_ rfl <;>
      simp only [StokesTilde.add_u1, StokesTilde.add_u2, D0h.toDh_add, StokesRaw.add_u1,
        StokesRaw.add_u2]
  map_smul' r u := by
    refine StokesRaw.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [RingHom.id_apply, StokesTilde.smul_s11, StokesTilde.smul_s12, StokesTilde.smul_s21,
        StokesTilde.smul_s22, StokesTilde.smul_u1, StokesTilde.smul_u2, StokesTilde.smul_p,
        D0h.toDh_smul, StokesRaw.smul_s11, StokesRaw.smul_s12, StokesRaw.smul_s21,
        StokesRaw.smul_s22, StokesRaw.smul_u1, StokesRaw.smul_u2, StokesRaw.smul_p]

theorem toRaw_def (u : StokesTilde N) :
    u.toRaw = ⟨u.s11, u.s12, u.s21, u.s22, u.u1.toDh, u.u2.toDh, u.p⟩ := by rfl

@[simp] theorem toRaw_s11 (u : StokesTilde N) : u.toRaw.s11 = u.s11 := by rfl
@[simp] theorem toRaw_s12 (u : StokesTilde N) : u.toRaw.s12 = u.s12 := by rfl
@[simp] theorem toRaw_s21 (u : StokesTilde N) : u.toRaw.s21 = u.s21 := by rfl
@[simp] theorem toRaw_s22 (u : StokesTilde N) : u.toRaw.s22 = u.s22 := by rfl
@[simp] theorem toRaw_u1 (u : StokesTilde N) : u.toRaw.u1 = u.u1.toDh := by rfl
@[simp] theorem toRaw_u2 (u : StokesTilde N) : u.toRaw.u2 = u.u2.toDh := by rfl
@[simp] theorem toRaw_p (u : StokesTilde N) : u.toRaw.p = u.p := by rfl

lemma toRaw_injective : Function.Injective (toRaw (N := N)) := by
  intro u v huv
  exact StokesTilde.ext
    (congrArg StokesRaw.s11 huv) (congrArg StokesRaw.s12 huv)
    (congrArg StokesRaw.s21 huv) (congrArg StokesRaw.s22 huv)
    (D0h.ext fun p ↦ congrArg (fun f : Dh N ↦ f p) (congrArg StokesRaw.u1 huv))
    (D0h.ext fun p ↦ congrArg (fun f : Dh N ↦ f p) (congrArg StokesRaw.u2 huv))
    (congrArg StokesRaw.p huv)

end StokesTilde

/-- Discrete Stokes trial/test subspace `U = D_h^σ × D_{0,h}^2 × D^p_h` with zero-mean pressure
(`main.tex:1089`). -/
def stokesUSubmodule (N : ℕ) : Submodule ℝ (StokesTilde N) where
  carrier := {v : StokesTilde N | l2Inner N v.p (constDh N 1) = 0}
  zero_mem' := l2Inner_zero_left N _
  add_mem' ha hb := by
    change l2Inner N (_ + _ : StokesTilde N).p _ = 0
    rw [StokesTilde.add_p, l2Inner_add_left, ha, hb, add_zero]
  smul_mem' c a ha := by
    change l2Inner N (c • a : StokesTilde N).p _ = 0
    rw [StokesTilde.smul_p, l2Inner_smul_left, ha, mul_zero]

@[simp]
lemma mem_stokesUSubmodule_iff {N : ℕ} {v : StokesTilde N} :
    v ∈ stokesUSubmodule N ↔ l2Inner N v.p (constDh N 1) = 0 := by rfl

/-- Degree-of-freedom index type for `D_h^{σ,1}` (indices `(i + 1, j)`). -/
abbrev Sigma1Idx (N : ℕ) : Type := Fin N × Fin (N + 1)

/-- Degree-of-freedom index type for `D_h^{σ,2}` (indices `(i, j + 1)`). -/
abbrev Sigma2Idx (N : ℕ) : Type := Fin (N + 1) × Fin N

/-- Degree-of-freedom index type for `D̃^p_h` (`GridPt N` outside `Γ_p`). -/
abbrev DpTildeIdx (N : ℕ) : Type := {p : GridPt N // ¬ isPressureBdry N p}

/-- Composite basis index type for `StokesTilde N`:
`((σ₁₁, σ₁₂), (σ₂₁, σ₂₂)), (u₁, u₂), p`. -/
abbrev StokesTildeIdx (N : ℕ) : Type :=
  (((Sigma1Idx N ⊕ Sigma2Idx N) ⊕ (Sigma1Idx N ⊕ Sigma2Idx N)) ⊕
    (InteriorPt N ⊕ InteriorPt N)) ⊕ DpTildeIdx N

/-- Grid embedding `Sigma1Idx N → GridPt N` sending `(i, j)` to `(i + 1, j)`. -/
def sigma1ToGrid (N : ℕ) (q : Sigma1Idx N) : GridPt N := (⟨q.1.1 + 1, by omega⟩, q.2)

theorem sigma1ToGrid_def (N : ℕ) (q : Sigma1Idx N) :
    sigma1ToGrid N q = (⟨q.1.1 + 1, by omega⟩, q.2) := by rfl

/-- Grid embedding `Sigma2Idx N → GridPt N` sending `(i, j)` to `(i, j + 1)`. -/
def sigma2ToGrid (N : ℕ) (q : Sigma2Idx N) : GridPt N := (q.1, ⟨q.2.1 + 1, by omega⟩)

theorem sigma2ToGrid_def (N : ℕ) (q : Sigma2Idx N) :
    sigma2ToGrid N q = (q.1, ⟨q.2.1 + 1, by omega⟩) := by rfl

lemma sigma1ToGrid_injective (N : ℕ) : Function.Injective (sigma1ToGrid N) := by
  intro a b hab
  have h1 := congrArg (fun p : GridPt N ↦ p.1.1) hab
  have h2 := congrArg (fun p : GridPt N ↦ p.2) hab
  exact Prod.ext (Fin.ext (by dsimp [sigma1ToGrid] at h1; omega)) h2

lemma sigma2ToGrid_injective (N : ℕ) : Function.Injective (sigma2ToGrid N) := by
  intro a b hab
  have h2 := congrArg (fun p : GridPt N ↦ p.2.1) hab
  have h1 := congrArg (fun p : GridPt N ↦ p.1) hab
  exact Prod.ext h1 (Fin.ext (by dsimp [sigma2ToGrid] at h2; omega))

/-- Kronecker delta basis function in `Dh N` for `D_h^{σ,1}`. -/
noncomputable def sigma1Delta (N : ℕ) (q : Sigma1Idx N) : Dh N := delta N (sigma1ToGrid N q)

theorem sigma1Delta_def (N : ℕ) (q : Sigma1Idx N) :
    sigma1Delta N q = delta N (sigma1ToGrid N q) := by rfl

/-- Kronecker delta basis function in `Dh N` for `D_h^{σ,2}`. -/
noncomputable def sigma2Delta (N : ℕ) (q : Sigma2Idx N) : Dh N := delta N (sigma2ToGrid N q)

theorem sigma2Delta_def (N : ℕ) (q : Sigma2Idx N) :
    sigma2Delta N q = delta N (sigma2ToGrid N q) := by rfl

/-- Kronecker delta basis function in `Dh N` for `D_{0,h}`. -/
noncomputable def d0hDelta (N : ℕ) (q : InteriorPt N) : Dh N := (D0h.deltaInterior N q).toDh

theorem d0hDelta_def (N : ℕ) (q : InteriorPt N) :
    d0hDelta N q = (D0h.deltaInterior N q).toDh := by rfl

/-- Kronecker delta basis function in `Dh N` for `D̃^p_h`. -/
noncomputable def dpTildeDelta (N : ℕ) (q : DpTildeIdx N) : Dh N := delta N q.1

theorem dpTildeDelta_def (N : ℕ) (q : DpTildeIdx N) :
    dpTildeDelta N q = delta N q.1 := by rfl

lemma sigma1Delta_mem (N : ℕ) (q : Sigma1Idx N) : sigma1Delta N q ∈ dsigma1Submodule N := by
  intro p hp
  have hne : p ≠ sigma1ToGrid N q := fun h ↦ by
    have := congrArg (fun r : GridPt N ↦ r.1.1) h
    simp only [sigma1ToGrid] at this; rw [isSigma1Bdry_iff] at hp; omega
  simp [sigma1Delta, delta_apply, hne]

lemma sigma2Delta_mem (N : ℕ) (q : Sigma2Idx N) : sigma2Delta N q ∈ dsigma2Submodule N := by
  intro p hp
  have hne : p ≠ sigma2ToGrid N q := fun h ↦ by
    have := congrArg (fun r : GridPt N ↦ r.2.1) h
    simp only [sigma2ToGrid] at this; rw [isSigma2Bdry_iff] at hp; omega
  simp [sigma2Delta, delta_apply, hne]

lemma dpTildeDelta_mem (N : ℕ) (q : DpTildeIdx N) : dpTildeDelta N q ∈ dpTildeSubmodule N := by
  intro p hp
  have hne : p ≠ q.1 := fun h ↦ q.2 (h ▸ hp)
  simp [dpTildeDelta, delta_apply, hne]

private noncomputable def dsigma1Equiv (N : ℕ) :
    {u : Dh N // u ∈ dsigma1Submodule N} ≃ₗ[ℝ] (Sigma1Idx N → ℝ) where
  toFun u q := u.1 (sigma1ToGrid N q)
  invFun f := ⟨⟨fun p ↦ if hp : isSigma1Bdry N p then 0 else
      f (⟨p.1.1 - 1, by simp only [isSigma1Bdry_iff] at hp; have := p.1.2; omega⟩, p.2)⟩, by
    intro p hp
    change (if hp' : isSigma1Bdry N p then 0 else _) = 0
    split_ifs
    rfl⟩
  left_inv u := by
    ext p
    dsimp
    split_ifs with hp
    · exact ((mem_dsigma1Submodule_iff.mp u.2) p hp).symm
    · have hpt : sigma1ToGrid N
          (⟨p.1.1 - 1, by simp only [isSigma1Bdry_iff] at hp; have := p.1.2; omega⟩, p.2) = p :=
        Prod.ext (Fin.ext (by simp only [sigma1ToGrid]; simp only [isSigma1Bdry_iff] at hp; omega))
          rfl
      rw [hpt]
  right_inv f := by
    ext q
    have hnot : ¬ isSigma1Bdry N (sigma1ToGrid N q) := by simp [sigma1ToGrid]
    dsimp
    rw [dite_eq_right hnot]
    congr 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def dsigma2Equiv (N : ℕ) :
    {u : Dh N // u ∈ dsigma2Submodule N} ≃ₗ[ℝ] (Sigma2Idx N → ℝ) where
  toFun u q := u.1 (sigma2ToGrid N q)
  invFun f := ⟨⟨fun p ↦ if hp : isSigma2Bdry N p then 0 else
      f (p.1, ⟨p.2.1 - 1, by simp only [isSigma2Bdry_iff] at hp; have := p.2.2; omega⟩)⟩, by
    intro p hp
    change (if hp' : isSigma2Bdry N p then 0 else _) = 0
    split_ifs
    rfl⟩
  left_inv u := by
    ext p
    dsimp
    split_ifs with hp
    · exact ((mem_dsigma2Submodule_iff.mp u.2) p hp).symm
    · have hpt : sigma2ToGrid N
          (p.1, ⟨p.2.1 - 1, by simp only [isSigma2Bdry_iff] at hp; have := p.2.2; omega⟩) = p :=
        Prod.ext rfl (Fin.ext
          (by simp only [sigma2ToGrid]; simp only [isSigma2Bdry_iff] at hp; omega))
      rw [hpt]
  right_inv f := by
    ext q
    have hnot : ¬ isSigma2Bdry N (sigma2ToGrid N q) := by simp [sigma2ToGrid]
    dsimp
    rw [dite_eq_right hnot]
    congr 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def dpTildeEquiv (N : ℕ) :
    {p : Dh N // p ∈ dpTildeSubmodule N} ≃ₗ[ℝ] (DpTildeIdx N → ℝ) where
  toFun p q := p.1 q.1
  invFun f := ⟨⟨fun q ↦ if hq : isPressureBdry N q then 0 else f ⟨q, hq⟩⟩, by
    intro q hq
    change (if hq' : isPressureBdry N q then 0 else _) = 0
    split_ifs
    rfl⟩
  left_inv p := by
    ext q
    dsimp
    split_ifs with hq
    · exact ((mem_dpTildeSubmodule_iff.mp p.2) q hq).symm
    · rfl
  right_inv f := by
    ext q
    dsimp
    split_ifs with hq
    · exact absurd hq q.2
    · rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Coordinate linear equivalence `StokesTilde N ≃ₗ[ℝ] (StokesTildeIdx N → ℝ)`. -/
noncomputable def stokesTildeToFunEquiv (N : ℕ) :
    StokesTilde N ≃ₗ[ℝ] (StokesTildeIdx N → ℝ) where
  toFun u := Sum.elim
    (Sum.elim
      (Sum.elim
        (Sum.elim (dsigma1Equiv N ⟨u.s11, u.s11_mem⟩) (dsigma2Equiv N ⟨u.s12, u.s12_mem⟩))
        (Sum.elim (dsigma1Equiv N ⟨u.s21, u.s21_mem⟩) (dsigma2Equiv N ⟨u.s22, u.s22_mem⟩)))
      (Sum.elim (D0h.toInteriorEquiv N u.u1) (D0h.toInteriorEquiv N u.u2)))
    (dpTildeEquiv N ⟨u.p, u.p_mem⟩)
  invFun f :=
    let s11 := (dsigma1Equiv N).symm (fun q ↦ f (Sum.inl (Sum.inl (Sum.inl (Sum.inl q)))))
    let s12 := (dsigma2Equiv N).symm (fun q ↦ f (Sum.inl (Sum.inl (Sum.inl (Sum.inr q)))))
    let s21 := (dsigma1Equiv N).symm (fun q ↦ f (Sum.inl (Sum.inl (Sum.inr (Sum.inl q)))))
    let s22 := (dsigma2Equiv N).symm (fun q ↦ f (Sum.inl (Sum.inl (Sum.inr (Sum.inr q)))))
    let u1 := (D0h.toInteriorEquiv N).symm (fun q ↦ f (Sum.inl (Sum.inr (Sum.inl q))))
    let u2 := (D0h.toInteriorEquiv N).symm (fun q ↦ f (Sum.inl (Sum.inr (Sum.inr q))))
    let p := (dpTildeEquiv N).symm (fun q ↦ f (Sum.inr q))
    ⟨s11.1, s12.1, s21.1, s22.1, u1, u2, p.1, s11.2, s12.2, s21.2, s22.2, p.2⟩
  left_inv u := StokesTilde.ext
    (congrArg Subtype.val ((dsigma1Equiv N).left_inv ⟨u.s11, u.s11_mem⟩))
    (congrArg Subtype.val ((dsigma2Equiv N).left_inv ⟨u.s12, u.s12_mem⟩))
    (congrArg Subtype.val ((dsigma1Equiv N).left_inv ⟨u.s21, u.s21_mem⟩))
    (congrArg Subtype.val ((dsigma2Equiv N).left_inv ⟨u.s22, u.s22_mem⟩))
    ((D0h.toInteriorEquiv N).left_inv u.u1) ((D0h.toInteriorEquiv N).left_inv u.u2)
    (congrArg Subtype.val ((dpTildeEquiv N).left_inv ⟨u.p, u.p_mem⟩))
  right_inv f := by
    funext idx
    dsimp
    rcases idx with (((i | i) | (i | i)) | (i | i)) | i
    · exact congrFun ((dsigma1Equiv N).apply_symm_apply _) i
    · exact congrFun ((dsigma2Equiv N).apply_symm_apply _) i
    · exact congrFun ((dsigma1Equiv N).apply_symm_apply _) i
    · exact congrFun ((dsigma2Equiv N).apply_symm_apply _) i
    · exact congrFun ((D0h.toInteriorEquiv N).apply_symm_apply _) i
    · exact congrFun ((D0h.toInteriorEquiv N).apply_symm_apply _) i
    · exact congrFun ((dpTildeEquiv N).apply_symm_apply _) i
  map_add' u v := by
    funext idx
    dsimp
    rcases idx with (((i | i) | (i | i)) | (i | i)) | i
    · exact congrFun ((dsigma1Equiv N).map_add ⟨u.s11, u.s11_mem⟩ ⟨v.s11, v.s11_mem⟩) i
    · exact congrFun ((dsigma2Equiv N).map_add ⟨u.s12, u.s12_mem⟩ ⟨v.s12, v.s12_mem⟩) i
    · exact congrFun ((dsigma1Equiv N).map_add ⟨u.s21, u.s21_mem⟩ ⟨v.s21, v.s21_mem⟩) i
    · exact congrFun ((dsigma2Equiv N).map_add ⟨u.s22, u.s22_mem⟩ ⟨v.s22, v.s22_mem⟩) i
    · simp [StokesTilde.add_u1, map_add]
    · simp [StokesTilde.add_u2, map_add]
    · exact congrFun ((dpTildeEquiv N).map_add ⟨u.p, u.p_mem⟩ ⟨v.p, v.p_mem⟩) i
  map_smul' r u := by
    funext idx
    dsimp
    rcases idx with (((i | i) | (i | i)) | (i | i)) | i
    · exact congrFun ((dsigma1Equiv N).map_smul r ⟨u.s11, u.s11_mem⟩) i
    · exact congrFun ((dsigma2Equiv N).map_smul r ⟨u.s12, u.s12_mem⟩) i
    · exact congrFun ((dsigma1Equiv N).map_smul r ⟨u.s21, u.s21_mem⟩) i
    · exact congrFun ((dsigma2Equiv N).map_smul r ⟨u.s22, u.s22_mem⟩) i
    · simp [StokesTilde.smul_u1, map_smul]
    · simp [StokesTilde.smul_u2, map_smul]
    · exact congrFun ((dpTildeEquiv N).map_smul r ⟨u.p, u.p_mem⟩) i

noncomputable instance StokesTilde.instFiniteDimensional (N : ℕ) :
    FiniteDimensional ℝ (StokesTilde N) :=
  Module.Finite.equiv (stokesTildeToFunEquiv N).symm

/-- Canonical Kronecker delta basis of `StokesTilde N`. -/
noncomputable def stokesTildeBasis (N : ℕ) :
    Module.Basis (StokesTildeIdx N) ℝ (StokesTilde N) :=
  (Pi.basisFun ℝ (StokesTildeIdx N)).map (stokesTildeToFunEquiv N).symm

theorem stokesTildeBasis_def (N : ℕ) :
    stokesTildeBasis N =
      (Pi.basisFun ℝ (StokesTildeIdx N)).map (stokesTildeToFunEquiv N).symm := by rfl

theorem stokesTildeBasis_equivFun_eq (N : ℕ) :
    (stokesTildeBasis N).equivFun = stokesTildeToFunEquiv N := by
  classical
  apply LinearEquiv.toLinearMap_injective
  apply (stokesTildeBasis N).ext
  intro j
  change (stokesTildeBasis N).equivFun (stokesTildeBasis N j) =
    stokesTildeToFunEquiv N (stokesTildeBasis N j)
  funext k
  rw [Module.Basis.equivFun_self, stokesTildeBasis_def, Module.Basis.map_apply,
    LinearEquiv.apply_symm_apply, Pi.basisFun_apply, Pi.single_apply]
  by_cases hjk : j = k
  · simp [hjk]
  · simp [hjk, Ne.symm hjk]

@[simp] theorem stokesTildeToFunEquiv_s11 (N : ℕ) (u : StokesTilde N) (q : Sigma1Idx N) :
    stokesTildeToFunEquiv N u (Sum.inl (Sum.inl (Sum.inl (Sum.inl q)))) =
      u.s11 (sigma1ToGrid N q) := by rfl

@[simp] theorem stokesTildeToFunEquiv_s12 (N : ℕ) (u : StokesTilde N) (q : Sigma2Idx N) :
    stokesTildeToFunEquiv N u (Sum.inl (Sum.inl (Sum.inl (Sum.inr q)))) =
      u.s12 (sigma2ToGrid N q) := by rfl

@[simp] theorem stokesTildeToFunEquiv_s21 (N : ℕ) (u : StokesTilde N) (q : Sigma1Idx N) :
    stokesTildeToFunEquiv N u (Sum.inl (Sum.inl (Sum.inr (Sum.inl q)))) =
      u.s21 (sigma1ToGrid N q) := by rfl

@[simp] theorem stokesTildeToFunEquiv_s22 (N : ℕ) (u : StokesTilde N) (q : Sigma2Idx N) :
    stokesTildeToFunEquiv N u (Sum.inl (Sum.inl (Sum.inr (Sum.inr q)))) =
      u.s22 (sigma2ToGrid N q) := by rfl

@[simp] theorem stokesTildeToFunEquiv_u1 (N : ℕ) (u : StokesTilde N) (q : InteriorPt N) :
    stokesTildeToFunEquiv N u (Sum.inl (Sum.inr (Sum.inl q))) =
      u.u1 (interiorToGrid N q) := by
  dsimp [stokesTildeToFunEquiv]; rw [D0h.toInteriorEquiv_apply]

@[simp] theorem stokesTildeToFunEquiv_u2 (N : ℕ) (u : StokesTilde N) (q : InteriorPt N) :
    stokesTildeToFunEquiv N u (Sum.inl (Sum.inr (Sum.inr q))) =
      u.u2 (interiorToGrid N q) := by
  dsimp [stokesTildeToFunEquiv]; rw [D0h.toInteriorEquiv_apply]

@[simp] theorem stokesTildeToFunEquiv_p (N : ℕ) (u : StokesTilde N) (q : DpTildeIdx N) :
    stokesTildeToFunEquiv N u (Sum.inr q) = u.p q.1 := by rfl

lemma l2Inner_sigma1Delta (N : ℕ) (p q : Sigma1Idx N) :
    l2Inner N (sigma1Delta N p) (sigma1Delta N q) = if p = q then stepSize N ^ 2 else 0 := by
  rw [sigma1Delta_def, sigma1Delta_def, l2Inner_delta_delta]
  by_cases h : p = q <;> simp [h, (sigma1ToGrid_injective N).eq_iff]

lemma l2Inner_sigma2Delta (N : ℕ) (p q : Sigma2Idx N) :
    l2Inner N (sigma2Delta N p) (sigma2Delta N q) = if p = q then stepSize N ^ 2 else 0 := by
  rw [sigma2Delta_def, sigma2Delta_def, l2Inner_delta_delta]
  by_cases h : p = q <;> simp [h, (sigma2ToGrid_injective N).eq_iff]

lemma l2Inner_d0hDelta (N : ℕ) (p q : InteriorPt N) :
    l2Inner N (d0hDelta N p) (d0hDelta N q) = if p = q then stepSize N ^ 2 else 0 := by
  rw [d0hDelta_def, d0hDelta_def, D0h.toDh_deltaInterior, D0h.toDh_deltaInterior,
    l2Inner_delta_delta]
  by_cases h : p = q <;> simp [h, (interiorToGrid_injective N).eq_iff]

lemma l2Inner_dpTildeDelta (N : ℕ) (p q : DpTildeIdx N) :
    l2Inner N (dpTildeDelta N p) (dpTildeDelta N q) = if p = q then stepSize N ^ 2 else 0 := by
  rw [dpTildeDelta_def, dpTildeDelta_def, l2Inner_delta_delta]
  by_cases h : p = q
  · simp [h]
  · have hne : p.1 ≠ q.1 := fun hpq ↦ h (Subtype.ext hpq)
    simp [h, hne]

private lemma dsigma1Equiv_sigma1Delta (N : ℕ) (q r : Sigma1Idx N) :
    dsigma1Equiv N ⟨sigma1Delta N q, sigma1Delta_mem N q⟩ r = if r = q then 1 else 0 := by
  change delta N (sigma1ToGrid N q) (sigma1ToGrid N r) = if r = q then 1 else 0
  rw [delta_apply]
  split_ifs with h1 h2 h3
  · rfl
  · exact absurd (sigma1ToGrid_injective N h1) h2
  · exact absurd (congrArg (sigma1ToGrid N) h3) h1
  · rfl

private lemma dsigma2Equiv_sigma2Delta (N : ℕ) (q r : Sigma2Idx N) :
    dsigma2Equiv N ⟨sigma2Delta N q, sigma2Delta_mem N q⟩ r = if r = q then 1 else 0 := by
  change delta N (sigma2ToGrid N q) (sigma2ToGrid N r) = if r = q then 1 else 0
  rw [delta_apply]
  split_ifs with h1 h2 h3
  · rfl
  · exact absurd (sigma2ToGrid_injective N h1) h2
  · exact absurd (congrArg (sigma2ToGrid N) h3) h1
  · rfl

private lemma dpTildeEquiv_dpTildeDelta (N : ℕ) (q r : DpTildeIdx N) :
    dpTildeEquiv N ⟨dpTildeDelta N q, dpTildeDelta_mem N q⟩ r = if r = q then 1 else 0 := by
  change delta N q.1 r.1 = if r = q then 1 else 0
  rw [delta_apply]
  split_ifs with h1 h2 h3
  · rfl
  · exact absurd (Subtype.ext h1) h2
  · exact absurd (congrArg Subtype.val h3) h1
  · rfl

private lemma dsigma1Equiv_zero (N : ℕ) (i : Sigma1Idx N) :
    dsigma1Equiv N ⟨0, (dsigma1Submodule N).zero_mem⟩ i = 0 := rfl

private lemma dsigma2Equiv_zero (N : ℕ) (i : Sigma2Idx N) :
    dsigma2Equiv N ⟨0, (dsigma2Submodule N).zero_mem⟩ i = 0 := rfl

private lemma dpTildeEquiv_zero (N : ℕ) (i : DpTildeIdx N) :
    dpTildeEquiv N ⟨0, (dpTildeSubmodule N).zero_mem⟩ i = 0 := rfl

private lemma stokesTildeBasis_toRaw_of7 {N : ℕ} (idx : StokesTildeIdx N) (u : StokesTilde N)
    (h1 : ∀ i, dsigma1Equiv N ⟨u.s11, u.s11_mem⟩ i =
      @ite ℝ (Sum.inl (Sum.inl (Sum.inl (Sum.inl i))) = idx) (Classical.propDecidable _) 1 0)
    (h2 : ∀ i, dsigma2Equiv N ⟨u.s12, u.s12_mem⟩ i =
      @ite ℝ (Sum.inl (Sum.inl (Sum.inl (Sum.inr i))) = idx) (Classical.propDecidable _) 1 0)
    (h3 : ∀ i, dsigma1Equiv N ⟨u.s21, u.s21_mem⟩ i =
      @ite ℝ (Sum.inl (Sum.inl (Sum.inr (Sum.inl i))) = idx) (Classical.propDecidable _) 1 0)
    (h4 : ∀ i, dsigma2Equiv N ⟨u.s22, u.s22_mem⟩ i =
      @ite ℝ (Sum.inl (Sum.inl (Sum.inr (Sum.inr i))) = idx) (Classical.propDecidable _) 1 0)
    (h5 : ∀ i, D0h.toInteriorEquiv N u.u1 i =
      @ite ℝ (Sum.inl (Sum.inr (Sum.inl i)) = idx) (Classical.propDecidable _) 1 0)
    (h6 : ∀ i, D0h.toInteriorEquiv N u.u2 i =
      @ite ℝ (Sum.inl (Sum.inr (Sum.inr i)) = idx) (Classical.propDecidable _) 1 0)
    (h7 : ∀ i, dpTildeEquiv N ⟨u.p, u.p_mem⟩ i =
      @ite ℝ (Sum.inr i = idx) (Classical.propDecidable _) 1 0) :
    (stokesTildeBasis N idx).toRaw = u.toRaw := by
  classical
  have h : stokesTildeBasis N idx = u := by
    apply (stokesTildeToFunEquiv N).injective
    ext j
    simp only [stokesTildeBasis, Module.Basis.map_apply, LinearEquiv.apply_symm_apply,
      Pi.basisFun_apply, Pi.single_apply]
    have hval : stokesTildeToFunEquiv N u j =
        @ite ℝ (j = idx) (Classical.propDecidable _) 1 0 := by
      rcases j with (((i | i) | (i | i)) | (i | i)) | i
      · exact h1 i
      · exact h2 i
      · exact h3 i
      · exact h4 i
      · exact h5 i
      · exact h6 i
      · exact h7 i
    rw [hval]
    by_cases hji : j = idx <;> simp [hji]
  rw [h]

@[simp]
lemma stokesTildeBasis_s11 (N : ℕ) (q : Sigma1Idx N) :
    (stokesTildeBasis N (Sum.inl (Sum.inl (Sum.inl (Sum.inl q))))).toRaw =
      ⟨sigma1Delta N q, 0, 0, 0, 0, 0, 0⟩ := by
  refine (stokesTildeBasis_toRaw_of7 (Sum.inl (Sum.inl (Sum.inl (Sum.inl q))))
    ⟨sigma1Delta N q, 0, 0, 0, 0, 0, 0, sigma1Delta_mem N q, (dsigma2Submodule N).zero_mem,
      (dsigma1Submodule N).zero_mem, (dsigma2Submodule N).zero_mem,
      (dpTildeSubmodule N).zero_mem⟩ ?_ ?_ ?_ ?_ ?_ ?_ ?_).trans (by simp [StokesTilde.toRaw])
  · intro i; rw [dsigma1Equiv_sigma1Delta]; by_cases h : i = q <;> simp [h]
  · intro i; simp [dsigma2Equiv_zero]
  · intro i; simp [dsigma1Equiv_zero]
  · intro i; simp [dsigma2Equiv_zero]
  · intro i; simp
  · intro i; simp
  · intro i; simp [dpTildeEquiv_zero]

@[simp]
lemma stokesTildeBasis_s12 (N : ℕ) (q : Sigma2Idx N) :
    (stokesTildeBasis N (Sum.inl (Sum.inl (Sum.inl (Sum.inr q))))).toRaw =
      ⟨0, sigma2Delta N q, 0, 0, 0, 0, 0⟩ := by
  refine (stokesTildeBasis_toRaw_of7 (Sum.inl (Sum.inl (Sum.inl (Sum.inr q))))
    ⟨0, sigma2Delta N q, 0, 0, 0, 0, 0, (dsigma1Submodule N).zero_mem, sigma2Delta_mem N q,
      (dsigma1Submodule N).zero_mem, (dsigma2Submodule N).zero_mem,
      (dpTildeSubmodule N).zero_mem⟩ ?_ ?_ ?_ ?_ ?_ ?_ ?_).trans (by simp [StokesTilde.toRaw])
  · intro i; simp [dsigma1Equiv_zero]
  · intro i; rw [dsigma2Equiv_sigma2Delta]; by_cases h : i = q <;> simp [h]
  · intro i; simp [dsigma1Equiv_zero]
  · intro i; simp [dsigma2Equiv_zero]
  · intro i; simp
  · intro i; simp
  · intro i; simp [dpTildeEquiv_zero]

@[simp]
lemma stokesTildeBasis_s21 (N : ℕ) (q : Sigma1Idx N) :
    (stokesTildeBasis N (Sum.inl (Sum.inl (Sum.inr (Sum.inl q))))).toRaw =
      ⟨0, 0, sigma1Delta N q, 0, 0, 0, 0⟩ := by
  refine (stokesTildeBasis_toRaw_of7 (Sum.inl (Sum.inl (Sum.inr (Sum.inl q))))
    ⟨0, 0, sigma1Delta N q, 0, 0, 0, 0, (dsigma1Submodule N).zero_mem,
      (dsigma2Submodule N).zero_mem, sigma1Delta_mem N q, (dsigma2Submodule N).zero_mem,
      (dpTildeSubmodule N).zero_mem⟩ ?_ ?_ ?_ ?_ ?_ ?_ ?_).trans (by simp [StokesTilde.toRaw])
  · intro i; simp [dsigma1Equiv_zero]
  · intro i; simp [dsigma2Equiv_zero]
  · intro i; rw [dsigma1Equiv_sigma1Delta]; by_cases h : i = q <;> simp [h]
  · intro i; simp [dsigma2Equiv_zero]
  · intro i; simp
  · intro i; simp
  · intro i; simp [dpTildeEquiv_zero]

@[simp]
lemma stokesTildeBasis_s22 (N : ℕ) (q : Sigma2Idx N) :
    (stokesTildeBasis N (Sum.inl (Sum.inl (Sum.inr (Sum.inr q))))).toRaw =
      ⟨0, 0, 0, sigma2Delta N q, 0, 0, 0⟩ := by
  refine (stokesTildeBasis_toRaw_of7 (Sum.inl (Sum.inl (Sum.inr (Sum.inr q))))
    ⟨0, 0, 0, sigma2Delta N q, 0, 0, 0, (dsigma1Submodule N).zero_mem,
      (dsigma2Submodule N).zero_mem, (dsigma1Submodule N).zero_mem, sigma2Delta_mem N q,
      (dpTildeSubmodule N).zero_mem⟩ ?_ ?_ ?_ ?_ ?_ ?_ ?_).trans (by simp [StokesTilde.toRaw])
  · intro i; simp [dsigma1Equiv_zero]
  · intro i; simp [dsigma2Equiv_zero]
  · intro i; simp [dsigma1Equiv_zero]
  · intro i; rw [dsigma2Equiv_sigma2Delta]; by_cases h : i = q <;> simp [h]
  · intro i; simp
  · intro i; simp
  · intro i; simp [dpTildeEquiv_zero]

@[simp]
lemma stokesTildeBasis_u1 (N : ℕ) (q : InteriorPt N) :
    (stokesTildeBasis N (Sum.inl (Sum.inr (Sum.inl q)))).toRaw =
      ⟨0, 0, 0, 0, d0hDelta N q, 0, 0⟩ := by
  refine (stokesTildeBasis_toRaw_of7 (Sum.inl (Sum.inr (Sum.inl q)))
    ⟨0, 0, 0, 0, D0h.deltaInterior N q, 0, 0, (dsigma1Submodule N).zero_mem,
      (dsigma2Submodule N).zero_mem, (dsigma1Submodule N).zero_mem,
      (dsigma2Submodule N).zero_mem, (dpTildeSubmodule N).zero_mem⟩ ?_ ?_ ?_ ?_ ?_ ?_ ?_).trans
    (by simp [StokesTilde.toRaw, d0hDelta])
  · intro i; simp [dsigma1Equiv_zero]
  · intro i; simp [dsigma2Equiv_zero]
  · intro i; simp [dsigma1Equiv_zero]
  · intro i; simp [dsigma2Equiv_zero]
  · intro i; rw [D0h.toInteriorEquiv_deltaInterior, Pi.single_apply]
    by_cases h : i = q <;> simp [h]
  · intro i; simp
  · intro i; simp [dpTildeEquiv_zero]

@[simp]
lemma stokesTildeBasis_u2 (N : ℕ) (q : InteriorPt N) :
    (stokesTildeBasis N (Sum.inl (Sum.inr (Sum.inr q)))).toRaw =
      ⟨0, 0, 0, 0, 0, d0hDelta N q, 0⟩ := by
  refine (stokesTildeBasis_toRaw_of7 (Sum.inl (Sum.inr (Sum.inr q)))
    ⟨0, 0, 0, 0, 0, D0h.deltaInterior N q, 0, (dsigma1Submodule N).zero_mem,
      (dsigma2Submodule N).zero_mem, (dsigma1Submodule N).zero_mem,
      (dsigma2Submodule N).zero_mem, (dpTildeSubmodule N).zero_mem⟩ ?_ ?_ ?_ ?_ ?_ ?_ ?_).trans
    (by simp [StokesTilde.toRaw, d0hDelta])
  · intro i; simp [dsigma1Equiv_zero]
  · intro i; simp [dsigma2Equiv_zero]
  · intro i; simp [dsigma1Equiv_zero]
  · intro i; simp [dsigma2Equiv_zero]
  · intro i; simp
  · intro i; rw [D0h.toInteriorEquiv_deltaInterior, Pi.single_apply]
    by_cases h : i = q <;> simp [h]
  · intro i; simp [dpTildeEquiv_zero]

@[simp]
lemma stokesTildeBasis_p (N : ℕ) (q : DpTildeIdx N) :
    (stokesTildeBasis N (Sum.inr q)).toRaw = ⟨0, 0, 0, 0, 0, 0, dpTildeDelta N q⟩ := by
  refine (stokesTildeBasis_toRaw_of7 (Sum.inr q)
    ⟨0, 0, 0, 0, 0, 0, dpTildeDelta N q, (dsigma1Submodule N).zero_mem,
      (dsigma2Submodule N).zero_mem, (dsigma1Submodule N).zero_mem,
      (dsigma2Submodule N).zero_mem, dpTildeDelta_mem N q⟩ ?_ ?_ ?_ ?_ ?_ ?_ ?_).trans
    (by simp [StokesTilde.toRaw])
  · intro i; simp [dsigma1Equiv_zero]
  · intro i; simp [dsigma2Equiv_zero]
  · intro i; simp [dsigma1Equiv_zero]
  · intro i; simp [dsigma2Equiv_zero]
  · intro i; simp
  · intro i; simp
  · intro i; rw [dpTildeEquiv_dpTildeDelta]; by_cases h : i = q <;> simp [h]


private lemma card_dpTildeIdx (N : ℕ) : Fintype.card (DpTildeIdx N) = N ^ 2 - 1 := by
  by_cases hN : N = 0
  · subst hN
    have hemp : IsEmpty (DpTildeIdx 0) := ⟨fun ⟨p, hp⟩ ↦ hp (Or.inl (Fin.eq_zero p.1 ▸ rfl))⟩
    simp
  · have hpos : 0 < N := Nat.pos_of_ne_zero hN
    let topRight : Fin N × Fin N := (⟨N - 1, by omega⟩, ⟨N - 1, by omega⟩)
    let e : DpTildeIdx N ≃ {q : Fin N × Fin N // q ≠ topRight} :=
      { toFun := fun ⟨p, hp⟩ ↦
          ⟨(⟨p.1.1 - 1, by rw [isPressureBdry_iff] at hp; have := p.1.2; omega⟩,
            ⟨p.2.1 - 1, by rw [isPressureBdry_iff] at hp; have := p.2.2; omega⟩), by
            intro heq; apply hp; rw [isPressureBdry_iff]
            rw [isPressureBdry_iff] at hp
            simp only [Prod.mk.injEq, Fin.ext_iff, topRight] at heq
            have := p.1.2; have := p.2.2
            exact Or.inr (Or.inr ⟨by omega, by omega⟩)⟩
        invFun := fun ⟨q, hq⟩ ↦
          ⟨(⟨q.1.1 + 1, by omega⟩, ⟨q.2.1 + 1, by omega⟩), by
            rw [isPressureBdry_iff]; rintro (h1 | h2 | ⟨h3, h4⟩)
            · simp at h1
            · simp at h2
            · dsimp at h3 h4
              apply hq; ext <;> dsimp [topRight] <;> omega⟩
        left_inv := fun ⟨p, hp⟩ ↦ by rw [isPressureBdry_iff] at hp; ext <;> dsimp <;> omega
        right_inv := fun ⟨q, hq⟩ ↦
          Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext rfl)) }
    rw [Fintype.card_congr e, Fintype.card_subtype_compl]
    simp [sq]

/-- Dimension formula for the extended discrete Stokes space `Ũ` (`main.tex:1347`). -/
theorem finrank_stokesTilde (N : ℕ) :
    Module.finrank ℝ (StokesTilde N) =
      4 * N * (N + 1) + 2 * (N - 1) ^ 2 + (N ^ 2 - 1) := by
  rw [(stokesTildeToFunEquiv N).finrank_eq, Module.finrank_fintype_fun_eq_card]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, card_dpTildeIdx, sq]
  ring

/-- Dimension formula for the zero-mean discrete Stokes space `U` (`N ≥ 2`). -/
theorem finrank_stokesUSubmodule (N : ℕ) (hN : 2 ≤ N) :
    Module.finrank ℝ (stokesUSubmodule N) =
      4 * N * (N + 1) + 2 * (N - 1) ^ 2 + (N ^ 2 - 1) - 1 := by
  let φ : StokesTilde N →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ l2Inner N v.p (constDh N 1)
      map_add' := fun u v ↦ l2Inner_add_left N u.p v.p (constDh N 1)
      map_smul' := fun r u ↦ l2Inner_smul_left N r u.p (constDh N 1) }
  have hker : stokesUSubmodule N = LinearMap.ker φ := by ext v; rfl
  have h11 : ¬ isPressureBdry N (⟨1, by omega⟩, ⟨1, by omega⟩) := by
    rw [isPressureBdry_iff]; dsimp; omega
  let idx11 : DpTildeIdx N := ⟨(⟨1, by omega⟩, ⟨1, by omega⟩), h11⟩
  let v0 : StokesTilde N := stokesTildeBasis N (Sum.inr idx11)
  have hv0 : φ v0 ≠ 0 := by
    have : NeZero N := ⟨by omega⟩
    have hp : v0.p = dpTildeDelta N idx11 := by
      rw [← StokesTilde.toRaw_p]; simp [v0]
    dsimp [φ]
    rw [hp, dpTildeDelta, l2Inner_delta_left, constDh_apply, mul_one]
    exact (stepSize_sq_pos N).ne'
  have hrange : LinearMap.range φ = ⊤ := by
    rw [eq_top_iff]
    intro r _
    refine ⟨(r / φ v0) • v0, ?_⟩
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv0]
  have hrk := LinearMap.finrank_range_add_finrank_ker φ
  rw [hrange, finrank_top, Module.finrank_self, ← hker, finrank_stokesTilde N] at hrk
  omega

/-! ### 3. Discrete Stokes First-Order Operator, Adjoint, and IBP -/

/-- Discrete first-order Stokes operator `A` (`main.tex:1046–1048, 1080`) on `StokesRaw N`. -/
noncomputable def stokesOp (N : ℕ) : StokesRaw N →ₗ[ℝ] StokesRaw N where
  toFun u :=
    { s11 := u.s11 - nablaXNeg N u.u1, s12 := u.s12 - nablaYNeg N u.u1
      s21 := u.s21 - nablaXNeg N u.u2, s22 := u.s22 - nablaYNeg N u.u2
      u1 := -(nablaXPos N u.s11 + nablaYPos N u.s12) + nablaXPos N u.p
      u2 := -(nablaXPos N u.s21 + nablaYPos N u.s22) + nablaYPos N u.p
      p := nablaXNeg N u.u1 + nablaYNeg N u.u2 }
  map_add' u v := by
    refine StokesRaw.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [StokesRaw.add_s11, StokesRaw.add_s12, StokesRaw.add_s21, StokesRaw.add_s22,
        StokesRaw.add_u1, StokesRaw.add_u2, StokesRaw.add_p, map_add, sub_eq_add_neg] <;>
      abel
  map_smul' r u := by
    refine StokesRaw.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [StokesRaw.smul_s11, StokesRaw.smul_s12, StokesRaw.smul_s21, StokesRaw.smul_s22,
        StokesRaw.smul_u1, StokesRaw.smul_u2, StokesRaw.smul_p, map_smul, RingHom.id_apply,
        smul_sub, smul_add, smul_neg]

theorem stokesOp_def (N : ℕ) (u : StokesRaw N) :
    stokesOp N u =
      { s11 := u.s11 - nablaXNeg N u.u1, s12 := u.s12 - nablaYNeg N u.u1
        s21 := u.s21 - nablaXNeg N u.u2, s22 := u.s22 - nablaYNeg N u.u2
        u1 := -(nablaXPos N u.s11 + nablaYPos N u.s12) + nablaXPos N u.p
        u2 := -(nablaXPos N u.s21 + nablaYPos N u.s22) + nablaYPos N u.p
        p := nablaXNeg N u.u1 + nablaYNeg N u.u2 } := by rfl

@[simp] lemma stokesOp_s11 (N : ℕ) (u : StokesRaw N) :
    (stokesOp N u).s11 = u.s11 - nablaXNeg N u.u1 := by rw [stokesOp_def]
@[simp] lemma stokesOp_s12 (N : ℕ) (u : StokesRaw N) :
    (stokesOp N u).s12 = u.s12 - nablaYNeg N u.u1 := by rw [stokesOp_def]
@[simp] lemma stokesOp_s21 (N : ℕ) (u : StokesRaw N) :
    (stokesOp N u).s21 = u.s21 - nablaXNeg N u.u2 := by rw [stokesOp_def]
@[simp] lemma stokesOp_s22 (N : ℕ) (u : StokesRaw N) :
    (stokesOp N u).s22 = u.s22 - nablaYNeg N u.u2 := by rw [stokesOp_def]
@[simp] lemma stokesOp_u1 (N : ℕ) (u : StokesRaw N) :
    (stokesOp N u).u1 = -(nablaXPos N u.s11 + nablaYPos N u.s12) + nablaXPos N u.p := by
  rw [stokesOp_def]
@[simp] lemma stokesOp_u2 (N : ℕ) (u : StokesRaw N) :
    (stokesOp N u).u2 = -(nablaXPos N u.s21 + nablaYPos N u.s22) + nablaYPos N u.p := by
  rw [stokesOp_def]
@[simp] lemma stokesOp_p (N : ℕ) (u : StokesRaw N) :
    (stokesOp N u).p = nablaXNeg N u.u1 + nablaYNeg N u.u2 := by rw [stokesOp_def]

/-- Formal discrete adjoint operator `A^*` (`main.tex:1097–1112`) on `StokesRaw N`. -/
noncomputable def stokesAdjointOp (N : ℕ) : StokesRaw N →ₗ[ℝ] StokesRaw N where
  toFun v :=
    { s11 := v.s11 + nablaXNeg N v.u1, s12 := v.s12 + nablaYNeg N v.u1
      s21 := v.s21 + nablaXNeg N v.u2, s22 := v.s22 + nablaYNeg N v.u2
      u1 := nablaXPos N v.s11 + nablaYPos N v.s12 - nablaXPos N v.p
      u2 := nablaXPos N v.s21 + nablaYPos N v.s22 - nablaYPos N v.p
      p := -(nablaXNeg N v.u1 + nablaYNeg N v.u2) }
  map_add' u v := by
    refine StokesRaw.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [StokesRaw.add_s11, StokesRaw.add_s12, StokesRaw.add_s21, StokesRaw.add_s22,
        StokesRaw.add_u1, StokesRaw.add_u2, StokesRaw.add_p, map_add, sub_eq_add_neg] <;>
      abel
  map_smul' r u := by
    refine StokesRaw.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [StokesRaw.smul_s11, StokesRaw.smul_s12, StokesRaw.smul_s21, StokesRaw.smul_s22,
        StokesRaw.smul_u1, StokesRaw.smul_u2, StokesRaw.smul_p, map_smul, RingHom.id_apply,
        smul_sub, smul_add, smul_neg]

theorem stokesAdjointOp_def (N : ℕ) (v : StokesRaw N) :
    stokesAdjointOp N v =
      { s11 := v.s11 + nablaXNeg N v.u1, s12 := v.s12 + nablaYNeg N v.u1
        s21 := v.s21 + nablaXNeg N v.u2, s22 := v.s22 + nablaYNeg N v.u2
        u1 := nablaXPos N v.s11 + nablaYPos N v.s12 - nablaXPos N v.p
        u2 := nablaXPos N v.s21 + nablaYPos N v.s22 - nablaYPos N v.p
        p := -(nablaXNeg N v.u1 + nablaYNeg N v.u2) } := by rfl

@[simp] lemma stokesAdjointOp_s11 (N : ℕ) (v : StokesRaw N) :
    (stokesAdjointOp N v).s11 = v.s11 + nablaXNeg N v.u1 := by rw [stokesAdjointOp_def]
@[simp] lemma stokesAdjointOp_s12 (N : ℕ) (v : StokesRaw N) :
    (stokesAdjointOp N v).s12 = v.s12 + nablaYNeg N v.u1 := by rw [stokesAdjointOp_def]
@[simp] lemma stokesAdjointOp_s21 (N : ℕ) (v : StokesRaw N) :
    (stokesAdjointOp N v).s21 = v.s21 + nablaXNeg N v.u2 := by rw [stokesAdjointOp_def]
@[simp] lemma stokesAdjointOp_s22 (N : ℕ) (v : StokesRaw N) :
    (stokesAdjointOp N v).s22 = v.s22 + nablaYNeg N v.u2 := by rw [stokesAdjointOp_def]
@[simp] lemma stokesAdjointOp_u1 (N : ℕ) (v : StokesRaw N) :
    (stokesAdjointOp N v).u1 = nablaXPos N v.s11 + nablaYPos N v.s12 - nablaXPos N v.p := by
  rw [stokesAdjointOp_def]
@[simp] lemma stokesAdjointOp_u2 (N : ℕ) (v : StokesRaw N) :
    (stokesAdjointOp N v).u2 = nablaXPos N v.s21 + nablaYPos N v.s22 - nablaYPos N v.p := by
  rw [stokesAdjointOp_def]
@[simp] lemma stokesAdjointOp_p (N : ℕ) (v : StokesRaw N) :
    (stokesAdjointOp N v).p = -(nablaXNeg N v.u1 + nablaYNeg N v.u2) := by rw [stokesAdjointOp_def]

/-- Discrete Stokes bilinear form `(Au, v)_h` (`main.tex:1080`). -/
noncomputable def stokesBilin (N : ℕ) (u v : StokesTilde N) : ℝ :=
  stokesRawL2Inner N (stokesOp N u.toRaw) v.toRaw

theorem stokesBilin_def (N : ℕ) (u v : StokesTilde N) :
    stokesBilin N u v = stokesRawL2Inner N (stokesOp N u.toRaw) v.toRaw := by rfl

private lemma l2Inner_neg_left (N : ℕ) (u v : Dh N) : l2Inner N (-u) v = -l2Inner N u v := by
  have heq : -u = (-1 : ℝ) • u := by ext p; simp
  rw [heq, l2Inner_smul_left]; ring

private lemma l2Inner_neg_right (N : ℕ) (u v : Dh N) : l2Inner N u (-v) = -l2Inner N u v := by
  rw [l2Inner_comm, l2Inner_neg_left, l2Inner_comm]

private lemma l2Inner_nablaXNeg_d0h_left (N : ℕ) (u : D0h N) (w : Dh N) :
    l2Inner N (nablaXNeg N u.toDh) w = -l2Inner N u.toDh (nablaXPos N w) := by
  have h := l2Inner_nablaXPos_d0h_right N w u
  rw [l2Inner_comm N (nablaXPos N w) u.toDh, l2Inner_comm N w (nablaXNeg N u.toDh)] at h
  linarith

private lemma l2Inner_nablaYNeg_d0h_left (N : ℕ) (u : D0h N) (w : Dh N) :
    l2Inner N (nablaYNeg N u.toDh) w = -l2Inner N u.toDh (nablaYPos N w) := by
  have h := l2Inner_nablaYPos_d0h_right N w u
  rw [l2Inner_comm N (nablaYPos N w) u.toDh, l2Inner_comm N w (nablaYNeg N u.toDh)] at h
  linarith

/-- Componentwise expansion of the discrete Stokes bilinear form `(Au, v)_h` (`main.tex:1080`). -/
theorem stokesBilin_eq_expanded (N : ℕ) (u v : StokesTilde N) :
    stokesBilin N u v =
      l2Inner N (-(nablaXPos N u.s11 + nablaYPos N u.s12) + nablaXPos N u.p) v.u1.toDh +
        l2Inner N (-(nablaXPos N u.s21 + nablaYPos N u.s22) + nablaYPos N u.p) v.u2.toDh +
        l2Inner N (nablaXNeg N u.u1.toDh + nablaYNeg N u.u2.toDh) v.p +
        (l2Inner N (u.s11 - nablaXNeg N u.u1.toDh) v.s11 +
          l2Inner N (u.s12 - nablaYNeg N u.u1.toDh) v.s12 +
          l2Inner N (u.s21 - nablaXNeg N u.u2.toDh) v.s21 +
          l2Inner N (u.s22 - nablaYNeg N u.u2.toDh) v.s22) := by
  simp only [stokesBilin_def, stokesRawL2Inner_def, stokesOp_s11, stokesOp_s12, stokesOp_s21,
    stokesOp_s22, stokesOp_u1, stokesOp_u2, stokesOp_p, StokesTilde.toRaw_s11,
    StokesTilde.toRaw_s12, StokesTilde.toRaw_s21, StokesTilde.toRaw_s22,
    StokesTilde.toRaw_u1, StokesTilde.toRaw_u2, StokesTilde.toRaw_p]
  ring

/-- Discrete Stokes integration by parts `(Au, v)_h = (u, A^* v)_h` (`main.tex:1334`). -/
theorem stokesBilin_eq_adjoint (N : ℕ) (u v : StokesTilde N) :
    stokesBilin N u v = stokesRawL2Inner N u.toRaw (stokesAdjointOp N v.toRaw) := by
  simp only [stokesBilin_def, stokesRawL2Inner_def, stokesOp_s11, stokesOp_s12, stokesOp_s21,
    stokesOp_s22, stokesOp_u1, stokesOp_u2, stokesOp_p, stokesAdjointOp_s11,
    stokesAdjointOp_s12, stokesAdjointOp_s21, stokesAdjointOp_s22, stokesAdjointOp_u1,
    stokesAdjointOp_u2, stokesAdjointOp_p, StokesTilde.toRaw_s11, StokesTilde.toRaw_s12,
    StokesTilde.toRaw_s21, StokesTilde.toRaw_s22, StokesTilde.toRaw_u1, StokesTilde.toRaw_u2,
    StokesTilde.toRaw_p, l2Inner_sub_left, l2Inner_add_left, l2Inner_neg_left, l2Inner_add_right,
    l2Inner_sub_right, l2Inner_neg_right, l2Inner_nablaXPos_d0h_right, l2Inner_nablaYPos_d0h_right,
    l2Inner_nablaXNeg_d0h_left, l2Inner_nablaYNeg_d0h_left]
  ring

/-- Trial space `L^2_h` inner product `(u, v)_U` (`main.tex:1096`). -/
noncomputable def stokesL2Inner (N : ℕ) (u v : StokesTilde N) : ℝ :=
  stokesRawL2Inner N u.toRaw v.toRaw

theorem stokesL2Inner_def (N : ℕ) (u v : StokesTilde N) :
    stokesL2Inner N u v = stokesRawL2Inner N u.toRaw v.toRaw := by rfl

/-- Trial space `L^2_h` norm `‖u‖_U` (`main.tex:1096`). -/
noncomputable def stokesL2Norm (N : ℕ) (u : StokesTilde N) : ℝ :=
  Real.sqrt (stokesL2Inner N u u)

theorem stokesL2Norm_def (N : ℕ) (u : StokesTilde N) :
    stokesL2Norm N u = Real.sqrt (stokesL2Inner N u u) := by rfl

/-- Adjoint graph inner product `(u, v)_graph = (u, v)_U + (A^* u, A^* v)_h`
(`main.tex:1097–1112`). -/
noncomputable def stokesGraphInner (N : ℕ) (u v : StokesTilde N) : ℝ :=
  stokesL2Inner N u v + stokesRawL2Inner N (stokesAdjointOp N u.toRaw) (stokesAdjointOp N v.toRaw)

theorem stokesGraphInner_def (N : ℕ) (u v : StokesTilde N) :
    stokesGraphInner N u v =
      stokesL2Inner N u v +
        stokesRawL2Inner N (stokesAdjointOp N u.toRaw) (stokesAdjointOp N v.toRaw) := by rfl

/-- Adjoint graph norm `‖v‖_V` (`main.tex:1097–1100`). -/
noncomputable def stokesGraphNorm (N : ℕ) (v : StokesTilde N) : ℝ :=
  Real.sqrt (stokesGraphInner N v v)

theorem stokesGraphNorm_def (N : ℕ) (v : StokesTilde N) :
    stokesGraphNorm N v = Real.sqrt (stokesGraphInner N v v) := by rfl

lemma stokesL2Inner_comm (N : ℕ) (u v : StokesTilde N) :
    stokesL2Inner N u v = stokesL2Inner N v u :=
  stokesRawL2Inner_comm N u.toRaw v.toRaw

lemma stokesL2Inner_sum_left {ι : Type*} (N : ℕ) (s : Finset ι) (f : ι → StokesTilde N)
    (v : StokesTilde N) :
    stokesL2Inner N (∑ i ∈ s, f i) v = ∑ i ∈ s, stokesL2Inner N (f i) v := by
  simp only [stokesL2Inner_def, map_sum, stokesRawL2Inner_sum_left]

lemma stokesL2Inner_sum_right {ι : Type*} (N : ℕ) (u : StokesTilde N) (s : Finset ι)
    (g : ι → StokesTilde N) :
    stokesL2Inner N u (∑ j ∈ s, g j) = ∑ j ∈ s, stokesL2Inner N u (g j) := by
  simp only [stokesL2Inner_def, map_sum, stokesRawL2Inner_sum_right]

lemma stokesGraphInner_comm (N : ℕ) (u v : StokesTilde N) :
    stokesGraphInner N u v = stokesGraphInner N v u := by
  simp only [stokesGraphInner_def, stokesL2Inner_comm, stokesRawL2Inner_comm]

lemma stokesGraphInner_sum_left {ι : Type*} (N : ℕ) (s : Finset ι) (f : ι → StokesTilde N)
    (v : StokesTilde N) :
    stokesGraphInner N (∑ i ∈ s, f i) v = ∑ i ∈ s, stokesGraphInner N (f i) v := by
  simp only [stokesGraphInner_def, stokesL2Inner_sum_left, map_sum,
    stokesRawL2Inner_sum_left, Finset.sum_add_distrib]

lemma stokesGraphInner_sum_right {ι : Type*} (N : ℕ) (u : StokesTilde N) (s : Finset ι)
    (g : ι → StokesTilde N) :
    stokesGraphInner N u (∑ j ∈ s, g j) = ∑ j ∈ s, stokesGraphInner N u (g j) := by
  simp only [stokesGraphInner_def, stokesL2Inner_sum_right, map_sum,
    stokesRawL2Inner_sum_right, Finset.sum_add_distrib]

lemma stokesL2Inner_le_stokesGraphInner (N : ℕ) (u : StokesTilde N) :
    stokesL2Inner N u u ≤ stokesGraphInner N u u := by
  rw [stokesGraphInner_def]
  linarith [stokesRawL2Inner_self_nonneg N (stokesAdjointOp N u.toRaw)]

/-- Expanded block decomposition of `(u, v)_graph` (`main.tex:1114–1123`). -/
theorem stokesGraphInner_eq_expanded (N : ℕ) (u v : StokesTilde N) :
    stokesGraphInner N u v =
      (l2Inner N (nablaXPos N u.s11 + nablaYPos N u.s12) (nablaXPos N v.s11 + nablaYPos N v.s12) +
        l2Inner N (nablaXPos N u.s21 + nablaYPos N u.s22) (nablaXPos N v.s21 + nablaYPos N v.s22) +
        2 * (l2Inner N u.s11 v.s11 + l2Inner N u.s12 v.s12 +
          l2Inner N u.s21 v.s21 + l2Inner N u.s22 v.s22)) +
      (l2Inner N (nablaXNeg N u.u1.toDh + nablaYNeg N u.u2.toDh)
          (nablaXNeg N v.u1.toDh + nablaYNeg N v.u2.toDh) +
        l2Inner N (nablaXNeg N u.u1.toDh) (nablaXNeg N v.u1.toDh) +
        l2Inner N (nablaYNeg N u.u1.toDh) (nablaYNeg N v.u1.toDh) +
        l2Inner N (nablaXNeg N u.u2.toDh) (nablaXNeg N v.u2.toDh) +
        l2Inner N (nablaYNeg N u.u2.toDh) (nablaYNeg N v.u2.toDh) +
        l2Inner N u.u1.toDh v.u1.toDh + l2Inner N u.u2.toDh v.u2.toDh) +
      (l2Inner N (nablaXPos N u.p) (nablaXPos N v.p) +
        l2Inner N (nablaYPos N u.p) (nablaYPos N v.p) + l2Inner N u.p v.p) +
      (l2Inner N (nablaXNeg N u.u1.toDh) v.s11 + l2Inner N (nablaYNeg N u.u1.toDh) v.s12 +
        l2Inner N (nablaXNeg N u.u2.toDh) v.s21 + l2Inner N (nablaYNeg N u.u2.toDh) v.s22 +
        l2Inner N u.s11 (nablaXNeg N v.u1.toDh) + l2Inner N u.s12 (nablaYNeg N v.u1.toDh) +
        l2Inner N u.s21 (nablaXNeg N v.u2.toDh) + l2Inner N u.s22 (nablaYNeg N v.u2.toDh)) +
      (-l2Inner N (nablaXPos N u.p) (nablaXPos N v.s11 + nablaYPos N v.s12) -
        l2Inner N (nablaYPos N u.p) (nablaXPos N v.s21 + nablaYPos N v.s22) -
        l2Inner N (nablaXPos N u.s11 + nablaYPos N u.s12) (nablaXPos N v.p) -
        l2Inner N (nablaXPos N u.s21 + nablaYPos N u.s22) (nablaYPos N v.p)) := by
  simp only [stokesGraphInner_def, stokesL2Inner_def, stokesRawL2Inner_def, stokesAdjointOp_s11,
    stokesAdjointOp_s12, stokesAdjointOp_s21, stokesAdjointOp_s22, stokesAdjointOp_u1,
    stokesAdjointOp_u2, stokesAdjointOp_p, StokesTilde.toRaw_s11, StokesTilde.toRaw_s12,
    StokesTilde.toRaw_s21, StokesTilde.toRaw_s22, StokesTilde.toRaw_u1, StokesTilde.toRaw_u2,
    StokesTilde.toRaw_p, l2Inner_add_left, l2Inner_add_right, l2Inner_sub_left, l2Inner_sub_right,
    l2Inner_neg_left, l2Inner_neg_right]
  ring

end

end Papers.arxiv_2401_02300
