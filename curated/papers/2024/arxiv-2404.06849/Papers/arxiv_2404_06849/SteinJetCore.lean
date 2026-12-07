

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Terry Lyons, Andrew D. McLeod, "Higher
   Order Lipschitz Sandwich Theorems", arXiv:2404.06849, https://arxiv.org/abs/2404.06849.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_06849.SymmetricCLM

/-!
# Stein–Whitney Jets, Taylor Remainders, and Proposal Polynomials

This module defines the `k`-jet structure `SteinJet ν S W k` over an arbitrary subset `S : Set V`
taking values in `TensorPower.SymmetricCLM ν W l` (`l ≤ k`), together with `ℕ`-indexed
derivatives `deriv`, degree-0 evaluations `evalZero`, truncation `trunc` / `truncLinearMap`,
restriction `restrict` / `restrictLinearMap`, constructors `ofFun` and `ofRealCoeffs`, Taylor
remainders `taylorRemainder`, and proposal polynomials `proposalPoly`.

## Main declarations

- `SteinJet`: `k`-jet structure `(ψ^{(0)}, …, ψ^{(k)})` over `S : Set V` with module structure.
- `SteinJet.deriv`, `SteinJet.evalZero`, `SteinJet.trunc`, `SteinJet.truncLinearMap`,
  `SteinJet.restrict`, `SteinJet.restrictLinearMap`, `SteinJet.ofFun`, `SteinJet.ofRealCoeffs`.
- `SteinJet.taylorRemainder`: `j`-th Taylor remainder operator `R^ψ_j(z, p)` with algebraic laws,
  self-vanishing, restriction, and truncation relation `evalTensor_taylorRemainder_trunc`.
- `SteinJet.proposalPoly`: proposal polynomial `Ψ_x(y)` and norm identity
  `norm_evalZero_sub_proposalPoly`.

## Source correspondence

- `main.tex`, Section 2 Part B (lines 1060–1160):
  - `\label{lip_k_def}`, `\label{lip_k_tay_expansion}`: `SteinJet`, `SteinJet.deriv`,
    `SteinJet.evalZero`, `SteinJet.trunc`, `SteinJet.taylorRemainder`.
  - `\label{intro_lip_k_psi_proposed_value}`: `SteinJet.proposalPoly`,
    `SteinJet.evalTensor_taylorRemainder_zero_gOne`, `SteinJet.norm_evalZero_sub_proposalPoly`.
-/

@[expose] public section

open scoped TensorProduct

namespace Papers.arxiv_2404_06849

section SteinJetCore

/-- A `k`-jet `ψ = (ψ^{(0)}, …, ψ^{(k)})` on a subset `S : Set V` taking values in symmetric
continuous linear maps `TensorPower.SymmetricCLM ν W l` for `l ≤ k`. -/
@[ext]
structure SteinJet {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ν : ∀ n : ℕ, Seminorm ℝ (⨂[ℝ]^n V)) (S : Set V) (W : Type*)
    [NormedAddCommGroup W] [NormedSpace ℝ W] (k : ℕ) where
  /-- Component symmetric operator `ψ^{(l)}(x)` of order `l : Fin (k + 1)` at `x : S`. -/
  coeff : ∀ l : Fin (k + 1), S → TensorPower.SymmetricCLM ν W l

namespace SteinJet

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

section BasicOps

variable {ν : ∀ n : ℕ, Seminorm ℝ (⨂[ℝ]^n V)} {S : Set V} {k : ℕ}

noncomputable instance : Zero (SteinJet ν S W k) := ⟨⟨0⟩⟩
noncomputable instance : Add (SteinJet ν S W k) := ⟨fun ψ₁ ψ₂ ↦ ⟨ψ₁.coeff + ψ₂.coeff⟩⟩
noncomputable instance : Neg (SteinJet ν S W k) := ⟨fun ψ ↦ ⟨-ψ.coeff⟩⟩
noncomputable instance : Sub (SteinJet ν S W k) := ⟨fun ψ₁ ψ₂ ↦ ⟨ψ₁.coeff - ψ₂.coeff⟩⟩
noncomputable instance : SMul ℝ (SteinJet ν S W k) := ⟨fun c ψ ↦ ⟨c • ψ.coeff⟩⟩

noncomputable instance : AddCommGroup (SteinJet ν S W k) where
  add_assoc a b c := by ext l x; exact add_assoc _ _ _
  zero_add a := by ext l x; exact zero_add _
  add_zero a := by ext l x; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext l x; exact neg_add_cancel _
  add_comm a b := by ext l x; exact add_comm _ _
  sub_eq_add_neg a b := by ext l x; exact sub_eq_add_neg _ _

noncomputable instance : Module ℝ (SteinJet ν S W k) where
  one_smul a := by ext l x; exact one_smul _ _
  mul_smul c₁ c₂ a := by ext l x; exact mul_smul _ _ _
  smul_zero c := by ext l x; exact smul_zero _
  smul_add c a b := by ext l x; exact smul_add _ _ _
  add_smul c₁ c₂ a := by ext l x; exact add_smul _ _ _
  zero_smul a := by ext l x; exact zero_smul _ _

@[simp, grind =] theorem coeff_zero (l : Fin (k + 1)) (x : S) :
    (0 : SteinJet ν S W k).coeff l x = 0 := rfl
@[simp, grind =] theorem coeff_add (ψ₁ ψ₂ : SteinJet ν S W k) (l : Fin (k + 1)) (x : S) :
    (ψ₁ + ψ₂).coeff l x = ψ₁.coeff l x + ψ₂.coeff l x := rfl
@[simp, grind =] theorem coeff_sub (ψ₁ ψ₂ : SteinJet ν S W k) (l : Fin (k + 1)) (x : S) :
    (ψ₁ - ψ₂).coeff l x = ψ₁.coeff l x - ψ₂.coeff l x := rfl
@[simp, grind =] theorem coeff_neg (ψ : SteinJet ν S W k) (l : Fin (k + 1)) (x : S) :
    (-ψ).coeff l x = -ψ.coeff l x := rfl
@[simp, grind =] theorem coeff_smul (c : ℝ) (ψ : SteinJet ν S W k) (l : Fin (k + 1)) (x : S) :
    (c • ψ).coeff l x = c • ψ.coeff l x := rfl

/-- `ℕ`-indexed derivative accessor `ψ^{(l)}(x)`, returning `0` for `l > k`. -/
noncomputable def deriv (ψ : SteinJet ν S W k) (l : ℕ) (x : S) : TensorPower.SymmetricCLM ν W l :=
  if hl : l ≤ k then ψ.coeff ⟨l, Nat.lt_succ_of_le hl⟩ x else 0

/-- Definitional unfolding of `SteinJet.deriv`. -/
theorem deriv_def (ψ : SteinJet ν S W k) (l : ℕ) (x : S) :
    ψ.deriv l x = if hl : l ≤ k then ψ.coeff ⟨l, Nat.lt_succ_of_le hl⟩ x else 0 := rfl

@[simp, grind =]
theorem deriv_of_le (ψ : SteinJet ν S W k) {l : ℕ} (hl : l ≤ k) (x : S) :
    ψ.deriv l x = ψ.coeff ⟨l, Nat.lt_succ_of_le hl⟩ x :=
  dite_eq_left hl

@[simp, grind =]
theorem deriv_of_gt (ψ : SteinJet ν S W k) {l : ℕ} (hl : k < l) (x : S) :
    ψ.deriv l x = 0 :=
  dite_eq_right (Nat.not_le.mpr hl)

@[simp, grind =] theorem deriv_zero (l : ℕ) (x : S) :
    (0 : SteinJet ν S W k).deriv l x = 0 := by
  by_cases hl : l ≤ k <;> simp [deriv_def, hl]

@[simp, grind =] theorem deriv_add (ψ₁ ψ₂ : SteinJet ν S W k) (l : ℕ) (x : S) :
    (ψ₁ + ψ₂).deriv l x = ψ₁.deriv l x + ψ₂.deriv l x := by
  by_cases hl : l ≤ k <;> simp [deriv_def, hl]

@[simp, grind =] theorem deriv_sub (ψ₁ ψ₂ : SteinJet ν S W k) (l : ℕ) (x : S) :
    (ψ₁ - ψ₂).deriv l x = ψ₁.deriv l x - ψ₂.deriv l x := by
  by_cases hl : l ≤ k <;> simp [deriv_def, hl]

@[simp, grind =] theorem deriv_neg (ψ : SteinJet ν S W k) (l : ℕ) (x : S) :
    (-ψ).deriv l x = -ψ.deriv l x := by
  by_cases hl : l ≤ k <;> simp [deriv_def, hl]

@[simp, grind =] theorem deriv_smul (c : ℝ) (ψ : SteinJet ν S W k) (l : ℕ) (x : S) :
    (c • ψ).deriv l x = c • ψ.deriv l x := by
  by_cases hl : l ≤ k <;> simp [deriv_def, hl]

/-- Extensionality for `SteinJet` in terms of `SteinJet.deriv` for all `l ≤ k`. -/
theorem ext_deriv {ψ₁ ψ₂ : SteinJet ν S W k} (h : ∀ l ≤ k, ∀ x : S, ψ₁.deriv l x = ψ₂.deriv l x) :
    ψ₁ = ψ₂ := by
  ext l x v
  have h1 := h l.1 (Nat.le_of_lt_succ l.2) x
  rw [deriv_of_le _ (Nat.le_of_lt_succ l.2), deriv_of_le _ (Nat.le_of_lt_succ l.2)] at h1
  exact congrArg (fun A ↦ A.evalTensor v) h1

/-- Casting a tensor along `m = n` agrees with evaluating the corresponding `SteinJet.deriv`. -/
theorem evalTensor_deriv_cast (ψ : SteinJet ν S W k) {m n : ℕ} (h : m = n) (x : S)
    (v : ⨂[ℝ]^m V) :
    (ψ.deriv n x).evalTensor (TensorPower.cast ℝ V h v) = (ψ.deriv m x).evalTensor v := by
  subst h; simp

/-- Degree-0 evaluation `ψ^{(0)}(x) ∈ W` via `1 : ⨂[ℝ]^0 V`. -/
noncomputable def evalZero (ψ : SteinJet ν S W k) (x : S) : W :=
  (ψ.deriv 0 x).evalTensor (GradedMonoid.GOne.one (A := fun n ↦ ⨂[ℝ]^n V))

/-- Definitional unfolding of `SteinJet.evalZero`. -/
theorem evalZero_def (ψ : SteinJet ν S W k) (x : S) :
    ψ.evalZero x = (ψ.deriv 0 x).evalTensor (GradedMonoid.GOne.one (A := fun n ↦ ⨂[ℝ]^n V)) :=
  rfl

@[simp, grind =] theorem evalZero_zero (x : S) : (0 : SteinJet ν S W k).evalZero x = 0 := by
  simp only [evalZero_def, deriv_zero, TensorPower.SymmetricCLM.evalTensor_zero]
@[simp, grind =] theorem evalZero_add (ψ₁ ψ₂ : SteinJet ν S W k) (x : S) :
    (ψ₁ + ψ₂).evalZero x = ψ₁.evalZero x + ψ₂.evalZero x := by
  simp only [evalZero_def, deriv_add, TensorPower.SymmetricCLM.evalTensor_add]
@[simp, grind =] theorem evalZero_sub (ψ₁ ψ₂ : SteinJet ν S W k) (x : S) :
    (ψ₁ - ψ₂).evalZero x = ψ₁.evalZero x - ψ₂.evalZero x := by
  simp only [evalZero_def, deriv_sub, TensorPower.SymmetricCLM.evalTensor_sub]
@[simp, grind =] theorem evalZero_neg (ψ : SteinJet ν S W k) (x : S) :
    (-ψ).evalZero x = -ψ.evalZero x := by
  simp only [evalZero_def, deriv_neg, TensorPower.SymmetricCLM.evalTensor_neg]
@[simp, grind =] theorem evalZero_smul (c : ℝ) (ψ : SteinJet ν S W k) (x : S) :
    (c • ψ).evalZero x = c • ψ.evalZero x := by
  simp only [evalZero_def, deriv_smul, TensorPower.SymmetricCLM.evalTensor_smul]

/-- Norm identification `‖ψ.evalZero x‖ = ‖ψ.deriv 0 x‖` under an admissible norm family `ν`. -/
theorem norm_evalZero (hν : TensorPower.IsAdmissibleNorm ν) (ψ : SteinJet ν S W k) (x : S) :
    ‖ψ.evalZero x‖ = ‖ψ.deriv 0 x‖ :=
  (TensorPower.SymmetricCLM.levelZeroLinearIsometryEquiv hν).norm_map (ψ.deriv 0 x)

/-- Truncate a `k`-jet `ψ` to order `q ≤ k` (`ψ_{[q]}`). -/
def trunc {q : ℕ} (hq : q ≤ k) (ψ : SteinJet ν S W k) : SteinJet ν S W q where
  coeff l x := ψ.coeff ⟨l.1, lt_of_lt_of_le l.2 (Nat.succ_le_succ hq)⟩ x

/-- Definitional unfolding of `SteinJet.trunc`. -/
theorem trunc_def {q : ℕ} (hq : q ≤ k) (ψ : SteinJet ν S W k) :
    ψ.trunc hq = ⟨fun l x ↦ ψ.coeff ⟨l.1, lt_of_lt_of_le l.2 (Nat.succ_le_succ hq)⟩ x⟩ := rfl

@[simp, grind =]
theorem coeff_trunc {q : ℕ} (hq : q ≤ k) (ψ : SteinJet ν S W k) (l : Fin (q + 1)) (x : S) :
    (ψ.trunc hq).coeff l x = ψ.coeff ⟨l.1, lt_of_lt_of_le l.2 (Nat.succ_le_succ hq)⟩ x := rfl

/-- Truncating `ψ` to order `q ≤ k` preserves `deriv l` for all `l ≤ q`. -/
@[grind =]
theorem deriv_trunc {q : ℕ} (hq : q ≤ k) (ψ : SteinJet ν S W k) {l : ℕ} (hl : l ≤ q) (x : S) :
    (ψ.trunc hq).deriv l x = ψ.deriv l x := by
  simp [deriv_of_le, hl, hl.trans hq]

@[simp, grind =]
theorem evalZero_trunc {q : ℕ} (hq : q ≤ k) (ψ : SteinJet ν S W k) (x : S) :
    (ψ.trunc hq).evalZero x = ψ.evalZero x := by
  rw [evalZero_def, evalZero_def, deriv_trunc hq ψ (Nat.zero_le q)]

@[simp, grind =]
theorem trunc_trunc {q₁ q₂ : ℕ} (hq₁ : q₁ ≤ q₂) (hq₂ : q₂ ≤ k) (ψ : SteinJet ν S W k) :
    (ψ.trunc hq₂).trunc hq₁ = ψ.trunc (hq₁.trans hq₂) := rfl

@[simp, grind =] theorem trunc_rfl (ψ : SteinJet ν S W k) : ψ.trunc le_rfl = ψ := rfl

/-- Bundled linear map `SteinJet.trunc hq`. -/
noncomputable def truncLinearMap {q : ℕ} (hq : q ≤ k) :
    SteinJet ν S W k →ₗ[ℝ] SteinJet ν S W q where
  toFun := trunc hq
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem truncLinearMap_apply {q : ℕ} (hq : q ≤ k) (ψ : SteinJet ν S W k) :
    truncLinearMap hq ψ = ψ.trunc hq := rfl

/-- Restrict a `k`-jet from `S : Set V` to a subset `T ⊆ S`. -/
def restrict {T : Set V} (hTS : T ⊆ S) (ψ : SteinJet ν S W k) : SteinJet ν T W k where
  coeff l x := ψ.coeff l ⟨x.1, hTS x.2⟩

/-- Definitional unfolding of `SteinJet.restrict`. -/
theorem restrict_def {T : Set V} (hTS : T ⊆ S) (ψ : SteinJet ν S W k) :
    ψ.restrict hTS = ⟨fun l x ↦ ψ.coeff l ⟨x.1, hTS x.2⟩⟩ := rfl

@[simp, grind =]
theorem deriv_restrict {T : Set V} (hTS : T ⊆ S) (ψ : SteinJet ν S W k) (l : ℕ) (x : T) :
    (ψ.restrict hTS).deriv l x = ψ.deriv l ⟨x.1, hTS x.2⟩ := by
  by_cases hl : l ≤ k <;> simp [deriv_def, restrict_def, hl]

@[simp, grind =]
theorem evalZero_restrict {T : Set V} (hTS : T ⊆ S) (ψ : SteinJet ν S W k) (x : T) :
    (ψ.restrict hTS).evalZero x = ψ.evalZero ⟨x.1, hTS x.2⟩ := by
  rw [evalZero_def, evalZero_def, deriv_restrict]

@[simp, grind =]
theorem restrict_trunc {T : Set V} (hTS : T ⊆ S) {q : ℕ} (hq : q ≤ k) (ψ : SteinJet ν S W k) :
    (ψ.trunc hq).restrict hTS = (ψ.restrict hTS).trunc hq := rfl

/-- Bundled linear map `SteinJet.restrict hTS`. -/
noncomputable def restrictLinearMap {T : Set V} (hTS : T ⊆ S) :
    SteinJet ν S W k →ₗ[ℝ] SteinJet ν T W k where
  toFun := restrict hTS
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem restrictLinearMap_apply {T : Set V} (hTS : T ⊆ S) (ψ : SteinJet ν S W k) :
    restrictLinearMap hTS ψ = ψ.restrict hTS := rfl

/-- Construct a `0`-jet from a function `f : S → W` under an admissible norm family `ν`. -/
noncomputable def ofFun (hν : TensorPower.IsAdmissibleNorm ν) (f : S → W) : SteinJet ν S W 0 where
  coeff l x := match l with
    | ⟨0, _⟩ => (TensorPower.SymmetricCLM.levelZeroLinearIsometryEquiv hν).symm (f x)

@[simp, grind =]
theorem evalZero_ofFun (hν : TensorPower.IsAdmissibleNorm ν) (f : S → W) (x : S) :
    (ofFun hν f).evalZero x = f x := by
  rw [evalZero_def, deriv_of_le _ le_rfl]
  simp only [ofFun, TensorPower.SymmetricCLM.evalTensor_levelZeroLinearIsometryEquiv_symm,
    TensorPower.gOne_def, PiTensorProduct.isEmptyEquiv_apply_tprod, one_smul]

/-- Construct a `k`-jet on `S : Set ℝ` from scalar derivative functions `Fin (k + 1) → S → W`. -/
noncomputable def ofRealCoeffs {ν : ∀ n : ℕ, Seminorm ℝ (⨂[ℝ]^n ℝ)}
    (hν : TensorPower.IsAdmissibleNorm ν) {S : Set ℝ} {k : ℕ}
    (c : Fin (k + 1) → S → W) : SteinJet ν S W k where
  coeff l x := TensorPower.SymmetricCLM.ofRealScalar hν l.1 (c l x)

@[simp, grind =]
theorem coeff_ofRealCoeffs {ν : ∀ n : ℕ, Seminorm ℝ (⨂[ℝ]^n ℝ)}
    (hν : TensorPower.IsAdmissibleNorm ν) {S : Set ℝ} {k : ℕ}
    (c : Fin (k + 1) → S → W) (l : Fin (k + 1)) (x : S) :
    (ofRealCoeffs hν c).coeff l x = TensorPower.SymmetricCLM.ofRealScalar hν l.1 (c l x) := rfl

/-- Evaluating `(ofRealCoeffs hν c).deriv l x` on `tprodPow ℝ l r` for `l ≤ k` yields
`r ^ l • c ⟨l, _⟩ x`. -/
@[grind =]
theorem evalTensor_deriv_ofRealCoeffs {ν : ∀ n : ℕ, Seminorm ℝ (⨂[ℝ]^n ℝ)}
    (hν : TensorPower.IsAdmissibleNorm ν) {S : Set ℝ} {k : ℕ}
    (c : Fin (k + 1) → S → W) {l : ℕ} (hl : l ≤ k) (x : S) (r : ℝ) :
    ((ofRealCoeffs hν c).deriv l x).evalTensor (TensorPower.tprodPow ℝ l r) =
      r ^ l • c ⟨l, Nat.lt_succ_of_le hl⟩ x := by
  rw [deriv_of_le _ hl]
  simp [TensorPower.tprodPow_def]

private lemma tprodPow_zero_eq_gOne' {U : Type*} [AddCommMonoid U] [Module ℝ U] (x : U) :
    TensorPower.tprodPow ℝ 0 x = GradedMonoid.GOne.one (A := fun n ↦ ⨂[ℝ]^n U) := by
  rw [TensorPower.tprodPow_def, TensorPower.gOne_def]
  congr 1; exact Subsingleton.elim _ _

@[simp, grind =]
theorem evalZero_ofRealCoeffs {ν : ∀ n : ℕ, Seminorm ℝ (⨂[ℝ]^n ℝ)}
    (hν : TensorPower.IsAdmissibleNorm ν) {S : Set ℝ} {k : ℕ}
    (c : Fin (k + 1) → S → W) (x : S) :
    (ofRealCoeffs hν c).evalZero x = c 0 x := by
  rw [evalZero_def, ← tprodPow_zero_eq_gOne' (1 : ℝ),
    evalTensor_deriv_ofRealCoeffs hν c (Nat.zero_le k) x 1, pow_zero, one_smul]
  rfl

/-- Operator norm of `(ofRealCoeffs hν c).deriv l x` equals `‖c ⟨l, _⟩ x‖` for `l ≤ k`. -/
@[grind =]
theorem norm_deriv_ofRealCoeffs {ν : ∀ n : ℕ, Seminorm ℝ (⨂[ℝ]^n ℝ)}
    (hν : TensorPower.IsAdmissibleNorm ν) {S : Set ℝ} {k : ℕ}
    (c : Fin (k + 1) → S → W) {l : ℕ} (hl : l ≤ k) (x : S) :
    ‖(ofRealCoeffs hν c).deriv l x‖ = ‖c ⟨l, Nat.lt_succ_of_le hl⟩ x‖ := by
  rw [deriv_of_le _ hl, coeff_ofRealCoeffs]
  exact (TensorPower.SymmetricCLM.ofRealScalar hν l).norm_map _

end BasicOps

section TaylorAndProposal

variable {ν : ∀ n : ℕ, Seminorm ℝ (⨂[ℝ]^n V)} {S : Set V} {k : ℕ}

private lemma tprodPow_zero_eq_gOne (x : V) :
    TensorPower.tprodPow ℝ 0 x = GradedMonoid.GOne.one (A := fun n ↦ ⨂[ℝ]^n V) := by
  rw [TensorPower.tprodPow_def, TensorPower.gOne_def]
  congr 1; exact Subsingleton.elim _ _

private lemma gMul_tprodPow_zero (j : ℕ) (v : ⨂[ℝ]^j V) (y : V) :
    GradedMonoid.GMul.mul (A := fun n ↦ ⨂[ℝ]^n V) v (TensorPower.tprodPow ℝ 0 y) =
      TensorPower.cast ℝ V (add_zero j).symm v := by
  rw [tprodPow_zero_eq_gOne]
  apply (TensorPower.cast ℝ V (add_zero j)).injective
  rw [TensorPower.mul_one, TensorPower.cast_cast, TensorPower.cast_refl, LinearEquiv.refl_apply]

private noncomputable def gMulLeftLin (s : ℕ) (y : V) (j : ℕ) :
    ⨂[ℝ]^j V →ₗ[ℝ] ⨂[ℝ]^(j + s) V where
  toFun v := GradedMonoid.GMul.mul (A := fun n ↦ ⨂[ℝ]^n V) v (TensorPower.tprodPow ℝ s y)
  map_add' v₁ v₂ := by
    rw [TensorPower.gMul_eq_coe_linearMap, map_add, LinearMap.add_apply]; rfl
  map_smul' c v := by
    rw [TensorPower.gMul_eq_coe_linearMap, map_smul, LinearMap.smul_apply, RingHom.id_apply]; rfl

private lemma reindex_gMul_tprodPow {j s : ℕ} (ρ : Equiv.Perm (Fin j)) (v : ⨂[ℝ]^j V) (y : V) :
    GradedMonoid.GMul.mul (A := fun n ↦ ⨂[ℝ]^n V)
        (PiTensorProduct.reindex ℝ (fun _ ↦ V) ρ v) (TensorPower.tprodPow ℝ s y) =
      PiTensorProduct.reindex ℝ (fun _ ↦ V)
        ((finSumFinEquiv.symm.trans (Equiv.sumCongr ρ (Equiv.refl (Fin s)))).trans
          finSumFinEquiv)
        (GradedMonoid.GMul.mul (A := fun n ↦ ⨂[ℝ]^n V) v (TensorPower.tprodPow ℝ s y)) := by
  let ρ' : Equiv.Perm (Fin (j + s)) :=
    (finSumFinEquiv.symm.trans (Equiv.sumCongr ρ (Equiv.refl (Fin s)))).trans finSumFinEquiv
  let L₁ : ⨂[ℝ]^j V →ₗ[ℝ] ⨂[ℝ]^(j + s) V :=
    (gMulLeftLin s y j).comp (PiTensorProduct.reindex ℝ (fun _ ↦ V) ρ).toLinearMap
  let L₂ : ⨂[ℝ]^j V →ₗ[ℝ] ⨂[ℝ]^(j + s) V :=
    (PiTensorProduct.reindex ℝ (fun _ ↦ V) ρ').toLinearMap.comp (gMulLeftLin s y j)
  suffices L₁ = L₂ from LinearMap.congr_fun this v
  ext a
  simp only [L₁, L₂, gMulLeftLin, LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearMap.coe_mk, AddHom.coe_mk, PiTensorProduct.reindex_tprod,
    TensorPower.tprodPow_def, TensorPower.tprod_mul_tprod]
  congr 1; ext i
  refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
  · simp [ρ', Equiv.sumCongr_apply, finSumFinEquiv_apply_left]
  · simp [ρ', Equiv.sumCongr_apply, finSumFinEquiv_apply_right]

/-- The `j`-th Taylor remainder operator `R^ψ_j(z, p) : TensorPower.SymmetricCLM ν W j` at
basepoint `z : S` and evaluation point `p : S`. -/
noncomputable def taylorRemainder (hν : TensorPower.IsAdmissibleNorm ν) (ψ : SteinJet ν S W k)
    (j : ℕ) (z p : S) : TensorPower.SymmetricCLM ν W j :=
  let f : ⨂[ℝ]^j V →ₗ[ℝ] W :=
    { toFun := fun v ↦ (ψ.deriv j p).evalTensor v -
        ∑ s ∈ Finset.range (k - j + 1), ((s.factorial : ℝ)⁻¹) •
          (ψ.deriv (j + s) z).evalTensor
            (GradedMonoid.GMul.mul (A := fun n ↦ ⨂[ℝ]^n V) v
              (TensorPower.tprodPow ℝ s ((p : V) - (z : V))))
      map_add' := fun v₁ v₂ ↦ by
        simp only [TensorPower.SymmetricCLM.evalTensor_tensor_add,
          TensorPower.gMul_eq_coe_linearMap, map_add, LinearMap.add_apply, smul_add,
          Finset.sum_add_distrib]
        abel
      map_smul' := fun c v ↦ by
        simp only [TensorPower.SymmetricCLM.evalTensor_tensor_smul,
          TensorPower.gMul_eq_coe_linearMap, map_smul, LinearMap.smul_apply, smul_sub,
          RingHom.id_apply]
        congr 1; rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun s _ ↦ smul_comm _ _ _ }
  let C : ℝ := ‖ψ.deriv j p‖ + ∑ s ∈ Finset.range (k - j + 1),
    ((s.factorial : ℝ)⁻¹) * ‖ψ.deriv (j + s) z‖ * ‖(p : V) - (z : V)‖ ^ s
  TensorPower.SymmetricCLM.mkOfBound f C
    (fun v ↦ by
      have htri : ‖f v‖ ≤ ‖(ψ.deriv j p).evalTensor v‖ +
          ∑ s ∈ Finset.range (k - j + 1),
            ‖((s.factorial : ℝ)⁻¹) • (ψ.deriv (j + s) z).evalTensor
              (GradedMonoid.GMul.mul (A := fun n ↦ ⨂[ℝ]^n V) v
                (TensorPower.tprodPow ℝ s ((p : V) - (z : V))))‖ :=
        (norm_sub_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
      refine htri.trans ?_
      rw [add_mul, Finset.sum_mul]
      refine add_le_add ((ψ.deriv j p).norm_evalTensor_le v) (Finset.sum_le_sum fun s _ ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      calc
        ((s.factorial : ℝ)⁻¹) *
            ‖(ψ.deriv (j + s) z).evalTensor
              (GradedMonoid.GMul.mul (A := fun n ↦ ⨂[ℝ]^n V) v
                (TensorPower.tprodPow ℝ s ((p : V) - (z : V))))‖
          ≤ ((s.factorial : ℝ)⁻¹) * (‖ψ.deriv (j + s) z‖ *
              (ν j v * ‖(p : V) - (z : V)‖ ^ s)) := by
            have hle := (ψ.deriv (j + s) z).norm_evalTensor_le
              (GradedMonoid.GMul.mul (A := fun n ↦ ⨂[ℝ]^n V) v
                (TensorPower.tprodPow ℝ s ((p : V) - (z : V))))
            rw [hν.mul_eq, hν.tprodPow_eq] at hle
            exact mul_le_mul_of_nonneg_left hle (by positivity)
        _ = ((s.factorial : ℝ)⁻¹) * ‖ψ.deriv (j + s) z‖ * ‖(p : V) - (z : V)‖ ^ s * ν j v := by
            ring)
    (fun ρ v ↦ by
      simp only [f, LinearMap.coe_mk, AddHom.coe_mk, TensorPower.SymmetricCLM.evalTensor_reindex]
      congr 1
      exact Finset.sum_congr rfl fun s _ ↦ by
        rw [reindex_gMul_tprodPow, TensorPower.SymmetricCLM.evalTensor_reindex])

@[simp, grind =]
theorem evalTensor_taylorRemainder (hν : TensorPower.IsAdmissibleNorm ν) (ψ : SteinJet ν S W k)
    (j : ℕ) (z p : S) (v : ⨂[ℝ]^j V) :
    (ψ.taylorRemainder hν j z p).evalTensor v =
      (ψ.deriv j p).evalTensor v -
        ∑ s ∈ Finset.range (k - j + 1), ((s.factorial : ℝ)⁻¹) •
          (ψ.deriv (j + s) z).evalTensor
            (GradedMonoid.GMul.mul (A := fun n ↦ ⨂[ℝ]^n V) v
              (TensorPower.tprodPow ℝ s ((p : V) - (z : V)))) := rfl

@[simp, grind =]
theorem taylorRemainder_zero_jet (hν : TensorPower.IsAdmissibleNorm ν) (j : ℕ) (z p : S) :
    (0 : SteinJet ν S W k).taylorRemainder hν j z p = 0 := by ext v; simp

@[simp, grind =]
theorem taylorRemainder_add (hν : TensorPower.IsAdmissibleNorm ν) (ψ₁ ψ₂ : SteinJet ν S W k)
    (j : ℕ) (z p : S) :
    (ψ₁ + ψ₂).taylorRemainder hν j z p =
      ψ₁.taylorRemainder hν j z p + ψ₂.taylorRemainder hν j z p := by
  ext v; simp [smul_add, Finset.sum_add_distrib]; abel

@[simp, grind =]
theorem taylorRemainder_sub (hν : TensorPower.IsAdmissibleNorm ν) (ψ₁ ψ₂ : SteinJet ν S W k)
    (j : ℕ) (z p : S) :
    (ψ₁ - ψ₂).taylorRemainder hν j z p =
      ψ₁.taylorRemainder hν j z p - ψ₂.taylorRemainder hν j z p := by
  ext v; simp [smul_sub, Finset.sum_sub_distrib]; abel

@[simp, grind =]
theorem taylorRemainder_neg (hν : TensorPower.IsAdmissibleNorm ν) (ψ : SteinJet ν S W k)
    (j : ℕ) (z p : S) :
    (-ψ).taylorRemainder hν j z p = -ψ.taylorRemainder hν j z p := by
  ext v; simp [Finset.sum_neg_distrib]; abel

@[simp, grind =]
theorem taylorRemainder_smul (hν : TensorPower.IsAdmissibleNorm ν) (c : ℝ) (ψ : SteinJet ν S W k)
    (j : ℕ) (z p : S) :
    (c • ψ).taylorRemainder hν j z p = c • ψ.taylorRemainder hν j z p := by
  ext v; simp [smul_comm _ c, ← Finset.smul_sum, smul_sub]

/-- Evaluating `SteinJet.taylorRemainder` at identical base and evaluation points returns `0`. -/
@[simp, grind =]
theorem taylorRemainder_self (hν : TensorPower.IsAdmissibleNorm ν) (ψ : SteinJet ν S W k)
    (j : ℕ) (x : S) :
    ψ.taylorRemainder hν j x x = 0 := by
  ext v
  rw [evalTensor_taylorRemainder, TensorPower.SymmetricCLM.evalTensor_zero, sub_self,
    Finset.sum_eq_single 0]
  · rw [gMul_tprodPow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
      ψ.evalTensor_deriv_cast (add_zero j).symm x, sub_self]
  · intro s _ hs0
    have : NeZero s := ⟨hs0⟩
    simp [TensorPower.gMul_eq_coe_linearMap]
  · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) hmem

@[simp, grind =]
theorem taylorRemainder_restrict (hν : TensorPower.IsAdmissibleNorm ν) {T : Set V} (hTS : T ⊆ S)
    (ψ : SteinJet ν S W k) (j : ℕ) (z p : T) :
    (ψ.restrict hTS).taylorRemainder hν j z p =
      ψ.taylorRemainder hν j ⟨z.1, hTS z.2⟩ ⟨p.1, hTS p.2⟩ := by ext v; simp

/-- Remainder relation between a truncated jet `ψ.trunc hq` and `ψ` itself for `l ≤ q ≤ k`. -/
theorem evalTensor_taylorRemainder_trunc (hν : TensorPower.IsAdmissibleNorm ν)
    {q : ℕ} (hq : q ≤ k) (ψ : SteinJet ν S W k) {l : ℕ} (hl : l ≤ q) (z p : S) (v : ⨂[ℝ]^l V) :
    ((ψ.trunc hq).taylorRemainder hν l z p).evalTensor v =
      (ψ.taylorRemainder hν l z p).evalTensor v +
        ∑ s ∈ Finset.Ico (q - l + 1) (k - l + 1), ((s.factorial : ℝ)⁻¹) •
          (ψ.deriv (l + s) z).evalTensor
            (GradedMonoid.GMul.mul (A := fun n ↦ ⨂[ℝ]^n V) v
              (TensorPower.tprodPow ℝ s ((p : V) - (z : V)))) := by
  rw [evalTensor_taylorRemainder, evalTensor_taylorRemainder, deriv_trunc hq ψ hl]
  have hsum_q :
      ∑ s ∈ Finset.range (q - l + 1), ((s.factorial : ℝ)⁻¹) •
        ((ψ.trunc hq).deriv (l + s) z).evalTensor
          (GradedMonoid.GMul.mul (A := fun n ↦ ⨂[ℝ]^n V) v
            (TensorPower.tprodPow ℝ s ((p : V) - (z : V)))) =
      ∑ s ∈ Finset.range (q - l + 1), ((s.factorial : ℝ)⁻¹) •
        (ψ.deriv (l + s) z).evalTensor
          (GradedMonoid.GMul.mul (A := fun n ↦ ⨂[ℝ]^n V) v
            (TensorPower.tprodPow ℝ s ((p : V) - (z : V)))) :=
    Finset.sum_congr rfl fun s hs ↦ by
      have hls : l + s ≤ q := by have := Finset.mem_range.mp hs; omega
      rw [deriv_trunc hq ψ hls]
  have hsplit := Finset.sum_range_add_sum_Ico
    (fun s ↦ ((s.factorial : ℝ)⁻¹) • (ψ.deriv (l + s) z).evalTensor
      (GradedMonoid.GMul.mul (A := fun n ↦ ⨂[ℝ]^n V) v
        (TensorPower.tprodPow ℝ s ((p : V) - (z : V))))) (show q - l + 1 ≤ k - l + 1 by omega)
  rw [hsum_q, ← hsplit]; abel

/-- Taylor proposal polynomial `Ψ_x(y) = ∑_{s=0}^k (s!)⁻¹ ψ^{(s)}(x)[(y - x)^{⊗ s}]` based at
`x : S` and evaluated at `y : V`. -/
noncomputable def proposalPoly (ψ : SteinJet ν S W k) (x : S) (y : V) : W :=
  ∑ s ∈ Finset.range (k + 1),
    ((s.factorial : ℝ)⁻¹) • (ψ.deriv s x).evalTensor (TensorPower.tprodPow ℝ s (y - (x : V)))

/-- Definitional unfolding of `SteinJet.proposalPoly`. -/
theorem proposalPoly_def (ψ : SteinJet ν S W k) (x : S) (y : V) :
    ψ.proposalPoly x y =
      ∑ s ∈ Finset.range (k + 1),
        ((s.factorial : ℝ)⁻¹) • (ψ.deriv s x).evalTensor (TensorPower.tprodPow ℝ s (y - (x : V))) :=
  rfl

@[simp, grind =] theorem proposalPoly_zero (x : S) (y : V) :
    (0 : SteinJet ν S W k).proposalPoly x y = 0 := by simp [proposalPoly_def]
@[simp, grind =] theorem proposalPoly_add (ψ₁ ψ₂ : SteinJet ν S W k) (x : S) (y : V) :
    (ψ₁ + ψ₂).proposalPoly x y = ψ₁.proposalPoly x y + ψ₂.proposalPoly x y := by
  simp [proposalPoly_def, smul_add, Finset.sum_add_distrib]
@[simp, grind =] theorem proposalPoly_sub (ψ₁ ψ₂ : SteinJet ν S W k) (x : S) (y : V) :
    (ψ₁ - ψ₂).proposalPoly x y = ψ₁.proposalPoly x y - ψ₂.proposalPoly x y := by
  simp [proposalPoly_def, smul_sub, Finset.sum_sub_distrib]
@[simp, grind =] theorem proposalPoly_neg (ψ : SteinJet ν S W k) (x : S) (y : V) :
    (-ψ).proposalPoly x y = -ψ.proposalPoly x y := by simp [proposalPoly_def]
@[simp, grind =] theorem proposalPoly_smul (c : ℝ) (ψ : SteinJet ν S W k) (x : S) (y : V) :
    (c • ψ).proposalPoly x y = c • ψ.proposalPoly x y := by
  simp [proposalPoly_def, smul_comm _ c, Finset.smul_sum]

@[simp, grind =]
theorem proposalPoly_self (ψ : SteinJet ν S W k) (x : S) :
    ψ.proposalPoly x (x : V) = ψ.evalZero x := by
  rw [proposalPoly_def, sub_self, Finset.sum_eq_single 0]
  · rw [tprodPow_zero_eq_gOne, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, evalZero_def]
  · intro s _ hs0; have : NeZero s := ⟨hs0⟩; simp
  · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ k)) hmem

/-- Relation between `ψ.taylorRemainder hν 0 x y` and `ψ.evalZero y - ψ.proposalPoly x y`. -/
theorem evalTensor_taylorRemainder_zero_gOne (hν : TensorPower.IsAdmissibleNorm ν)
    (ψ : SteinJet ν S W k) (x y : S) :
    (ψ.taylorRemainder hν 0 x y).evalTensor (GradedMonoid.GOne.one (A := fun n ↦ ⨂[ℝ]^n V)) =
      ψ.evalZero y - ψ.proposalPoly x (y : V) := by
  rw [evalTensor_taylorRemainder hν, Nat.sub_zero, ← evalZero_def, proposalPoly_def]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hmul : GradedMonoid.GMul.mul (A := fun n ↦ ⨂[ℝ]^n V)
      (GradedMonoid.GOne.one (A := fun n ↦ ⨂[ℝ]^n V))
      (TensorPower.tprodPow ℝ s ((y : V) - (x : V))) =
      TensorPower.cast ℝ V (zero_add s).symm (TensorPower.tprodPow ℝ s ((y : V) - (x : V))) := by
    apply (TensorPower.cast ℝ V (zero_add s)).injective
    rw [TensorPower.one_mul, TensorPower.cast_cast, TensorPower.cast_refl, LinearEquiv.refl_apply]
  rw [hmul, ψ.evalTensor_deriv_cast (zero_add s).symm x]

/-- Norm identity `‖ψ.taylorRemainder hν 0 x y‖ = ‖ψ.evalZero y - ψ.proposalPoly x y‖`. -/
theorem norm_evalZero_sub_proposalPoly (hν : TensorPower.IsAdmissibleNorm ν)
    (ψ : SteinJet ν S W k) (x y : S) :
    ‖ψ.evalZero y - ψ.proposalPoly x (y : V)‖ = ‖ψ.taylorRemainder hν 0 x y‖ := by
  rw [← evalTensor_taylorRemainder_zero_gOne hν]
  exact (TensorPower.SymmetricCLM.levelZeroLinearIsometryEquiv hν).norm_map
    (ψ.taylorRemainder hν 0 x y)

end TaylorAndProposal

end SteinJet

end SteinJetCore

end Papers.arxiv_2404_06849
