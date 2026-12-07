module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdelaziz Bounhar, Mireille Sarkiss,
   Michèle Wigger, "Distributed Detection under Stringent Resource Constraints",
   arXiv:2601.07989 (v1), https://arxiv.org/abs/2601.07989. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_07989.SublinearCost
public import Papers.arxiv_2601_07989.ExpectedCostConverse
public import Papers.arxiv_2601_07989.ExpectedCostAchievability

/-!
# Optimal Stein Exponents under Expected Resource Constraints (Theorem 3)

Assembly of Section IV (`\label{thm:expected}`, `\eqref{eq:IIIa}`, `\eqref{eq:IIIb}`,
`\eqref{eq:IIIc}` / `\eqref{eq:IIId}`) of Bounhar–Sarkiss–Wigger (`arXiv:2601.07989v1`) under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Case 1 (`HasZeroErrorInputPair Γ`)**: `expCostBoth_case1_achievable`,
   `expCostH0_case1_achievable`, and `thm_expected_case1`, matching the almost-sure cost exponent
   `exponentE1 P Q` under both `H = 0` and both-hypotheses expected-cost constraints.
2. **Case 2 (`¬ HasZeroErrorInputPair Γ`)**: `expCostBoth_case2_le_exponentE1`,
   `expCostBoth_case2_le_exponentE2`, `thm_expected_case2_H0`, and `thm_expected_case2_both`,
   establishing `min E₁ E₂` under `H = 0` and `min E₁ (min E₂ E₃)` under both hypotheses.
3. **Theorem 3 (`thm_expected`)**: Full dichotomy combining both cases.
-/

public section

open InformationTheory

namespace Papers.arxiv_2601_07989

/-! ### 1. Case 1 achievability and Theorem 3 Case 1 (`\eqref{eq:IIIa}`) -/

/-- **Theorem 3, Case 1 achievability under both hypotheses** (`\eqref{eq:IIIa}` lower bound):
when `HasZeroErrorInputPair Γ`, `Q` has full support, `IsZeroCostFn c`, `IsSublinearCostSeq C`,
and `0 ≤ ε`, `exponentE1 P Q ≤ steinExponentExpCostBoth P Q Γ c C ε`. -/
theorem expCostBoth_case1_achievable {U V X Y : Type*} [Fintype U] [Fintype V] [Finite X]
    [Zero X] [Fintype Y] (P Q : PMF (U × V)) (hQ : ∀ uv : U × V, 0 < Q uv)
    (Γ : DiscreteChannel X Y) (hconn : HasZeroErrorInputPair Γ) {c : X → ℝ} (hc : IsZeroCostFn c)
    {C : ℕ → ℝ} (hC : IsSublinearCostSeq C) {ε : ℝ} (hε : 0 ≤ ε) :
    exponentE1 P Q ≤ steinExponentExpCostBoth P Q Γ c C ε :=
  (strCost_case1_achievable P Q hQ Γ hconn hc hC hε).trans
    (steinExponentStrCost_le_steinExponentExpCostBoth P Q Γ c
      ((isSublinearCostSeq_def C).mp hC).1 ε)

/-- **Theorem 3, Case 1 achievability under `H = 0`** (`\eqref{eq:IIIa}` lower bound):
`exponentE1 P Q ≤ steinExponentExpCostH0 P Q Γ c C ε`. -/
theorem expCostH0_case1_achievable {U V X Y : Type*} [Fintype U] [Fintype V] [Finite X]
    [Zero X] [Fintype Y] (P Q : PMF (U × V)) (hQ : ∀ uv : U × V, 0 < Q uv)
    (Γ : DiscreteChannel X Y) (hconn : HasZeroErrorInputPair Γ) {c : X → ℝ} (hc : IsZeroCostFn c)
    {C : ℕ → ℝ} (hC : IsSublinearCostSeq C) {ε : ℝ} (hε : 0 ≤ ε) :
    exponentE1 P Q ≤ steinExponentExpCostH0 P Q Γ c C ε :=
  (expCostBoth_case1_achievable P Q hQ Γ hconn hc hC hε).trans
    (steinExponentExpCostBoth_le_steinExponentExpCostH0 P Q Γ c C ε)

/-- **Theorem 3, Case 1** (`\eqref{eq:IIIa}`): for a partially-connected DMC
(`HasZeroErrorInputPair Γ`), full-support `Q`, zero-cost function `c`, sublinear expected cost
constraint `C`, and `ε ∈ [0, 1)`, both expected-cost Stein exponents equal `exponentE1 P Q`. -/
theorem thm_expected_case1 {U V X Y : Type*} [Fintype U] [Fintype V] [Finite X] [Zero X]
    [Fintype Y] (P Q : PMF (U × V)) (hQ : ∀ uv : U × V, 0 < Q uv) (Γ : DiscreteChannel X Y)
    (hconn : HasZeroErrorInputPair Γ) {c : X → ℝ} (hc : IsZeroCostFn c) {C : ℕ → ℝ}
    (hC : IsSublinearCostSeq C) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    steinExponentExpCostBoth P Q Γ c C ε = exponentE1 P Q ∧
      steinExponentExpCostH0 P Q Γ c C ε = exponentE1 P Q := by
  have hH0 : steinExponentExpCostH0 P Q Γ c C ε = exponentE1 P Q :=
    le_antisymm (expCostH0_le_exponentE1 P Q hQ Γ hc hC hε1)
      (expCostH0_case1_achievable P Q hQ Γ hconn hc hC hε0)
  have hBoth : steinExponentExpCostBoth P Q Γ c C ε = exponentE1 P Q :=
    le_antisymm
      ((steinExponentExpCostBoth_le_steinExponentExpCostH0 P Q Γ c C ε).trans hH0.le)
      (expCostBoth_case1_achievable P Q hQ Γ hconn hc hC hε0)
  exact ⟨hBoth, hH0⟩

/-! ### 2. Case 2 bounds and Theorem 3 (`\eqref{eq:IIIb}`, `\eqref{eq:IIIc}`) -/

/-- **Theorem 3, Case 2 `E₁` upper bound under both hypotheses**:
`steinExponentExpCostBoth P Q Γ c C ε ≤ exponentE1 P Q`. -/
theorem expCostBoth_case2_le_exponentE1 {U V X Y : Type*} [Fintype U] [Fintype V] [Finite X]
    [Zero X] [Fintype Y] (P Q : PMF (U × V)) (hQ : ∀ uv : U × V, 0 < Q uv)
    (Γ : DiscreteChannel X Y) {c : X → ℝ} (hc : IsZeroCostFn c) {C : ℕ → ℝ}
    (hC : IsSublinearCostSeq C) {ε : ℝ} (hε : ε < 1) :
    steinExponentExpCostBoth P Q Γ c C ε ≤ exponentE1 P Q :=
  (steinExponentExpCostBoth_le_steinExponentExpCostH0 P Q Γ c C ε).trans
    (expCostH0_le_exponentE1 P Q hQ Γ hc hC hε)

/-- **Theorem 3, Case 2 `E₂` upper bound under both hypotheses**:
`steinExponentExpCostBoth P Q Γ c C ε ≤ exponentE2 P Q Γ`. -/
theorem expCostBoth_case2_le_exponentE2 {U V X Y : Type*} [Fintype U] [Fintype V] [Fintype X]
    [Zero X] [DecidableEq X] [Fintype Y] (P Q : PMF (U × V)) (hQ : ∀ uv : U × V, 0 < Q uv)
    (Γ : DiscreteChannel X Y) (hconn : ¬ HasZeroErrorInputPair Γ) {c : X → ℝ}
    (hc : IsZeroCostFn c) {C : ℕ → ℝ} (hC : IsSublinearCostSeq C) {ε : ℝ} (hε : ε < 1) :
    steinExponentExpCostBoth P Q Γ c C ε ≤ exponentE2 P Q Γ :=
  (steinExponentExpCostBoth_le_steinExponentExpCostH0 P Q Γ c C ε).trans
    (expCostH0_case2_le_exponentE2 P Q hQ Γ hconn hc hC hε)

/-- **Theorem 3, Case 2 under `H = 0`** (`\eqref{eq:IIIb}`): for a fully-connected DMC
(`¬ HasZeroErrorInputPair Γ`), full-support `Q`, zero-cost function `c`, sublinear expected cost
constraint `C`, and `ε ∈ [0, 1)`,
`steinExponentExpCostH0 P Q Γ c C ε = min (exponentE1 P Q) (exponentE2 P Q Γ)`. -/
theorem thm_expected_case2_H0 {U V X Y : Type*} [Fintype U] [Fintype V] [Fintype X] [Zero X]
    [DecidableEq X] [Fintype Y] (P Q : PMF (U × V)) (hQ : ∀ uv : U × V, 0 < Q uv)
    (Γ : DiscreteChannel X Y) (hconn : ¬ HasZeroErrorInputPair Γ) {c : X → ℝ}
    (hc : IsZeroCostFn c) {C : ℕ → ℝ} (hC : IsSublinearCostSeq C) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε < 1) :
    steinExponentExpCostH0 P Q Γ c C ε = min (exponentE1 P Q) (exponentE2 P Q Γ) :=
  le_antisymm
    (le_min (expCostH0_le_exponentE1 P Q hQ Γ hc hC hε1)
      (expCostH0_case2_le_exponentE2 P Q hQ Γ hconn hc hC hε1))
    (exponent_le_steinExponentExpCostH0_case2 P Q hQ Γ hconn hc hC hε0)

/-- **Theorem 3, Case 2 under both hypotheses** (`\eqref{eq:IIIc}` / `\eqref{eq:IIId}`): for a
fully-connected DMC (`¬ HasZeroErrorInputPair Γ`), full-support `Q`, zero-cost function `c`,
sublinear expected cost constraint `C`, and `ε ∈ [0, 1)`,
`steinExponentExpCostBoth P Q Γ c C ε` equals
`min (exponentE1 P Q) (min (exponentE2 P Q Γ) (exponentE3 P Q))`. -/
theorem thm_expected_case2_both {U V X Y : Type*} [Fintype U] [Fintype V] [Fintype X] [Zero X]
    [DecidableEq X] [Fintype Y] (P Q : PMF (U × V)) (hQ : ∀ uv : U × V, 0 < Q uv)
    (Γ : DiscreteChannel X Y) (hconn : ¬ HasZeroErrorInputPair Γ) {c : X → ℝ}
    (hc : IsZeroCostFn c) {C : ℕ → ℝ} (hC : IsSublinearCostSeq C) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε < 1) :
    steinExponentExpCostBoth P Q Γ c C ε =
      min (exponentE1 P Q) (min (exponentE2 P Q Γ) (exponentE3 P Q)) :=
  le_antisymm
    (le_min (expCostBoth_case2_le_exponentE1 P Q hQ Γ hc hC hε1)
      (le_min (expCostBoth_case2_le_exponentE2 P Q hQ Γ hconn hc hC hε1)
        (expCostBoth_case2_le_exponentE3 P Q hQ Γ hconn hc hC hε1)))
    (exponent_le_steinExponentExpCostBoth_case2 P Q hQ Γ hconn hc hC hε0)

/-- **Theorem 3** (`\label{thm:expected}`, `\eqref{eq:IIIa}`, `\eqref{eq:IIIb}`,
`\eqref{eq:IIIc}` / `\eqref{eq:IIId}`): complete dichotomy for expected sublinear block-cost
constraints at Type-I error threshold `ε ∈ [0, 1)` when `Q` has full support:
1. If `HasZeroErrorInputPair Γ`, both `steinExponentExpCostBoth` and `steinExponentExpCostH0` equal
   `exponentE1 P Q`.
2. If `¬ HasZeroErrorInputPair Γ`, `steinExponentExpCostH0` equals `min E₁ E₂` and
   `steinExponentExpCostBoth` equals `min E₁ (min E₂ E₃)`. -/
theorem thm_expected {U V X Y : Type*} [Fintype U] [Fintype V] [Fintype X] [Zero X]
    [DecidableEq X] [Fintype Y] (P Q : PMF (U × V)) (hQ : ∀ uv : U × V, 0 < Q uv)
    (Γ : DiscreteChannel X Y) {c : X → ℝ} (hc : IsZeroCostFn c) {C : ℕ → ℝ}
    (hC : IsSublinearCostSeq C) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    (HasZeroErrorInputPair Γ →
      steinExponentExpCostBoth P Q Γ c C ε = exponentE1 P Q ∧
        steinExponentExpCostH0 P Q Γ c C ε = exponentE1 P Q) ∧
    (¬ HasZeroErrorInputPair Γ →
      steinExponentExpCostH0 P Q Γ c C ε = min (exponentE1 P Q) (exponentE2 P Q Γ) ∧
        steinExponentExpCostBoth P Q Γ c C ε =
          min (exponentE1 P Q) (min (exponentE2 P Q Γ) (exponentE3 P Q))) :=
  ⟨fun hconn ↦ thm_expected_case1 P Q hQ Γ hconn hc hC hε0 hε1,
   fun hnconn ↦ ⟨thm_expected_case2_H0 P Q hQ Γ hnconn hc hC hε0 hε1,
     thm_expected_case2_both P Q hQ Γ hnconn hc hC hε0 hε1⟩⟩

end Papers.arxiv_2601_07989

end
