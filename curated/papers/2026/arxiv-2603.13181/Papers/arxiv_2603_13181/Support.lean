module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander V. Gheorghiu, "Verification of
   Robust Properties for Access Control Policies", arXiv:2603.13181,
   https://arxiv.org/abs/2603.13181. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_13181.ProofSearch
public import Mathlib.Data.Set.Insert

/-! # Base-Extension Semantics and Support Judgment for Robust Properties

This module formalizes Section 3 of Alexander V. Gheorghiu, *Verification of Robust Properties
for Access Control Policies* (`arXiv:2603.13181`), specifically Figure 1 (`fig:support`,
`main.tex:629-660`) and Proposition 6 (`prop:monotonicity`, `main.tex:691-705`):

- `SupportsWith` and `CondSupportsWith`: the support judgment `⊩_P φ` and conditional support
  judgment `Γ ⊩_P φ` parameterized by an atomic derivability relation `⊢_P A`.
- `Supports` and `CondSupports`: the concrete support judgments instantiated with uniform
  proof-search atomic derivability `Derives P (.atom a)` (`main.tex:796-797`).

## Main definitions

- `SupportsWith`, `CondSupportsWith`: base-extension semantics parametric in atomic
  derivability.
- `Supports`, `CondSupports`: concrete base-extension support judgments over `Derives`.

## Main results

- `supportsWith_mono`, `supports_mono` (Proposition 6, `prop:monotonicity`,
  `main.tex:691-695`, repaired extension direction `P ⊆ Q`): monotonicity of support under
  policy extension.
- `supports_atom_iff`, `supports_imp_iff`, `supports_and_iff`, `supports_or_iff`,
  `supports_falsum_iff`, `supports_neg_iff`: exact 1-to-1 characterizations matching Figure 1.
- `supportsWith_and_of_and`, `supports_and_of_and`: monotonicity implies that supporting `φ`
  and `ψ` individually always implies supporting `φ ⊗ ψ` (clarifying the prose remark at
  `main.tex:512-515`).
-/

public section

namespace Papers.arxiv_2603_13181

universe u

section ParametricSupport

variable {Atom : Type u}

/-- Base-extension support judgment `⊩_P φ` (Figure 1, `fig:support`, `main.tex:629-660`)
grounded on an atomic derivability relation `atomDerives : Program Atom → Atom → Prop`:
- `⊩_P A` iff `⊢_P A`
- `⊩_P 0` iff `∀ A, ⊩_P A`
- `⊩_P (φ ⇒ ψ)` iff `∀ Q ⊇ P, ⊩_Q φ → ⊩_Q ψ`
- `⊩_P (φ ⊗ ψ)` iff `∀ Q ⊇ P, ∀ A, (φ, ψ ⊩_Q A) → ⊢_Q A`
- `⊩_P (φ ⊕ ψ)` iff `∀ Q ⊇ P, ∀ A, (φ ⊩_Q A ∧ ψ ⊩_Q A) → ⊢_Q A`. -/
@[expose] def SupportsWith (atomDerives : Program Atom → Atom → Prop)
    (P : Program Atom) : Formula Atom → Prop
  | .atom a => atomDerives P a
  | .falsum => ∀ a : Atom, atomDerives P a
  | .imp φ ψ => ∀ Q : Program Atom, P ⊆ Q →
      SupportsWith atomDerives Q φ → SupportsWith atomDerives Q ψ
  | .and φ ψ => ∀ Q : Program Atom, P ⊆ Q → ∀ a : Atom,
      (∀ Q' : Program Atom, Q ⊆ Q' →
        SupportsWith atomDerives Q' φ → SupportsWith atomDerives Q' ψ →
        atomDerives Q' a) →
      atomDerives Q a
  | .or φ ψ => ∀ Q : Program Atom, P ⊆ Q → ∀ a : Atom,
      (∀ Q' : Program Atom, Q ⊆ Q' → SupportsWith atomDerives Q' φ → atomDerives Q' a) →
      (∀ Q' : Program Atom, Q ⊆ Q' → SupportsWith atomDerives Q' ψ → atomDerives Q' a) →
      atomDerives Q a

/-- Conditional support judgment `Γ ⊩_P φ` (`main.tex:370-375`, Figure 1, `main.tex:650-654`):
for every extension `Q ⊇ P`, if `⊩_Q ψ` for all `ψ ∈ Γ`, then `⊩_Q φ`. -/
@[expose] def CondSupportsWith (atomDerives : Program Atom → Atom → Prop)
    (Γ : Set (Formula Atom)) (P : Program Atom) (φ : Formula Atom) : Prop :=
  ∀ Q : Program Atom, P ⊆ Q →
    (∀ ψ ∈ Γ, SupportsWith atomDerives Q ψ) → SupportsWith atomDerives Q φ

/-- Atomic clause of Figure 1 (`main.tex:633-634`). -/
theorem supportsWith_atom_iff (atomDerives : Program Atom → Atom → Prop)
    (P : Program Atom) (a : Atom) :
    SupportsWith atomDerives P (.atom a) ↔ atomDerives P a :=
  Iff.rfl

/-- Corruption clause of Figure 1 (`main.tex:648-649`). -/
theorem supportsWith_falsum_iff (atomDerives : Program Atom → Atom → Prop)
    (P : Program Atom) :
    SupportsWith atomDerives P .falsum ↔ ∀ a : Atom, SupportsWith atomDerives P (.atom a) :=
  Iff.rfl

/-- Implication clause of Figure 1 (`main.tex:636-637`). -/
theorem supportsWith_imp_iff (atomDerives : Program Atom → Atom → Prop)
    (P : Program Atom) (φ ψ : Formula Atom) :
    SupportsWith atomDerives P (.imp φ ψ) ↔ CondSupportsWith atomDerives {φ} P ψ := by
  constructor
  · intro h Q hPQ hΓ
    exact h Q hPQ (hΓ φ (Set.mem_singleton φ))
  · intro h Q hPQ hφ
    refine h Q hPQ (fun χ hχ => ?_)
    rw [Set.mem_singleton_iff.mp hχ]
    exact hφ

/-- Conjunction clause of Figure 1 (`main.tex:638-642`). -/
theorem supportsWith_and_iff (atomDerives : Program Atom → Atom → Prop)
    (P : Program Atom) (φ ψ : Formula Atom) :
    SupportsWith atomDerives P (.and φ ψ) ↔
      ∀ Q : Program Atom, P ⊆ Q → ∀ a : Atom,
        CondSupportsWith atomDerives {φ, ψ} Q (.atom a) → atomDerives Q a := by
  constructor
  · intro h Q hPQ a hcond
    refine h Q hPQ a (fun Q' hQQ' hφ hψ => hcond Q' hQQ' (fun χ hχ => ?_))
    rcases hχ with rfl | rfl
    · exact hφ
    · exact hψ
  · intro h Q hPQ a hcond
    refine h Q hPQ a (fun Q' hQQ' hΓ =>
      hcond Q' hQQ' (hΓ φ (Set.mem_insert φ {ψ}))
        (hΓ ψ (Set.mem_insert_of_mem φ (Set.mem_singleton ψ))))

/-- Disjunction clause of Figure 1 (`main.tex:643-647`). -/
theorem supportsWith_or_iff (atomDerives : Program Atom → Atom → Prop)
    (P : Program Atom) (φ ψ : Formula Atom) :
    SupportsWith atomDerives P (.or φ ψ) ↔
      ∀ Q : Program Atom, P ⊆ Q → ∀ a : Atom,
        CondSupportsWith atomDerives {φ} Q (.atom a) →
        CondSupportsWith atomDerives {ψ} Q (.atom a) →
        atomDerives Q a := by
  constructor
  · intro h Q hPQ a hφ hψ
    refine h Q hPQ a
      (fun Q' hQQ' h1 => hφ Q' hQQ' (fun χ hχ => (Set.mem_singleton_iff.mp hχ) ▸ h1))
      (fun Q' hQQ' h2 => hψ Q' hQQ' (fun χ hχ => (Set.mem_singleton_iff.mp hχ) ▸ h2))
  · intro h Q hPQ a hφ hψ
    exact h Q hPQ a
      (fun Q' hQQ' hΓ => hφ Q' hQQ' (hΓ φ (Set.mem_singleton φ)))
      (fun Q' hQQ' hΓ => hψ Q' hQQ' (hΓ ψ (Set.mem_singleton ψ)))

/-- Negation clause (`main.tex:577-581`): `⊩_P ¬φ` iff `φ ⊩_P 0`. -/
theorem supportsWith_neg_iff (atomDerives : Program Atom → Atom → Prop)
    (P : Program Atom) (φ : Formula Atom) :
    SupportsWith atomDerives P (.neg φ) ↔ CondSupportsWith atomDerives {φ} P .falsum :=
  supportsWith_imp_iff atomDerives P φ .falsum

/-- **Proposition 6 (Monotonicity, parametric Section 3 version)** (`prop:monotonicity`,
`main.tex:691-705`, repaired extension direction `P ⊆ Q`, i.e., `Q ⊇ P`):
if atomic derivability is monotone under policy extension, then `SupportsWith` is monotone
for every robust property formula `φ`. -/
theorem supportsWith_mono {atomDerives : Program Atom → Atom → Prop}
    (hmono : ∀ {P Q : Program Atom} {a : Atom}, P ⊆ Q → atomDerives P a → atomDerives Q a)
    {P Q : Program Atom} {φ : Formula Atom}
    (hP : SupportsWith atomDerives P φ) (hPQ : P ⊆ Q) :
    SupportsWith atomDerives Q φ := by
  cases φ with
  | atom a => exact hmono hPQ hP
  | falsum => intro a; exact hmono hPQ (hP a)
  | imp φ₁ φ₂ => intro R hQR hφ₁; exact hP R (Finset.Subset.trans hPQ hQR) hφ₁
  | and φ₁ φ₂ => intro R hQR a hcond; exact hP R (Finset.Subset.trans hPQ hQR) a hcond
  | or φ₁ φ₂ => intro R hQR a h₁ h₂; exact hP R (Finset.Subset.trans hPQ hQR) a h₁ h₂

/-- Monotonicity of conditional support under policy extension. -/
theorem condSupportsWith_mono {atomDerives : Program Atom → Atom → Prop}
    {Γ : Set (Formula Atom)} {P Q : Program Atom} {φ : Formula Atom}
    (hP : CondSupportsWith atomDerives Γ P φ) (hPQ : P ⊆ Q) :
    CondSupportsWith atomDerives Γ Q φ :=
  fun R hQR hΓ => hP R (Finset.Subset.trans hPQ hQR) hΓ

/-- Under any monotone atomic derivability relation, individual support for `φ` and `ψ`
already entails support for the robust conjunction `φ ⊗ ψ` (compare the prose remark at
`main.tex:512-515`). -/
theorem supportsWith_and_of_and {atomDerives : Program Atom → Atom → Prop}
    (hmono : ∀ {P Q : Program Atom} {a : Atom}, P ⊆ Q → atomDerives P a → atomDerives Q a)
    {P : Program Atom} {φ ψ : Formula Atom}
    (hφ : SupportsWith atomDerives P φ) (hψ : SupportsWith atomDerives P ψ) :
    SupportsWith atomDerives P (.and φ ψ) := by
  intro Q hPQ a hcond
  exact hcond Q (Finset.Subset.refl Q)
    (supportsWith_mono (atomDerives := atomDerives) hmono hφ hPQ)
    (supportsWith_mono (atomDerives := atomDerives) hmono hψ hPQ)

end ParametricSupport

section ConcreteSupport

variable {Atom : Type u} [DecidableEq Atom]

/-- The support judgment `⊩_P φ` grounded on uniform proof-search atomic derivability
`Derives P (.atom a)` (`main.tex:629-660, 796-797`). -/
@[expose] def Supports (P : Program Atom) (φ : Formula Atom) : Prop :=
  SupportsWith (fun Q a => Derives Q (.atom a)) P φ

/-- The conditional support judgment `Γ ⊩_P φ` grounded on uniform proof-search atomic
derivability (`main.tex:650-654, 796-797`). -/
@[expose] def CondSupports (Γ : Set (Formula Atom)) (P : Program Atom)
    (φ : Formula Atom) : Prop :=
  CondSupportsWith (fun Q a => Derives Q (.atom a)) Γ P φ

/-- Atomic clause of Figure 1 for `Supports` (`main.tex:633-634, 796-797`). -/
theorem supports_atom_iff (P : Program Atom) (a : Atom) :
    Supports P (.atom a) ↔ Derives P (.atom a) :=
  Iff.rfl

/-- Corruption clause of Figure 1 for `Supports` (`main.tex:648-649`). -/
theorem supports_falsum_iff (P : Program Atom) :
    Supports P .falsum ↔ ∀ a : Atom, Supports P (.atom a) :=
  Iff.rfl

/-- Implication clause of Figure 1 for `Supports` (`main.tex:636-637`). -/
theorem supports_imp_iff (P : Program Atom) (φ ψ : Formula Atom) :
    Supports P (.imp φ ψ) ↔ CondSupports {φ} P ψ :=
  supportsWith_imp_iff _ P φ ψ

/-- Conjunction clause of Figure 1 for `Supports` (`main.tex:638-642`). -/
theorem supports_and_iff (P : Program Atom) (φ ψ : Formula Atom) :
    Supports P (.and φ ψ) ↔
      ∀ Q : Program Atom, P ⊆ Q → ∀ a : Atom,
        CondSupports {φ, ψ} Q (.atom a) → Derives Q (.atom a) :=
  supportsWith_and_iff _ P φ ψ

/-- Disjunction clause of Figure 1 for `Supports` (`main.tex:643-647`). -/
theorem supports_or_iff (P : Program Atom) (φ ψ : Formula Atom) :
    Supports P (.or φ ψ) ↔
      ∀ Q : Program Atom, P ⊆ Q → ∀ a : Atom,
        CondSupports {φ} Q (.atom a) →
        CondSupports {ψ} Q (.atom a) →
        Derives Q (.atom a) :=
  supportsWith_or_iff _ P φ ψ

/-- Negation clause for `Supports` (`main.tex:577-581`): `⊩_P ¬φ` iff `φ ⊩_P 0`. -/
theorem supports_neg_iff (P : Program Atom) (φ : Formula Atom) :
    Supports P (.neg φ) ↔ CondSupports {φ} P .falsum :=
  supportsWith_neg_iff _ P φ

/-- **Proposition 6 (Monotonicity)** (`prop:monotonicity`, `main.tex:691-695`, repaired
extension direction `P ⊆ Q`, i.e., `Q ⊇ P`):
if `⊩_P φ` and `P ⊆ Q`, then `⊩_Q φ`. -/
theorem supports_mono [Infinite Atom] {P Q : Program Atom} {φ : Formula Atom}
    (hP : Supports P φ) (hPQ : P ⊆ Q) : Supports Q φ :=
  supportsWith_mono (atomDerives := fun R a => Derives R (.atom a))
    (fun hsub hd => derives_mono hd hsub) hP hPQ

/-- Monotonicity of conditional support `Γ ⊩_P φ` under policy extension. -/
theorem condSupports_mono {Γ : Set (Formula Atom)} {P Q : Program Atom} {φ : Formula Atom}
    (hP : CondSupports Γ P φ) (hPQ : P ⊆ Q) : CondSupports Γ Q φ :=
  condSupportsWith_mono hP hPQ

/-- Individual support for `φ` and `ψ` always implies support for `φ ⊗ ψ`. -/
theorem supports_and_of_and [Infinite Atom] {P : Program Atom} {φ ψ : Formula Atom}
    (hφ : Supports P φ) (hψ : Supports P ψ) : Supports P (.and φ ψ) :=
  supportsWith_and_of_and (atomDerives := fun R a => Derives R (.atom a))
    (fun hsub hd => derives_mono hd hsub) hφ hψ

end ConcreteSupport

end Papers.arxiv_2603_13181
