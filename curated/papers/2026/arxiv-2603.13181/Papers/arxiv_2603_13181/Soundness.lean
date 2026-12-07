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

public import Papers.arxiv_2603_13181.Support

/-! # Goal Encoding and Soundness and Completeness

This module formalizes Sections 4.2 and 4.3 of Alexander V. Gheorghiu,
*Verification of Robust Properties for Access Control Policies* (`arXiv:2603.13181`),
specifically Definition 10 (`def:encoding`, `main.tex:833-846`) and Theorem 12
(`thm:soundness`, `thm:completeness`, `main.tex:900-1055`):

- `encode`: the continuation-passing goal encoding `⌜·⌝ : Formula Atom → Clause Atom 0`.
- `soundness_and_completeness`: `Supports P φ ↔ Derives P (encode φ)` for every finite policy
  `P` and robust property formula `φ`.

## Main definitions

- `encode` (Definition 10, `def:encoding`, `main.tex:833-846`): goal encoding `⌜φ⌝`.

## Main results

- `soundness_and_completeness` (Theorem 12, `thm:soundness` / `thm:completeness`,
  `main.tex:900-909`): `Supports P φ ↔ Derives P (encode φ)`.
- `soundness`, `completeness`: the individual directions of Theorem 12.
- `supports_iff_extDerives`, `supports_iff_intuitDerives`: equivalence with program-extending
  proof-search and intuitionistic natural deduction.
- `supports_or_falsum_iff` (`main.tex:572-573`): `0` is a unit of robust disjunction
  (`Supports P (φ ⊕ 0) ↔ Supports P φ`).
- `supports_and_iff_and`: `Supports P (φ ⊗ ψ) ↔ Supports P φ ∧ Supports P ψ` (clarifying
  `main.tex:512-515`).
- `condSupports_finset_iff_derives`: conditional support for a finite hypothesis set `Γ`
  reduces to proof-search from `P ∪ ⌜Γ⌝`.
-/

public section

namespace Papers.arxiv_2603_13181

universe u

section GoalEncoding

variable {Atom : Type u}

/-- **Definition 10 (Goal Encoding)** (`def:encoding`, `main.tex:833-846`):
continuation-passing translation `⌜·⌝` mapping robust property formulas to closed clauses of
the second-order atomic logic programming language:
- `⌜A⌝ = A`
- `⌜0⌝ = ∀ X. X`
- `⌜φ ⇒ ψ⌝ = ⌜φ⌝ ⊃ ⌜ψ⌝`
- `⌜φ ⊗ ψ⌝ = ∀ X. ((⌜φ⌝ ⊃ ⌜ψ⌝ ⊃ X) ⊃ X)`
- `⌜φ ⊕ ψ⌝ = ∀ X. ((⌜φ⌝ ⊃ X) ⊃ (⌜ψ⌝ ⊃ X) ⊃ X)`. -/
@[expose] def encode : Formula Atom → Clause Atom 0
  | .atom a => .atom a
  | .falsum => .all (.var 0)
  | .imp φ ψ => .imp (encode φ) (encode ψ)
  | .and φ ψ =>
      .all (.imp (.imp (encode φ).weaken (.imp (encode ψ).weaken (.var 0))) (.var 0))
  | .or φ ψ =>
      .all (.imp (.imp (encode φ).weaken (.var 0))
        (.imp (.imp (encode ψ).weaken (.var 0)) (.var 0)))

@[simp]
theorem encode_atom (a : Atom) : encode (.atom a) = .atom a := rfl

@[simp]
theorem encode_falsum : encode (.falsum : Formula Atom) = .all (.var 0) := rfl

@[simp]
theorem encode_imp (φ ψ : Formula Atom) :
    encode (.imp φ ψ) = .imp (encode φ) (encode ψ) := rfl

@[simp]
theorem encode_and (φ ψ : Formula Atom) :
    encode (.and φ ψ) =
      .all (.imp (.imp (encode φ).weaken (.imp (encode ψ).weaken (.var 0))) (.var 0)) := rfl

@[simp]
theorem encode_or (φ ψ : Formula Atom) :
    encode (.or φ ψ) =
      .all (.imp (.imp (encode φ).weaken (.var 0))
        (.imp (.imp (encode ψ).weaken (.var 0)) (.var 0))) := rfl

/-- Goal encoding of negation (`main.tex:1051-1052`): `⌜¬φ⌝ = ⌜φ⌝ ⊃ ∀ X. X`. -/
theorem encode_neg (φ : Formula Atom) :
    encode (.neg φ) = .imp (encode φ) (.all (.var 0)) := rfl

end GoalEncoding

section SoundnessCompleteness

variable {Atom : Type u} [DecidableEq Atom] [Infinite Atom]

/-- **Theorem 12 (Soundness and Completeness)** (`thm:soundness`, `thm:completeness`,
`main.tex:900-909`): for any policy `P` and robust property formula `φ`,
`⊩_P φ` if and only if `P ⊢_O ⌜φ⌝`. -/
theorem soundness_and_completeness (P : Program Atom) (φ : Formula Atom) :
    Supports P φ ↔ Derives P (encode φ) := by
  induction φ generalizing P with
  | atom a =>
      -- Case φ = A (atomic) (`main.tex:917-919`)
      rfl
  | falsum =>
      -- Case φ = 0 (corruption) (`main.tex:922-934`)
      simp only [encode_falsum]
      rw [derives_all_iff_forall]
      simp only [Clause.openAtom_var_zero]
      rfl
  | imp φ₁ φ₂ ih₁ ih₂ =>
      -- Case φ = φ₁ ⇒ φ₂ (implication) (`main.tex:937-965`)
      simp only [encode_imp]
      constructor
      · intro hsup
        apply Derives.augment
        have hQ₁ : Supports (insert (encode φ₁) P) φ₁ :=
          (ih₁ (insert (encode φ₁) P)).mpr (derives_of_mem (Finset.mem_insert_self _ _))
        have hQ₂ : Supports (insert (encode φ₁) P) φ₂ :=
          hsup (insert (encode φ₁) P) (Finset.subset_insert _ P) hQ₁
        exact (ih₂ (insert (encode φ₁) P)).mp hQ₂
      · intro hder Q hPQ hQ₁
        have hder₁ : Derives Q (encode φ₁) := (ih₁ Q).mp hQ₁
        have hderImp : Derives Q (.imp (encode φ₁) (encode φ₂)) := derives_mono hder hPQ
        exact (ih₂ Q).mpr (derives_mp hderImp hder₁)
  | and φ₁ φ₂ ih₁ ih₂ =>
      -- Case φ = φ₁ ⊗ φ₂ (conjunction) (`main.tex:968-1011`)
      simp only [encode_and]
      rw [derives_all_iff_forall]
      simp only [Clause.openAtom_imp, Clause.openAtom_weaken, Clause.openAtom_var_zero]
      constructor
      · intro hsup a
        apply Derives.augment
        let D : Clause Atom 0 := (encode φ₁).imp ((encode φ₂).imp (.atom a))
        let Q : Program Atom := insert D P
        refine hsup Q (Finset.subset_insert D P) a ?_
        intro Q' hQQ' h₁ h₂
        exact derives_backchain₂ (hQQ' (Finset.mem_insert_self D P))
          ((ih₁ Q').mp h₁) ((ih₂ Q').mp h₂)
      · intro hder Q hPQ a hcond
        have hinst : Derives (insert ((encode φ₁).imp ((encode φ₂).imp (.atom a))) Q) (.atom a) :=
          derives_imp_iff.mp (derives_mono (hder a) hPQ)
        have hD : Derives Q ((encode φ₁).imp ((encode φ₂).imp (.atom a))) := by
          apply Derives.augment
          apply Derives.augment
          let R : Program Atom := insert (encode φ₂) (insert (encode φ₁) Q)
          have hQR : Q ⊆ R :=
            Finset.Subset.trans (Finset.subset_insert _ Q) (Finset.subset_insert _ _)
          have h₁ : Supports R φ₁ :=
            (ih₁ R).mpr (derives_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
          have h₂ : Supports R φ₂ :=
            (ih₂ R).mpr (derives_of_mem (Finset.mem_insert_self _ _))
          exact hcond R hQR h₁ h₂
        exact derives_cut_self hD hinst
  | or φ₁ φ₂ ih₁ ih₂ =>
      -- Case φ = φ₁ ⊕ φ₂ (disjunction) (`main.tex:1014-1048`)
      simp only [encode_or]
      rw [derives_all_iff_forall]
      simp only [Clause.openAtom_imp, Clause.openAtom_weaken, Clause.openAtom_var_zero]
      constructor
      · intro hsup a
        apply Derives.augment
        apply Derives.augment
        let D₁ : Clause Atom 0 := (encode φ₁).imp (.atom a)
        let D₂ : Clause Atom 0 := (encode φ₂).imp (.atom a)
        let Q : Program Atom := insert D₂ (insert D₁ P)
        have hPQ : P ⊆ Q :=
          Finset.Subset.trans (Finset.subset_insert D₁ P) (Finset.subset_insert D₂ _)
        refine hsup Q hPQ a ?_ ?_
        · intro Q' hQQ' h₁
          exact derives_backchain
            (hQQ' (Finset.mem_insert_of_mem (Finset.mem_insert_self D₁ P)))
            ((ih₁ Q').mp h₁)
        · intro Q' hQQ' h₂
          exact derives_backchain
            (hQQ' (Finset.mem_insert_self D₂ _))
            ((ih₂ Q').mp h₂)
      · intro hder Q hPQ a h₁ h₂
        have hinst : Derives
            (insert ((encode φ₂).imp (.atom a)) (insert ((encode φ₁).imp (.atom a)) Q))
            (.atom a) :=
          derives_imp_iff.mp (derives_imp_iff.mp (derives_mono (hder a) hPQ))
        have hD₁ : Derives Q ((encode φ₁).imp (.atom a)) := by
          apply Derives.augment
          exact h₁ (insert (encode φ₁) Q) (Finset.subset_insert _ Q)
            ((ih₁ _).mpr (derives_of_mem (Finset.mem_insert_self _ _)))
        have hD₂ : Derives (insert ((encode φ₁).imp (.atom a)) Q)
            ((encode φ₂).imp (.atom a)) := by
          apply Derives.augment
          have hsub : Q ⊆ insert (encode φ₂) (insert ((encode φ₁).imp (.atom a)) Q) :=
            Finset.Subset.trans (Finset.subset_insert _ Q) (Finset.subset_insert _ _)
          exact h₂ _ hsub ((ih₂ _).mpr (derives_of_mem (Finset.mem_insert_self _ _)))
        exact derives_cut_self hD₁ (derives_cut_self hD₂ hinst)

/-- **Completeness direction of Theorem 12** (`thm:completeness`, `main.tex:900-909`):
if `⊩_P φ`, then `P ⊢_O ⌜φ⌝`. -/
theorem completeness {P : Program Atom} {φ : Formula Atom}
    (h : Supports P φ) : Derives P (encode φ) :=
  (soundness_and_completeness P φ).mp h

/-- **Soundness direction of Theorem 12** (`thm:soundness`, `main.tex:900-909`):
if `P ⊢_O ⌜φ⌝`, then `⊩_P φ`. -/
theorem soundness {P : Program Atom} {φ : Formula Atom}
    (h : Derives P (encode φ)) : Supports P φ :=
  (soundness_and_completeness P φ).mpr h

/-- Soundness and completeness with respect to the repaired five-rule program-extending
formulation `ExtDerives`. -/
theorem supports_iff_extDerives (P : Program Atom) (φ : Formula Atom) :
    Supports P φ ↔ ExtDerives P (encode φ) :=
  (soundness_and_completeness P φ).trans extDerives_iff_derives.symm

/-- Soundness and completeness with respect to intuitionistic natural deduction
`IntuitDerives` (`main.tex:779-781`). -/
theorem supports_iff_intuitDerives (P : Program Atom) (φ : Formula Atom) :
    Supports P φ ↔ IntuitDerives P (encode φ) :=
  (soundness_and_completeness P φ).trans intuitDerives_iff_derives.symm

/-- Negation case of Theorem 12 (`main.tex:1050-1054`), derived directly from the
implication and corruption cases. -/
theorem soundness_and_completeness_neg (P : Program Atom) (φ : Formula Atom) :
    Supports P (.neg φ) ↔ Derives P (.imp (encode φ) (.all (.var 0))) :=
  soundness_and_completeness P (.neg φ)

/-- Atomic elimination principle for support: `⊩_P φ` iff every atomic consequence
forced by `φ` in any extension `Q ⊇ P` is already derivable in `Q`. -/
theorem supports_iff_atomic_elim (P : Program Atom) (φ : Formula Atom) :
    Supports P φ ↔
      ∀ Q : Program Atom, P ⊆ Q → ∀ a : Atom,
        CondSupports {φ} Q (.atom a) → Derives Q (.atom a) := by
  constructor
  · intro hP Q hPQ a hcond
    exact hcond Q (Finset.Subset.refl Q) (fun ψ hψ => by
      rw [Set.mem_singleton_iff.mp hψ]
      exact supports_mono hP hPQ)
  · intro helim
    rw [soundness_and_completeness]
    refine (derives_atomic_cps_iff (encode φ).size (Nat.le_refl _)).mp ?_
    refine derives_all_iff_forall.mpr (fun a => ?_)
    simp only [Clause.openAtom_imp, Clause.openAtom_weaken, Clause.openAtom_var_zero]
    apply Derives.augment
    refine helim (insert ((encode φ).imp (.atom a)) P) (Finset.subset_insert _ P) a ?_
    intro Q' hQQ' hΓ
    have hφ : Supports Q' φ := hΓ φ (Set.mem_singleton φ)
    exact derives_backchain (hQQ' (Finset.mem_insert_self _ P)) (completeness hφ)

/-- **Unit law for corruption and robust disjunction** (`main.tex:572-573`):
`0` is a right unit of `⊕`, i.e., `⊩_P (φ ⊕ 0)` iff `⊩_P φ`. -/
theorem supports_or_falsum_iff (P : Program Atom) (φ : Formula Atom) :
    Supports P (.or φ .falsum) ↔ Supports P φ := by
  rw [supports_or_iff, supports_iff_atomic_elim]
  constructor
  · intro hor Q hPQ a hφ
    refine hor Q hPQ a hφ ?_
    intro Q' _ hΓ
    exact hΓ .falsum (Set.mem_singleton (Cslib.Logic.PL.Proposition.falsum)) a
  · intro helim Q hPQ a hφ _
    exact helim Q hPQ a hφ

/-- `0` is also a left unit of `⊕`: `⊩_P (0 ⊕ φ)` iff `⊩_P φ`. -/
theorem supports_falsum_or_iff (P : Program Atom) (φ : Formula Atom) :
    Supports P (.or .falsum φ) ↔ Supports P φ := by
  rw [supports_or_iff, supports_iff_atomic_elim]
  constructor
  · intro hor Q hPQ a hφ
    refine hor Q hPQ a ?_ hφ
    intro Q' _ hΓ
    exact hΓ .falsum (Set.mem_singleton (Cslib.Logic.PL.Proposition.falsum)) a
  · intro helim Q hPQ a _ hφ
    exact helim Q hPQ a hφ

/-- **Equivalence of robust conjunction and componentwise support**:
for every policy `P` and formulas `φ, ψ`, `⊩_P (φ ⊗ ψ)` holds if and only if
`⊩_P φ` and `⊩_P ψ` hold individually (clarifying the informal remark in `main.tex:512-515`). -/
theorem supports_and_iff_and (P : Program Atom) (φ ψ : Formula Atom) :
    Supports P (.and φ ψ) ↔ Supports P φ ∧ Supports P ψ := by
  constructor
  · intro hand
    constructor
    · rw [supports_iff_atomic_elim]
      intro Q hPQ a hφ
      refine (supports_and_iff P φ ψ).mp hand Q hPQ a ?_
      intro Q' hQQ' hΓ
      exact hφ Q' hQQ' (fun χ hχ => by
        rw [Set.mem_singleton_iff.mp hχ]
        exact hΓ φ (Set.mem_insert φ {ψ}))
    · rw [supports_iff_atomic_elim]
      intro Q hPQ a hψ
      refine (supports_and_iff P φ ψ).mp hand Q hPQ a ?_
      intro Q' hQQ' hΓ
      exact hψ Q' hQQ' (fun χ hχ => by
        rw [Set.mem_singleton_iff.mp hχ]
        exact hΓ ψ (Set.mem_insert_of_mem φ (Set.mem_singleton ψ)))
  · rintro ⟨hφ, hψ⟩
    exact supports_and_of_and hφ hψ

/-- Helper for cutting a finite set of derivable encoded hypotheses out of a derivation. -/
private theorem derives_cut_finset {Q : Program Atom} {G : Clause Atom 0}
    (S : Finset (Clause Atom 0)) :
    (∀ D ∈ S, Derives Q D) → Derives (Q ∪ S) G → Derives Q G := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      intro _ hG
      simpa using hG
  | @insert D S _ ih =>
      intro hall hG
      have hD : Derives Q D := hall D (Finset.mem_insert_self D S)
      have hG' : Derives (insert D (Q ∪ S)) G := by
        simpa [Finset.union_insert] using hG
      have hcut : Derives (Q ∪ S) G := by
        have h := derives_cut hD hG'
        have hEq : (Q ∪ S) ∪ Q = Q ∪ S := by
          ext x
          simp only [Finset.mem_union]
          tauto
        rwa [hEq] at h
      exact ih (fun E hE => hall E (Finset.mem_insert_of_mem hE)) hcut

/-- Conditional support for a finite set of hypotheses `Γ` reduces to uniform proof-search
from `P ∪ ⌜Γ⌝`. -/
theorem condSupports_finset_iff_derives (Γ : Finset (Formula Atom))
    (P : Program Atom) (φ : Formula Atom) :
    CondSupports (Γ : Set (Formula Atom)) P φ ↔ Derives (P ∪ Γ.image encode) (encode φ) := by
  constructor
  · intro hcond
    apply completeness
    refine hcond (P ∪ Γ.image encode) Finset.subset_union_left ?_
    intro ψ hψ
    apply soundness
    exact derives_of_mem
      (Finset.mem_union_right P (Finset.mem_image_of_mem encode (Finset.mem_coe.mp hψ)))
  · intro hder Q hPQ hΓ
    apply soundness
    have hQ : Derives (Q ∪ Γ.image encode) (encode φ) :=
      derives_mono hder (Finset.union_subset_union_left hPQ)
    refine derives_cut_finset (Γ.image encode) ?_ hQ
    intro D hD
    rcases Finset.mem_image.mp hD with ⟨ψ, hψ, rfl⟩
    exact completeness (hΓ ψ (Finset.mem_coe.mpr hψ))

end SoundnessCompleteness

end Papers.arxiv_2603_13181
