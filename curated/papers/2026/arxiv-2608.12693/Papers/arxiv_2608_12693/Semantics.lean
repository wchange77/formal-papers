module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Logan Kenwright, Partha Roop, Sobhan
   Chatterjee, Nathan Allen, "Synchronous Observers Revisited for Runtime Verification of Lustre
   Using STL", arXiv:2608.12693, https://arxiv.org/abs/2608.12693. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_12693.Defs

/-!
# Semantic Properties of Three-Valued SSTL and Compositional Substitution

This module establishes the semantic foundations of Kenwright, Roop, Chatterjee, and Allen
(`arXiv:2608.12693`, Sections 2.4 & 4.4):

- **Property 1 (`prop:kleene-invariant`)**: Kleene mutual exclusion (`explicitPair_valid`) and
  verdict trichotomy for arbitrary nested bounded SSTL formulas.
- **Definition 7 (`def:derived-ops`)**: Exact three-valued equivalences for `◇_{[a,b]} φ` and
  `□_{[a,b]} φ` under both explicit enumerated semantics and LTL₃ universal-continuation semantics.
- **Lemma 2 (`lem:convergence`, `lem:causality`, semantic level)**: Monotonicity in the Kleene
  information order `Cslib.Logic.Kleene.Value.InfoLE` (`⊑`), collapse to Boolean SSTL semantics
  from the horizon tick `t + φ.horizon` onward, prefix causality, and early-justification
  independence from still-unknown children.
- **Soundness w.r.t. Definition 6 (`def:three-valued`)**: `explicitVal s t n φ ⊑ ltl3Verdict`
  at every tick `n`, full agreement at/after the horizon and on single atomic operators, and a
  sharp tautology separation witness (`p ∨ ¬p`).
- **Lemma 3 (`lem:substitution`, obligation (ii))**: Compositional substitution
  (`explicitPairEnv_substAtom`, `explicitPair_substAtom`).
-/

public section

namespace Papers.arxiv_2608_12693

universe u

open Cslib
open Cslib.Logic

/-! ### Property 1: Kleene Mutual-Exclusion Invariant -/

/-- Kleene mutual exclusion holds for `explicitPairEnv` over any mutually exclusive environment. -/
theorem explicitPairEnv_valid {Atom : Type u} {env : Atom → ℕ → ℕ → VerdictPair}
    (henv : ∀ p t n, (env p t n).Valid) (t n : ℕ) (φ : SSTLFormula Atom) :
    (explicitPairEnv env t n φ).Valid := by
  induction φ generalizing t with
  | top =>
    rw [explicitPairEnv_top]
    exact VerdictPair.valid_defTrue
  | atom p =>
    rw [explicitPairEnv_atom]
    exact henv p t n
  | neg φ ih =>
    rw [explicitPairEnv_neg]
    exact (ih t).kNot
  | and φ ψ ih₁ ih₂ =>
    rw [explicitPairEnv_and]
    exact (ih₁ t).kAnd (ih₂ t)
  | or φ ψ ih₁ ih₂ =>
    rw [explicitPairEnv_or]
    exact (ih₁ t).kOr (ih₂ t)
  | always a b φ ih =>
    rw [explicitPairEnv_always]
    exact (untilPair_valid (fun _ ↦ VerdictPair.valid_defTrue) (fun k ↦ (ih k).kNot) a b t).kNot
  | eventually a b φ ih =>
    rw [explicitPairEnv_eventually]
    exact untilPair_valid (fun _ ↦ VerdictPair.valid_defTrue) (fun k ↦ ih k) a b t
  | bUntil a b ψ φ ihψ ihφ =>
    rw [explicitPairEnv_bUntil]
    exact untilPair_valid (fun k ↦ ihψ k) (fun k ↦ ihφ k) a b t

/-- **Property 1 (`prop:kleene-invariant`)**: For every bounded SSTL formula `φ`, trace `s`,
anchor tick `t`, and observation tick `n`, `pos ∧ neg = false`. -/
theorem explicitPair_valid {Atom : Type u} (s : ωSequence (Atom → Bool)) (t n : ℕ)
    (φ : SSTLFormula Atom) :
    (explicitPair s t n φ).Valid := by
  rw [explicitPair_eq_explicitPairEnv]
  exact explicitPairEnv_valid (atomEnv_valid s) t n φ

/-- Exact trichotomy of `explicitPair`: at every tick, exactly one of `def_true`, `def_false`, or
`unknown` holds. -/
theorem explicitPair_trichotomy {Atom : Type u} (s : ωSequence (Atom → Bool)) (t n : ℕ)
    (φ : SSTLFormula Atom) :
    ((explicitPair s t n φ).pos = true ∧ (explicitPair s t n φ).neg = false) ∨
    ((explicitPair s t n φ).pos = false ∧ (explicitPair s t n φ).neg = true) ∨
    ((explicitPair s t n φ).pos = false ∧ (explicitPair s t n φ).neg = false) :=
  VerdictPair.trichotomy (explicitPair_valid s t n φ)

/-! ### Definition 7: Derived Operator Equivalences -/

/-- Exact three-valued explicit equivalence `◇_{[a,b]} φ ≡ ⊤ U_{[a,b]} φ` (Definition 7,
`eq:ev-from-u`). -/
theorem explicitPairEnv_eventually_eq_top_bUntil {Atom : Type u}
    (env : Atom → ℕ → ℕ → VerdictPair) (t n a b : ℕ) (φ : SSTLFormula Atom) :
    explicitPairEnv env t n (.eventually a b φ) =
      explicitPairEnv env t n (.bUntil a b .top φ) := by
  simp only [explicitPairEnv_eventually, explicitPairEnv_bUntil, explicitPairEnv_top]

/-- Exact three-valued explicit equivalence `□_{[a,b]} φ ≡ ¬(⊤ U_{[a,b]} ¬φ)` (Definition 7,
`eq:al-from-u`). -/
theorem explicitPairEnv_always_eq_neg_top_bUntil_neg {Atom : Type u}
    (env : Atom → ℕ → ℕ → VerdictPair) (t n a b : ℕ) (φ : SSTLFormula Atom) :
    explicitPairEnv env t n (.always a b φ) =
      explicitPairEnv env t n (.neg (.bUntil a b .top (.neg φ))) := by
  simp only [explicitPairEnv_always, explicitPairEnv_neg, explicitPairEnv_bUntil,
    explicitPairEnv_top]

/-- Exact positive characterization of `◇_{[a,b]} φ`: some child in `[a, b]` is `def_true`. -/
theorem explicitPairEnv_eventually_pos_iff {Atom : Type u}
    (env : Atom → ℕ → ℕ → VerdictPair) (t n a b : ℕ) (φ : SSTLFormula Atom) :
    (explicitPairEnv env t n (.eventually a b φ)).pos = true ↔
      ∃ i, a ≤ i ∧ i ≤ b ∧ (explicitPairEnv env (t + i) n φ).pos = true := by
  simp [untilPos_eq_true_iff]

/-- Exact negative characterization of `◇_{[a,b]} φ`: every child in `[a, b]` is `def_false`. -/
theorem explicitPairEnv_eventually_neg_iff {Atom : Type u}
    (env : Atom → ℕ → ℕ → VerdictPair) (t n a b : ℕ) (φ : SSTLFormula Atom) :
    (explicitPairEnv env t n (.eventually a b φ)).neg = true ↔
      ∀ i, a ≤ i → i ≤ b → (explicitPairEnv env (t + i) n φ).neg = true := by
  simp [untilNeg_eq_true_iff_kleeneDual]

/-- Exact positive characterization of `□_{[a,b]} φ`: every child in `[a, b]` is `def_true`. -/
theorem explicitPairEnv_always_pos_iff {Atom : Type u}
    (env : Atom → ℕ → ℕ → VerdictPair) (t n a b : ℕ) (φ : SSTLFormula Atom) :
    (explicitPairEnv env t n (.always a b φ)).pos = true ↔
      ∀ i, a ≤ i → i ≤ b → (explicitPairEnv env (t + i) n φ).pos = true := by
  simp [untilNeg_eq_true_iff_kleeneDual]

/-- Exact negative characterization of `□_{[a,b]} φ`: some child in `[a, b]` is `def_false`. -/
theorem explicitPairEnv_always_neg_iff {Atom : Type u}
    (env : Atom → ℕ → ℕ → VerdictPair) (t n a b : ℕ) (φ : SSTLFormula Atom) :
    (explicitPairEnv env t n (.always a b φ)).neg = true ↔
      ∃ i, a ≤ i ∧ i ≤ b ∧ (explicitPairEnv env (t + i) n φ).neg = true := by
  simp [untilPos_eq_true_iff]

/-- Exact LTL₃ three-valued equivalence `◇_{[a,b]} φ ≡ ⊤ U_{[a,b]} φ` (Definition 7). -/
theorem ltl3Verdict_eventually_eq_top_bUntil {Atom : Type u} (u : List (Atom → Bool))
    (t a b : ℕ) (φ : SSTLFormula Atom) :
    ltl3Verdict u t (.eventually a b φ) = ltl3Verdict u t (.bUntil a b .top φ) :=
  ltl3Verdict_congr u t (fun σ ↦ sstlSat_eventually_iff_top_bUntil (u ++ω σ) t a b φ)

/-- Exact LTL₃ three-valued equivalence `□_{[a,b]} φ ≡ ¬(⊤ U_{[a,b]} ¬φ)` (Definition 7). -/
theorem ltl3Verdict_always_eq_neg_top_bUntil_neg {Atom : Type u} (u : List (Atom → Bool))
    (t a b : ℕ) (φ : SSTLFormula Atom) :
    ltl3Verdict u t (.always a b φ) = ltl3Verdict u t (.neg (.bUntil a b .top (.neg φ))) :=
  ltl3Verdict_congr u t (fun σ ↦ sstlSat_always_iff_neg_top_bUntil_neg (u ++ω σ) t a b φ)

/-! ### Information Monotonicity (Kleene `⊑`) and Early-Justification Causality -/

/-- `untilPair` is monotone in both child streams with respect to the Kleene information order
`Cslib.Logic.Kleene.Value.InfoLE` (`⊑`). -/
theorem untilPair_mono_infoLE {ψ₁ ψ₂ φ₁ φ₂ : ℕ → VerdictPair}
    (hψ₁ : ∀ k, (ψ₁ k).Valid) (hψ₂ : ∀ k, (ψ₂ k).Valid)
    (hφ₁ : ∀ k, (φ₁ k).Valid) (hφ₂ : ∀ k, (φ₂ k).Valid)
    (hψ : ∀ k, Kleene.Value.InfoLE (ψ₁ k).toKleene (ψ₂ k).toKleene)
    (hφ : ∀ k, Kleene.Value.InfoLE (φ₁ k).toKleene (φ₂ k).toKleene)
    (a b t : ℕ) :
    Kleene.Value.InfoLE (untilPair ψ₁ φ₁ a b t).toKleene (untilPair ψ₂ φ₂ a b t).toKleene := by
  rw [VerdictPair.toKleene_infoLE_iff (untilPair_valid hψ₁ hφ₁ a b t)
    (untilPair_valid hψ₂ hφ₂ a b t)]
  constructor
  · intro hpos
    rw [untilPair_pos, untilPos_eq_true_iff] at hpos ⊢
    obtain ⟨i, ha, hb, hφi, hψi⟩ := hpos
    have hφi' := ((VerdictPair.toKleene_infoLE_iff (hφ₁ (t + i)) (hφ₂ (t + i))).mp (hφ (t + i))).1
      hφi
    refine ⟨i, ha, hb, hφi', fun j hj ↦ ?_⟩
    exact ((VerdictPair.toKleene_infoLE_iff (hψ₁ (t + j)) (hψ₂ (t + j))).mp (hψ (t + j))).1
      (hψi j hj)
  · intro hneg
    rw [untilPair_neg, untilNeg_eq_true_iff_kleeneDual] at hneg ⊢
    intro i ha hb
    rcases hneg i ha hb with hφi | ⟨j, hj, hψj⟩
    · exact Or.inl (((VerdictPair.toKleene_infoLE_iff (hφ₁ (t + i)) (hφ₂ (t + i))).mp
        (hφ (t + i))).2 hφi)
    · exact Or.inr ⟨j, hj, ((VerdictPair.toKleene_infoLE_iff (hψ₁ (t + j)) (hψ₂ (t + j))).mp
        (hψ (t + j))).2 hψj⟩

/-- `explicitPairEnv` is monotone in its Kleene verdict environment with respect to `InfoLE`
(`⊑`). -/
theorem explicitPairEnv_mono_infoLE {Atom : Type u}
    {env₁ env₂ : Atom → ℕ → ℕ → VerdictPair}
    (h₁ : ∀ p t n, (env₁ p t n).Valid) (h₂ : ∀ p t n, (env₂ p t n).Valid)
    {n₁ n₂ : ℕ}
    (hle : ∀ p k, Kleene.Value.InfoLE (env₁ p k n₁).toKleene (env₂ p k n₂).toKleene)
    (t : ℕ) (φ : SSTLFormula Atom) :
    Kleene.Value.InfoLE (explicitPairEnv env₁ t n₁ φ).toKleene
      (explicitPairEnv env₂ t n₂ φ).toKleene := by
  induction φ generalizing t with
  | top =>
    simp only [explicitPairEnv_top]
    exact Kleene.Value.InfoLE.refl _
  | atom p =>
    simp only [explicitPairEnv_atom]
    exact hle p t
  | neg φ ih =>
    simp only [explicitPairEnv_neg]
    rw [VerdictPair.toKleene_kNot (explicitPairEnv_valid h₁ t n₁ φ),
      VerdictPair.toKleene_kNot (explicitPairEnv_valid h₂ t n₂ φ)]
    exact (ih t).compl
  | and φ ψ ih₁ ih₂ =>
    simp only [explicitPairEnv_and]
    rw [VerdictPair.toKleene_kAnd (explicitPairEnv_valid h₁ t n₁ φ)
        (explicitPairEnv_valid h₁ t n₁ ψ),
      VerdictPair.toKleene_kAnd (explicitPairEnv_valid h₂ t n₂ φ)
        (explicitPairEnv_valid h₂ t n₂ ψ)]
    exact (ih₁ t).inf (ih₂ t)
  | or φ ψ ih₁ ih₂ =>
    simp only [explicitPairEnv_or]
    rw [VerdictPair.toKleene_kOr (explicitPairEnv_valid h₁ t n₁ φ)
        (explicitPairEnv_valid h₁ t n₁ ψ),
      VerdictPair.toKleene_kOr (explicitPairEnv_valid h₂ t n₂ φ)
        (explicitPairEnv_valid h₂ t n₂ ψ)]
    exact (ih₁ t).sup (ih₂ t)
  | always a b φ ih =>
    simp only [explicitPairEnv_always]
    have hv₁ := untilPair_valid (fun _ ↦ VerdictPair.valid_defTrue)
      (fun k ↦ (explicitPairEnv_valid h₁ k n₁ φ).kNot) a b t
    have hv₂ := untilPair_valid (fun _ ↦ VerdictPair.valid_defTrue)
      (fun k ↦ (explicitPairEnv_valid h₂ k n₂ φ).kNot) a b t
    rw [VerdictPair.toKleene_kNot hv₁, VerdictPair.toKleene_kNot hv₂]
    apply Kleene.Value.InfoLE.compl
    refine untilPair_mono_infoLE (fun _ ↦ VerdictPair.valid_defTrue)
      (fun _ ↦ VerdictPair.valid_defTrue)
      (fun k ↦ (explicitPairEnv_valid h₁ k n₁ φ).kNot)
      (fun k ↦ (explicitPairEnv_valid h₂ k n₂ φ).kNot)
      (fun _ ↦ Kleene.Value.InfoLE.refl _) (fun k ↦ ?_) a b t
    rw [VerdictPair.toKleene_kNot (explicitPairEnv_valid h₁ k n₁ φ),
      VerdictPair.toKleene_kNot (explicitPairEnv_valid h₂ k n₂ φ)]
    exact (ih k).compl
  | eventually a b φ ih =>
    simp only [explicitPairEnv_eventually]
    exact untilPair_mono_infoLE (fun _ ↦ VerdictPair.valid_defTrue)
      (fun _ ↦ VerdictPair.valid_defTrue)
      (fun k ↦ explicitPairEnv_valid h₁ k n₁ φ)
      (fun k ↦ explicitPairEnv_valid h₂ k n₂ φ)
      (fun _ ↦ Kleene.Value.InfoLE.refl _) (fun k ↦ ih k) a b t
  | bUntil a b ψ φ ihψ ihφ =>
    simp only [explicitPairEnv_bUntil]
    exact untilPair_mono_infoLE
      (fun k ↦ explicitPairEnv_valid h₁ k n₁ ψ)
      (fun k ↦ explicitPairEnv_valid h₂ k n₂ ψ)
      (fun k ↦ explicitPairEnv_valid h₁ k n₁ φ)
      (fun k ↦ explicitPairEnv_valid h₂ k n₂ φ)
      (fun k ↦ ihψ k) (fun k ↦ ihφ k) a b t

/-- **Early-justification causality (Lemma 2, `lem:causality`)**: once `explicitPairEnv env₁ t n φ`
is definitive (`≠ .unknown`), refining any still-`unknown` child verdicts in `env₁` arbitrarily
(yielding any `env₂` with `env₁ ⊑ env₂`) leaves the verdict strictly unchanged. -/
theorem explicitPairEnv_definitive_independent_of_unknown {Atom : Type u}
    {env₁ env₂ : Atom → ℕ → ℕ → VerdictPair}
    (h₁ : ∀ p t n, (env₁ p t n).Valid) (h₂ : ∀ p t n, (env₂ p t n).Valid)
    {n₁ n₂ : ℕ}
    (hle : ∀ p k, Kleene.Value.InfoLE (env₁ p k n₁).toKleene (env₂ p k n₂).toKleene)
    {t : ℕ} {φ : SSTLFormula Atom}
    (hdef : (explicitPairEnv env₁ t n₁ φ).toKleene ≠ .unknown) :
    explicitPairEnv env₂ t n₂ φ = explicitPairEnv env₁ t n₁ φ := by
  have hmono := explicitPairEnv_mono_infoLE h₁ h₂ hle t φ
  have hkeq : (explicitPairEnv env₂ t n₂ φ).toKleene = (explicitPairEnv env₁ t n₁ φ).toKleene := by
    rw [Kleene.Value.infoLE_def] at hmono
    rcases hmono with hu | heq
    · exact absurd hu hdef
    · exact heq.symm
  have hback := congrArg VerdictPair.ofKleene hkeq
  rwa [VerdictPair.ofKleene_toKleene (explicitPairEnv_valid h₂ t n₂ φ),
    VerdictPair.ofKleene_toKleene (explicitPairEnv_valid h₁ t n₁ φ)] at hback

/-- **Monotonicity (Lemma 2, `lem:convergence`)**: `explicitVal` is monotone in the observation
tick `n` with respect to the Kleene information order `⊑`. -/
theorem explicitVal_mono {Atom : Type u} (s : ωSequence (Atom → Bool)) (t : ℕ)
    {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) (φ : SSTLFormula Atom) :
    Kleene.Value.InfoLE (explicitVal s t n₁ φ) (explicitVal s t n₂ φ) := by
  rw [explicitVal_eq_toKleene, explicitVal_eq_toKleene, explicitPair_eq_explicitPairEnv,
    explicitPair_eq_explicitPairEnv]
  apply explicitPairEnv_mono_infoLE (atomEnv_valid s) (atomEnv_valid s) _ t φ
  intro p k
  by_cases hk : k ≤ n₁
  · have hk₂ : k ≤ n₂ := le_trans hk hn
    simp [atomEnv_of_le s p hk, atomEnv_of_le s p hk₂, Kleene.Value.InfoLE.refl]
  · have hlt : n₁ < k := Nat.lt_of_not_ge hk
    simp [atomEnv_of_gt s p hlt]

/-- Once `explicitVal` reaches a definitive value (`≠ .unknown`), it remains constant forever
(Lemma 2, `lem:convergence`). -/
theorem explicitVal_eq_of_ne_unknown {Atom : Type u} (s : ωSequence (Atom → Bool)) (t : ℕ)
    {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) (φ : SSTLFormula Atom)
    (hdef : explicitVal s t n₁ φ ≠ .unknown) :
    explicitVal s t n₂ φ = explicitVal s t n₁ φ := by
  have h := explicitVal_mono s t hn φ
  rw [Kleene.Value.infoLE_def] at h
  rcases h with hu | heq
  · exact absurd hu hdef
  · exact heq.symm

/-- Componentwise monotonicity of `explicitPair.pos`. -/
theorem explicitPair_pos_mono {Atom : Type u} (s : ωSequence (Atom → Bool)) (t : ℕ)
    {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) (φ : SSTLFormula Atom)
    (hpos : (explicitPair s t n₁ φ).pos = true) :
    (explicitPair s t n₂ φ).pos = true := by
  have h := explicitVal_mono s t hn φ
  rw [explicitVal_eq_toKleene, explicitVal_eq_toKleene,
    VerdictPair.toKleene_infoLE_iff (explicitPair_valid s t n₁ φ)
      (explicitPair_valid s t n₂ φ)] at h
  exact h.1 hpos

/-- Componentwise monotonicity of `explicitPair.neg`. -/
theorem explicitPair_neg_mono {Atom : Type u} (s : ωSequence (Atom → Bool)) (t : ℕ)
    {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) (φ : SSTLFormula Atom)
    (hneg : (explicitPair s t n₁ φ).neg = true) :
    (explicitPair s t n₂ φ).neg = true := by
  have h := explicitVal_mono s t hn φ
  rw [explicitVal_eq_toKleene, explicitVal_eq_toKleene,
    VerdictPair.toKleene_infoLE_iff (explicitPair_valid s t n₁ φ)
      (explicitPair_valid s t n₂ φ)] at h
  exact h.2 hneg

/-! ### Horizon Convergence and Collapse to Boolean SSTL Semantics -/

/-- **Horizon convergence (Lemma 2, `lem:convergence`)**: once the observation tick reaches the
formula horizon `t + φ.horizon ≤ n`, the explicit three-valued verdict pair collapses to the
exact Boolean SSTL truth value `ofBool (sstlSatBool s t φ)`. -/
theorem explicitPair_eq_ofBool_of_horizon_le {Atom : Type u} (s : ωSequence (Atom → Bool))
    (t n : ℕ) (φ : SSTLFormula Atom) (h : t + φ.horizon ≤ n) :
    explicitPair s t n φ = VerdictPair.ofBool (sstlSatBool s t φ) := by
  induction φ generalizing t with
  | top => simp
  | atom p =>
    simp only [STLFormula.horizon_atom, add_zero] at h
    simp [atomEnv_of_le s p h]
  | neg φ ih =>
    simp only [STLFormula.horizon_neg] at h
    rw [explicitPair_neg, ih t h, sstlSatBool_neg, VerdictPair.kNot_ofBool]
  | and φ ψ ih₁ ih₂ =>
    simp only [STLFormula.horizon_and] at h
    have h₁ : t + φ.horizon ≤ n := le_trans (Nat.add_le_add_left (le_max_left _ _) t) h
    have h₂ : t + ψ.horizon ≤ n := le_trans (Nat.add_le_add_left (le_max_right _ _) t) h
    rw [explicitPair_and, ih₁ t h₁, ih₂ t h₂, sstlSatBool_and, VerdictPair.kAnd_ofBool]
  | or φ ψ ih₁ ih₂ =>
    simp only [STLFormula.horizon_or] at h
    have h₁ : t + φ.horizon ≤ n := le_trans (Nat.add_le_add_left (le_max_left _ _) t) h
    have h₂ : t + ψ.horizon ≤ n := le_trans (Nat.add_le_add_left (le_max_right _ _) t) h
    rw [explicitPair_or, ih₁ t h₁, ih₂ t h₂, sstlSatBool_or, VerdictPair.kOr_ofBool]
  | always a b φ ih =>
    simp only [STLFormula.horizon_always] at h
    have hchild : ∀ i, a ≤ i → i ≤ b →
        explicitPair s (t + i) n φ = VerdictPair.ofBool (sstlSatBool s (t + i) φ) := by
      intro i _ hb
      exact ih (t + i) (by omega)
    ext
    · rw [Bool.eq_iff_iff, explicitPair_eq_explicitPairEnv, explicitPairEnv_always_pos_iff,
        VerdictPair.pos_ofBool, sstlSatBool_eq_true_iff, sstlSat_always_iff]
      constructor
      · intro hall t' hlo hhi
        have hi := hall (t' - t) (by omega) (by omega)
        have hsub : t + (t' - t) = t' := by omega
        rw [hsub, ← explicitPair_eq_explicitPairEnv] at hi
        have hc := hchild (t' - t) (by omega) (by omega)
        rw [hsub] at hc
        rw [hc, VerdictPair.pos_ofBool] at hi
        exact (sstlSatBool_eq_true_iff s t' φ).mp hi
      · intro hall i ha hb
        rw [← explicitPair_eq_explicitPairEnv, hchild i ha hb, VerdictPair.pos_ofBool,
          sstlSatBool_eq_true_iff]
        exact hall (t + i) (by omega) (by omega)
    · rw [Bool.eq_iff_iff, explicitPair_eq_explicitPairEnv, explicitPairEnv_always_neg_iff,
        VerdictPair.neg_ofBool, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
        sstlSatBool_eq_true_iff, sstlSat_always_iff]
      push Not
      constructor
      · rintro ⟨i, ha, hb, hneg⟩
        rw [← explicitPair_eq_explicitPairEnv, hchild i ha hb, VerdictPair.neg_ofBool,
          Bool.not_eq_true', Bool.eq_false_iff, ne_eq, sstlSatBool_eq_true_iff] at hneg
        exact ⟨t + i, by omega, by omega, hneg⟩
      · rintro ⟨t', hlo, hhi, hnot⟩
        refine ⟨t' - t, by omega, by omega, ?_⟩
        have hsub : t + (t' - t) = t' := by omega
        rw [hsub, ← explicitPair_eq_explicitPairEnv]
        have hc := hchild (t' - t) (by omega) (by omega)
        rw [hsub] at hc
        rw [hc, VerdictPair.neg_ofBool, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
          sstlSatBool_eq_true_iff]
        exact hnot
  | eventually a b φ ih =>
    simp only [STLFormula.horizon_eventually] at h
    have hchild : ∀ i, a ≤ i → i ≤ b →
        explicitPair s (t + i) n φ = VerdictPair.ofBool (sstlSatBool s (t + i) φ) := by
      intro i _ hb
      exact ih (t + i) (by omega)
    ext
    · rw [Bool.eq_iff_iff, explicitPair_eq_explicitPairEnv, explicitPairEnv_eventually_pos_iff,
        VerdictPair.pos_ofBool, sstlSatBool_eq_true_iff, sstlSat_eventually_iff]
      constructor
      · rintro ⟨i, ha, hb, hpos⟩
        rw [← explicitPair_eq_explicitPairEnv, hchild i ha hb, VerdictPair.pos_ofBool,
          sstlSatBool_eq_true_iff] at hpos
        exact ⟨t + i, by omega, by omega, hpos⟩
      · rintro ⟨t', hlo, hhi, hsat⟩
        refine ⟨t' - t, by omega, by omega, ?_⟩
        have hsub : t + (t' - t) = t' := by omega
        rw [hsub, ← explicitPair_eq_explicitPairEnv]
        have hc := hchild (t' - t) (by omega) (by omega)
        rw [hsub] at hc
        rw [hc, VerdictPair.pos_ofBool, sstlSatBool_eq_true_iff]
        exact hsat
    · rw [Bool.eq_iff_iff, explicitPair_eq_explicitPairEnv, explicitPairEnv_eventually_neg_iff,
        VerdictPair.neg_ofBool, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
        sstlSatBool_eq_true_iff, sstlSat_eventually_iff]
      push Not
      constructor
      · intro hall t' hlo hhi
        have hi := hall (t' - t) (by omega) (by omega)
        have hsub : t + (t' - t) = t' := by omega
        rw [hsub, ← explicitPair_eq_explicitPairEnv] at hi
        have hc := hchild (t' - t) (by omega) (by omega)
        rw [hsub] at hc
        rw [hc, VerdictPair.neg_ofBool, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
          sstlSatBool_eq_true_iff] at hi
        exact hi
      · intro hall i ha hb
        rw [← explicitPair_eq_explicitPairEnv, hchild i ha hb, VerdictPair.neg_ofBool,
          Bool.not_eq_true', Bool.eq_false_iff, ne_eq, sstlSatBool_eq_true_iff]
        exact hall (t + i) (by omega) (by omega)
  | bUntil a b ψ φ ihψ ihφ =>
    simp only [STLFormula.horizon_bUntil] at h
    have hφ : ∀ i ≤ b,
        explicitPair s (t + i) n φ = VerdictPair.ofBool (sstlSatBool s (t + i) φ) := by
      intro i hb
      have h1 : t + (b + φ.horizon) ≤ n := le_trans (Nat.add_le_add_left (le_max_left _ _) t) h
      exact ihφ (t + i) (by omega)
    have hψ : ∀ j ≤ b,
        explicitPair s (t + j) n ψ = VerdictPair.ofBool (sstlSatBool s (t + j) ψ) := by
      intro j hb
      have h1 : t + (b + ψ.horizon) ≤ n := le_trans (Nat.add_le_add_left (le_max_right _ _) t) h
      exact ihψ (t + j) (by omega)
    ext
    · rw [Bool.eq_iff_iff, explicitPair_bUntil, untilPair_pos, untilPos_eq_true_iff,
        VerdictPair.pos_ofBool, sstlSatBool_eq_true_iff, sstlSat_bUntil_iff]
      constructor
      · rintro ⟨i, ha, hb, hφi, hψi⟩
        rw [hφ i hb, VerdictPair.pos_ofBool, sstlSatBool_eq_true_iff] at hφi
        refine ⟨t + i, by omega, by omega, hφi, fun t'' hge hlt ↦ ?_⟩
        have hj := hψi (t'' - t) (by omega)
        have hsub : t + (t'' - t) = t'' := by omega
        rw [hsub] at hj
        have hc := hψ (t'' - t) (by omega)
        rw [hsub] at hc
        rw [hc, VerdictPair.pos_ofBool, sstlSatBool_eq_true_iff] at hj
        exact hj
      · rintro ⟨t', hlo, hhi, hφt, hψt⟩
        refine ⟨t' - t, by omega, by omega, ?_, fun j hj ↦ ?_⟩
        · have hsub : t + (t' - t) = t' := by omega
          rw [hφ (t' - t) (by omega), hsub, VerdictPair.pos_ofBool, sstlSatBool_eq_true_iff]
          exact hφt
        · rw [hψ j (by omega), VerdictPair.pos_ofBool, sstlSatBool_eq_true_iff]
          exact hψt (t + j) (by omega) (by omega)
    · rw [Bool.eq_iff_iff, explicitPair_bUntil, untilPair_neg, untilNeg_eq_true_iff_kleeneDual,
        VerdictPair.neg_ofBool, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
        sstlSatBool_eq_true_iff, sstlSat_bUntil_iff]
      push Not
      constructor
      · intro hall t' hlo hhi hφt
        rcases hall (t' - t) (by omega) (by omega) with hφn | ⟨j, hj, hψn⟩
        · have hsub : t + (t' - t) = t' := by omega
          rw [hφ (t' - t) (by omega), hsub, VerdictPair.neg_ofBool, Bool.not_eq_true',
            Bool.eq_false_iff, ne_eq, sstlSatBool_eq_true_iff] at hφn
          exact absurd hφt hφn
        · rw [hψ j (by omega), VerdictPair.neg_ofBool, Bool.not_eq_true', Bool.eq_false_iff,
            ne_eq, sstlSatBool_eq_true_iff] at hψn
          exact ⟨t + j, by omega, by omega, hψn⟩
      · intro hall i ha hb
        by_cases hφi : sstlSat s (t + i) φ
        · obtain ⟨t'', hge, hlt, hψn⟩ := hall (t + i) (by omega) (by omega) hφi
          refine Or.inr ⟨t'' - t, by omega, ?_⟩
          have hsub : t + (t'' - t) = t'' := by omega
          rw [hψ (t'' - t) (by omega), hsub, VerdictPair.neg_ofBool, Bool.not_eq_true',
            Bool.eq_false_iff, ne_eq, sstlSatBool_eq_true_iff]
          exact hψn
        · left
          rw [hφ i hb, VerdictPair.neg_ofBool, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
            sstlSatBool_eq_true_iff]
          exact hφi

/-- `explicitVal` collapses to `Kleene.Value.ofBool (sstlSatBool s t φ)` from the horizon tick
onward. -/
theorem explicitVal_eq_ofBool_of_horizon_le {Atom : Type u} (s : ωSequence (Atom → Bool))
    (t n : ℕ) (φ : SSTLFormula Atom) (h : t + φ.horizon ≤ n) :
    explicitVal s t n φ = Kleene.Value.ofBool (sstlSatBool s t φ) := by
  rw [explicitVal_eq_toKleene, explicitPair_eq_ofBool_of_horizon_le s t n φ h,
    VerdictPair.toKleene_ofBool]

/-- From the horizon tick `t + φ.horizon` onward, `explicitVal` is definitive (`≠ .unknown`). -/
theorem explicitVal_ne_unknown_of_horizon_le {Atom : Type u} (s : ωSequence (Atom → Bool))
    (t n : ℕ) (φ : SSTLFormula Atom) (h : t + φ.horizon ≤ n) :
    explicitVal s t n φ ≠ .unknown := by
  rw [explicitVal_eq_ofBool_of_horizon_le s t n φ h]
  exact Kleene.Value.ofBool_ne_unknown _

/-- From the horizon tick `t + φ.horizon` onward, `explicitPair` is constant. -/
theorem explicitPair_eq_of_horizon_le {Atom : Type u} (s : ωSequence (Atom → Bool))
    (t n₁ n₂ : ℕ) (φ : SSTLFormula Atom)
    (h₁ : t + φ.horizon ≤ n₁) (h₂ : t + φ.horizon ≤ n₂) :
    explicitPair s t n₁ φ = explicitPair s t n₂ φ := by
  rw [explicitPair_eq_ofBool_of_horizon_le s t n₁ φ h₁,
    explicitPair_eq_ofBool_of_horizon_le s t n₂ φ h₂]

/-! ### Prefix Causality and Soundness w.r.t. Definition 6 (LTL₃ Semantics) -/

/-- **Prefix causality (Lemma 2, `lem:causality`)**: the explicit verdict at observation tick `n`
depends only on the observed trace prefix on ticks `0, …, n`. -/
theorem explicitPair_prefix_causal {Atom : Type u} {s₁ s₂ : ωSequence (Atom → Bool)}
    {n : ℕ} (h : ∀ k ≤ n, s₁ k = s₂ k) (t : ℕ) (φ : SSTLFormula Atom) :
    explicitPair s₁ t n φ = explicitPair s₂ t n φ := by
  have henv : ∀ p k, atomEnv s₁ p k n = atomEnv s₂ p k n := by
    intro p k
    by_cases hk : k ≤ n
    · simp [atomEnv_of_le _ p hk, h k hk]
    · have hgt : n < k := Nat.lt_of_not_ge hk
      simp [atomEnv_of_gt _ p hgt]
  induction φ generalizing t with
  | top => simp
  | atom p => simpa using henv p t
  | neg φ ih => simp [ih t]
  | and φ ψ ih₁ ih₂ => simp [ih₁ t, ih₂ t]
  | or φ ψ ih₁ ih₂ => simp [ih₁ t, ih₂ t]
  | always a b φ ih =>
    simp only [explicitPair_always]
    have hfun : (fun k ↦ (explicitPair s₁ k n φ).kNot) =
        (fun k ↦ (explicitPair s₂ k n φ).kNot) := funext (fun k ↦ congrArg VerdictPair.kNot (ih k))
    rw [hfun]
  | eventually a b φ ih =>
    simp only [explicitPair_eventually]
    have hfun : (fun k ↦ explicitPair s₁ k n φ) = (fun k ↦ explicitPair s₂ k n φ) :=
      funext (fun k ↦ ih k)
    rw [hfun]
  | bUntil a b ψ φ ihψ ihφ =>
    simp only [explicitPair_bUntil]
    have hfun₁ : (fun k ↦ explicitPair s₁ k n ψ) = (fun k ↦ explicitPair s₂ k n ψ) :=
      funext (fun k ↦ ihψ k)
    have hfun₂ : (fun k ↦ explicitPair s₁ k n φ) = (fun k ↦ explicitPair s₂ k n φ) :=
      funext (fun k ↦ ihφ k)
    rw [hfun₁, hfun₂]

/-- Prefix agreement helper for `s.take (n + 1) ++ω σ`. -/
private theorem take_append_eq_of_le {Atom : Type u} (s σ : ωSequence (Atom → Bool))
    {k n : ℕ} (hk : k ≤ n) :
    (s.take (n + 1) ++ω σ) k = s k := by
  have hk' : k < (s.take (n + 1)).length := by
    rw [ωSequence.length_take]
    omega
  rw [ωSequence.get_append_left (h := hk'), ωSequence.take_get (h := hk')]

/-- **Soundness of explicit verdicts w.r.t. Definition 6 (`def:three-valued`)**: at every tick `n`,
`explicitVal s t n φ ⊑ ltl3Verdict (s.take (n + 1)) t φ`. That is, whenever the explicit verdict
is `def_true` (resp. `def_false`), every infinite continuation of the prefix `s.take (n + 1)`
satisfies (resp. falsifies) `φ` at tick `t`. -/
theorem explicitVal_infoLE_ltl3Verdict {Atom : Type u} (s : ωSequence (Atom → Bool))
    (t n : ℕ) (φ : SSTLFormula Atom) :
    Kleene.Value.InfoLE (explicitVal s t n φ) (ltl3Verdict (s.take (n + 1)) t φ) := by
  have hcont : ∀ σ : ωSequence (Atom → Bool),
      Kleene.Value.InfoLE (explicitVal s t n φ)
        (Kleene.Value.ofBool (sstlSatBool (s.take (n + 1) ++ω σ) t φ)) := by
    intro σ
    set m := max n (t + φ.horizon)
    have hnm : n ≤ m := le_max_left _ _
    have hhm : t + φ.horizon ≤ m := le_max_right _ _
    have heq : explicitPair s t n φ = explicitPair (s.take (n + 1) ++ω σ) t n φ :=
      explicitPair_prefix_causal (fun k hk ↦ (take_append_eq_of_le s σ hk).symm) t φ
    have hmono := explicitVal_mono (s.take (n + 1) ++ω σ) t hnm φ
    rw [explicitVal_eq_ofBool_of_horizon_le _ t m φ hhm] at hmono
    rwa [explicitVal_eq_toKleene, heq, ← explicitVal_eq_toKleene]
  cases hval : explicitVal s t n φ
  · rw [Kleene.Value.true_infoLE_iff, ltl3Verdict_eq_true_iff]
    intro σ
    have hc := hcont σ
    rw [hval, Kleene.Value.true_infoLE_iff] at hc
    exact (sstlSatBool_eq_true_iff _ t φ).mp
      (Kleene.Value.ofBool_injective (hc.trans Kleene.Value.ofBool_true.symm))
  · rw [Kleene.Value.false_infoLE_iff, ltl3Verdict_eq_false_iff]
    intro σ
    have hc := hcont σ
    rw [hval, Kleene.Value.false_infoLE_iff] at hc
    have hbf : sstlSatBool (s.take (n + 1) ++ω σ) t φ = false :=
      Kleene.Value.ofBool_injective (hc.trans Kleene.Value.ofBool_false.symm)
    rw [← sstlSatBool_eq_true_iff, hbf]
    decide
  · exact Kleene.Value.unknown_infoLE _

/-- Soundness corollary: `explicitPair.pos = true` forces satisfaction on every continuation. -/
theorem explicitPair_pos_implies_forall_cont {Atom : Type u} (s : ωSequence (Atom → Bool))
    (t n : ℕ) (φ : SSTLFormula Atom) (h : (explicitPair s t n φ).pos = true) :
    ∀ σ : ωSequence (Atom → Bool), sstlSat (s.take (n + 1) ++ω σ) t φ := by
  have hle := explicitVal_infoLE_ltl3Verdict s t n φ
  have hvt : explicitVal s t n φ = .true := by
    rw [explicitVal_eq_toKleene]
    exact (VerdictPair.toKleene_eq_true_iff (explicitPair_valid s t n φ)).mpr h
  rw [hvt, Kleene.Value.true_infoLE_iff, ltl3Verdict_eq_true_iff] at hle
  exact hle

/-- Soundness corollary: `explicitPair.neg = true` forces falsification on every continuation. -/
theorem explicitPair_neg_implies_forall_cont {Atom : Type u} (s : ωSequence (Atom → Bool))
    (t n : ℕ) (φ : SSTLFormula Atom) (h : (explicitPair s t n φ).neg = true) :
    ∀ σ : ωSequence (Atom → Bool), ¬ sstlSat (s.take (n + 1) ++ω σ) t φ := by
  have hle := explicitVal_infoLE_ltl3Verdict s t n φ
  have hvf : explicitVal s t n φ = .false := by
    rw [explicitVal_eq_toKleene]
    exact (VerdictPair.toKleene_eq_false_iff (explicitPair_valid s t n φ)).mpr h
  rw [hvf, Kleene.Value.false_infoLE_iff, ltl3Verdict_eq_false_iff] at hle
  exact hle

/-- Once the formula horizon has elapsed (`t + φ.horizon ≤ n`), both `explicitVal` and
`ltl3Verdict` agree with the Boolean SSTL semantics `ofBool (sstlSatBool s t φ)`. -/
theorem ltl3Verdict_eq_explicitVal_of_horizon_le {Atom : Type u} (s : ωSequence (Atom → Bool))
    (t n : ℕ) (φ : SSTLFormula Atom) (h : t + φ.horizon ≤ n) :
    ltl3Verdict (s.take (n + 1)) t φ = explicitVal s t n φ := by
  have hle := explicitVal_infoLE_ltl3Verdict s t n φ
  rw [explicitVal_eq_ofBool_of_horizon_le s t n φ h, Kleene.Value.ofBool_infoLE_iff] at hle
  rw [hle, explicitVal_eq_ofBool_of_horizon_le s t n φ h]

/-- Exact tick-by-tick agreement between `explicitVal` and `ltl3Verdict` on a single atomic
`◇_{[a,b]} p` (with `a ≤ b`). -/
theorem explicitVal_eq_ltl3Verdict_eventually_atom {Atom : Type u}
    (s : ωSequence (Atom → Bool)) (t n a b : ℕ) (hab : a ≤ b) (p : Atom) :
    explicitVal s t n (.eventually a b (.atom p)) =
      ltl3Verdict (s.take (n + 1)) t (.eventually a b (.atom p)) := by
  have hle := explicitVal_infoLE_ltl3Verdict s t n (.eventually a b (.atom p))
  cases hv : explicitVal s t n (.eventually a b (.atom p))
  · rw [hv, Kleene.Value.true_infoLE_iff] at hle; exact hle.symm
  · rw [hv, Kleene.Value.false_infoLE_iff] at hle; exact hle.symm
  · symm
    have hval := explicitPair_valid s t n (.eventually a b (.atom p))
    rw [explicitVal_eq_toKleene] at hv
    have hpair := (VerdictPair.toKleene_eq_unknown_iff hval).mp hv
    have hnotpos : ¬ ∃ i, a ≤ i ∧ i ≤ b ∧ t + i ≤ n ∧ s (t + i) p = true := by
      rintro ⟨i, ha, hb, hle', hsp⟩
      have hp : (explicitPair s t n (.eventually a b (.atom p))).pos = true := by
        rw [explicitPair_eq_explicitPairEnv, explicitPairEnv_eventually_pos_iff]
        exact ⟨i, ha, hb, by simp [atomEnv_of_le s p hle', hsp]⟩
      rw [hpair.1] at hp
      exact absurd hp (by decide)
    have hnotneg : ¬ ∀ i, a ≤ i → i ≤ b → t + i ≤ n ∧ s (t + i) p = false := by
      intro hall
      have hn : (explicitPair s t n (.eventually a b (.atom p))).neg = true := by
        rw [explicitPair_eq_explicitPairEnv, explicitPairEnv_eventually_neg_iff]
        intro i ha hb
        obtain ⟨hle', hsf⟩ := hall i ha hb
        simp [atomEnv_of_le s p hle', hsf]
      rw [hpair.2] at hn
      exact absurd hn (by decide)
    have hlt_b : n < t + b := by
      by_contra hge
      push Not at hge
      apply hnotneg
      intro i ha hb
      refine ⟨by omega, ?_⟩
      cases hsp : s (t + i) p
      · rfl
      · exact absurd ⟨i, ha, hb, by omega, hsp⟩ hnotpos
    have hnot_true : ltl3Verdict (s.take (n + 1)) t (.eventually a b (.atom p)) ≠ .true := by
      rw [ne_eq, ltl3Verdict_eq_true_iff]
      intro hall
      let σF : ωSequence (Atom → Bool) := ⟨fun _ _ ↦ false⟩
      obtain ⟨t', hlo, hhi, hsat⟩ := (sstlSat_eventually_iff _ _ _ _ _).mp (hall σF)
      rw [sstlSat_atom_iff] at hsat
      by_cases hle' : t' ≤ n
      · rw [take_append_eq_of_le s σF hle'] at hsat
        exact hnotpos ⟨t' - t, by omega, by omega, by omega,
          by rwa [Nat.add_sub_cancel' (by omega)]⟩
      · have hgt : n + 1 ≤ t' := by omega
        have hdrop : (s.take (n + 1) ++ω σF) t' = σF (t' - (n + 1)) := by
          have h1 := ωSequence.drop_append_of_ge_length (xl := s.take (n + 1)) (xs := σF)
            (n := t') (by rw [ωSequence.length_take]; exact hgt)
          have h2 := congrArg (fun w ↦ w 0) h1
          simpa [ωSequence.get_drop, ωSequence.length_take] using h2
        rw [hdrop] at hsat
        simp [σF] at hsat
    have hnot_false : ltl3Verdict (s.take (n + 1)) t (.eventually a b (.atom p)) ≠ .false := by
      rw [ne_eq, ltl3Verdict_eq_false_iff]
      intro hall
      let σT : ωSequence (Atom → Bool) := ⟨fun _ _ ↦ true⟩
      apply hall σT
      rw [sstlSat_eventually_iff]
      refine ⟨t + b, by omega, le_rfl, ?_⟩
      rw [sstlSat_atom_iff]
      have hgt : n + 1 ≤ t + b := by omega
      have hdrop : (s.take (n + 1) ++ω σT) (t + b) = σT (t + b - (n + 1)) := by
        have h1 := ωSequence.drop_append_of_ge_length (xl := s.take (n + 1)) (xs := σT)
          (n := t + b) (by rw [ωSequence.length_take]; exact hgt)
        have h2 := congrArg (fun w ↦ w 0) h1
        simpa [ωSequence.get_drop, ωSequence.length_take] using h2
      rw [hdrop]
      rfl
    cases hl : ltl3Verdict (s.take (n + 1)) t (.eventually a b (.atom p))
    · exact absurd hl hnot_true
    · exact absurd hl hnot_false
    · rfl

/-- Exact tick-by-tick agreement between `explicitVal` and `ltl3Verdict` on a single atomic
`□_{[a,b]} p` (with `a ≤ b`). -/
theorem explicitVal_eq_ltl3Verdict_always_atom {Atom : Type u}
    (s : ωSequence (Atom → Bool)) (t n a b : ℕ) (hab : a ≤ b) (p : Atom) :
    explicitVal s t n (.always a b (.atom p)) =
      ltl3Verdict (s.take (n + 1)) t (.always a b (.atom p)) := by
  let sNeg : ωSequence (Atom → Bool) := ⟨fun k q ↦ !(s k q)⟩
  have hev := explicitVal_eq_ltl3Verdict_eventually_atom sNeg t n a b hab p
  have h1 : explicitVal s t n (.always a b (.atom p)) =
      (explicitVal sNeg t n (.eventually a b (.atom p)))ᶜ := by
    rw [explicitVal_eq_toKleene, explicitVal_eq_toKleene]
    have hv := explicitPair_valid sNeg t n (.eventually a b (.atom p))
    rw [← VerdictPair.toKleene_kNot hv]
    congr 1
    rw [explicitPair_always, explicitPair_eventually]
    congr 1
    have hfun : (fun k ↦ (explicitPair s k n (.atom p)).kNot) =
        (fun k ↦ explicitPair sNeg k n (.atom p)) := by
      funext k
      by_cases hk : k ≤ n
      · simp [atomEnv_of_le _ p hk, sNeg]
      · have hgt : n < k := Nat.lt_of_not_ge hk
        simp [atomEnv_of_gt _ p hgt]
    rw [hfun]
  have h2 : ltl3Verdict (s.take (n + 1)) t (.always a b (.atom p)) =
      (ltl3Verdict (sNeg.take (n + 1)) t (.eventually a b (.atom p)))ᶜ := by
    let flipSeq : ωSequence (Atom → Bool) → ωSequence (Atom → Bool) :=
      fun σ ↦ ⟨fun k q ↦ !(σ k q)⟩
    have hflip_inv : ∀ σ : ωSequence (Atom → Bool), flipSeq (flipSeq σ) = σ := by
      intro σ
      apply ωSequence.ext
      intro k
      funext q
      simp [flipSeq]
    have hswap : ∀ σ : ωSequence (Atom → Bool),
        sstlSat (s.take (n + 1) ++ω σ) t (.always a b (.atom p)) ↔
          ¬ sstlSat (sNeg.take (n + 1) ++ω flipSeq σ) t (.eventually a b (.atom p)) := by
      intro σ
      simp only [sstlSat_always_iff, sstlSat_eventually_iff, sstlSat_atom_iff, not_exists, not_and]
      constructor
      · intro hall t' hlo hhi
        have ht' := hall t' hlo hhi
        by_cases hle : t' ≤ n
        · rw [take_append_eq_of_le s σ hle] at ht'
          rw [take_append_eq_of_le sNeg _ hle]
          simp [sNeg, ht']
        · have hgt : n + 1 ≤ t' := by omega
          have hd₁ : (s.take (n + 1) ++ω σ) t' = σ (t' - (n + 1)) := by
            have hh := congrArg (fun w ↦ w 0) (ωSequence.drop_append_of_ge_length
              (xl := s.take (n + 1)) (xs := σ) (n := t')
              (by rw [ωSequence.length_take]; exact hgt))
            simpa [ωSequence.get_drop, ωSequence.length_take] using hh
          have hd₂ : (sNeg.take (n + 1) ++ω flipSeq σ) t' = flipSeq σ (t' - (n + 1)) := by
            have hh := congrArg (fun w ↦ w 0) (ωSequence.drop_append_of_ge_length
              (xl := sNeg.take (n + 1)) (xs := flipSeq σ) (n := t')
              (by rw [ωSequence.length_take]; exact hgt))
            simpa [ωSequence.get_drop, ωSequence.length_take] using hh
          rw [hd₁] at ht'
          rw [hd₂]
          simp [flipSeq, ht']
      · intro hall t' hlo hhi
        have ht' := hall t' hlo hhi
        by_cases hle : t' ≤ n
        · rw [take_append_eq_of_le sNeg _ hle] at ht'
          rw [take_append_eq_of_le s σ hle]
          simpa [sNeg] using ht'
        · have hgt : n + 1 ≤ t' := by omega
          have hd₁ : (s.take (n + 1) ++ω σ) t' = σ (t' - (n + 1)) := by
            have hh := congrArg (fun w ↦ w 0) (ωSequence.drop_append_of_ge_length
              (xl := s.take (n + 1)) (xs := σ) (n := t')
              (by rw [ωSequence.length_take]; exact hgt))
            simpa [ωSequence.get_drop, ωSequence.length_take] using hh
          have hd₂ : (sNeg.take (n + 1) ++ω flipSeq σ) t' = flipSeq σ (t' - (n + 1)) := by
            have hh := congrArg (fun w ↦ w 0) (ωSequence.drop_append_of_ge_length
              (xl := sNeg.take (n + 1)) (xs := flipSeq σ) (n := t')
              (by rw [ωSequence.length_take]; exact hgt))
            simpa [ωSequence.get_drop, ωSequence.length_take] using hh
          rw [hd₂] at ht'
          rw [hd₁]
          simpa [flipSeq] using ht'
    cases hl : ltl3Verdict (sNeg.take (n + 1)) t (.eventually a b (.atom p))
    · rw [Kleene.Value.compl_true, ltl3Verdict_eq_false_iff]
      rw [ltl3Verdict_eq_true_iff] at hl
      intro σ
      rw [hswap σ]
      push Not
      exact hl _
    · rw [Kleene.Value.compl_false, ltl3Verdict_eq_true_iff]
      rw [ltl3Verdict_eq_false_iff] at hl
      intro σ
      rw [hswap σ]
      exact hl _
    · rw [Kleene.Value.compl_unknown]
      have hnt : ltl3Verdict (s.take (n + 1)) t (.always a b (.atom p)) ≠ .true := by
        rw [ne_eq, ltl3Verdict_eq_true_iff]
        intro hall
        have hf : ltl3Verdict (sNeg.take (n + 1)) t (.eventually a b (.atom p)) = .false := by
          rw [ltl3Verdict_eq_false_iff]
          intro σ
          have hσ := (hswap (flipSeq σ)).mp (hall (flipSeq σ))
          rwa [hflip_inv σ] at hσ
        rw [hl] at hf
        exact absurd hf (by decide)
      have hnf : ltl3Verdict (s.take (n + 1)) t (.always a b (.atom p)) ≠ .false := by
        rw [ne_eq, ltl3Verdict_eq_false_iff]
        intro hall
        have ht : ltl3Verdict (sNeg.take (n + 1)) t (.eventually a b (.atom p)) = .true := by
          rw [ltl3Verdict_eq_true_iff]
          intro σ
          have hσ := hall (flipSeq σ)
          rw [hswap] at hσ
          push Not at hσ
          rwa [hflip_inv σ] at hσ
        rw [hl] at ht
        exact absurd ht (by decide)
      cases hcur : ltl3Verdict (s.take (n + 1)) t (.always a b (.atom p))
      · exact absurd hcur hnt
      · exact absurd hcur hnf
      · rfl
  rw [h1, h2, hev]

/-- Sharpness of `explicitVal_infoLE_ltl3Verdict`: on the propositional tautology `p ∨ ¬p`
anchored at a future tick `t = 1` observed at `n = 0`, Kleene explicit semantics returns `unknown`
whereas universal-continuation LTL₃ semantics returns `true`. -/
theorem explicitVal_strict_ltl3Verdict_tautology :
    let s : ωSequence (Unit → Bool) := ⟨fun _ _ ↦ false⟩
    let φ : SSTLFormula Unit := .or (.atom ()) (.neg (.atom ()))
    explicitVal s 1 0 φ = .unknown ∧ ltl3Verdict (s.take 1) 1 φ = .true := by
  refine ⟨?_, ?_⟩
  · rw [explicitVal_eq_toKleene]
    simp [atomEnv_of_gt]
  · rw [ltl3Verdict_eq_true_iff]
    intro σ
    simp only [sstlSat_or_iff, sstlSat_neg_iff, sstlSat_atom_iff]
    exact Classical.em _

/-! ### Lemma 3: Compositional Substitution (Obligation (ii)) -/

/-- **Lemma 3 (`lem:substitution`, general Kleene environment form)**: substituting a child
formula `χ` for an atom `a` inside `φ` yields the exact same explicit three-valued verdict pair as
evaluating `φ` with `a` bound to `χ`'s explicit verdict stream `(⟦χ⟧⁺, ⟦χ⟧⁻)`. -/
theorem explicitPairEnv_substAtom {Atom : Type u} [DecidableEq Atom]
    (env : Atom → ℕ → ℕ → VerdictPair) (φ χ : SSTLFormula Atom) (a : Atom)
    (t n : ℕ) :
    explicitPairEnv (Function.update env a (fun k m ↦ explicitPairEnv env k m χ)) t n φ =
      explicitPairEnv env t n (φ.substAtom a χ) := by
  induction φ generalizing t with
  | top => simp
  | atom p =>
    by_cases h : p = a
    · subst h
      simp [Function.update]
    · simp [Function.update, h]
  | neg φ ih => simp [ih t]
  | and φ ψ ih₁ ih₂ => simp [ih₁ t, ih₂ t]
  | or φ ψ ih₁ ih₂ => simp [ih₁ t, ih₂ t]
  | always lo hi φ ih =>
    simp only [STLFormula.substAtom_always, explicitPairEnv_always]
    have hfun :
        (fun k ↦ (explicitPairEnv (Function.update env a (fun k m ↦ explicitPairEnv env k m χ))
          k n φ).kNot) =
        (fun k ↦ (explicitPairEnv env k n (φ.substAtom a χ)).kNot) :=
      funext (fun k ↦ congrArg VerdictPair.kNot (ih k))
    rw [hfun]
  | eventually lo hi φ ih =>
    simp only [STLFormula.substAtom_eventually, explicitPairEnv_eventually]
    have hfun :
        (fun k ↦ explicitPairEnv (Function.update env a (fun k m ↦ explicitPairEnv env k m χ))
          k n φ) =
        (fun k ↦ explicitPairEnv env k n (φ.substAtom a χ)) :=
      funext (fun k ↦ ih k)
    rw [hfun]
  | bUntil lo hi ψ φ ihψ ihφ =>
    simp only [STLFormula.substAtom_bUntil, explicitPairEnv_bUntil]
    have hfun₁ :
        (fun k ↦ explicitPairEnv (Function.update env a (fun k m ↦ explicitPairEnv env k m χ))
          k n ψ) =
        (fun k ↦ explicitPairEnv env k n (ψ.substAtom a χ)) :=
      funext (fun k ↦ ihψ k)
    have hfun₂ :
        (fun k ↦ explicitPairEnv (Function.update env a (fun k m ↦ explicitPairEnv env k m χ))
          k n φ) =
        (fun k ↦ explicitPairEnv env k n (φ.substAtom a χ)) :=
      funext (fun k ↦ ihφ k)
    rw [hfun₁, hfun₂]

/-- **Lemma 3 (`lem:substitution`, obligation (ii))**: if a child observer `childObs` emits the
exact explicit verdicts `(⟦χ⟧⁺, ⟦χ⟧⁻)` of `χ` at every anchor tick and observation tick, then
substituting `childObs` for atom `a` in `explicitPairEnv (atomEnv s)` yields the exact explicit
verdicts of `φ.substAtom a χ`. -/
theorem explicitPair_substAtom {Atom : Type u} [DecidableEq Atom]
    (s : ωSequence (Atom → Bool)) (φ χ : SSTLFormula Atom) (a : Atom)
    (childObs : ℕ → ℕ → VerdictPair)
    (hchild : ∀ k m, childObs k m = explicitPair s k m χ)
    (t n : ℕ) :
    explicitPairEnv (Function.update (atomEnv s) a childObs) t n φ =
      explicitPair s t n (φ.substAtom a χ) := by
  have hfun : childObs = fun k m ↦ explicitPairEnv (atomEnv s) k m χ := by
    funext k m
    rw [hchild k m, explicitPair_eq_explicitPairEnv]
  rw [hfun, explicitPair_eq_explicitPairEnv]
  exact explicitPairEnv_substAtom (atomEnv s) φ χ a t n

end Papers.arxiv_2608_12693
