module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vrunda Dave, Taylor Dohmen, Shankara
   Narayana Krishna, Ashutosh Trivedi, "Regular Model Checking with Regular Relations",
   arXiv:1910.09072, https://arxiv.org/abs/1910.09072. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1910_09072.Defs
public import Papers.arxiv_1910_09072.OmegaMSOBuchi

/-!
# Quantifier-Rank MSO Types, Feferman–Vaught Composition, and Suffix-Type Automata

This module defines finite quantifier-rank MSO types (`MSOType A q m k`), proves Hintikka
characteristic definability (`realize_toFormula`) and Feferman–Vaught / Shelah composition
(`omegaType_appendω`, `finType_append`), and derives ω-regularity of the suffix-type-annotated
language `SuffixTypeLang A q` (`suffixTypeLang_isRegular`).
-/

public section

open Filter Set Cslib Cslib.Automata Cslib.Automata.ωAcceptor

namespace Papers.arxiv_1910_09072

universe u

/-! ### Finite-Word MSO Semantics & Quantifier-Rank Types -/

section MSOTypes

/-- Satisfaction of an `OmegaMSOFormula` on a finite string `u : List A`
(domain `{0, …, u.length - 1}`). -/
@[expose] def OmegaMSOFormula.RealizeFin {A : Type u} (u : List A) :
    ∀ {m k : ℕ}, OmegaMSOFormula A m k → (Fin m → ℕ) → (Fin k → Set ℕ) → Prop
  | _, _, .letter a x, v, _ => ∃ h : v x < u.length, u[v x] = a
  | _, _, .lt x y, v, _ => v x < v y
  | _, _, .mem x X, v, V => v x ∈ V X
  | _, _, .not φ, v, V => ¬ φ.RealizeFin u v V
  | _, _, .and φ ψ, v, V => φ.RealizeFin u v V ∧ ψ.RealizeFin u v V
  | _, _, .or φ ψ, v, V => φ.RealizeFin u v V ∨ ψ.RealizeFin u v V
  | _, _, .ex φ, v, V => ∃ i : ℕ, i < u.length ∧ φ.RealizeFin u (Fin.snoc v i) V
  | _, _, .exSet φ, v, V =>
      ∃ S : Set ℕ, (∀ i ∈ S, i < u.length) ∧ φ.RealizeFin u v (Fin.snoc V S)

/-- Atomic MSO type of `m` first-order positions and `k` second-order sets over `A`. -/
abbrev AtomicType (A : Type u) (m k : ℕ) : Type u :=
  (A → Fin m → Bool) × (Fin m → Fin m → Bool) × (Fin m → Fin k → Bool)

/-- Underlying recursive carrier for rank-`q` MSO types. -/
@[expose] def MSOTypeData (A : Type u) : ℕ → ℕ → ℕ → Type u
  | 0, m, k => AtomicType A m k
  | q + 1, m, k =>
      AtomicType A m k ×
      Finset (MSOTypeData A q (m + 1) k) ×
      Finset (MSOTypeData A q m (k + 1))

/-- Decidable equality on `MSOTypeData` for finite alphabets. -/
@[expose, instance_reducible] def decEqMSOTypeData {A : Type u} [Fintype A] :
    ∀ {q m k : ℕ}, DecidableEq (MSOTypeData A q m k)
  | 0, m, k => inferInstanceAs (DecidableEq (AtomicType A m k))
  | q + 1, m, k =>
      @instDecidableEqProd _ _ (inferInstanceAs (DecidableEq (AtomicType A m k)))
        (@instDecidableEqProd _ _
          (@Finset.decidableEq _ (decEqMSOTypeData (q := q) (m := m + 1) (k := k)))
          (@Finset.decidableEq _ (decEqMSOTypeData (q := q) (m := m) (k := k + 1))))

/-- `Fintype` structure on `MSOTypeData` for finite alphabets. -/
@[expose, instance_reducible] def fintypeMSOTypeData {A : Type u} [Fintype A] [DecidableEq A] :
    ∀ {q m k : ℕ}, Fintype (MSOTypeData A q m k)
  | 0, m, k => inferInstanceAs (Fintype (AtomicType A m k))
  | q + 1, m, k => by
      have : Fintype (MSOTypeData A q (m + 1) k) := fintypeMSOTypeData
      have : Fintype (MSOTypeData A q m (k + 1)) := fintypeMSOTypeData
      exact inferInstanceAs (Fintype
        (AtomicType A m k ×
          Finset (MSOTypeData A q (m + 1) k) × Finset (MSOTypeData A q m (k + 1))))

/-- Quantifier-rank-`q` MSO type with `m` free FO variables and `k` free SO variables. -/
@[ext]
structure MSOType (A : Type u) (q m k : ℕ) where
  /-- Underlying nested atomic/quantifier-type data. -/
  val : MSOTypeData A q m k

/-- Decidable equality on `MSOType` for finite alphabets. -/
instance instDecidableEqMSOType {A : Type u} [Fintype A] {q m k : ℕ} :
    DecidableEq (MSOType A q m k) := by
  have : DecidableEq (MSOTypeData A q m k) := decEqMSOTypeData
  exact fun x y => decidable_of_iff (x.val = y.val) (MSOType.ext_iff.symm)

/-- `MSOType A q m k` is finite whenever `A` is finite. -/
instance instFintypeMSOType {A : Type u} [Fintype A] [DecidableEq A] {q m k : ℕ} :
    Fintype (MSOType A q m k) := by
  have : Fintype (MSOTypeData A q m k) := fintypeMSOTypeData
  exact Fintype.ofEquiv (MSOTypeData A q m k)
    { toFun := MSOType.mk
      invFun := MSOType.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Extract the underlying atomic type of `MSOTypeData`. -/
@[expose] def MSOTypeData.atom {A : Type u} :
    ∀ {q m k : ℕ}, MSOTypeData A q m k → AtomicType A m k
  | 0, _, _, a => a
  | _ + 1, _, _, (a, _, _) => a

/-- Project a rank-`(q + 1)` `MSOTypeData` down to rank `q`. -/
@[expose] def MSOTypeData.lower {A : Type u} [Fintype A] :
    ∀ {q m k : ℕ}, MSOTypeData A (q + 1) m k → MSOTypeData A q m k
  | 0, _, _, (a, _, _) => a
  | q + 1, m, k, (a, fo, so) => by
      have : DecidableEq (MSOTypeData A q (m + 1) k) := decEqMSOTypeData
      have : DecidableEq (MSOTypeData A q m (k + 1)) := decEqMSOTypeData
      exact (a, fo.image MSOTypeData.lower, so.image MSOTypeData.lower)

/-- Lift an FO variable reindexing `f : Fin m' → Fin m` under one FO quantifier (`Fin.snoc`). -/
@[expose] def liftFO {m' m : ℕ} (f : Fin m' → Fin m) : Fin (m' + 1) → Fin (m + 1) :=
  Fin.lastCases (Fin.last m) (fun i => (f i).castSucc)

private theorem comp_liftFO {α : Type*} {m' m : ℕ} (f : Fin m' → Fin m)
    (v : Fin m → α) (x : α) :
    (Fin.snoc v x) ∘ liftFO f = Fin.snoc (v ∘ f) x := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · simp [liftFO]
  · intro j; simp [liftFO]

/-- Reindex the free FO variables of an `AtomicType` along `f : Fin m' → Fin m`. -/
@[expose] def AtomicType.mapFO {A : Type u} {m' m k : ℕ} (f : Fin m' → Fin m)
    (at0 : AtomicType A m k) : AtomicType A m' k :=
  (fun a i => at0.1 a (f i), fun i j => at0.2.1 (f i) (f j), fun i X => at0.2.2 (f i) X)

/-- Reindex the free FO variables of an `MSOTypeData` along `f : Fin m' → Fin m`. -/
@[expose] def MSOTypeData.mapFO {A : Type u} [Fintype A] :
    ∀ {q m' m k : ℕ}, (Fin m' → Fin m) → MSOTypeData A q m k → MSOTypeData A q m' k
  | 0, _, _, _, f, a => AtomicType.mapFO f a
  | q + 1, m', _, k, f, (a, fo, so) => by
      have : DecidableEq (MSOTypeData A q (m' + 1) k) := decEqMSOTypeData
      have : DecidableEq (MSOTypeData A q m' (k + 1)) := decEqMSOTypeData
      exact (AtomicType.mapFO f a, fo.image (MSOTypeData.mapFO (liftFO f)),
        so.image (MSOTypeData.mapFO f))

/-- Evaluate a formula of quantifier rank `≤ q` directly on a rank-`q` `MSOTypeData`. -/
@[expose] def MSOTypeData.eval {A : Type u} [Fintype A] :
    ∀ {q m k : ℕ}, MSOTypeData A q m k → (φ : OmegaMSOFormula A m k) →
      φ.quantifierRank ≤ q → Bool
  | _, _, _, τ, .letter a x, _ => (MSOTypeData.atom τ).1 a x
  | _, _, _, τ, .lt x y, _ => (MSOTypeData.atom τ).2.1 x y
  | _, _, _, τ, .mem x X, _ => (MSOTypeData.atom τ).2.2 x X
  | _, _, _, τ, .not φ, hq => !MSOTypeData.eval τ φ hq
  | _, _, _, τ, .and φ ψ, hq =>
      MSOTypeData.eval τ φ (le_trans (le_max_left _ _) hq) &&
      MSOTypeData.eval τ ψ (le_trans (le_max_right _ _) hq)
  | _, _, _, τ, .or φ ψ, hq =>
      MSOTypeData.eval τ φ (le_trans (le_max_left _ _) hq) ||
      MSOTypeData.eval τ ψ (le_trans (le_max_right _ _) hq)
  | 0, _, _, _, .ex _, hq => by simp [OmegaMSOFormula.quantifierRank] at hq
  | q + 1, _, _, (_, fo, _), .ex φ, hq =>
      decide (∃ σ ∈ fo, MSOTypeData.eval σ φ
        (by simp [OmegaMSOFormula.quantifierRank] at hq; omega) = true)
  | 0, _, _, _, .exSet _, hq => by simp [OmegaMSOFormula.quantifierRank] at hq
  | q + 1, _, _, (_, _, so), .exSet φ, hq =>
      decide (∃ σ ∈ so, MSOTypeData.eval σ φ
        (by simp [OmegaMSOFormula.quantifierRank] at hq; omega) = true)

/-- Atomic type on a finite word `u : List A`. -/
@[expose] noncomputable def finAtomic {A : Type u} (u : List A) {m k : ℕ}
    (v : Fin m → ℕ) (V : Fin k → Set ℕ) : AtomicType A m k := by
  classical
  exact (fun a x => decide (∃ h : v x < u.length, u[v x] = a),
    fun x y => decide (v x < v y),
    fun x X => decide (v x ∈ V X))

/-- Atomic type on an infinite word `w : ωSequence A`. -/
@[expose] noncomputable def omegaAtomic {A : Type u} (w : ωSequence A) {m k : ℕ}
    (v : Fin m → ℕ) (V : Fin k → Set ℕ) : AtomicType A m k := by
  classical
  exact (fun a x => decide (w (v x) = a),
    fun x y => decide (v x < v y),
    fun x X => decide (v x ∈ V X))

/-- Rank-`q` MSO type data of `(u, v, V)` on a finite word `u : List A`. -/
@[expose] noncomputable def finTypeData {A : Type u} [Fintype A] [DecidableEq A] (u : List A) :
    ∀ (q : ℕ) {m k : ℕ}, (Fin m → ℕ) → (Fin k → Set ℕ) → MSOTypeData A q m k
  | 0, _, _, v, V => finAtomic u v V
  | q + 1, m, k, v, V => by
      classical
      have : Fintype (MSOTypeData A q (m + 1) k) := fintypeMSOTypeData
      have : Fintype (MSOTypeData A q m (k + 1)) := fintypeMSOTypeData
      exact (finAtomic u v V,
        Finset.univ.filter fun τ => ∃ i : ℕ, i < u.length ∧ finTypeData u q (Fin.snoc v i) V = τ,
        Finset.univ.filter fun τ =>
          ∃ S : Set ℕ, (∀ i ∈ S, i < u.length) ∧ finTypeData u q v (Fin.snoc V S) = τ)

/-- Rank-`q` MSO type data of `(w, v, V)` on an ω-word `w : ωSequence A`. -/
@[expose] noncomputable def omegaTypeData {A : Type u} [Fintype A] [DecidableEq A]
    (w : ωSequence A) :
    ∀ (q : ℕ) {m k : ℕ}, (Fin m → ℕ) → (Fin k → Set ℕ) → MSOTypeData A q m k
  | 0, _, _, v, V => omegaAtomic w v V
  | q + 1, m, k, v, V => by
      classical
      have : Fintype (MSOTypeData A q (m + 1) k) := fintypeMSOTypeData
      have : Fintype (MSOTypeData A q m (k + 1)) := fintypeMSOTypeData
      exact (omegaAtomic w v V,
        Finset.univ.filter fun τ => ∃ i : ℕ, omegaTypeData w q (Fin.snoc v i) V = τ,
        Finset.univ.filter fun τ => ∃ S : Set ℕ, omegaTypeData w q v (Fin.snoc V S) = τ)

private theorem finTypeData_atom {A : Type u} [Fintype A] [DecidableEq A] (u : List A) (q : ℕ)
    {m k : ℕ} (v : Fin m → ℕ) (V : Fin k → Set ℕ) :
    MSOTypeData.atom (finTypeData u q v V) = finAtomic u v V := by
  cases q <;> rfl

private theorem omegaTypeData_atom {A : Type u} [Fintype A] [DecidableEq A] (w : ωSequence A)
    (q : ℕ) {m k : ℕ} (v : Fin m → ℕ) (V : Fin k → Set ℕ) :
    MSOTypeData.atom (omegaTypeData w q v V) = omegaAtomic w v V := by
  cases q <;> rfl

private theorem finTypeData_lower {A : Type u} [Fintype A] [DecidableEq A] (u : List A) :
    ∀ (q : ℕ) {m k : ℕ} (v : Fin m → ℕ) (V : Fin k → Set ℕ),
      MSOTypeData.lower (finTypeData u (q + 1) v V) = finTypeData u q v V
  | 0, _, _, _, _ => rfl
  | q + 1, _, _, v, V => by
    classical
    rw [finTypeData, finTypeData, MSOTypeData.lower]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · ext τ
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨σ, ⟨i, hi, rfl⟩, rfl⟩
        exact ⟨i, hi, (finTypeData_lower u q (Fin.snoc v i) V).symm⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨finTypeData u (q + 1) (Fin.snoc v i) V, ⟨i, hi, rfl⟩,
          finTypeData_lower u q (Fin.snoc v i) V⟩
    · ext τ
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨σ, ⟨S, hS, rfl⟩, rfl⟩
        exact ⟨S, hS, (finTypeData_lower u q v (Fin.snoc V S)).symm⟩
      · rintro ⟨S, hS, rfl⟩
        exact ⟨finTypeData u (q + 1) v (Fin.snoc V S), ⟨S, hS, rfl⟩,
          finTypeData_lower u q v (Fin.snoc V S)⟩

private theorem omegaTypeData_lower {A : Type u} [Fintype A] [DecidableEq A] (w : ωSequence A) :
    ∀ (q : ℕ) {m k : ℕ} (v : Fin m → ℕ) (V : Fin k → Set ℕ),
      MSOTypeData.lower (omegaTypeData w (q + 1) v V) = omegaTypeData w q v V
  | 0, _, _, _, _ => rfl
  | q + 1, _, _, v, V => by
    classical
    rw [omegaTypeData, omegaTypeData, MSOTypeData.lower]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · ext τ
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨σ, ⟨i, rfl⟩, rfl⟩
        exact ⟨i, (omegaTypeData_lower w q (Fin.snoc v i) V).symm⟩
      · rintro ⟨i, rfl⟩
        exact ⟨omegaTypeData w (q + 1) (Fin.snoc v i) V, ⟨i, rfl⟩,
          omegaTypeData_lower w q (Fin.snoc v i) V⟩
    · ext τ
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨σ, ⟨S, rfl⟩, rfl⟩
        exact ⟨S, (omegaTypeData_lower w q v (Fin.snoc V S)).symm⟩
      · rintro ⟨S, rfl⟩
        exact ⟨omegaTypeData w (q + 1) v (Fin.snoc V S), ⟨S, rfl⟩,
          omegaTypeData_lower w q v (Fin.snoc V S)⟩

private theorem finTypeData_mapFO {A : Type u} [Fintype A] [DecidableEq A] (u : List A) :
    ∀ (q : ℕ) {m' m k : ℕ} (f : Fin m' → Fin m) (v : Fin m → ℕ) (V : Fin k → Set ℕ),
      MSOTypeData.mapFO f (finTypeData u q v V) = finTypeData u q (v ∘ f) V
  | 0, _, _, _, _, _, _ => rfl
  | q + 1, _, _, _, f, v, V => by
    classical
    rw [finTypeData, finTypeData, MSOTypeData.mapFO]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · ext τ
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨σ, ⟨i, hi, rfl⟩, rfl⟩
        refine ⟨i, hi, ?_⟩
        rw [finTypeData_mapFO u q (liftFO f) (Fin.snoc v i) V, comp_liftFO]
      · rintro ⟨i, hi, rfl⟩
        refine ⟨finTypeData u q (Fin.snoc v i) V, ⟨i, hi, rfl⟩, ?_⟩
        rw [finTypeData_mapFO u q (liftFO f) (Fin.snoc v i) V, comp_liftFO]
    · ext τ
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨σ, ⟨S, hS, rfl⟩, rfl⟩
        exact ⟨S, hS, (finTypeData_mapFO u q f v (Fin.snoc V S)).symm⟩
      · rintro ⟨S, hS, rfl⟩
        exact ⟨finTypeData u q v (Fin.snoc V S), ⟨S, hS, rfl⟩,
          finTypeData_mapFO u q f v (Fin.snoc V S)⟩

private theorem omegaTypeData_mapFO {A : Type u} [Fintype A] [DecidableEq A] (w : ωSequence A) :
    ∀ (q : ℕ) {m' m k : ℕ} (f : Fin m' → Fin m) (v : Fin m → ℕ) (V : Fin k → Set ℕ),
      MSOTypeData.mapFO f (omegaTypeData w q v V) = omegaTypeData w q (v ∘ f) V
  | 0, _, _, _, _, _, _ => rfl
  | q + 1, _, _, _, f, v, V => by
    classical
    rw [omegaTypeData, omegaTypeData, MSOTypeData.mapFO]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · ext τ
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨σ, ⟨i, rfl⟩, rfl⟩
        refine ⟨i, ?_⟩
        rw [omegaTypeData_mapFO w q (liftFO f) (Fin.snoc v i) V, comp_liftFO]
      · rintro ⟨i, rfl⟩
        refine ⟨omegaTypeData w q (Fin.snoc v i) V, ⟨i, rfl⟩, ?_⟩
        rw [omegaTypeData_mapFO w q (liftFO f) (Fin.snoc v i) V, comp_liftFO]
    · ext τ
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨σ, ⟨S, rfl⟩, rfl⟩
        exact ⟨S, (omegaTypeData_mapFO w q f v (Fin.snoc V S)).symm⟩
      · rintro ⟨S, rfl⟩
        exact ⟨omegaTypeData w q v (Fin.snoc V S), ⟨S, rfl⟩,
          omegaTypeData_mapFO w q f v (Fin.snoc V S)⟩

private theorem eval_omegaTypeData {A : Type u} [Fintype A] [DecidableEq A] (w : ωSequence A) :
    ∀ {m k : ℕ} (φ : OmegaMSOFormula A m k) {q : ℕ} (hq : φ.quantifierRank ≤ q)
      (v : Fin m → ℕ) (V : Fin k → Set ℕ),
      MSOTypeData.eval (omegaTypeData w q v V) φ hq = true ↔ φ.Realize w v V
  | _, _, .letter a x, q, _, v, V => by
    classical
    simp [MSOTypeData.eval, omegaTypeData_atom, omegaAtomic]
  | _, _, .lt x y, q, _, v, V => by
    classical
    simp [MSOTypeData.eval, omegaTypeData_atom, omegaAtomic]
  | _, _, .mem x X, q, _, v, V => by
    classical
    simp [MSOTypeData.eval, omegaTypeData_atom, omegaAtomic]
  | _, _, .not φ, q, hq, v, V => by
    have hq' : φ.quantifierRank ≤ q := hq
    simp only [MSOTypeData.eval, Bool.not_eq_true', Bool.eq_false_iff, OmegaMSOFormula.realize_not]
    exact not_congr (eval_omegaTypeData w φ hq' v V)
  | _, _, .and φ ψ, q, hq, v, V => by
    simp [MSOTypeData.eval, eval_omegaTypeData w φ _ v V, eval_omegaTypeData w ψ _ v V]
  | _, _, .or φ ψ, q, hq, v, V => by
    simp [MSOTypeData.eval, eval_omegaTypeData w φ _ v V, eval_omegaTypeData w ψ _ v V]
  | _, _, .ex φ, 0, hq, _, _ => by simp [OmegaMSOFormula.quantifierRank_ex] at hq
  | _, _, .ex φ, q + 1, hq, v, V => by
    classical
    simp only [omegaTypeData, MSOTypeData.eval, decide_eq_true_eq, Finset.mem_filter,
      Finset.mem_univ, true_and, OmegaMSOFormula.realize_ex]
    constructor
    · rintro ⟨σ, ⟨i, rfl⟩, hev⟩
      exact ⟨i, (eval_omegaTypeData w φ _ (Fin.snoc v i) V).mp hev⟩
    · rintro ⟨i, hreal⟩
      exact ⟨omegaTypeData w q (Fin.snoc v i) V, ⟨i, rfl⟩,
        (eval_omegaTypeData w φ _ (Fin.snoc v i) V).mpr hreal⟩
  | _, _, .exSet φ, 0, hq, _, _ => by simp [OmegaMSOFormula.quantifierRank_exSet] at hq
  | _, _, .exSet φ, q + 1, hq, v, V => by
    classical
    simp only [omegaTypeData, MSOTypeData.eval, decide_eq_true_eq, Finset.mem_filter,
      Finset.mem_univ, true_and, OmegaMSOFormula.realize_exSet]
    constructor
    · rintro ⟨σ, ⟨S, rfl⟩, hev⟩
      exact ⟨S, (eval_omegaTypeData w φ _ v (Fin.snoc V S)).mp hev⟩
    · rintro ⟨S, hreal⟩
      exact ⟨omegaTypeData w q v (Fin.snoc V S), ⟨S, rfl⟩,
        (eval_omegaTypeData w φ _ v (Fin.snoc V S)).mpr hreal⟩

/-- Characteristic (Hintikka) formula for an `AtomicType`. -/
@[expose] noncomputable def AtomicType.toFormula {A : Type u} [Fintype A] {m k : ℕ}
    (a : AtomicType A m k) : OmegaMSOFormula A m k :=
  let fLit : List (OmegaMSOFormula A m k) :=
    (Finset.univ : Finset (A × Fin m)).toList.map fun ⟨c, x⟩ =>
      if a.1 c x then OmegaMSOFormula.letter c x else OmegaMSOFormula.not (.letter c x)
  let fLt : List (OmegaMSOFormula A m k) :=
    (Finset.univ : Finset (Fin m × Fin m)).toList.map fun ⟨x, y⟩ =>
      if a.2.1 x y then OmegaMSOFormula.lt x y else OmegaMSOFormula.not (.lt x y)
  let fMem : List (OmegaMSOFormula A m k) :=
    (Finset.univ : Finset (Fin m × Fin k)).toList.map fun ⟨x, X⟩ =>
      if a.2.2 x X then OmegaMSOFormula.mem x X else OmegaMSOFormula.not (.mem x X)
  .and (.conjList fLit) (.and (.conjList fLt) (.conjList fMem))

private theorem realize_atomicToFormula {A : Type u} [Fintype A] {m k : ℕ}
    (w : ωSequence A) (v : Fin m → ℕ) (V : Fin k → Set ℕ) (a : AtomicType A m k) :
    a.toFormula.Realize w v V ↔ omegaAtomic w v V = a := by
  classical
  simp only [AtomicType.toFormula, OmegaMSOFormula.realize_and, OmegaMSOFormula.realize_conjList,
    List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine Prod.ext (funext fun c => funext fun x => ?_)
      (Prod.ext (funext fun x => funext fun y => ?_) (funext fun x => funext fun X => ?_))
    · have hc := h1 _ ⟨(c, x), rfl⟩
      cases h : a.1 c x
      · simp only [h, Bool.false_eq_true, ↓reduceIte, OmegaMSOFormula.realize_not,
          OmegaMSOFormula.realize_letter] at hc
        simp [omegaAtomic, hc]
      · simp only [h, ↓reduceIte, OmegaMSOFormula.realize_letter] at hc
        simp [omegaAtomic, hc]
    · have hc := h2 _ ⟨(x, y), rfl⟩
      cases h : a.2.1 x y
      · simp only [h, Bool.false_eq_true, ↓reduceIte, OmegaMSOFormula.realize_not,
          OmegaMSOFormula.realize_lt] at hc
        simp [omegaAtomic, hc]
      · simp only [h, ↓reduceIte, OmegaMSOFormula.realize_lt] at hc
        simp [omegaAtomic, hc]
    · have hc := h3 _ ⟨(x, X), rfl⟩
      cases h : a.2.2 x X
      · simp only [h, Bool.false_eq_true, ↓reduceIte, OmegaMSOFormula.realize_not,
          OmegaMSOFormula.realize_mem] at hc
        simp [omegaAtomic, hc]
      · simp only [h, ↓reduceIte, OmegaMSOFormula.realize_mem] at hc
        simp [omegaAtomic, hc]
  · rintro rfl
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨⟨c, x⟩, rfl⟩
      by_cases h : w (v x) = c <;> simp [omegaAtomic, h]
    · rintro _ ⟨⟨x, y⟩, rfl⟩
      by_cases h : v x < v y <;> simp [omegaAtomic, h]
    · rintro _ ⟨⟨x, X⟩, rfl⟩
      by_cases h : v x ∈ V X <;> simp [omegaAtomic, h]

/-- Characteristic (Hintikka) formula for a rank-`q` `MSOTypeData`. -/
@[expose] noncomputable def MSOTypeData.toFormula {A : Type u} [Fintype A] [DecidableEq A] :
    ∀ {q m k : ℕ}, MSOTypeData A q m k → OmegaMSOFormula A m k
  | 0, _, _, a => AtomicType.toFormula a
  | q + 1, m, k, (a, fo, so) => by
      have : Fintype (MSOTypeData A q (m + 1) k) := fintypeMSOTypeData
      have : Fintype (MSOTypeData A q m (k + 1)) := fintypeMSOTypeData
      have : DecidableEq (MSOTypeData A q (m + 1) k) := decEqMSOTypeData
      have : DecidableEq (MSOTypeData A q m (k + 1)) := decEqMSOTypeData
      let allFO : List (OmegaMSOFormula A m k) :=
        (Finset.univ : Finset (MSOTypeData A q (m + 1) k)).toList.filterMap fun σ =>
          if σ ∈ fo then some (.ex (MSOTypeData.toFormula σ)) else none
      let coverFO : OmegaMSOFormula A m k :=
        .all (.disjList
          ((Finset.univ : Finset (MSOTypeData A q (m + 1) k)).toList.filterMap fun σ =>
            if σ ∈ fo then some (MSOTypeData.toFormula σ) else none))
      let allSO : List (OmegaMSOFormula A m k) :=
        (Finset.univ : Finset (MSOTypeData A q m (k + 1))).toList.filterMap fun σ =>
          if σ ∈ so then some (.exSet (MSOTypeData.toFormula σ)) else none
      let coverSO : OmegaMSOFormula A m k :=
        .allSet (.disjList
          ((Finset.univ : Finset (MSOTypeData A q m (k + 1))).toList.filterMap fun σ =>
            if σ ∈ so then some (MSOTypeData.toFormula σ) else none))
      exact .and (AtomicType.toFormula a)
        (.and (.and (.conjList allFO) coverFO) (.and (.conjList allSO) coverSO))

private theorem realize_toFormulaData {A : Type u} [Fintype A] [DecidableEq A] (w : ωSequence A) :
    ∀ {q m k : ℕ} (v : Fin m → ℕ) (V : Fin k → Set ℕ) (τ : MSOTypeData A q m k),
      (MSOTypeData.toFormula τ).Realize w v V ↔ omegaTypeData w q v V = τ
  | 0, _, _, v, V, a => by
    simp only [MSOTypeData.toFormula, omegaTypeData]
    exact realize_atomicToFormula w v V a
  | q + 1, m, k, v, V, (a, fo, so) => by
    classical
    rw [MSOTypeData.toFormula, omegaTypeData]
    simp only [OmegaMSOFormula.realize_and, realize_atomicToFormula,
      OmegaMSOFormula.realize_conjList, OmegaMSOFormula.realize_all,
      OmegaMSOFormula.realize_allSet, OmegaMSOFormula.realize_disjList, List.mem_filterMap,
      Finset.mem_toList, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨ha, ⟨hfo1, hfo2⟩, ⟨hso1, hso2⟩⟩
      refine Prod.ext ha (Prod.ext ?_ ?_)
      · ext σ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, rfl⟩
          obtain ⟨_, ⟨σ', hσ'⟩, hreal⟩ := hfo2 i
          simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hσ'
          rcases hσ' with ⟨hmem, rfl⟩
          have heq := (realize_toFormulaData w (Fin.snoc v i) V σ').mp hreal
          rwa [heq]
        · intro hmem
          have hex := hfo1 (.ex (MSOTypeData.toFormula σ)) ⟨σ, by simp [hmem]⟩
          rw [OmegaMSOFormula.realize_ex] at hex
          obtain ⟨i, hi⟩ := hex
          exact ⟨i, (realize_toFormulaData w (Fin.snoc v i) V σ).mp hi⟩
      · ext σ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨S, rfl⟩
          obtain ⟨_, ⟨σ', hσ'⟩, hreal⟩ := hso2 S
          simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hσ'
          rcases hσ' with ⟨hmem, rfl⟩
          have heq := (realize_toFormulaData w v (Fin.snoc V S) σ').mp hreal
          rwa [heq]
        · intro hmem
          have hex := hso1 (.exSet (MSOTypeData.toFormula σ)) ⟨σ, by simp [hmem]⟩
          rw [OmegaMSOFormula.realize_exSet] at hex
          obtain ⟨S, hS⟩ := hex
          exact ⟨S, (realize_toFormulaData w v (Fin.snoc V S) σ).mp hS⟩
    · intro heq
      have ha : omegaAtomic w v V = a := congrArg Prod.fst heq
      have hfo := congrArg (fun p => p.2.1) heq
      have hso := congrArg (fun p => p.2.2) heq
      dsimp only at hfo hso
      refine ⟨ha, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · rintro _ ⟨σ, hσ⟩
        simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hσ
        rcases hσ with ⟨hmem, rfl⟩
        rw [← hfo, Finset.mem_filter] at hmem
        obtain ⟨i, hi⟩ := hmem.2
        rw [OmegaMSOFormula.realize_ex]
        exact ⟨i, (realize_toFormulaData w (Fin.snoc v i) V σ).mpr hi⟩
      · intro i
        have hmem : omegaTypeData w q (Fin.snoc v i) V ∈ fo := by
          rw [← hfo]; simp
        exact ⟨MSOTypeData.toFormula (omegaTypeData w q (Fin.snoc v i) V),
          ⟨omegaTypeData w q (Fin.snoc v i) V, by simp [hmem]⟩,
          (realize_toFormulaData w (Fin.snoc v i) V _).mpr rfl⟩
      · rintro _ ⟨σ, hσ⟩
        simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hσ
        rcases hσ with ⟨hmem, rfl⟩
        rw [← hso, Finset.mem_filter] at hmem
        obtain ⟨S, hS⟩ := hmem.2
        rw [OmegaMSOFormula.realize_exSet]
        exact ⟨S, (realize_toFormulaData w v (Fin.snoc V S) σ).mpr hS⟩
      · intro S
        have hmem : omegaTypeData w q v (Fin.snoc V S) ∈ so := by
          rw [← hso]; simp
        exact ⟨MSOTypeData.toFormula (omegaTypeData w q v (Fin.snoc V S)),
          ⟨omegaTypeData w q v (Fin.snoc V S), by simp [hmem]⟩,
          (realize_toFormulaData w v (Fin.snoc V S) _).mpr rfl⟩

/-! ### Feferman–Vaught / Shelah Composition of MSO Types -/

/-- Reindexing map from `Fin ((mL + mR) + 1)` to `Fin ((mL + 1) + mR)` that sends the newly added
last FO variable to position `mL` (the end of the left block). -/
@[expose] def insertLeftIdx (mL mR : ℕ) : Fin ((mL + mR) + 1) → Fin ((mL + 1) + mR) :=
  Fin.lastCases (Fin.castAdd mR (Fin.last mL))
    (Fin.addCases (fun i => Fin.castAdd mR i.castSucc) (fun j => Fin.natAdd (mL + 1) j))

/-- Reindexing map from `Fin ((mL + mR) + 1)` to `Fin (mL + (mR + 1))`. -/
@[expose] def insertRightIdx (mL mR : ℕ) : Fin ((mL + mR) + 1) → Fin (mL + (mR + 1)) :=
  Fin.cast (Nat.add_assoc mL mR 1)

private theorem append_comp_insertLeftIdx {α : Type*} {mL mR : ℕ}
    (vL : Fin mL → α) (vR : Fin mR → α) (x : α) :
    Fin.append (Fin.snoc vL x) vR ∘ insertLeftIdx mL mR = Fin.snoc (Fin.append vL vR) x := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · simp [insertLeftIdx]
  · intro j
    refine Fin.addCases ?_ ?_ j
    · intro a
      simp only [Function.comp_apply, insertLeftIdx, Fin.lastCases_castSucc, Fin.addCases_left,
        Fin.append_left, Fin.snoc_castSucc]
    · intro b
      simp only [Function.comp_apply, insertLeftIdx, Fin.lastCases_castSucc, Fin.addCases_right,
        Fin.append_right, Fin.snoc_castSucc]

private theorem append_comp_insertRightIdx {α : Type*} {mL mR : ℕ}
    (vL : Fin mL → α) (vR : Fin mR → α) (x : α) :
    Fin.append vL (Fin.snoc vR x) ∘ insertRightIdx mL mR = Fin.snoc (Fin.append vL vR) x := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · simp only [Function.comp_apply, insertRightIdx, Fin.snoc_last]
    have h : Fin.cast (Nat.add_assoc mL mR 1) (Fin.last (mL + mR)) =
        Fin.natAdd mL (Fin.last mR) := by
      ext; simp
    rw [h, Fin.append_right, Fin.snoc_last]
  · intro j
    refine Fin.addCases ?_ ?_ j
    · intro a
      simp only [Function.comp_apply, insertRightIdx, Fin.snoc_castSucc, Fin.append_left]
      have h : Fin.cast (Nat.add_assoc mL mR 1) (Fin.castAdd mR a).castSucc =
          Fin.castAdd (mR + 1) a := by ext; simp
      rw [h, Fin.append_left]
    · intro b
      simp only [Function.comp_apply, insertRightIdx, Fin.snoc_castSucc, Fin.append_right]
      have h : Fin.cast (Nat.add_assoc mL mR 1) (Fin.natAdd mL b).castSucc =
          Fin.natAdd mL b.castSucc := by ext; simp
      rw [h, Fin.append_right, Fin.snoc_castSucc]

/-- Atomic type composition of a left block (`mL` FO vars) and a right block (`mR` FO vars). -/
@[expose] def compAtomic {A : Type u} {mL mR k : ℕ}
    (aL : AtomicType A mL k) (aR : AtomicType A mR k) : AtomicType A (mL + mR) k :=
  (fun c => Fin.addCases (aL.1 c) (aR.1 c),
   Fin.addCases
     (fun i₁ => Fin.addCases (fun i₂ => aL.2.1 i₁ i₂) (fun _ => true))
     (fun j₁ => Fin.addCases (fun _ => false) (fun j₂ => aR.2.1 j₁ j₂)),
   Fin.addCases aL.2.2 aR.2.2)

/-- Feferman–Vaught / Shelah composition of rank-`q` `MSOTypeData`. -/
@[expose] def compTypeData {A : Type u} [Fintype A] :
    ∀ {q mL mR k : ℕ}, MSOTypeData A q mL k → MSOTypeData A q mR k →
      MSOTypeData A q (mL + mR) k
  | 0, _, _, _, aL, aR => compAtomic aL aR
  | q + 1, mL, mR, k, τL, τR => by
      have : DecidableEq (MSOTypeData A q ((mL + mR) + 1) k) := decEqMSOTypeData
      have : DecidableEq (MSOTypeData A q (mL + mR) (k + 1)) := decEqMSOTypeData
      exact (compAtomic τL.1 τR.1,
       (τL.2.1.image fun σL =>
          MSOTypeData.mapFO (insertLeftIdx mL mR) (compTypeData σL (MSOTypeData.lower τR))) ∪
       (τR.2.1.image fun σR =>
          MSOTypeData.mapFO (insertRightIdx mL mR) (compTypeData (MSOTypeData.lower τL) σR)),
       (τL.2.2 ×ˢ τR.2.2).image fun p => compTypeData p.1 p.2)

/-- Restrict a family of position sets to `< L`. -/
@[expose] def restrictLeft {k : ℕ} (L : ℕ) (V : Fin k → Set ℕ) : Fin k → Set ℕ :=
  fun X => { i : ℕ | i < L ∧ i ∈ V X }

/-- Shift a family of position sets leftward by `L` (`j ↦ L + j`). -/
@[expose] def shiftRight {k : ℕ} (L : ℕ) (V : Fin k → Set ℕ) : Fin k → Set ℕ :=
  fun X => { j : ℕ | L + j ∈ V X }

/-- Shift a family of position sets leftward by `L` and bound by `< R`. -/
@[expose] def shiftRightFin {k : ℕ} (L R : ℕ) (V : Fin k → Set ℕ) : Fin k → Set ℕ :=
  fun X => { j : ℕ | j < R ∧ L + j ∈ V X }

private theorem appendωSequence_get {A : Type u} (u : List A) (w : ωSequence A) (n : ℕ) :
    (u ++ω w) n = if h : n < u.length then u[n] else w (n - u.length) := by
  induction u generalizing n with
  | nil => simp [ωSequence.appendωSequence]
  | cons a rest ih =>
    cases n with
    | zero => simp [ωSequence.appendωSequence, ωSequence.cons]
    | succ k =>
      change (rest ++ω w) k =
        if h : k + 1 < (a :: rest).length then (a :: rest)[k + 1]
        else w (k + 1 - (a :: rest).length)
      rw [ih k]
      simp only [List.length_cons]
      by_cases h : k < rest.length
      · simp [h, show k + 1 < rest.length + 1 by omega]
      · simp [h, show ¬ k + 1 < rest.length + 1 by omega]

private theorem compAtomic_omega {A : Type u} (u : List A) (w : ωSequence A)
    {mL mR k : ℕ} (vL : Fin mL → ℕ) (hvL : ∀ i, vL i < u.length)
    (vR : Fin mR → ℕ) (V : Fin k → Set ℕ) :
    omegaAtomic (u ++ω w) (Fin.append vL (fun j => u.length + vR j)) V =
      compAtomic (finAtomic u vL (restrictLeft u.length V))
        (omegaAtomic w vR (shiftRight u.length V)) := by
  classical
  refine Prod.ext (funext fun c => funext fun x => ?_)
    (Prod.ext (funext fun x => funext fun y => ?_) (funext fun x => funext fun X => ?_))
  · refine Fin.addCases ?_ ?_ x
    · intro i
      simp only [omegaAtomic, compAtomic, finAtomic, Fin.append_left, Fin.addCases_left,
        appendωSequence_get, hvL i, ↓reduceDIte, exists_true_left]
    · intro j
      simp only [omegaAtomic, compAtomic, Fin.append_right, Fin.addCases_right,
        appendωSequence_get, show ¬ u.length + vR j < u.length by omega, ↓reduceDIte,
        Nat.add_sub_cancel_left]
  · refine Fin.addCases (fun i₁ => Fin.addCases (fun i₂ => ?_) (fun j₂ => ?_) y)
      (fun j₁ => Fin.addCases (fun i₂ => ?_) (fun j₂ => ?_) y) x
    · simp [omegaAtomic, compAtomic, finAtomic]
    · have hlt : vL i₁ < u.length + vR j₂ := by have := hvL i₁; omega
      simp [omegaAtomic, compAtomic, hlt]
    · have hnot : ¬ u.length + vR j₁ < vL i₂ := by have := hvL i₂; omega
      simp [omegaAtomic, compAtomic, hnot]
    · simp [omegaAtomic, compAtomic]
  · refine Fin.addCases ?_ ?_ x
    · intro i; simp [omegaAtomic, compAtomic, finAtomic, restrictLeft, hvL i]
    · intro j
      simp only [omegaAtomic, compAtomic, Fin.append_right, Fin.addCases_right, shiftRight,
        Set.mem_ofPred_eq]
      exact decide_eq_decide.mpr Iff.rfl

private theorem omegaTypeData_appendω {A : Type u} [Fintype A] [DecidableEq A]
    (u : List A) (w : ωSequence A) :
    ∀ (q : ℕ) {mL mR k : ℕ} (vL : Fin mL → ℕ) (_ : ∀ i, vL i < u.length)
      (vR : Fin mR → ℕ) (V : Fin k → Set ℕ),
      omegaTypeData (u ++ω w) q (Fin.append vL (fun j => u.length + vR j)) V =
        compTypeData (finTypeData u q vL (restrictLeft u.length V))
          (omegaTypeData w q vR (shiftRight u.length V))
  | 0, _, _, _, vL, hvL, vR, V => compAtomic_omega u w vL hvL vR V
  | q + 1, mL, mR, k, vL, hvL, vR, V => by
    classical
    rw [compTypeData, omegaTypeData_lower, finTypeData_lower, omegaTypeData, finTypeData,
      omegaTypeData]
    refine Prod.ext (compAtomic_omega u w vL hvL vR V) (Prod.ext ?_ ?_)
    · ext τ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_image]
      constructor
      · rintro ⟨n, rfl⟩
        by_cases hn : n < u.length
        · left
          refine ⟨finTypeData u q (Fin.snoc vL n) (restrictLeft u.length V), ⟨n, hn, rfl⟩, ?_⟩
          have hvL' : ∀ i : Fin (mL + 1), Fin.snoc (α := fun _ => ℕ) vL n i < u.length :=
            fun i => by refine Fin.lastCases ?_ ?_ i <;> simp [hn, hvL]
          rw [← omegaTypeData_appendω u w q (Fin.snoc vL n) hvL' vR V,
            omegaTypeData_mapFO, append_comp_insertLeftIdx]
        · right
          let j := n - u.length
          have hj : n = u.length + j := by omega
          refine ⟨omegaTypeData w q (Fin.snoc vR j) (shiftRight u.length V), ⟨j, rfl⟩, ?_⟩
          have hfn : (fun r => u.length + Fin.snoc (α := fun _ => ℕ) vR j r) =
              Fin.snoc (fun r => u.length + vR r) n := by
            ext r; refine Fin.lastCases ?_ ?_ r <;> simp [hj]
          rw [← omegaTypeData_appendω u w q vL hvL (Fin.snoc vR j) V, hfn,
            omegaTypeData_mapFO, append_comp_insertRightIdx]
      · rintro (⟨σL, ⟨n, hn, rfl⟩, rfl⟩ | ⟨σR, ⟨j, rfl⟩, rfl⟩)
        · refine ⟨n, ?_⟩
          have hvL' : ∀ i : Fin (mL + 1), Fin.snoc (α := fun _ => ℕ) vL n i < u.length :=
            fun i => by refine Fin.lastCases ?_ ?_ i <;> simp [hn, hvL]
          rw [← omegaTypeData_appendω u w q (Fin.snoc vL n) hvL' vR V,
            omegaTypeData_mapFO, append_comp_insertLeftIdx]
        · refine ⟨u.length + j, ?_⟩
          have hfn : (fun r => u.length + Fin.snoc (α := fun _ => ℕ) vR j r) =
              Fin.snoc (fun r => u.length + vR r) (u.length + j) := by
            ext r; refine Fin.lastCases ?_ ?_ r <;> simp
          rw [← omegaTypeData_appendω u w q vL hvL (Fin.snoc vR j) V, hfn,
            omegaTypeData_mapFO, append_comp_insertRightIdx]
    · ext τ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_product, Prod.exists]
      constructor
      · rintro ⟨S, rfl⟩
        let SL : Set ℕ := { i | i < u.length ∧ i ∈ S }
        let SR : Set ℕ := { j | u.length + j ∈ S }
        have hSL_eq : restrictLeft u.length (Fin.snoc V S) =
            Fin.snoc (restrictLeft u.length V) SL := by
          ext X i; refine Fin.lastCases ?_ ?_ X <;> simp [restrictLeft, SL]
        have hSR_eq : shiftRight u.length (Fin.snoc V S) =
            Fin.snoc (shiftRight u.length V) SR := by
          ext X j; refine Fin.lastCases ?_ ?_ X <;> simp [shiftRight, SR]
        refine ⟨finTypeData u q vL (Fin.snoc (restrictLeft u.length V) SL),
          omegaTypeData w q vR (Fin.snoc (shiftRight u.length V) SR),
          ⟨⟨SL, fun _ h => h.1, rfl⟩, ⟨SR, rfl⟩⟩, ?_⟩
        rw [← hSL_eq, ← hSR_eq, ← omegaTypeData_appendω u w q vL hvL vR (Fin.snoc V S)]
      · rintro ⟨σL, σR, ⟨⟨SL, hSL, rfl⟩, ⟨SR, rfl⟩⟩, rfl⟩
        let S : Set ℕ := { n | (n < u.length ∧ n ∈ SL) ∨ (u.length ≤ n ∧ n - u.length ∈ SR) }
        have hSL_eq : restrictLeft u.length (Fin.snoc V S) =
            Fin.snoc (restrictLeft u.length V) SL := by
          ext X i
          refine Fin.lastCases ?_ ?_ X
          · simp only [restrictLeft, Fin.snoc_last, Set.mem_ofPred_eq, S]
            constructor
            · rintro ⟨hlt, ⟨_, hmem⟩ | ⟨hge, _⟩⟩
              · exact hmem
              · omega
            · intro hmem; exact ⟨hSL i hmem, Or.inl ⟨hSL i hmem, hmem⟩⟩
          · intro Y; simp [restrictLeft]
        have hSR_eq : shiftRight u.length (Fin.snoc V S) =
            Fin.snoc (shiftRight u.length V) SR := by
          ext X j
          refine Fin.lastCases ?_ ?_ X
          · simp only [shiftRight, Fin.snoc_last, Set.mem_ofPred_eq, S]
            constructor
            · rintro (⟨hlt, _⟩ | ⟨_, hmem⟩)
              · omega
              · simpa using hmem
            · intro hmem; exact Or.inr ⟨by omega, by simpa using hmem⟩
          · intro Y; simp [shiftRight]
        refine ⟨S, ?_⟩
        rw [omegaTypeData_appendω u w q vL hvL vR (Fin.snoc V S), hSL_eq, hSR_eq]

private theorem compAtomic_fin {A : Type u} (u₁ u₂ : List A)
    {mL mR k : ℕ} (vL : Fin mL → ℕ) (hvL : ∀ i, vL i < u₁.length)
    (vR : Fin mR → ℕ) (hvR : ∀ j, vR j < u₂.length) (V : Fin k → Set ℕ) :
    finAtomic (u₁ ++ u₂) (Fin.append vL (fun j => u₁.length + vR j)) V =
      compAtomic (finAtomic u₁ vL (restrictLeft u₁.length V))
        (finAtomic u₂ vR (shiftRightFin u₁.length u₂.length V)) := by
  classical
  refine Prod.ext (funext fun c => funext fun x => ?_)
    (Prod.ext (funext fun x => funext fun y => ?_) (funext fun x => funext fun X => ?_))
  · refine Fin.addCases ?_ ?_ x
    · intro i
      have h1 : vL i < (u₁ ++ u₂).length := by simp; have := hvL i; omega
      simp only [finAtomic, compAtomic, Fin.append_left, Fin.addCases_left, h1, hvL i,
        exists_true_left, List.getElem_append_left (hvL i)]
    · intro j
      have h2 : u₁.length + vR j < (u₁ ++ u₂).length := by simp; have := hvR j; omega
      simp only [finAtomic, compAtomic, Fin.append_right, Fin.addCases_right, h2, hvR j,
        exists_true_left, List.getElem_append_right (by omega : u₁.length ≤ u₁.length + vR j),
        Nat.add_sub_cancel_left]
  · refine Fin.addCases (fun i₁ => Fin.addCases (fun i₂ => ?_) (fun j₂ => ?_) y)
      (fun j₁ => Fin.addCases (fun i₂ => ?_) (fun j₂ => ?_) y) x
    · simp [finAtomic, compAtomic]
    · have hlt : vL i₁ < u₁.length + vR j₂ := by have := hvL i₁; omega
      simp [finAtomic, compAtomic, hlt]
    · have hnot : ¬ u₁.length + vR j₁ < vL i₂ := by have := hvL i₂; omega
      simp [finAtomic, compAtomic, hnot]
    · simp [finAtomic, compAtomic]
  · refine Fin.addCases ?_ ?_ x
    · intro i; simp [finAtomic, compAtomic, restrictLeft, hvL i]
    · intro j; simp [finAtomic, compAtomic, shiftRightFin, hvR j]

private theorem finTypeData_append {A : Type u} [Fintype A] [DecidableEq A] (u₁ u₂ : List A) :
    ∀ (q : ℕ) {mL mR k : ℕ} (vL : Fin mL → ℕ) (_ : ∀ i, vL i < u₁.length)
      (vR : Fin mR → ℕ) (_ : ∀ j, vR j < u₂.length) (V : Fin k → Set ℕ),
      finTypeData (u₁ ++ u₂) q (Fin.append vL (fun j => u₁.length + vR j)) V =
        compTypeData (finTypeData u₁ q vL (restrictLeft u₁.length V))
          (finTypeData u₂ q vR (shiftRightFin u₁.length u₂.length V))
  | 0, _, _, _, vL, hvL, vR, hvR, V => compAtomic_fin u₁ u₂ vL hvL vR hvR V
  | q + 1, mL, mR, k, vL, hvL, vR, hvR, V => by
    classical
    rw [compTypeData, finTypeData_lower, finTypeData_lower, finTypeData, finTypeData, finTypeData]
    refine Prod.ext (compAtomic_fin u₁ u₂ vL hvL vR hvR V) (Prod.ext ?_ ?_)
    · ext τ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_image]
      constructor
      · rintro ⟨n, hnlen, rfl⟩
        by_cases hn : n < u₁.length
        · left
          refine ⟨finTypeData u₁ q (Fin.snoc vL n) (restrictLeft u₁.length V), ⟨n, hn, rfl⟩, ?_⟩
          have hvL' : ∀ i : Fin (mL + 1), Fin.snoc (α := fun _ => ℕ) vL n i < u₁.length :=
            fun i => by refine Fin.lastCases ?_ ?_ i <;> simp [hn, hvL]
          rw [← finTypeData_append u₁ u₂ q (Fin.snoc vL n) hvL' vR hvR V,
            finTypeData_mapFO, append_comp_insertLeftIdx]
        · right
          let j := n - u₁.length
          have hj : n = u₁.length + j := by omega
          have hjlt : j < u₂.length := by simp at hnlen; omega
          refine ⟨finTypeData u₂ q (Fin.snoc vR j) (shiftRightFin u₁.length u₂.length V),
            ⟨j, hjlt, rfl⟩, ?_⟩
          have hvR' : ∀ r : Fin (mR + 1), Fin.snoc (α := fun _ => ℕ) vR j r < u₂.length :=
            fun r => by refine Fin.lastCases ?_ ?_ r <;> simp [hjlt, hvR]
          have hfn : (fun r => u₁.length + Fin.snoc (α := fun _ => ℕ) vR j r) =
              Fin.snoc (fun r => u₁.length + vR r) n := by
            ext r; refine Fin.lastCases ?_ ?_ r <;> simp [hj]
          rw [← finTypeData_append u₁ u₂ q vL hvL (Fin.snoc vR j) hvR' V, hfn,
            finTypeData_mapFO, append_comp_insertRightIdx]
      · rintro (⟨σL, ⟨n, hn, rfl⟩, rfl⟩ | ⟨σR, ⟨j, hjlt, rfl⟩, rfl⟩)
        · refine ⟨n, by simp; omega, ?_⟩
          have hvL' : ∀ i : Fin (mL + 1), Fin.snoc (α := fun _ => ℕ) vL n i < u₁.length :=
            fun i => by refine Fin.lastCases ?_ ?_ i <;> simp [hn, hvL]
          rw [← finTypeData_append u₁ u₂ q (Fin.snoc vL n) hvL' vR hvR V,
            finTypeData_mapFO, append_comp_insertLeftIdx]
        · refine ⟨u₁.length + j, by simp; omega, ?_⟩
          have hvR' : ∀ r : Fin (mR + 1), Fin.snoc (α := fun _ => ℕ) vR j r < u₂.length :=
            fun r => by refine Fin.lastCases ?_ ?_ r <;> simp [hjlt, hvR]
          have hfn : (fun r => u₁.length + Fin.snoc (α := fun _ => ℕ) vR j r) =
              Fin.snoc (fun r => u₁.length + vR r) (u₁.length + j) := by
            ext r; refine Fin.lastCases ?_ ?_ r <;> simp
          rw [← finTypeData_append u₁ u₂ q vL hvL (Fin.snoc vR j) hvR' V, hfn,
            finTypeData_mapFO, append_comp_insertRightIdx]
    · ext τ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_product, Prod.exists]
      constructor
      · rintro ⟨S, hS, rfl⟩
        let SL : Set ℕ := { i | i < u₁.length ∧ i ∈ S }
        let SR : Set ℕ := { j | j < u₂.length ∧ u₁.length + j ∈ S }
        have hSL_eq : restrictLeft u₁.length (Fin.snoc V S) =
            Fin.snoc (restrictLeft u₁.length V) SL := by
          ext X i; refine Fin.lastCases ?_ ?_ X <;> simp [restrictLeft, SL]
        have hSR_eq : shiftRightFin u₁.length u₂.length (Fin.snoc V S) =
            Fin.snoc (shiftRightFin u₁.length u₂.length V) SR := by
          ext X j; refine Fin.lastCases ?_ ?_ X <;> simp [shiftRightFin, SR]
        refine ⟨finTypeData u₁ q vL (Fin.snoc (restrictLeft u₁.length V) SL),
          finTypeData u₂ q vR (Fin.snoc (shiftRightFin u₁.length u₂.length V) SR),
          ⟨⟨SL, fun _ h => h.1, rfl⟩, ⟨SR, fun _ h => h.1, rfl⟩⟩, ?_⟩
        rw [← hSL_eq, ← hSR_eq, ← finTypeData_append u₁ u₂ q vL hvL vR hvR (Fin.snoc V S)]
      · rintro ⟨σL, σR, ⟨⟨SL, hSL, rfl⟩, ⟨SR, hSR, rfl⟩⟩, rfl⟩
        let S : Set ℕ := { n | (n < u₁.length ∧ n ∈ SL) ∨ (u₁.length ≤ n ∧ n - u₁.length ∈ SR) }
        have hS_bd : ∀ n ∈ S, n < (u₁ ++ u₂).length := by
          rintro n (⟨hlt, _⟩ | ⟨hge, hmem⟩)
          · simp; omega
          · have := hSR (n - u₁.length) hmem; simp; omega
        have hSL_eq : restrictLeft u₁.length (Fin.snoc V S) =
            Fin.snoc (restrictLeft u₁.length V) SL := by
          ext X i
          refine Fin.lastCases ?_ ?_ X
          · simp only [restrictLeft, Fin.snoc_last, Set.mem_ofPred_eq, S]
            constructor
            · rintro ⟨hlt, ⟨_, hmem⟩ | ⟨hge, _⟩⟩
              · exact hmem
              · omega
            · intro hmem; exact ⟨hSL i hmem, Or.inl ⟨hSL i hmem, hmem⟩⟩
          · intro Y; simp [restrictLeft]
        have hSR_eq : shiftRightFin u₁.length u₂.length (Fin.snoc V S) =
            Fin.snoc (shiftRightFin u₁.length u₂.length V) SR := by
          ext X j
          refine Fin.lastCases ?_ ?_ X
          · simp only [shiftRightFin, Fin.snoc_last, Set.mem_ofPred_eq, S]
            constructor
            · rintro ⟨_, ⟨hlt, _⟩ | ⟨_, hmem⟩⟩
              · omega
              · simpa using hmem
            · intro hmem; exact ⟨hSR j hmem, Or.inr ⟨by omega, by simpa using hmem⟩⟩
          · intro Y; simp [shiftRightFin]
        refine ⟨S, hS_bd, ?_⟩
        rw [finTypeData_append u₁ u₂ q vL hvL vR hvR (Fin.snoc V S), hSL_eq, hSR_eq]

/-! ### Public `MSOType` API -/

/-- Rank-`q` MSO type of `(u, v, V)` on a finite word `u : List A`. -/
@[expose] noncomputable def finType {A : Type u} [Fintype A] [DecidableEq A] (u : List A)
    (q : ℕ) {m k : ℕ} (v : Fin m → ℕ) (V : Fin k → Set ℕ) : MSOType A q m k :=
  ⟨finTypeData u q v V⟩

/-- Rank-`q` MSO type of `(w, v, V)` on an ω-word `w : ωSequence A`. -/
@[expose] noncomputable def omegaType {A : Type u} [Fintype A] [DecidableEq A] (w : ωSequence A)
    (q : ℕ) {m k : ℕ} (v : Fin m → ℕ) (V : Fin k → Set ℕ) : MSOType A q m k :=
  ⟨omegaTypeData w q v V⟩

/-- Evaluate a formula of quantifier rank `≤ q` on a rank-`q` `MSOType`. -/
@[expose] def MSOType.eval {A : Type u} [Fintype A] {q m k : ℕ} (τ : MSOType A q m k)
    (φ : OmegaMSOFormula A m k) (hq : φ.quantifierRank ≤ q) : Bool :=
  MSOTypeData.eval τ.val φ hq

/-- Reindex the free FO variables of an `MSOType`. -/
@[expose] def MSOType.mapFO {A : Type u} [Fintype A] {q m' m k : ℕ} (f : Fin m' → Fin m)
    (τ : MSOType A q m k) : MSOType A q m' k :=
  ⟨MSOTypeData.mapFO f τ.val⟩

/-- Characteristic (Hintikka) formula for a rank-`q` `MSOType`. -/
@[expose] noncomputable def MSOType.toFormula {A : Type u} [Fintype A] [DecidableEq A] {q m k : ℕ}
    (τ : MSOType A q m k) : OmegaMSOFormula A m k :=
  MSOTypeData.toFormula τ.val

/-- Feferman–Vaught / Shelah composition of rank-`q` `MSOType`s. -/
@[expose] def compType {A : Type u} [Fintype A] {q mL mR k : ℕ}
    (τL : MSOType A q mL k) (τR : MSOType A q mR k) : MSOType A q (mL + mR) k :=
  ⟨compTypeData τL.val τR.val⟩

theorem eval_omegaType {A : Type u} [Fintype A] [DecidableEq A] (w : ωSequence A)
    {m k q : ℕ} (φ : OmegaMSOFormula A m k) (hq : φ.quantifierRank ≤ q)
    (v : Fin m → ℕ) (V : Fin k → Set ℕ) :
    (omegaType w q v V).eval φ hq = true ↔ φ.Realize w v V :=
  eval_omegaTypeData w φ hq v V

theorem realize_toFormula {A : Type u} [Fintype A] [DecidableEq A] (w : ωSequence A)
    {q m k : ℕ} (v : Fin m → ℕ) (V : Fin k → Set ℕ) (τ : MSOType A q m k) :
    τ.toFormula.Realize w v V ↔ omegaType w q v V = τ := by
  rw [MSOType.ext_iff]
  exact realize_toFormulaData w v V τ.val

theorem finType_mapFO {A : Type u} [Fintype A] [DecidableEq A] (u : List A)
    (q : ℕ) {m' m k : ℕ} (f : Fin m' → Fin m) (v : Fin m → ℕ) (V : Fin k → Set ℕ) :
    (finType u q v V).mapFO f = finType u q (v ∘ f) V :=
  MSOType.ext (finTypeData_mapFO u q f v V)

theorem omegaType_mapFO {A : Type u} [Fintype A] [DecidableEq A] (w : ωSequence A)
    (q : ℕ) {m' m k : ℕ} (f : Fin m' → Fin m) (v : Fin m → ℕ) (V : Fin k → Set ℕ) :
    (omegaType w q v V).mapFO f = omegaType w q (v ∘ f) V :=
  MSOType.ext (omegaTypeData_mapFO w q f v V)

/-- **Feferman–Vaught / Shelah composition (`u ++ω w`)**: the rank-`q` MSO type of `u ++ω w`
is uniquely determined by the rank-`q` types of `u` and `w` via `compType`. -/
theorem omegaType_appendω {A : Type u} [Fintype A] [DecidableEq A]
    (u : List A) (w : ωSequence A) (q : ℕ) {mL mR k : ℕ}
    (vL : Fin mL → ℕ) (hvL : ∀ i, vL i < u.length)
    (vR : Fin mR → ℕ) (V : Fin k → Set ℕ) :
    omegaType (u ++ω w) q (Fin.append vL (fun j => u.length + vR j)) V =
      compType (finType u q vL (restrictLeft u.length V))
        (omegaType w q vR (shiftRight u.length V)) :=
  MSOType.ext (omegaTypeData_appendω u w q vL hvL vR V)

/-- **Feferman–Vaught / Shelah composition (`u₁ ++ u₂`)**: the rank-`q` MSO type of `u₁ ++ u₂`
is uniquely determined by the rank-`q` types of `u₁` and `u₂` via `compType`. -/
theorem finType_append {A : Type u} [Fintype A] [DecidableEq A]
    (u₁ u₂ : List A) (q : ℕ) {mL mR k : ℕ}
    (vL : Fin mL → ℕ) (hvL : ∀ i, vL i < u₁.length)
    (vR : Fin mR → ℕ) (hvR : ∀ j, vR j < u₂.length) (V : Fin k → Set ℕ) :
    finType (u₁ ++ u₂) q (Fin.append vL (fun j => u₁.length + vR j)) V =
      compType (finType u₁ q vL (restrictLeft u₁.length V))
        (finType u₂ q vR (shiftRightFin u₁.length u₂.length V)) :=
  MSOType.ext (finTypeData_append u₁ u₂ q vL hvL vR hvR V)

end MSOTypes

/-! ### Suffix-Type-Verifying Automaton (`SuffixTypeLang`) -/

section SuffixTypeAutomaton

/-- Pull back an `OmegaMSOFormula` over `A` along a projection `p : A' → A`. -/
@[expose] noncomputable def OmegaMSOFormula.liftAlphabet {A A' : Type u} [Fintype A']
    [DecidableEq A] (p : A' → A) :
    ∀ {m k : ℕ}, OmegaMSOFormula A m k → OmegaMSOFormula A' m k
  | _, _, .letter a x =>
      .disjList ((Finset.univ : Finset A').toList.filterMap fun a' =>
        if p a' = a then some (.letter a' x) else none)
  | _, _, .lt x y => .lt x y
  | _, _, .mem x X => .mem x X
  | _, _, .not φ => .not (φ.liftAlphabet p)
  | _, _, .and φ ψ => .and (φ.liftAlphabet p) (ψ.liftAlphabet p)
  | _, _, .or φ ψ => .or (φ.liftAlphabet p) (ψ.liftAlphabet p)
  | _, _, .ex φ => .ex (φ.liftAlphabet p)
  | _, _, .exSet φ => .exSet (φ.liftAlphabet p)

theorem realize_liftAlphabet {A A' : Type u} [Fintype A'] [DecidableEq A]
    (p : A' → A) (u : ωSequence A') :
    ∀ {m k : ℕ} (φ : OmegaMSOFormula A m k) (v : Fin m → ℕ) (V : Fin k → Set ℕ),
      (φ.liftAlphabet p).Realize u v V ↔ φ.Realize (u.map p) v V
  | _, _, .letter a x, v, _ => by
    simp only [OmegaMSOFormula.liftAlphabet, OmegaMSOFormula.realize_disjList,
      List.mem_filterMap, Finset.mem_toList, Finset.mem_univ, true_and,
      OmegaMSOFormula.realize_letter]
    change (∃ φ', (∃ a', (if p a' = a then some (OmegaMSOFormula.letter a' x) else none) =
      some φ') ∧ φ'.Realize u v _) ↔ p (u (v x)) = a
    constructor
    · rintro ⟨_, ⟨a', ha'⟩, heq⟩
      simp only [Option.ite_none_right_eq_some, Option.some.injEq] at ha'
      rcases ha' with ⟨hpa', rfl⟩
      rw [OmegaMSOFormula.realize_letter] at heq
      rw [heq]; exact hpa'
    · intro hpu
      exact ⟨.letter (u (v x)) x, ⟨u (v x), by simp [hpu]⟩, rfl⟩
  | _, _, .lt _ _, _, _ => Iff.rfl
  | _, _, .mem _ _, _, _ => Iff.rfl
  | _, _, .not φ, v, V => not_congr (realize_liftAlphabet p u φ v V)
  | _, _, .and φ ψ, v, V =>
      and_congr (realize_liftAlphabet p u φ v V) (realize_liftAlphabet p u ψ v V)
  | _, _, .or φ ψ, v, V =>
      or_congr (realize_liftAlphabet p u φ v V) (realize_liftAlphabet p u ψ v V)
  | _, _, .ex φ, v, V => exists_congr fun i => realize_liftAlphabet p u φ (Fin.snoc v i) V
  | _, _, .exSet φ, v, V => exists_congr fun S => realize_liftAlphabet p u φ v (Fin.snoc V S)

/-- Relativize all first-order quantifiers in `φ` to positions `≥ x₀` (where `x₀` is index `0`),
evaluating `φ` on the suffix `w.drop (v 0)`. -/
@[expose] def OmegaMSOFormula.relativizeGe {A : Type u} :
    ∀ {m k : ℕ}, OmegaMSOFormula A m k → OmegaMSOFormula A (m + 1) k
  | _, _, .letter a x => .letter a x.succ
  | _, _, .lt x y => .lt x.succ y.succ
  | _, _, .mem x X => .mem x.succ X
  | _, _, .not φ => .not φ.relativizeGe
  | _, _, .and φ ψ => .and φ.relativizeGe ψ.relativizeGe
  | _, _, .or φ ψ => .or φ.relativizeGe ψ.relativizeGe
  | m, _, .ex φ =>
      .ex (.and (.not (.lt (Fin.last (m + 1)) 0)) φ.relativizeGe)
  | _, _, .exSet φ => .exSet φ.relativizeGe

theorem realize_relativizeGe {A : Type u} (w : ωSequence A) (t : ℕ) :
    ∀ {m k : ℕ} (φ : OmegaMSOFormula A m k) (v : Fin m → ℕ)
      (V V' : Fin k → Set ℕ) (_ : ∀ X j, j ∈ V X ↔ t + j ∈ V' X),
      φ.relativizeGe.Realize w (Fin.cons t (fun i => t + v i)) V' ↔
        φ.Realize (w.drop t) v V
  | _, _, .letter a x, v, _, _, _ => by
    simp [OmegaMSOFormula.relativizeGe, ωSequence.drop, Nat.add_comm]
  | _, _, .lt x y, v, _, _, _ => by
    simp [OmegaMSOFormula.relativizeGe]
  | _, _, .mem x X, v, V, V', hV => by
    simp only [OmegaMSOFormula.relativizeGe, OmegaMSOFormula.realize_mem, Fin.cons_succ]
    exact (hV X (v x)).symm
  | _, _, .not φ, v, V, V', hV => not_congr (realize_relativizeGe w t φ v V V' hV)
  | _, _, .and φ ψ, v, V, V', hV =>
      and_congr (realize_relativizeGe w t φ v V V' hV) (realize_relativizeGe w t ψ v V V' hV)
  | _, _, .or φ ψ, v, V, V', hV =>
      or_congr (realize_relativizeGe w t φ v V V' hV) (realize_relativizeGe w t ψ v V V' hV)
  | m, _, .ex φ, v, V, V', hV => by
    simp only [OmegaMSOFormula.relativizeGe, OmegaMSOFormula.realize_ex,
      OmegaMSOFormula.realize_and, OmegaMSOFormula.realize_not, OmegaMSOFormula.realize_lt,
      Fin.snoc_last]
    have hsn0 : Fin.snoc (α := fun _ => ℕ) (Fin.cons t (fun i => t + v i)) = fun n =>
        Fin.cons t (Fin.snoc (α := fun _ => ℕ) (fun i => t + v i) n) := by
      funext n; ext r
      refine Fin.cases ?_ ?_ r
      · simp [Fin.snoc]
      · intro j
        refine Fin.lastCases ?_ ?_ j
        · simp [Fin.snoc_last]
        · intro s
          rw [Fin.cons_succ, Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc,
            Fin.cons_succ]
    constructor
    · rintro ⟨n, hnot, hreal⟩
      have hge : t ≤ n := by
        have h0 : Fin.snoc (α := fun _ => ℕ) (Fin.cons t (fun i => t + v i)) n 0 = t := by
          rw [hsn0]; rfl
        rw [h0] at hnot; omega
      let j := n - t
      have hj : n = t + j := by omega
      have hfn : Fin.snoc (α := fun _ => ℕ) (Fin.cons t (fun i => t + v i)) n =
          Fin.cons t (fun i => t + Fin.snoc (α := fun _ => ℕ) v j i) := by
        rw [hsn0]; ext r
        refine Fin.cases ?_ ?_ r
        · simp
        · intro s; refine Fin.lastCases ?_ ?_ s <;> simp [hj]
      rw [hfn] at hreal
      exact ⟨j, (realize_relativizeGe w t φ (Fin.snoc v j) V V' hV).mp hreal⟩
    · rintro ⟨j, hreal⟩
      refine ⟨t + j, ?_, ?_⟩
      · have h0 : Fin.snoc (α := fun _ => ℕ) (Fin.cons t (fun i => t + v i)) (t + j) 0 = t := by
          rw [hsn0]; rfl
        rw [h0]; omega
      · have hfn : Fin.snoc (α := fun _ => ℕ) (Fin.cons t (fun i => t + v i)) (t + j) =
            Fin.cons t (fun i => t + Fin.snoc (α := fun _ => ℕ) v j i) := by
          rw [hsn0]; ext r
          refine Fin.cases ?_ ?_ r
          · simp
          · intro s; refine Fin.lastCases ?_ ?_ s <;> simp
        rw [hfn]
        exact (realize_relativizeGe w t φ (Fin.snoc v j) V V' hV).mpr hreal
  | _, _, .exSet φ, v, V, V', hV => by
    simp only [OmegaMSOFormula.relativizeGe, OmegaMSOFormula.realize_exSet]
    constructor
    · rintro ⟨S', hreal⟩
      let S : Set ℕ := { j | t + j ∈ S' }
      have hVS : ∀ X j, j ∈ Fin.snoc (α := fun _ => Set ℕ) V S X ↔
          t + j ∈ Fin.snoc (α := fun _ => Set ℕ) V' S' X := by
        intro X j
        refine Fin.lastCases ?_ ?_ X
        · simp [S]
        · intro Y; simpa using hV Y j
      exact ⟨S, (realize_relativizeGe w t φ v (Fin.snoc V S) (Fin.snoc V' S') hVS).mp hreal⟩
    · rintro ⟨S, hreal⟩
      let S' : Set ℕ := { n | t ≤ n ∧ n - t ∈ S }
      have hVS : ∀ X j, j ∈ Fin.snoc (α := fun _ => Set ℕ) V S X ↔
          t + j ∈ Fin.snoc (α := fun _ => Set ℕ) V' S' X := by
        intro X j
        refine Fin.lastCases ?_ ?_ X
        · simp [S']
        · intro Y; simpa using hV Y j
      exact ⟨S', (realize_relativizeGe w t φ v (Fin.snoc V S) (Fin.snoc V' S') hVS).mpr hreal⟩

/-- The ω-language of words over `A × MSOType A q 0 0` whose second coordinate at every step `t`
equals the rank-`q` MSO type of the suffix starting at `t`. -/
@[expose] def SuffixTypeLang (A : Type u) [Fintype A] [DecidableEq A] (q : ℕ) :
    ωLanguage (A × MSOType A q 0 0) :=
  ωLanguage.ofSet
    { u | ∀ t : ℕ, (u t).2 = omegaType ((u.map Prod.fst).drop t) q Fin.elim0 Fin.elim0 }

/-- `SuffixTypeLang A q` is ω-regular (definable by a closed MSO sentence, hence accepted by a
finite-state Büchi automaton via Büchi's theorem). -/
theorem suffixTypeLang_isRegular {A : Type u} [Fintype A] [DecidableEq A] (q : ℕ) :
    (SuffixTypeLang A q).IsRegular := by
  let C := A × MSOType A q 0 0
  let φ : OmegaMSOFormula C 0 0 :=
    .all (.disjList ((Finset.univ : Finset C).toList.map fun ⟨a, τ⟩ =>
      .and (.letter (a, τ) 0) (τ.toFormula.relativizeGe.liftAlphabet Prod.fst)))
  have hlang : φ.language = SuffixTypeLang A q := by
    apply ωLanguage.mem_ext
    intro u
    change φ.Realize u Fin.elim0 Fin.elim0 ↔
      ∀ t : ℕ, (u t).2 = omegaType ((u.map Prod.fst).drop t) q Fin.elim0 Fin.elim0
    simp only [φ, OmegaMSOFormula.realize_all, OmegaMSOFormula.realize_disjList, List.mem_map,
      Finset.mem_toList, Finset.mem_univ, true_and]
    have hsn0 : ∀ t : ℕ, Fin.snoc (α := fun _ => ℕ) Fin.elim0 t (0 : Fin 1) = t := fun t => by
      simp [Fin.snoc]
    have hcons : ∀ t : ℕ, Fin.snoc (α := fun _ => ℕ) Fin.elim0 t =
        Fin.cons t (fun i : Fin 0 => t + Fin.elim0 i) := fun t => by
      ext i; rw [Fin.eq_zero i]; exact hsn0 t
    refine forall_congr' fun t => ?_
    constructor
    · rintro ⟨_, ⟨⟨a, τ⟩, rfl⟩, hreal⟩
      simp only [OmegaMSOFormula.realize_and, OmegaMSOFormula.realize_letter, hsn0 t] at hreal
      rcases hreal with ⟨hlet, hrel⟩
      rw [hcons t, realize_liftAlphabet,
        realize_relativizeGe _ t _ Fin.elim0 Fin.elim0 Fin.elim0 (fun X => Fin.elim0 X),
        realize_toFormula] at hrel
      rw [hlet, hrel]
    · intro ht
      rcases hut : u t with ⟨a, τ⟩
      refine ⟨_, ⟨(a, τ), rfl⟩, ?_⟩
      simp only [OmegaMSOFormula.realize_and, OmegaMSOFormula.realize_letter, hsn0 t]
      refine ⟨hut, ?_⟩
      rw [hcons t, realize_liftAlphabet,
        realize_relativizeGe _ t _ Fin.elim0 Fin.elim0 Fin.elim0 (fun X => Fin.elim0 X),
        realize_toFormula]
      have hτ : (u t).2 = τ := by rw [hut]
      exact (hτ ▸ ht).symm
  rw [← hlang]
  exact omegaMSO_isRegular φ

end SuffixTypeAutomaton

end Papers.arxiv_1910_09072
