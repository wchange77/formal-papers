module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Bilò, Keerti Choudhary, Sarel Cohen,
   Tobias Friedrich, Martin Schirneck, "Efficient Fault-Tolerant Search by Fast Indexing of
   Subnetworks", arXiv:2412.17776, https://arxiv.org/abs/2412.17776. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_17776.BinomialBound
public import Papers.arxiv_2412_17776.ReplacementPathCovering

import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.Product.Event
import CslibFrontier.Probability.Product.Split
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.FinRange
import Mathlib.Logic.Function.DependsOn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Motif Sampling Trees and Lemma 5 (`arXiv:2412.17776`, Section 4)

This module formalizes the general `k`-edge motif sensitivity oracle framework from Section 4
(`sec:k_path`, `main.tex:760-968`) of Bilò, Choudhary, Cohen, Friedrich, and Schirneck
(`arXiv:2412.17776`), including:
- the inheritance property for static motif finders and a constructive proof that every finite
  motif family admits an inheritance-respecting selector (`canonicalMotifSelector`);
- the `MotifTree` sampling construction (`A_y`, `P_y`, `S_y`) and deterministic query algorithm;
- properties `(P1)`, `(P2)`, `(P3)`, `IsWellBehaved`, and **Lemma 5 (`lem:well-behaved`)**
  (all three clauses plus independence / combined single-step transition bound);
- finite-sample high-probability correctness across `K = ⌈c * 8 ^ h * f * ln n⌉` independent
  motif sampling trees.

## Main definitions

* `Papers.arxiv_2412_17776.MotifSelector`, `canonicalMotifSelector`: inheritance-respecting
  static motif selector and its constructive existence for any finite motif family `M`.
* `Papers.arxiv_2412_17776.MotifTree`: complete `α`-ary motif sampling tree holding
  `(A_y, S_y, P_y)` at each node.
* `Papers.arxiv_2412_17776.motifHeight`, `motifProb`, `motifAlpha`, `motifRounds`,
  `motifNumTrees`: Section 4 parameter choices.
* `Papers.arxiv_2412_17776.sampleMotifTree`, `sampleMotifForest`, `queryMotifTreeFound`,
  `queryMotifForestFound`: randomized tree/forest construction and query procedure.

## Main results

* `Papers.arxiv_2412_17776.lem_well_behaved_p1`, `lem_well_behaved_p2`,
  `lem_well_behaved_p1_p2_indep`, `lem_well_behaved_p3`: Lemma 5 (`lem:well-behaved`).
* `Papers.arxiv_2412_17776.motifForest_no_false_positives`: deterministic soundness (zero
  false positives).
* `Papers.arxiv_2412_17776.motifForest_whp_correct`: finite-sample high-probability
  completeness over all edge failure sets `F` with `|F| ≤ f`.
-/

public section

namespace Papers.arxiv_2412_17776

open scoped ENNReal unitInterval
open Cslib.Probability.PMF

/-! ### Inheritance-respecting motif selectors (`main.tex:765-772`) -/

/-- A deterministic static solver for a `k`-edge motif family `M` on edge universe `E`
satisfying the *inheritance property* (`main.tex:766-770`): if `select H₁ = some P` and
`P ⊆ H₂ ⊆ H₁`, then `select H₂ = some P`. -/
structure MotifSelector {E : Type*} [DecidableEq E] (M : Finset (Finset E)) where
  /-- Deterministic motif finder on subnetworks `H ⊆ E`. -/
  select : Finset E → Option (Finset E)
  /-- Soundness: any returned motif lies in `M` and uses only edges of `H`. -/
  sound : ∀ H P, select H = some P → P ∈ M ∧ P ⊆ H
  /-- Completeness: whenever `H` contains some motif in `M`, `select H` succeeds. -/
  complete : ∀ H, (∃ P ∈ M, P ⊆ H) → (select H).isSome
  /-- Inheritance property: shrinking `H₁` to `H₂ ⊇ P` preserves the chosen motif `P`. -/
  inherit : ∀ H₁ H₂ P, select H₁ = some P → H₂ ⊆ H₁ → P ⊆ H₂ → select H₂ = some P

/-- Constructive existence of an inheritance-respecting selector for any finite motif family
`M` on a finite edge universe `E` (`main.tex:771-772`), via minimum selection under a linear
order induced by `Fintype.equivFin (Finset E)`. -/
noncomputable def canonicalMotifSelector {E : Type*} [Fintype E] [DecidableEq E]
    (M : Finset (Finset E)) : MotifSelector M := by
  classical
  let ord : Finset E ≃ Fin (Fintype.card (Finset E)) := Fintype.equivFin (Finset E)
  let sel : Finset E → Option (Finset E) := fun H ↦
    let cand := M.filter (· ⊆ H)
    if h : cand.Nonempty then
      some (ord.symm ((cand.image ord).min' (h.image ord)))
    else none
  refine ⟨sel, ?_, ?_, ?_⟩
  · intro H P hP
    dsimp only [sel] at hP
    split_ifs at hP with hne
    have hEq := Option.some.inj hP
    subst hEq
    have hmem : ((M.filter (· ⊆ H)).image ord).min' (hne.image ord) ∈
        (M.filter (· ⊆ H)).image ord := Finset.min'_mem _ _
    rcases Finset.mem_image.mp hmem with ⟨Q, hQ, hQeq⟩
    rw [← hQeq, Equiv.symm_apply_apply]
    exact Finset.mem_filter.mp hQ
  · intro H ⟨P, hPM, hPH⟩
    dsimp only [sel]
    have hne : (M.filter (· ⊆ H)).Nonempty := ⟨P, Finset.mem_filter.mpr ⟨hPM, hPH⟩⟩
    rw [dite_eq_left_of_eq_true (eq_true hne)]
    rfl
  · intro H₁ H₂ P hsel₁ hsub hPH₂
    dsimp only [sel] at hsel₁ ⊢
    split_ifs at hsel₁ with hne₁
    have hPeq := Option.some.inj hsel₁
    have hPM : P ∈ M := by
      rw [← hPeq]
      have hmem := Finset.min'_mem ((M.filter (· ⊆ H₁)).image ord) (hne₁.image ord)
      rcases Finset.mem_image.mp hmem with ⟨Q, hQ, hQeq⟩
      rw [← hQeq, Equiv.symm_apply_apply]
      exact (Finset.mem_filter.mp hQ).1
    have hne₂ : (M.filter (· ⊆ H₂)).Nonempty := ⟨P, Finset.mem_filter.mpr ⟨hPM, hPH₂⟩⟩
    rw [dite_eq_left_of_eq_true (eq_true hne₂)]
    congr 1
    apply ord.injective
    rw [Equiv.apply_symm_apply]
    have hordP : ord P = ((M.filter (· ⊆ H₁)).image ord).min' (hne₁.image ord) := by
      rw [← hPeq, Equiv.apply_symm_apply]
    rw [hordP]
    apply le_antisymm
    · rw [← hordP]
      exact Finset.min'_le _ _ (Finset.mem_image_of_mem ord (Finset.mem_filter.mpr ⟨hPM, hPH₂⟩))
    · apply Finset.le_min'
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨Q, hQ, rfl⟩
      have hQ₁ : Q ∈ M.filter (· ⊆ H₁) :=
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hQ).1, (Finset.mem_filter.mp hQ).2.trans hsub⟩
      exact Finset.min'_le _ _ (Finset.mem_image_of_mem ord hQ₁)

/-! ### Motif sampling trees, parameters, and query algorithm (`main.tex:774-818`) -/

/-- Complete `α`-ary motif sampling tree of remaining height `d`: each node stores `(A_y, S_y, P_y)`
where `A_y` is the subsampled edge set, `P_y` is the collected motif family, and `S_y = ⋃ P_y`. -/
inductive MotifTree (α : ℕ) (E : Type*) : ℕ → Type _ where
  /-- Leaf node at remaining height `0`. -/
  | leaf (A S : Finset E) (motifs : Finset (Finset E)) : MotifTree α E 0
  /-- Internal node at remaining height `d + 1` with `α` children. -/
  | node {d : ℕ} (A S : Finset E) (motifs : Finset (Finset E))
      (children : Fin α → MotifTree α E d) : MotifTree α E (d + 1)

namespace MotifTree

/-- Missing-edge set `A_y` stored at the root of a motif tree. -/
@[expose] def rootA {α : ℕ} {E : Type*} : {d : ℕ} → MotifTree α E d → Finset E
  | 0, .leaf A _ _ => A
  | _ + 1, .node A _ _ _ => A

/-- Union edge set `S_y` stored at the root of a motif tree. -/
@[expose] def rootS {α : ℕ} {E : Type*} : {d : ℕ} → MotifTree α E d → Finset E
  | 0, .leaf _ S _ => S
  | _ + 1, .node _ S _ _ => S

/-- Collected motif set `P_y` stored at the root of a motif tree. -/
@[expose] def rootMotifs {α : ℕ} {E : Type*} : {d : ℕ} → MotifTree α E d → Finset (Finset E)
  | 0, .leaf _ _ P => P
  | _ + 1, .node _ _ P _ => P

/-- Equivalence unfolding a leaf `MotifTree α E 0`. -/
def equivLeaf (α : ℕ) (E : Type*) :
    MotifTree α E 0 ≃ Finset E × Finset E × Finset (Finset E) where
  toFun | .leaf A S P => (A, S, P)
  invFun t := .leaf t.1 t.2.1 t.2.2
  left_inv | .leaf _ _ _ => rfl
  right_inv _ := rfl

/-- Equivalence unfolding an internal `MotifTree α E (d + 1)`. -/
def equivNode (α : ℕ) (E : Type*) (d : ℕ) :
    MotifTree α E (d + 1) ≃
      Finset E × Finset E × Finset (Finset E) × (Fin α → MotifTree α E d) where
  toFun | .node A S P cs => (A, S, P, cs)
  invFun t := .node t.1 t.2.1 t.2.2.1 t.2.2.2
  left_inv | .node _ _ _ _ => rfl
  right_inv _ := rfl

/-- Finiteness of `MotifTree α E d` for finite edge sets `E`. -/
@[instance_reducible] def fintypeMotifTree {α : ℕ} {E : Type*} [Fintype E] :
    {d : ℕ} → Fintype (MotifTree α E d)
  | 0 => Fintype.ofEquiv _ (equivLeaf α E).symm
  | d + 1 =>
    let _ : Fintype (MotifTree α E d) := fintypeMotifTree (α := α) (E := E) (d := d)
    Fintype.ofEquiv _ (equivNode α E d).symm

instance instFintype {α : ℕ} {E : Type*} [Fintype E] {d : ℕ} :
    Fintype (MotifTree α E d) :=
  fintypeMotifTree

end MotifTree

/-- Tree height `h = max 6 ⌈√(f ln(k / f))⌉` for the motif sensitivity oracle
(`main.tex:807`). -/
noncomputable def motifHeight (k f : ℕ) : ℕ :=
  max 6 ⌈Real.sqrt ((f : ℝ) * Real.log ((k : ℝ) / (f : ℝ)))⌉₊

/-- Survival probability `p = (f / k) ^ (1 / h)` in `[0, 1]` (`main.tex:807`). -/
noncomputable def motifProb (k f : ℕ) : I :=
  if hfk : 1 ≤ f ∧ f ≤ k then
    ⟨((f : ℝ) / (k : ℝ)) ^ ((1 : ℝ) / (motifHeight k f : ℝ)), by
      have hf_pos : (0 : ℝ) < (f : ℝ) := by exact_mod_cast (by omega : 0 < f)
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hfk_le1 : (f : ℝ) / (k : ℝ) ≤ 1 := by
        rw [div_le_one hk_pos]
        exact_mod_cast hfk.2
      have hh_pos : (0 : ℝ) < (motifHeight k f : ℝ) := by
        have : 6 ≤ motifHeight k f := le_max_left 6 _
        exact_mod_cast (by omega : 0 < motifHeight k f)
      constructor
      · exact Real.rpow_nonneg (div_nonneg (le_of_lt hf_pos) (le_of_lt hk_pos)) _
      · exact Real.rpow_le_one (div_nonneg (le_of_lt hf_pos) (le_of_lt hk_pos)) hfk_le1
          (div_nonneg zero_le_one (le_of_lt hh_pos))⟩
  else ⟨0, by norm_num⟩

/-- Branching factor `α = max 2 ⌈(k / f) ^ (f / h)⌉` (`main.tex:807`). -/
noncomputable def motifAlpha (k f : ℕ) : ℕ :=
  max 2 ⌈((k : ℝ) / (f : ℝ)) ^ ((f : ℝ) / (motifHeight k f : ℝ))⌉₊

/-- Number of independent rounds `R_d = max 1 ⌈4 ^ f * α ^ d * ln h⌉` at remaining height `d`
(`main.tex:786`, `887`). -/
noncomputable def motifRounds (α f d h : ℕ) : ℕ :=
  max 1 ⌈(4 : ℝ) ^ f * (α : ℝ) ^ d * Real.log (h : ℝ)⌉₊

/-- Number of independent motif trees `K = ⌈c * 8 ^ h * f * ln n⌉` (`main.tex:807`). -/
noncomputable def motifNumTrees (c : ℝ) (n k f : ℕ) : ℕ :=
  ⌈c * (8 : ℝ) ^ motifHeight k f * (f : ℝ) * Real.log (n : ℝ)⌉₊

/-- Lower bound `6 ≤ motifHeight k f`. -/
theorem six_le_motifHeight (k f : ℕ) : 6 ≤ motifHeight k f :=
  le_max_left 6 _

/-- Lower bound `√(f ln(k / f)) ≤ motifHeight k f`. -/
theorem sqrt_le_motifHeight (k f : ℕ) :
    Real.sqrt ((f : ℝ) * Real.log ((k : ℝ) / (f : ℝ))) ≤ (motifHeight k f : ℝ) :=
  (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 6 _)

/-- Upper bound `motifHeight k f ≤ max 6 (√(f ln(k / f)) + 1)`. -/
theorem motifHeight_le (k f : ℕ) :
    (motifHeight k f : ℝ) ≤
      max (6 : ℝ) (Real.sqrt ((f : ℝ) * Real.log ((k : ℝ) / (f : ℝ))) + 1) := by
  unfold motifHeight
  rw [Nat.cast_max]
  exact max_le (by norm_num)
    (le_trans (le_of_lt (Nat.ceil_lt_add_one (Real.sqrt_nonneg _))) (le_max_right _ _))

/-- Exact value of `motifProb k f` when `1 ≤ f ≤ k`. -/
theorem motifProb_val_eq {k f : ℕ} (hf : 1 ≤ f) (hfk : f ≤ k) :
    ((motifProb k f : I) : ℝ) = ((f : ℝ) / (k : ℝ)) ^ ((1 : ℝ) / (motifHeight k f : ℝ)) := by
  simp only [motifProb, hf, hfk, and_self, ↓reduceDIte]

/-- Lower bound `2 ≤ motifAlpha k f`. -/
theorem two_le_motifAlpha (k f : ℕ) : 2 ≤ motifAlpha k f :=
  le_max_left 2 _

/-- Upper bound `motifAlpha k f ≤ max 2 ((k / f) ^ (f / h) + 1)`. -/
theorem motifAlpha_le (k f : ℕ) :
    (motifAlpha k f : ℝ) ≤
      max (2 : ℝ) (((k : ℝ) / (f : ℝ)) ^ ((f : ℝ) / (motifHeight k f : ℝ)) + 1) := by
  unfold motifAlpha
  rw [Nat.cast_max]
  exact max_le (by norm_num)
    (le_trans (le_of_lt (Nat.ceil_lt_add_one (Real.rpow_nonneg (by positivity) _)))
      (le_max_right _ _))

/-- Upper bound `motifRounds α f d h ≤ max 1 (4 ^ f * α ^ d * log h + 1)` for `1 ≤ h`. -/
theorem motifRounds_le {α f d h : ℕ} (hh : 1 ≤ h) :
    (motifRounds α f d h : ℝ) ≤
      max (1 : ℝ) ((4 : ℝ) ^ f * (α : ℝ) ^ d * Real.log (h : ℝ) + 1) := by
  unfold motifRounds
  rw [Nat.cast_max]
  have hlog : 0 ≤ Real.log (h : ℝ) := Real.log_nonneg (by exact_mod_cast hh)
  exact max_le (by norm_num)
    (le_trans (le_of_lt (Nat.ceil_lt_add_one (by positivity))) (le_max_right _ _))

/-- Upper bound `motifNumTrees c n k f ≤ c * 8 ^ h * f * log n + 1` under nonnegativity. -/
theorem motifNumTrees_le {c : ℝ} {n k f : ℕ}
    (hnn : 0 ≤ c * (8 : ℝ) ^ motifHeight k f * (f : ℝ) * Real.log (n : ℝ)) :
    (motifNumTrees c n k f : ℝ) ≤
      c * (8 : ℝ) ^ motifHeight k f * (f : ℝ) * Real.log (n : ℝ) + 1 :=
  le_of_lt (Nat.ceil_lt_add_one hnn)

/-- Round deletion probability `p ^ d / 2` in `[0, 1]` at remaining height `d`
(`main.tex:788`). -/
noncomputable def roundProb (p : I) (d : ℕ) : I :=
  ⟨(p : ℝ) ^ d / 2, by
    constructor
    · exact div_nonneg (pow_nonneg p.2.1 d) (by norm_num)
    · have : (p : ℝ) ^ d ≤ 1 := pow_le_one₀ p.2.1 p.2.2
      linarith⟩

/-- Exact identity `(motifProb k f : ℝ) ^ (motifHeight k f) = f / k` for `1 ≤ f ≤ k`. -/
theorem motifProb_pow_height {k f : ℕ} (hf : 1 ≤ f) (hfk : f ≤ k) :
    ((motifProb k f : I) : ℝ) ^ motifHeight k f = (f : ℝ) / (k : ℝ) := by
  simp only [motifProb, hf, hfk, and_self, ↓reduceDIte]
  have hf_pos : (0 : ℝ) < (f : ℝ) := by exact_mod_cast (by omega : 0 < f)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hh_ne : (motifHeight k f : ℝ) ≠ 0 := by
    have : 6 ≤ motifHeight k f := le_max_left 6 _
    exact_mod_cast (by omega : motifHeight k f ≠ 0)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg (le_of_lt hf_pos) (le_of_lt hk_pos))]
  have hexp : (1 : ℝ) / (motifHeight k f : ℝ) * (motifHeight k f : ℝ) = 1 := by field_simp
  rw [hexp, Real.rpow_one]

/-- Exact lower bound `1 ≤ motifAlpha k f * (motifProb k f) ^ f` for `1 ≤ f ≤ k`
(`main.tex:808`). -/
theorem one_le_motifAlpha_mul_motifProb_pow {k f : ℕ} (hf : 1 ≤ f) (hfk : f ≤ k) :
    (1 : ℝ) ≤ (motifAlpha k f : ℝ) * ((motifProb k f : I) : ℝ) ^ f := by
  simp only [motifProb, hf, hfk, and_self, ↓reduceDIte]
  have hf_pos : (0 : ℝ) < (f : ℝ) := by exact_mod_cast (by omega : 0 < f)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hα_ge : ((k : ℝ) / (f : ℝ)) ^ ((f : ℝ) / (motifHeight k f : ℝ)) ≤ (motifAlpha k f : ℝ) := by
    calc ((k : ℝ) / (f : ℝ)) ^ ((f : ℝ) / (motifHeight k f : ℝ))
        ≤ (⌈((k : ℝ) / (f : ℝ)) ^ ((f : ℝ) / (motifHeight k f : ℝ))⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ (motifAlpha k f : ℝ) := by exact_mod_cast le_max_right 2 _
  have hpow :
      (((f : ℝ) / (k : ℝ)) ^ ((1 : ℝ) / (motifHeight k f : ℝ))) ^ f =
        ((f : ℝ) / (k : ℝ)) ^ ((f : ℝ) / (motifHeight k f : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg (le_of_lt hf_pos) (le_of_lt hk_pos))]
    congr 1
    ring
  rw [hpow]
  have hprod :
      ((k : ℝ) / (f : ℝ)) ^ ((f : ℝ) / (motifHeight k f : ℝ)) *
        ((f : ℝ) / (k : ℝ)) ^ ((f : ℝ) / (motifHeight k f : ℝ)) = 1 := by
    rw [← Real.mul_rpow (div_nonneg (le_of_lt hk_pos) (le_of_lt hf_pos))
      (div_nonneg (le_of_lt hf_pos) (le_of_lt hk_pos))]
    have h1 : (k : ℝ) / (f : ℝ) * ((f : ℝ) / (k : ℝ)) = 1 := by field_simp
    rw [h1, Real.one_rpow]
  rw [← hprod]
  exact mul_le_mul_of_nonneg_right hα_ge
    (Real.rpow_nonneg (div_nonneg (le_of_lt hf_pos) (le_of_lt hk_pos)) _)

/-- Sample `R` independent subsets `I_t ⊆ A_y` with probability `roundProb p d`, run `sel` on
`S_parent \ I_t`, and collect all discovered motifs into a finset `P_y`. -/
noncomputable def sampleMotifRounds {E : Type*} [Fintype E] [DecidableEq E]
    {M : Finset (Finset E)} (sel : MotifSelector M)
    (p : I) (R d : ℕ) (S_parent A_y : Finset E) : PMF (Finset (Finset E)) :=
  (iid (subsample (roundProb p d) A_y) R).map fun samples ↦
    (Finset.univ : Finset (Fin R)).biUnion fun t ↦
      match sel.select (S_parent \ samples t) with
      | some Q => {Q}
      | none => ∅

/-- Recursive sampling distribution for a `MotifTree` of remaining height `d` with total tree
height `h`, branching factor `α`, sensitivity `f`, survival probability `p`, parent edge set
`S_parent`, and node missing-edge set `A_y` (`main.tex:776-795`). -/
noncomputable def sampleMotifTreeFrom {E : Type*} [Fintype E] [DecidableEq E]
    {M : Finset (Finset E)} (sel : MotifSelector M)
    (α f h : ℕ) (p : I) :
    (d : ℕ) → Finset E → Finset E → PMF (MotifTree α E d)
  | 0, S_parent, A_y =>
    (sampleMotifRounds sel p (motifRounds α f 0 h) 0 S_parent A_y).map fun P_y ↦
      .leaf A_y (P_y.biUnion id) P_y
  | d + 1, S_parent, A_y =>
    (sampleMotifRounds sel p (motifRounds α f (d + 1) h) (d + 1) S_parent A_y).bind fun P_y ↦
      let S_y := P_y.biUnion id
      (pi fun _ : Fin α ↦
        (subsample p A_y).bind fun A_child ↦
          sampleMotifTreeFrom sel α f h p d S_y A_child).map fun cs ↦
        .node A_y S_y P_y cs

/-- Forest of `K` independent motif sampling trees rooted at `(E_G, E_G)` with height `h`. -/
noncomputable def sampleMotifForest {E : Type*} [Fintype E] [DecidableEq E]
    {M : Finset (Finset E)} (sel : MotifSelector M)
    (K α f h : ℕ) (p : I) (E_G : Finset E) :
    PMF (Fin K → MotifTree α E h) :=
  iid (sampleMotifTreeFrom sel α f h p h E_G E_G) K

/-- Query algorithm on a single motif sampling tree (`main.tex:796-803`): walks down by choosing
the first child `y` satisfying `F ∩ S_x ⊆ A_y`, and at a leaf checks whether any motif in
`P_leaf` is disjoint from `F`. -/
def queryMotifTreeFound {E : Type*} [DecidableEq E] {α : ℕ} (F : Finset E) :
    {d : ℕ} → MotifTree α E d → Bool
  | 0, .leaf _ _ motifs => decide (∃ P ∈ motifs, Disjoint P F)
  | _ + 1, .node _ S _ cs =>
    match (List.finRange α).find? (fun j ↦ decide (F ∩ S ⊆ (cs j).rootA)) with
    | some j => queryMotifTreeFound F (cs j)
    | none => false

/-- Query algorithm across all `K` motif sampling trees: reports `true` iff at least one tree
reaches a leaf containing a motif disjoint from `F` (`main.tex:798-803`). -/
def queryMotifForestFound {E : Type*} [DecidableEq E] {K α h : ℕ} (F : Finset E)
    (forest : Fin K → MotifTree α E h) : Bool :=
  decide (∃ i : Fin K, queryMotifTreeFound F (forest i) = true)

/-! ### Support invariants: zero false positives and subset monotonicity -/

private theorem sampleMotifRounds_support {E : Type*} [Fintype E] [DecidableEq E]
    {M : Finset (Finset E)} (sel : MotifSelector M)
    (p : I) (R d : ℕ) (S_parent A_y : Finset E)
    {P_y : Finset (Finset E)}
    (hsupp : P_y ∈ (sampleMotifRounds sel p R d S_parent A_y).support) :
    (∀ Q ∈ P_y, Q ∈ M ∧ Q ⊆ S_parent) ∧ P_y.biUnion id ⊆ S_parent ∧ P_y.card ≤ R := by
  simp only [sampleMotifRounds, PMF.mem_support_map_iff] at hsupp
  rcases hsupp with ⟨samples, _, rfl⟩
  have hQ : ∀ Q ∈ (Finset.univ : Finset (Fin R)).biUnion (fun t ↦
      match sel.select (S_parent \ samples t) with | some Q => {Q} | none => ∅),
      Q ∈ M ∧ Q ⊆ S_parent := by
    intro Q hmem
    rcases Finset.mem_biUnion.mp hmem with ⟨t, _, ht⟩
    cases hsel : sel.select (S_parent \ samples t) with
    | none => simp [hsel] at ht
    | some Q' =>
      simp only [hsel, Finset.mem_singleton] at ht
      subst ht
      have ⟨hM, hsub⟩ := sel.sound _ _ hsel
      exact ⟨hM, hsub.trans Finset.sdiff_subset⟩
  refine ⟨hQ, ?_, ?_⟩
  · intro e he
    rcases Finset.mem_biUnion.mp he with ⟨Q, hQm, heQ⟩
    exact (hQ Q hQm).2 heQ
  · calc ((Finset.univ : Finset (Fin R)).biUnion fun t ↦
            match sel.select (S_parent \ samples t) with | some Q => {Q} | none => ∅).card
        ≤ ∑ t : Fin R, (match sel.select (S_parent \ samples t) with
            | some Q => ({Q} : Finset (Finset E)) | none => ∅).card := Finset.card_biUnion_le
      _ ≤ ∑ _t : Fin R, (1 : ℕ) := by
          apply Finset.sum_le_sum
          intro t _
          cases sel.select (S_parent \ samples t) <;> simp
      _ = R := by simp

private theorem sampleMotifTreeFrom_rootA_eq {E : Type*} [Fintype E] [DecidableEq E]
    {M : Finset (Finset E)} (sel : MotifSelector M)
    (α f h : ℕ) (p : I) {d : ℕ} (S_parent A_y : Finset E)
    {t : MotifTree α E d} (ht : t ∈ (sampleMotifTreeFrom sel α f h p d S_parent A_y).support) :
    t.rootA = A_y := by
  cases d with
  | zero =>
    simp only [sampleMotifTreeFrom, PMF.mem_support_map_iff] at ht
    rcases ht with ⟨P_y, _, rfl⟩
    rfl
  | succ d =>
    simp only [sampleMotifTreeFrom, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at ht
    rcases ht with ⟨P_y, _, cs, _, rfl⟩
    rfl

private theorem queryMotifTreeFound_sound {E : Type*} [Fintype E] [DecidableEq E]
    {M : Finset (Finset E)} (sel : MotifSelector M)
    (α f h : ℕ) (p : I) {d : ℕ} (S_parent A_y : Finset E)
    {t : MotifTree α E d} (ht : t ∈ (sampleMotifTreeFrom sel α f h p d S_parent A_y).support)
    (F : Finset E) (hfound : queryMotifTreeFound F t = true) :
    ∃ P ∈ M, P ⊆ S_parent ∧ Disjoint P F := by
  induction d generalizing S_parent A_y with
  | zero =>
    simp only [sampleMotifTreeFrom, PMF.mem_support_map_iff] at ht
    rcases ht with ⟨P_y, hP_supp, rfl⟩
    simp only [queryMotifTreeFound, decide_eq_true_eq] at hfound
    rcases hfound with ⟨P, hPmem, hdisj⟩
    have ⟨hPM, hPS⟩ := (sampleMotifRounds_support sel p _ 0 S_parent A_y hP_supp).1 P hPmem
    exact ⟨P, hPM, hPS, hdisj⟩
  | succ d ih =>
    simp only [sampleMotifTreeFrom, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at ht
    rcases ht with ⟨P_y, hP_supp, cs, hcs_supp, rfl⟩
    have hS_sub : P_y.biUnion id ⊆ S_parent :=
      (sampleMotifRounds_support sel p _ (d + 1) S_parent A_y hP_supp).2.1
    simp only [queryMotifTreeFound] at hfound
    cases hfind : (List.finRange α).find? (fun j ↦ decide (F ∩ P_y.biUnion id ⊆ (cs j).rootA)) with
    | none => simp [hfind] at hfound
    | some j =>
      simp only [hfind] at hfound
      rw [mem_support_pi_iff] at hcs_supp
      have hcj := hcs_supp j
      rw [PMF.mem_support_bind_iff] at hcj
      rcases hcj with ⟨A_child, _, ht_child⟩
      obtain ⟨P, hPM, hPSy, hdisj⟩ := ih (P_y.biUnion id) A_child ht_child hfound
      exact ⟨P, hPM, hPSy.trans hS_sub, hdisj⟩

/-- Deterministic soundness (`main.tex:894-895`): if `G - F` has no motif in `M`, then every
forest in the support of `sampleMotifForest` reports `false` (zero false positives). -/
theorem motifForest_no_false_positives {E : Type*} [Fintype E] [DecidableEq E]
    {M : Finset (Finset E)} (sel : MotifSelector M)
    (K α f h : ℕ) (p : I) (E_G F : Finset E)
    {forest : Fin K → MotifTree α E h}
    (hsupp : forest ∈ (sampleMotifForest sel K α f h p E_G).support)
    (hfound : queryMotifForestFound F forest = true) :
    ∃ P ∈ M, P ⊆ E_G \ F := by
  simp only [queryMotifForestFound, decide_eq_true_eq] at hfound
  rcases hfound with ⟨i, hi⟩
  have htree : forest i ∈ (sampleMotifTreeFrom sel α f h p h E_G E_G).support := by
    rw [PMF.mem_support_iff] at hsupp ⊢
    unfold sampleMotifForest at hsupp
    rw [iid_apply] at hsupp
    intro h0
    exact hsupp (Finset.prod_eq_zero (Finset.mem_univ i) h0)
  obtain ⟨P, hPM, hPE, hdisj⟩ := queryMotifTreeFound_sound sel α f h p E_G E_G htree F hi
  exact ⟨P, hPM, Finset.subset_sdiff.mpr ⟨hPE, hdisj⟩⟩

/-! ### Lemma 5 (`lem:well-behaved`, `main.tex:823-891`) -/

/-- Property `(P1)` (`main.tex:815`): `F ∩ S_parent ⊆ A_y`. -/
@[expose] def MotifP1 {E : Type*} [DecidableEq E] (F S_parent A_y : Finset E) : Prop :=
  F ∩ S_parent ⊆ A_y

/-- Property `(P2)` (`main.tex:816`): `|P ∩ A_y| ≤ p ^ r * k`. -/
@[expose] def MotifP2 {E : Type*} [DecidableEq E] (P A_y : Finset E) (p : I) (r k : ℕ) : Prop :=
  ((P ∩ A_y).card : ℝ) ≤ (p : ℝ) ^ r * (k : ℝ)

/-- Property `(P3)` (`main.tex:817`): `P ∈ P_y`. -/
@[expose] def MotifP3 {E : Type*} (P : Finset E) (motifs_y : Finset (Finset E)) : Prop :=
  P ∈ motifs_y

/-- Monotonicity lemma used in Lemma 5 `(iii)` (`main.tex:873-874`):
for `f ≥ 1` and `x ≥ f`, `(1 / 2) ^ f ≤ (1 - f / (2 * x)) ^ x`. -/
private theorem half_pow_le_one_sub_div_rpow {f : ℕ} {x : ℝ} (hf : 1 ≤ f) (hx : (f : ℝ) ≤ x) :
    (1 / 2 : ℝ) ^ f ≤ (1 - (f : ℝ) / (2 * x)) ^ x := by
  have hf_pos : (0 : ℝ) < (f : ℝ) := by exact_mod_cast (by omega : 0 < f)
  have hx_pos : (0 : ℝ) < x := lt_of_lt_of_le hf_pos hx
  have hu_le : (f : ℝ) / (2 * x) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have h1u_pos : 0 < 1 - (f : ℝ) / (2 * x) := by linarith
  -- Compare logs: f * log(1/2) ≤ x * log(1 - f/(2x))
  -- Equivalently, log(1 - u) / u ≥ log(1/2) / (1/2) = -2 log 2 for u ∈ (0, 1/2].
  -- Since t ↦ log(1 - t) is concave on [0, 1/2] with value 0 at 0 and -log 2 at 1/2,
  -- log(1 - u) ≥ (-2 log 2) * u = (2 * log (1/2)) * u!
  have hconc : ∀ u : ℝ, 0 ≤ u → u ≤ 1 / 2 → (2 * Real.log (1 / 2 : ℝ)) * u ≤ Real.log (1 - u) := by
    intro u hu0 hu1
    have hconv := StrictConcaveOn.concaveOn strictConcaveOn_log_Ioi
    have hmem0 : (1 : ℝ) ∈ Set.Ioi (0 : ℝ) := one_pos
    have hmem1 : (1 / 2 : ℝ) ∈ Set.Ioi (0 : ℝ) := by norm_num
    have ha0 : 0 ≤ 1 - 2 * u := by linarith
    have hb0 : 0 ≤ 2 * u := by linarith
    have hab : (1 - 2 * u) + (2 * u) = 1 := by ring
    have hineq := hconv.2 hmem0 hmem1 ha0 hb0 hab
    simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add] at hineq
    have hcomb : (1 - 2 * u) * 1 + 2 * u * (1 / 2 : ℝ) = 1 - u := by ring
    rw [hcomb] at hineq
    linarith
  have hlog : (f : ℝ) * Real.log (1 / 2 : ℝ) ≤ x * Real.log (1 - (f : ℝ) / (2 * x)) := by
    have h1 := hconc ((f : ℝ) / (2 * x)) (by positivity) hu_le
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hx_pos)
    have hcancel : x * (2 * Real.log (1 / 2 : ℝ) * ((f : ℝ) / (2 * x))) =
        (f : ℝ) * Real.log (1 / 2 : ℝ) := by field_simp
    linarith
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    Real.rpow_def_of_pos h1u_pos]
  exact Real.exp_le_exp.mpr (by linarith)

/-- **Lemma 5 (`lem:well-behaved`), Clause `(i)`** (`main.tex:826-827`):
if `x` satisfies `(P1)` (and `S_x ⊆ S_parent`, so `F ∩ S_x ⊆ A_x`), then with probability at
least `1 - exp (-1)`, at least one of the `α` children satisfies `(P1)` (`F ∩ S_x ⊆ A_y`). -/
theorem lem_well_behaved_p1 {E : Type*} [Fintype E] [DecidableEq E]
    {α f : ℕ} {p : I} {F S_x A_x : Finset E}
    (hFf : F.card ≤ f) (hsub : F ∩ S_x ⊆ A_x)
    (hαp : (1 : ℝ) ≤ (α : ℝ) * (p : ℝ) ^ f) :
    1 - Real.exp (-1) ≤
      ((pi fun _ : Fin α ↦ subsample p A_x).toOuterMeasure
        {As | ∃ j : Fin α, MotifP1 F S_x (As j)}).toReal := by
  let μ := pi fun _ : Fin α ↦ subsample p A_x
  have hcompl :
      ({As : Fin α → Finset E | ∃ j : Fin α, MotifP1 F S_x (As j)})ᶜ =
        {As | ∀ j : Fin α, As j ∈ {A' | ¬ F ∩ S_x ⊆ A'}} := by
    ext As
    simp [MotifP1]
  have hadd := toOuterMeasure_toReal_add_compl μ {As | ∃ j : Fin α, MotifP1 F S_x (As j)}
  rw [hcompl, toOuterMeasure_pi_forall, ENNReal.toReal_prod] at hadd
  have hnot : ((subsample p A_x).toOuterMeasure {A' | ¬ F ∩ S_x ⊆ A'}).toReal =
      1 - (p : ℝ) ^ (F ∩ S_x).card := by
    have h1 := toOuterMeasure_toReal_add_compl (subsample p A_x) {A' | F ∩ S_x ⊆ A'}
    rw [subsample_subset_prob p hsub] at h1
    change ((subsample p A_x).toOuterMeasure {A' | F ∩ S_x ⊆ A'}ᶜ).toReal = _
    linarith
  simp_rw [hnot] at hadd
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hadd
  have hcard : (F ∩ S_x).card ≤ f := (Finset.card_le_card Finset.inter_subset_left).trans hFf
  have hpow : (p : ℝ) ^ f ≤ (p : ℝ) ^ (F ∩ S_x).card :=
    pow_le_pow_of_le_one p.2.1 p.2.2 hcard
  have hbase_nn : 0 ≤ 1 - (p : ℝ) ^ (F ∩ S_x).card := by
    linarith [pow_le_one₀ p.2.1 p.2.2 (n := (F ∩ S_x).card)]
  have hle : (1 - (p : ℝ) ^ (F ∩ S_x).card) ^ α ≤ (1 - (p : ℝ) ^ f) ^ α :=
    pow_le_pow_left₀ hbase_nn (by linarith) α
  have hexp := one_sub_pow_ge_one_sub_exp_neg_one p.2.1 p.2.2 hαp
  linarith

/-- **Lemma 5 (`lem:well-behaved`), Clause `(ii)`** (`main.tex:828-829`):
if `x` satisfies `(P2)` at depth `r` and `p ≤ 1 / 2`, then any child `y` satisfies `(P2)` at
depth `r + 1` with probability at least `1 / 4`. -/
theorem lem_well_behaved_p2 {E : Type*} [Fintype E] [DecidableEq E]
    {p : I} (hp_half : (p : ℝ) ≤ 1 / 2) {P A_x : Finset E} {r k : ℕ}
    (hp2 : MotifP2 P A_x p r k) :
    (1 / 4 : ℝ) ≤
      ((subsample p A_x).toOuterMeasure {A_y | MotifP2 P A_y p (r + 1) k}).toReal := by
  have hB : ((P ∩ A_x).card : ℝ) ≤ (p : ℝ) ^ r * (k : ℝ) := hp2
  have hmain := subsample_card_inter_le_ge_quarter p hp_half A_x P hB
  refine hmain.trans (le_of_eq ?_)
  congr 2
  ext A_y
  simp only [Set.mem_ofPred_eq, MotifP2, pow_succ', mul_assoc]

/-- **Lemma 5 (`lem:well-behaved`), combined Clauses `(i)` & `(ii)` with independence**
(`main.tex:826-833`): conditioned on `F ∩ S_x ⊆ A_x` and `(P2)` at `x`, the probability that
the FIRST child `j*` satisfying `(P1)` exists AND that specific child `j*` ALSO satisfies `(P2)`
is at least `(1 - exp (-1)) * (1 / 4)`. -/
theorem lem_well_behaved_p1_p2_indep {E : Type*} [Fintype E] [DecidableEq E]
    {α f r k : ℕ} {p : I} (hp_half : (p : ℝ) ≤ 1 / 2)
    {F S_x A_x P : Finset E} (hFf : F.card ≤ f) (hsub : F ∩ S_x ⊆ A_x)
    (hαp : (1 : ℝ) ≤ (α : ℝ) * (p : ℝ) ^ f) (hp2 : MotifP2 P A_x p r k)
    (hPF : Disjoint P F) :
    (1 - Real.exp (-1)) * (1 / 4 : ℝ) ≤
      ((pi fun _ : Fin α ↦ subsample p A_x).toOuterMeasure
        {As | ∃ j : Fin α,
          (List.finRange α).find? (fun j' ↦ decide (F ∩ S_x ⊆ As j')) = some j ∧
          MotifP2 P (As j) p (r + 1) k}).toReal := by
  -- Express `pi (fun _ : Fin α ↦ subsample p A_x)` as a product over `Fin α × E`!
  let coinGrid : PMF ((Fin α × E) → Bool) :=
    pi fun q : Fin α × E ↦ if q.2 ∈ A_x then coin p else PMF.pure false
  let decodeGrid : ((Fin α × E) → Bool) → (Fin α → Finset E) :=
    fun g j ↦ Finset.univ.filter fun e ↦ g (j, e) = true
  have hgrid :
      (pi fun _ : Fin α ↦ subsample p A_x) = coinGrid.map decodeGrid := by
    simp_rw [subsample_eq_map_pi]
    rw [pi_map]
    let ePair : (Fin α → E → Bool) ≃ ((Fin α × E) → Bool) := Equiv.curry (Fin α) E Bool |>.symm
    have hpi : (pi fun _ : Fin α ↦ pi fun u : E ↦ if u ∈ A_x then coin p else PMF.pure false) =
        coinGrid.map ePair.symm := by
      ext f
      rw [map_equiv_apply, pi_apply]
      simp only [pi_apply, coinGrid]
      rw [← Fintype.prod_prod_type']
      rfl
    rw [hpi, PMF.map_comp]
    rfl
  rw [hgrid, PMF.toOuterMeasure_map_apply]
  -- Partition by which `j : Fin α` is the first child satisfying `F ∩ S_x ⊆ As j`.
  let E_j : Fin α → Set ((Fin α × E) → Bool) := fun j ↦
    {g | (List.finRange α).find? (fun j' ↦ decide (F ∩ S_x ⊆ decodeGrid g j')) = some j}
  let G_j : Fin α → Set ((Fin α × E) → Bool) := fun j ↦
    {g | MotifP2 P (decodeGrid g j) p (r + 1) k}
  have hunion :
      decodeGrid ⁻¹' {As | ∃ j : Fin α,
          (List.finRange α).find? (fun j' ↦ decide (F ∩ S_x ⊆ As j')) = some j ∧
          MotifP2 P (As j) p (r + 1) k} =
        ⋃ j : Fin α, (E_j j ∩ G_j j) := by
    ext g
    simp [E_j, G_j]
  rw [hunion]
  have hpair : Pairwise fun j₁ j₂ : Fin α ↦ Disjoint (E_j j₁ ∩ G_j j₁) (E_j j₂ ∩ G_j j₂) := by
    intro j₁ j₂ hne
    rw [Set.disjoint_left]
    rintro g ⟨h1, _⟩ ⟨h2, _⟩
    exact hne (Option.some.inj (h1.symm.trans h2))
  have hsum_enn :
      coinGrid.toOuterMeasure (⋃ j : Fin α, (E_j j ∩ G_j j)) =
        ∑ j : Fin α, coinGrid.toOuterMeasure (E_j j ∩ G_j j) := by
    classical
    simp only [PMF.toOuterMeasure_apply, tsum_fintype]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro g _
    by_cases hg : ∃ j : Fin α, g ∈ E_j j ∩ G_j j
    · rcases hg with ⟨j, hj⟩
      rw [Set.indicator_of_mem (Set.mem_iUnion.mpr ⟨j, hj⟩), Finset.sum_eq_single j]
      · rw [Set.indicator_of_mem hj]
      · intro i _ hij
        rw [Set.indicator_of_notMem (fun hi ↦ Set.disjoint_left.mp (hpair hij) hi hj)]
      · intro hni; exact absurd (Finset.mem_univ j) hni
    · have hnot : g ∉ ⋃ j : Fin α, (E_j j ∩ G_j j) := by simpa [Set.mem_iUnion] using hg
      rw [Set.indicator_of_notMem hnot, Finset.sum_eq_zero]
      intro j _
      rw [Set.indicator_of_notMem (fun hj ↦ hg ⟨j, hj⟩)]
  rw [hsum_enn, ENNReal.toReal_sum (fun _ _ ↦ toOuterMeasure_ne_top _ _)]
  -- For each `j`, `E_j j` depends only on `Fin α × F` and `G_j j` depends only on `Fin α × P`,
  -- which are disjoint since `Disjoint P F`!
  have hindep : ∀ j : Fin α,
      (coinGrid.toOuterMeasure (E_j j ∩ G_j j)).toReal =
        (coinGrid.toOuterMeasure (E_j j)).toReal * (coinGrid.toOuterMeasure (G_j j)).toReal := by
    intro j
    rw [← ENNReal.toReal_mul]
    congr 1
    refine toOuterMeasure_pi_inter_eq_mul _
      (S := {q : Fin α × E | q.2 ∈ F}) (T := {q : Fin α × E | q.2 ∈ P}) ?_ ?_ ?_
    · rw [Set.disjoint_left]
      intro q hqF hqP
      exact Finset.disjoint_left.mp hPF hqP hqF
    · intro g₁ g₂ hagree
      have hpred : ∀ j' : Fin α,
          (F ∩ S_x ⊆ decodeGrid g₁ j') ↔ (F ∩ S_x ⊆ decodeGrid g₂ j') := by
        intro j'
        simp only [Finset.subset_iff, decodeGrid, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_inter]
        exact ⟨fun h e ⟨heF, heS⟩ ↦ by rw [← hagree (j', e) heF]; exact h ⟨heF, heS⟩,
          fun h e ⟨heF, heS⟩ ↦ by rw [hagree (j', e) heF]; exact h ⟨heF, heS⟩⟩
      have hfind :
          (List.finRange α).find? (fun j' ↦ decide (F ∩ S_x ⊆ decodeGrid g₁ j')) =
          (List.finRange α).find? (fun j' ↦ decide (F ∩ S_x ⊆ decodeGrid g₂ j')) := by
        congr 1
        funext j'
        exact decide_eq_decide.mpr (hpred j')
      simp only [E_j, Set.mem_ofPred_eq, hfind]
    · intro g₁ g₂ hagree
      have hinter : P ∩ decodeGrid g₁ j = P ∩ decodeGrid g₂ j := by
        ext e
        simp only [Finset.mem_inter, decodeGrid, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨heP, hg1⟩ ↦ ⟨heP, by rw [← hagree (j, e) heP]; exact hg1⟩,
          fun ⟨heP, hg2⟩ ↦ ⟨heP, by rw [hagree (j, e) heP]; exact hg2⟩⟩
      simp only [G_j, Set.mem_ofPred_eq, MotifP2, hinter]
  simp_rw [hindep]
  -- Each `(coinGrid.toOuterMeasure (G_j j)).toReal` equals `(subsample p A_x)` prob ≥ 1/4.
  have hGj : ∀ j : Fin α, (1 / 4 : ℝ) ≤ (coinGrid.toOuterMeasure (G_j j)).toReal := by
    intro j
    have hmap_j :
        (coinGrid.map (fun g ↦ decodeGrid g j)) = subsample p A_x := by
      have h1 := congrArg (PMF.map (fun As : Fin α → Finset E ↦ As j)) hgrid
      rw [pi_map_eval, PMF.map_comp] at h1
      exact h1.symm
    have heq : coinGrid.toOuterMeasure (G_j j) =
        (subsample p A_x).toOuterMeasure {A_y | MotifP2 P A_y p (r + 1) k} := by
      rw [← hmap_j, PMF.toOuterMeasure_map_apply]
      rfl
    rw [heq]
    exact lem_well_behaved_p2 hp_half hp2
  have hsum_Ej :
      ∑ j : Fin α, (coinGrid.toOuterMeasure (E_j j)).toReal =
        ((pi fun _ : Fin α ↦ subsample p A_x).toOuterMeasure
          {As | ∃ j : Fin α, MotifP1 F S_x (As j)}).toReal := by
    rw [hgrid, PMF.toOuterMeasure_map_apply]
    have hunionE :
        decodeGrid ⁻¹' {As | ∃ j : Fin α, MotifP1 F S_x (As j)} = ⋃ j : Fin α, E_j j := by
      ext g
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_iUnion, E_j, MotifP1]
      constructor
      · rintro ⟨j, hj⟩
        cases hfind : (List.finRange α).find? (fun j' ↦ decide (F ∩ S_x ⊆ decodeGrid g j')) with
        | none =>
          have := List.find?_eq_none.mp hfind j (List.mem_finRange j)
          simp [hj] at this
        | some j₀ => exact ⟨j₀, rfl⟩
      · rintro ⟨j₀, hfind⟩
        exact ⟨j₀, of_decide_eq_true
          (List.find?_some (p := fun j' ↦ decide (F ∩ S_x ⊆ decodeGrid g j')) hfind)⟩
    rw [hunionE]
    have hpairE : Pairwise fun j₁ j₂ : Fin α ↦ Disjoint (E_j j₁) (E_j j₂) := by
      intro j₁ j₂ hne
      rw [Set.disjoint_left]
      intro g h1 h2
      exact hne (Option.some.inj (h1.symm.trans h2))
    have hsumE : coinGrid.toOuterMeasure (⋃ j : Fin α, E_j j) =
        ∑ j : Fin α, coinGrid.toOuterMeasure (E_j j) := by
      classical
      simp only [PMF.toOuterMeasure_apply, tsum_fintype]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro g _
      by_cases hg : ∃ j : Fin α, g ∈ E_j j
      · rcases hg with ⟨j, hj⟩
        rw [Set.indicator_of_mem (Set.mem_iUnion.mpr ⟨j, hj⟩), Finset.sum_eq_single j]
        · rw [Set.indicator_of_mem hj]
        · intro i _ hij
          rw [Set.indicator_of_notMem (fun hi ↦ Set.disjoint_left.mp (hpairE hij) hi hj)]
        · intro hni; exact absurd (Finset.mem_univ j) hni
      · have hnot : g ∉ ⋃ j : Fin α, E_j j := by simpa [Set.mem_iUnion] using hg
        rw [Set.indicator_of_notMem hnot, Finset.sum_eq_zero]
        intro j _
        rw [Set.indicator_of_notMem (fun hj ↦ hg ⟨j, hj⟩)]
    rw [hsumE, ENNReal.toReal_sum (fun _ _ ↦ toOuterMeasure_ne_top _ _)]
  calc (1 - Real.exp (-1)) * (1 / 4 : ℝ)
      ≤ (∑ j : Fin α, (coinGrid.toOuterMeasure (E_j j)).toReal) * (1 / 4 : ℝ) := by
        rw [hsum_Ej]
        exact mul_le_mul_of_nonneg_right (lem_well_behaved_p1 hFf hsub hαp) (by norm_num)
    _ = ∑ j : Fin α, (coinGrid.toOuterMeasure (E_j j)).toReal * (1 / 4 : ℝ) := Finset.sum_mul _ _ _
    _ ≤ ∑ j : Fin α, (coinGrid.toOuterMeasure (E_j j)).toReal *
          (coinGrid.toOuterMeasure (G_j j)).toReal :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (hGj j) ENNReal.toReal_nonneg

/-- **Lemma 5 (`lem:well-behaved`), Clause `(iii)`** (`main.tex:830-831`, `855-891`):
if `P ⊆ S_parent ⊆ E_G` (from `(P3)` at parent), `y` at remaining height `d ≤ h` satisfies
`(P1)` (`F ∩ S_parent ⊆ A_y`) and `(P2)` (`|P ∩ A_y| ≤ p ^ (h - d) * k`), where
`sel.select (E_G \ F) = some P`, `p ^ h = f / k`, `1 ≤ α * p ^ f`, `h ≥ 2`, then after
`motifRounds α f d h` independent rounds, `P ∈ P_y` (`(P3)`) holds with probability at least
`1 - 1 / h`. -/
theorem lem_well_behaved_p3 {E : Type*} [Fintype E] [DecidableEq E]
    {M : Finset (Finset E)} (sel : MotifSelector M)
    {α f h d k : ℕ} {p : I} (hf : 1 ≤ f) (hh : 2 ≤ h) (hd : d ≤ h)
    (hph : (p : ℝ) ^ h = (f : ℝ) / (k : ℝ))
    (hαp : (1 : ℝ) ≤ (α : ℝ) * (p : ℝ) ^ f)
    {E_G F S_parent A_y P : Finset E}
    (hFf : F.card ≤ f) (hSE : S_parent ⊆ E_G)
    (hP_sel : sel.select (E_G \ F) = some P) (hPS : P ⊆ S_parent)
    (hp1 : MotifP1 F S_parent A_y) (hp2 : MotifP2 P A_y p (h - d) k) :
    1 - 1 / (h : ℝ) ≤
      ((sampleMotifRounds sel p (motifRounds α f d h) d S_parent A_y).toOuterMeasure
        {P_y | MotifP3 P P_y}).toReal := by
  have hP_sound := sel.sound _ _ hP_sel
  have hPF : Disjoint P F := (Finset.subset_sdiff.mp hP_sound.2).2
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    by_contra hk0
    push Not at hk0
    have hk_eq0 : k = 0 := by
      have : (k : ℝ) ≤ 0 := hk0
      have : (k : ℕ) = 0 := by exact_mod_cast le_antisymm this (Nat.cast_nonneg k)
      exact this
    rw [hk_eq0, Nat.cast_zero, div_zero] at hph
    have hp0 : (p : ℝ) = 0 := by
      by_contra hne
      exact pow_ne_zero h hne hph
    have hpf0 : (p : ℝ) ^ f = 0 := by rw [hp0, zero_pow (by omega)]
    rw [hpf0, mul_zero] at hαp
    linarith
  have hf_pos : (0 : ℝ) < (f : ℝ) := by exact_mod_cast (by omega : 0 < f)
  have hp_pos : 0 < (p : ℝ) := by
    by_contra hle
    push Not at hle
    have hp0 : (p : ℝ) = 0 := le_antisymm hle p.2.1
    rw [hp0, zero_pow (by omega)] at hph
    exact (div_pos hf_pos hk_pos).ne' hph.symm
  -- Single-round success probability lower bound: `≥ (4 ^ f * α ^ d)⁻¹`.
  let q : I := roundProb p d
  have hround_prob :
      ((4 : ℝ) ^ f * (α : ℝ) ^ d)⁻¹ ≤
        ((subsample q A_y).toOuterMeasure
          {I_set | Disjoint (P ∩ A_y) I_set ∧ F ∩ S_parent ⊆ I_set}).toReal := by
    rw [subsample_toOuterMeasure]
    let coinDist : PMF (E → Bool) := pi fun e : E ↦ if e ∈ A_y then coin q else PMF.pure false
    let E₁ : Set (E → Bool) := {b | ∀ e ∈ P ∩ A_y, b e = false}
    let E₂ : Set (E → Bool) := {b | ∀ e ∈ F ∩ S_parent, b e = true}
    have hpre :
        (fun b : E → Bool ↦ Finset.univ.filter fun e ↦ b e = true) ⁻¹'
            {I_set | Disjoint (P ∩ A_y) I_set ∧ F ∩ S_parent ⊆ I_set} = E₁ ∩ E₂ := by
      ext b
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_inter_iff, E₁, E₂,
        Finset.disjoint_left, Finset.subset_iff, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨fun e he ↦ Bool.eq_false_iff.mpr (h1 he), h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨fun e he htrue ↦ by rw [h1 e he] at htrue; exact Bool.noConfusion htrue, h2⟩
    rw [hpre]
    have hdisj_sets :
        Disjoint ((P ∩ A_y : Finset E) : Set E) ((F ∩ S_parent : Finset E) : Set E) := by
      rw [Finset.disjoint_coe]
      exact (hPF.mono_left Finset.inter_subset_left).mono_right Finset.inter_subset_left
    have hind :
        coinDist.toOuterMeasure (E₁ ∩ E₂) =
          coinDist.toOuterMeasure E₁ * coinDist.toOuterMeasure E₂ :=
      toOuterMeasure_pi_inter_eq_mul _ hdisj_sets
        (fun b₁ b₂ h ↦ by
          simp only [E₁, Set.mem_ofPred_eq]
          exact propext ⟨fun h1 e he ↦ by rw [← h e he]; exact h1 e he,
            fun h2 e he ↦ by rw [h e he]; exact h2 e he⟩)
        (fun b₁ b₂ h ↦ by
          simp only [E₂, Set.mem_ofPred_eq]
          exact propext ⟨fun h1 e he ↦ by rw [← h e he]; exact h1 e he,
            fun h2 e he ↦ by rw [h e he]; exact h2 e he⟩)
    rw [hind, ENNReal.toReal_mul]
    -- Compute `P[E₁] = (1 - q) ^ |P ∩ A_y| ≥ (1 / 2) ^ f`.
    have hE1_eq : (coinDist.toOuterMeasure E₁).toReal = (1 - (q : ℝ)) ^ (P ∩ A_y).card := by
      have hset : E₁ =
          {b | ∀ e : E, b e ∈ if e ∈ P ∩ A_y then ({false} : Set Bool) else Set.univ} := by
        ext b
        simp only [E₁, Set.mem_ofPred_eq]
        constructor
        · intro h e
          by_cases he : e ∈ P ∩ A_y <;> simp [he, h]
        · intro h e he
          simpa [he] using h e
      rw [hset, toOuterMeasure_pi_forall, ENNReal.toReal_prod]
      have hprod :
          ∏ e : E, ((if e ∈ A_y then coin q else PMF.pure false).toOuterMeasure
              (if e ∈ P ∩ A_y then {false} else Set.univ)).toReal =
            ∏ _e ∈ P ∩ A_y, (1 - (q : ℝ)) := by
        rw [← Finset.prod_subset (Finset.subset_univ (P ∩ A_y))]
        · apply Finset.prod_congr rfl
          intro e he
          have heA : e ∈ A_y := (Finset.mem_inter.mp he).2
          simp only [he, heA, ↓reduceIte, PMF.toOuterMeasure_apply_singleton, coin_apply_toReal]
          simp
        · intro e _ he
          have huniv :
              (if e ∈ A_y then coin q else PMF.pure false).toOuterMeasure Set.univ = 1 := by
            rw [PMF.toOuterMeasure_apply]
            simp only [Set.mem_univ, Set.indicator_of_mem, PMF.tsum_coe]
          simp only [he, ↓reduceIte, huniv, ENNReal.toReal_one]
      rw [hprod, Finset.prod_const]
    -- Compute `P[E₂] = q ^ |F ∩ S_parent| ≥ (1 / 2) ^ f * (α ^ d)⁻¹`.
    have hE2_eq : (coinDist.toOuterMeasure E₂).toReal = (q : ℝ) ^ (F ∩ S_parent).card := by
      have hset : E₂ =
          {b | ∀ e : E, b e ∈ if e ∈ F ∩ S_parent then ({true} : Set Bool) else Set.univ} := by
        ext b
        simp only [E₂, Set.mem_ofPred_eq]
        constructor
        · intro h e
          by_cases he : e ∈ F ∩ S_parent <;> simp [he, h]
        · intro h e he
          simpa [he] using h e
      rw [hset, toOuterMeasure_pi_forall, ENNReal.toReal_prod]
      have hprod :
          ∏ e : E, ((if e ∈ A_y then coin q else PMF.pure false).toOuterMeasure
              (if e ∈ F ∩ S_parent then {true} else Set.univ)).toReal =
            ∏ _e ∈ F ∩ S_parent, (q : ℝ) := by
        rw [← Finset.prod_subset (Finset.subset_univ (F ∩ S_parent))]
        · apply Finset.prod_congr rfl
          intro e he
          have heA : e ∈ A_y := hp1 he
          simp only [he, heA, ↓reduceIte, PMF.toOuterMeasure_apply_singleton, coin_apply_toReal]
        · intro e _ he
          have huniv :
              (if e ∈ A_y then coin q else PMF.pure false).toOuterMeasure Set.univ = 1 := by
            rw [PMF.toOuterMeasure_apply]
            simp only [Set.mem_univ, Set.indicator_of_mem, PMF.tsum_coe]
          simp only [he, ↓reduceIte, huniv, ENNReal.toReal_one]
      rw [hprod, Finset.prod_const]
    rw [hE1_eq, hE2_eq]
    -- Bound 1: `(1 - q) ^ |P ∩ A_y| ≥ (1 / 2) ^ f`.
    have hE1_ge : (1 / 2 : ℝ) ^ f ≤ (1 - (q : ℝ)) ^ (P ∩ A_y).card := by
      let x : ℝ := (p : ℝ) ^ (h - d) * (k : ℝ)
      have hx_ge_f : (f : ℝ) ≤ x := by
        have hpow_ge : (p : ℝ) ^ h ≤ (p : ℝ) ^ (h - d) :=
          pow_le_pow_of_le_one p.2.1 p.2.2 (Nat.sub_le h d)
        calc (f : ℝ) = ((f : ℝ) / (k : ℝ)) * (k : ℝ) := by field_simp
          _ = (p : ℝ) ^ h * (k : ℝ) := by rw [hph]
          _ ≤ (p : ℝ) ^ (h - d) * (k : ℝ) := mul_le_mul_of_nonneg_right hpow_ge (le_of_lt hk_pos)
      have hq_eq : (q : ℝ) = (f : ℝ) / (2 * x) := by
        have hmul_pow : (p : ℝ) ^ d * (p : ℝ) ^ (h - d) = (p : ℝ) ^ h := by
          rw [← pow_add, Nat.add_sub_of_le hd]
        dsimp only [q, roundProb, x]
        have hne1 : (p : ℝ) ^ (h - d) ≠ 0 := (pow_pos hp_pos _).ne'
        have hne2 : (k : ℝ) ≠ 0 := hk_pos.ne'
        rw [div_eq_div_iff (by norm_num) (by positivity)]
        calc (p : ℝ) ^ d * (2 * ((p : ℝ) ^ (h - d) * (k : ℝ)))
            = 2 * (((p : ℝ) ^ d * (p : ℝ) ^ (h - d)) * (k : ℝ)) := by ring
          _ = 2 * ((p : ℝ) ^ h * (k : ℝ)) := by rw [hmul_pow]
          _ = 2 * (((f : ℝ) / (k : ℝ)) * (k : ℝ)) := by rw [hph]
          _ = (f : ℝ) * 2 := by field_simp
      have h1q_pos : 0 < 1 - (q : ℝ) := by
        have : (q : ℝ) ≤ 1 / 2 := by
          dsimp only [q, roundProb]
          have : (p : ℝ) ^ d ≤ 1 := pow_le_one₀ p.2.1 p.2.2
          linarith
        linarith
      have h1q_le1 : 1 - (q : ℝ) ≤ 1 := by linarith [q.2.1]
      calc (1 / 2 : ℝ) ^ f
          ≤ (1 - (f : ℝ) / (2 * x)) ^ x := half_pow_le_one_sub_div_rpow hf hx_ge_f
        _ = (1 - (q : ℝ)) ^ x := by rw [← hq_eq]
        _ ≤ (1 - (q : ℝ)) ^ ((P ∩ A_y).card : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge h1q_pos h1q_le1 hp2
        _ = (1 - (q : ℝ)) ^ (P ∩ A_y).card := Real.rpow_natCast _ _
    -- Bound 2: `q ^ |F ∩ S_parent| ≥ (1 / 2) ^ f * (α ^ d)⁻¹`.
    have hE2_ge : (1 / 2 : ℝ) ^ f * ((α : ℝ) ^ d)⁻¹ ≤ (q : ℝ) ^ (F ∩ S_parent).card := by
      have hcard : (F ∩ S_parent).card ≤ f :=
        (Finset.card_le_card Finset.inter_subset_left).trans hFf
      have hα_pos : (0 : ℝ) < (α : ℝ) := by
        by_contra h0
        push Not at h0
        have hα0 : (α : ℝ) = 0 := le_antisymm h0 (Nat.cast_nonneg α)
        rw [hα0, zero_mul] at hαp
        linarith
      have hinv_le : ((α : ℝ))⁻¹ ≤ (p : ℝ) ^ f := by
        rw [inv_le_iff_one_le_mul₀' hα_pos]
        exact hαp
      calc (1 / 2 : ℝ) ^ f * ((α : ℝ) ^ d)⁻¹
          = (1 / 2 : ℝ) ^ f * (((α : ℝ))⁻¹) ^ d := by rw [inv_pow]
        _ ≤ (1 / 2 : ℝ) ^ f * ((p : ℝ) ^ f) ^ d :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hinv_le d) (by positivity)
        _ = ((p : ℝ) ^ d / 2) ^ f := by
            rw [div_pow, ← pow_mul, mul_comm f d, pow_mul, div_pow, one_pow]
            ring
        _ = (q : ℝ) ^ f := rfl
        _ ≤ (q : ℝ) ^ (F ∩ S_parent).card := pow_le_pow_of_le_one q.2.1 q.2.2 hcard
    calc ((4 : ℝ) ^ f * (α : ℝ) ^ d)⁻¹
        = (1 / 2 : ℝ) ^ f * ((1 / 2 : ℝ) ^ f * ((α : ℝ) ^ d)⁻¹) := by
          have h4 : (4 : ℝ) = 2 * 2 := by norm_num
          rw [h4, mul_pow, mul_inv, mul_inv, one_div, inv_pow]
          ring
      _ ≤ (1 - (q : ℝ)) ^ (P ∩ A_y).card * (q : ℝ) ^ (F ∩ S_parent).card :=
          mul_le_mul hE1_ge hE2_ge (by positivity) (pow_nonneg (by linarith [q.2.2]) _)
  -- Now aggregate across `R = motifRounds α f d h` independent rounds.
  let R : ℕ := motifRounds α f d h
  let goodRound : Set (Finset E) :=
    {I_set | Disjoint (P ∩ A_y) I_set ∧ F ∩ S_parent ⊆ I_set}
  have hgood_implies :
      ∀ I_set : Finset E, I_set ∈ (subsample q A_y).support → I_set ∈ goodRound →
        sel.select (S_parent \ I_set) = some P := by
    intro I_set hsupp ⟨hdisj_PA, hFS_sub⟩
    have hIA : I_set ⊆ A_y := subset_of_mem_support_subsample hsupp
    have hsub1 : S_parent \ I_set ⊆ E_G \ F := by
      intro e he
      rw [Finset.mem_sdiff] at he ⊢
      refine ⟨hSE he.1, fun heF ↦ he.2 (hFS_sub (Finset.mem_inter.mpr ⟨heF, he.1⟩))⟩
    have hsub2 : P ⊆ S_parent \ I_set := by
      intro e heP
      rw [Finset.mem_sdiff]
      refine ⟨hPS heP, fun heI ↦ ?_⟩
      exact Finset.disjoint_left.mp hdisj_PA (Finset.mem_inter.mpr ⟨heP, hIA heI⟩) heI
    exact sel.inherit (E_G \ F) (S_parent \ I_set) P hP_sel hsub1 hsub2
  -- Complement bound: P[P ∉ P_y] ≤ P[∀ t, samples t ∉ goodRound] ≤ (1 - (4^f α^d)⁻¹)^R ≤ 1 / h.
  have hbad_le :
      ((sampleMotifRounds sel p R d S_parent A_y).toOuterMeasure {P_y | ¬ MotifP3 P P_y}).toReal ≤
        1 / (h : ℝ) := by
    unfold sampleMotifRounds
    rw [PMF.toOuterMeasure_map_apply]
    have hsub_bad :
        (iid (subsample q A_y) R).toOuterMeasure
            ((fun samples : Fin R → Finset E ↦ (Finset.univ : Finset (Fin R)).biUnion fun t ↦
              match sel.select (S_parent \ samples t) with | some Q => {Q} | none => ∅) ⁻¹'
                {P_y | ¬ MotifP3 P P_y}) ≤
          (iid (subsample q A_y) R).toOuterMeasure
            {samples | ∀ t : Fin R, samples t ∈ goodRoundᶜ} := by
      rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
      refine tsum_le_tsum fun samples ↦ ?_
      by_cases hsupp : samples ∈ (iid (subsample q A_y) R).support
      · by_cases hmem : samples ∈ ((fun samples : Fin R → Finset E ↦
            (Finset.univ : Finset (Fin R)).biUnion fun t ↦
              match sel.select (S_parent \ samples t) with | some Q => {Q} | none => ∅) ⁻¹'
                {P_y | ¬ MotifP3 P P_y})
        · have hall :
              samples ∈ {samples : Fin R → Finset E | ∀ t : Fin R, samples t ∈ goodRoundᶜ} := by
            intro t ht_good
            have ht_supp : samples t ∈ (subsample q A_y).support := by
              rw [PMF.mem_support_iff, iid_apply] at hsupp
              rw [PMF.mem_support_iff]
              intro h0
              exact hsupp (Finset.prod_eq_zero (Finset.mem_univ t) h0)
            have hsel := hgood_implies (samples t) ht_supp ht_good
            apply hmem
            simp only [MotifP3, Finset.mem_biUnion, Finset.mem_univ, true_and]
            exact ⟨t, by simp [hsel]⟩
          rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hall]
        · rw [Set.indicator_of_notMem hmem]
          exact bot_le
      · simp only [PMF.mem_support_iff, not_not] at hsupp
        simp [Set.indicator, hsupp]
    have hmono := ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) hsub_bad
    rw [toOuterMeasure_iid_forall, ENNReal.toReal_pow] at hmono
    have hcompl :
        ((subsample q A_y).toOuterMeasure goodRoundᶜ).toReal =
          1 - ((subsample q A_y).toOuterMeasure goodRound).toReal := by
      linarith [toOuterMeasure_toReal_add_compl (subsample q A_y) goodRound]
    rw [hcompl] at hmono
    have hle1 : ((subsample q A_y).toOuterMeasure goodRound).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top
        (toOuterMeasure_le_one (subsample q A_y) goodRound)
    have hpow_le :
        (1 - ((subsample q A_y).toOuterMeasure goodRound).toReal) ^ R ≤
          (1 - ((4 : ℝ) ^ f * (α : ℝ) ^ d)⁻¹) ^ R :=
      pow_le_pow_left₀ (by linarith) (by linarith) R
    have hR_ge : (4 : ℝ) ^ f * (α : ℝ) ^ d * Real.log (h : ℝ) ≤ (R : ℝ) := by
      have hle : ⌈(4 : ℝ) ^ f * (α : ℝ) ^ d * Real.log (h : ℝ)⌉₊ ≤ R :=
        le_max_right 1 _
      exact (Nat.le_ceil _).trans (by exact_mod_cast hle)
    have hα_pos : (0 : ℝ) < (α : ℝ) := by
      by_contra h0
      push Not at h0
      have hα0 : (α : ℝ) = 0 := le_antisymm h0 (Nat.cast_nonneg α)
      rw [hα0, zero_mul] at hαp
      linarith
    have hden_pos : 0 < (4 : ℝ) ^ f * (α : ℝ) ^ d := by positivity
    have hRmul : Real.log (h : ℝ) ≤ (R : ℝ) * ((4 : ℝ) ^ f * (α : ℝ) ^ d)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hden_pos]
      linarith
    have hexp := Real.one_sub_pow_le_exp (p := ((4 : ℝ) ^ f * (α : ℝ) ^ d)⁻¹)
      (c := Real.log (h : ℝ)) (R := R)
      (by
        have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ f := one_le_pow₀ (by norm_num)
        have hα1 : (1 : ℝ) ≤ (α : ℝ) := by
          have : 0 < α := by exact_mod_cast hα_pos
          exact_mod_cast (by omega : 1 ≤ α)
        have hαd : (1 : ℝ) ≤ (α : ℝ) ^ d := one_le_pow₀ hα1
        exact inv_le_one_of_one_le₀ (by nlinarith))
      hRmul
    have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
    have hexp_eq : Real.exp (-Real.log (h : ℝ)) = 1 / (h : ℝ) := by
      rw [Real.exp_neg, Real.exp_log hh_pos, one_div]
    rw [hexp_eq] at hexp
    exact (hmono.trans hpow_le).trans hexp
  have hadd := toOuterMeasure_toReal_add_compl
    (sampleMotifRounds sel p R d S_parent A_y) {P_y | MotifP3 P P_y}
  change _ ≤
    ((sampleMotifRounds sel p R d S_parent A_y).toOuterMeasure {P_y | MotifP3 P P_y}).toReal
  have hceq : ({P_y : Finset (Finset E) | MotifP3 P P_y})ᶜ = {P_y | ¬ MotifP3 P P_y} := rfl
  rw [hceq] at hadd
  linarith

/-! ### Induction across the tree (`main.tex:896-905`) -/

/-- Inductive lower bound across remaining height `d ≤ h`: starting from `(S_parent, A_y)`
satisfying `(P1)`, `(P2)`, and `P ⊆ S_parent ⊆ E_G`, `queryMotifTreeFound F` returns `true`
with probability at least `(1 - 1 / h) * ((1 - exp (-1)) * (1 / 4) * (1 - 1 / h)) ^ d`. -/
theorem sampleMotifTreeFrom_found_prob {E : Type*} [Fintype E] [DecidableEq E]
    {M : Finset (Finset E)} (sel : MotifSelector M)
    {α f h k : ℕ} {p : I} (hf : 1 ≤ f) (hh : 2 ≤ h) (hp_half : (p : ℝ) ≤ 1 / 2)
    (hph : (p : ℝ) ^ h = (f : ℝ) / (k : ℝ))
    (hαp : (1 : ℝ) ≤ (α : ℝ) * (p : ℝ) ^ f)
    {E_G F P : Finset E} (hFf : F.card ≤ f) (hP_sel : sel.select (E_G \ F) = some P) :
    ∀ {d : ℕ}, d ≤ h → ∀ {S_parent A_y : Finset E},
      S_parent ⊆ E_G → P ⊆ S_parent →
      MotifP1 F S_parent A_y → MotifP2 P A_y p (h - d) k →
      (1 - 1 / (h : ℝ)) * ((1 - Real.exp (-1)) * (1 / 4 : ℝ) * (1 - 1 / (h : ℝ))) ^ d ≤
        ((sampleMotifTreeFrom sel α f h p d S_parent A_y).toOuterMeasure
          {t | queryMotifTreeFound F t = true}).toReal := by
  have hP_sound := sel.sound _ _ hP_sel
  have hPF : Disjoint P F := (Finset.subset_sdiff.mp hP_sound.2).2
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
  have h1h_nn : 0 ≤ 1 - 1 / (h : ℝ) := by
    have : 1 / (h : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ h)) (le_of_lt hh_pos)
    linarith
  have h1e_nn : 0 ≤ 1 - Real.exp (-1) := by
    have : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    linarith
  intro d
  induction d with
  | zero =>
    intro hd S_parent A_y hSE hPS hp1 hp2
    simp only [pow_zero, mul_one, sampleMotifTreeFrom, PMF.toOuterMeasure_map_apply]
    have hsub : {P_y : Finset (Finset E) | MotifP3 P P_y} ⊆
        (fun P_y ↦ MotifTree.leaf (α := α) A_y (P_y.biUnion id) P_y) ⁻¹'
          {t | queryMotifTreeFound F t = true} := by
      intro P_y hPy
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, queryMotifTreeFound, decide_eq_true_eq]
      exact ⟨P, hPy, hPF⟩
    exact (lem_well_behaved_p3 sel hf hh hd hph hαp hFf hSE hP_sel hPS hp1 hp2).trans
      (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
        ((sampleMotifRounds sel p _ 0 S_parent A_y).toOuterMeasure.mono hsub))
  | succ d ih =>
    intro hd S_parent A_y hSE hPS hp1 hp2
    have hstep_base :
        ((1 - 1 / (h : ℝ)) *
          ((1 - Real.exp (-1)) * (1 / 4 : ℝ) * (1 - 1 / (h : ℝ))) ^ (d + 1)) =
        (1 - 1 / (h : ℝ)) *
          (((1 - Real.exp (-1)) * (1 / 4 : ℝ)) *
            ((1 - 1 / (h : ℝ)) *
              ((1 - Real.exp (-1)) * (1 / 4 : ℝ) * (1 - 1 / (h : ℝ))) ^ d)) := by
      rw [pow_succ']
      ring
    rw [hstep_base]
    simp only [sampleMotifTreeFrom]
    -- Step 1: bind over `P_y ← sampleMotifRounds ...`, conditioning on `P ∈ P_y` (prob ≥ 1 - 1/h).
    refine toOuterMeasure_bind_ge_mul (sampleMotifRounds sel p _ (d + 1) S_parent A_y) _
      {P_y | MotifP3 P P_y} _ (by positivity)
      (lem_well_behaved_p3 sel hf hh hd hph hαp hFf hSE hP_sel hPS hp1 hp2) ?_
    intro P_y hPy_supp hPy_mem
    let S_y := P_y.biUnion id
    have hSy_sub : S_y ⊆ S_parent :=
      (sampleMotifRounds_support sel p _ (d + 1) S_parent A_y hPy_supp).2.1
    have hSy_E : S_y ⊆ E_G := hSy_sub.trans hSE
    have hP_Sy : P ⊆ S_y := fun e he ↦ Finset.mem_biUnion.mpr ⟨P, hPy_mem, he⟩
    have hFSy_sub : F ∩ S_y ⊆ A_y :=
      (Finset.inter_subset_inter_left hSy_sub).trans hp1
    -- Rewrite the `map (.node ...)` in terms of `pi` of `(subsample p A_y).bind ...`.
    rw [PMF.toOuterMeasure_map_apply]
    -- Factor `pi (fun _ : Fin α ↦ (subsample p A_y).bind (sampleMotifTreeFrom ...))`
    -- via `pi_bind` into sampling `As` then independent subtrees.
    have hpi_factor :
        (pi fun _ : Fin α ↦
            (subsample p A_y).bind fun A_child ↦
              sampleMotifTreeFrom sel α f h p d S_y A_child) =
        (pi fun _ : Fin α ↦ subsample p A_y).bind fun As ↦
          pi fun j : Fin α ↦ sampleMotifTreeFrom sel α f h p d S_y (As j) :=
      pi_bind (fun _ : Fin α ↦ subsample p A_y)
        (fun _ A_child ↦ sampleMotifTreeFrom sel α f h p d S_y A_child)
    rw [hpi_factor]
    let preChild : Set (Fin α → Finset E) :=
      {As | ∃ j : Fin α,
        (List.finRange α).find? (fun j' ↦ decide (F ∩ S_y ⊆ As j')) = some j ∧
        MotifP2 P (As j) p (h - (d + 1) + 1) k}
    have hsub_depth : h - (d + 1) + 1 = h - d := by omega
    refine toOuterMeasure_bind_ge_mul (pi fun _ : Fin α ↦ subsample p A_y) _ preChild _
      (by positivity)
      (lem_well_behaved_p1_p2_indep hp_half hFf hFSy_sub hαp hp2 hPF) ?_
    intro As _ ⟨j, hj_find, hj_p2⟩
    rw [hsub_depth] at hj_p2
    have hj_p1 : MotifP1 F S_y (As j) := by
      change F ∩ S_y ⊆ As j
      exact of_decide_eq_true (List.find?_some (p := fun j' ↦ decide (F ∩ S_y ⊆ As j')) hj_find)
    -- Conditioned on `As`, every `cs` in the support of `pi (sampleMotifTreeFrom ... (As j'))`
    -- has `(cs j').rootA = As j'`, so `find?` picks `j` deterministically!
    have hsub_tree :
        (pi fun j' : Fin α ↦ sampleMotifTreeFrom sel α f h p d S_y (As j')).toOuterMeasure
            {cs | queryMotifTreeFound F (cs j) = true} ≤
          (pi fun j' : Fin α ↦ sampleMotifTreeFrom sel α f h p d S_y (As j')).toOuterMeasure
            ((MotifTree.node A_y S_y P_y) ⁻¹' {t | queryMotifTreeFound F t = true}) := by
      rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
      refine tsum_le_tsum fun cs ↦ ?_
      by_cases hcs_supp : cs ∈
          (pi fun j' : Fin α ↦ sampleMotifTreeFrom sel α f h p d S_y (As j')).support
      · have hrootA : ∀ j' : Fin α, (cs j').rootA = As j' := fun j' ↦
          sampleMotifTreeFrom_rootA_eq sel α f h p S_y (As j')
            ((mem_support_pi_iff _ cs).mp hcs_supp j')
        by_cases hmem : queryMotifTreeFound F (cs j) = true
        · have hpre_mem : cs ∈
              ((MotifTree.node A_y S_y P_y) ⁻¹' {t | queryMotifTreeFound F t = true}) := by
            simp only [Set.mem_preimage, Set.mem_ofPred_eq, queryMotifTreeFound]
            have hfind_eq :
                (List.finRange α).find? (fun j' ↦ decide (F ∩ S_y ⊆ (cs j').rootA)) = some j := by
              convert hj_find using 2
              rw [hrootA]
            rw [hfind_eq]
            exact hmem
          rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hpre_mem]
        · rw [Set.indicator_of_notMem hmem]
          exact bot_le
      · simp only [PMF.mem_support_iff, not_not] at hcs_supp
        simp [Set.indicator, hcs_supp]
    have hmarg :
        (pi fun j' : Fin α ↦ sampleMotifTreeFrom sel α f h p d S_y (As j')).toOuterMeasure
            {cs | queryMotifTreeFound F (cs j) = true} =
          (sampleMotifTreeFrom sel α f h p d S_y (As j)).toOuterMeasure
            {t | queryMotifTreeFound F t = true} := by
      have heval := pi_map_eval (fun j' : Fin α ↦ sampleMotifTreeFrom sel α f h p d S_y (As j')) j
      have h1 := congrArg (fun μ : PMF (MotifTree α E d) ↦
        μ.toOuterMeasure {t | queryMotifTreeFound F t = true}) heval
      rw [PMF.toOuterMeasure_map_apply] at h1
      exact h1
    have hrec := ih (Nat.le_of_succ_le hd) hSy_E hP_Sy hj_p1 hj_p2
    refine hrec.trans ?_
    rw [← hmarg]
    exact ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) hsub_tree

/-- Numerical inequality for `h ≥ 6` (`main.tex:903`):
`(1 - 1 / h) * ((1 - exp (-1)) * (1 / 4) * (1 - 1 / h)) ^ h ≥ (1 / 8) ^ h`. -/
theorem motif_single_tree_ge_eighth_pow {h : ℕ} (hh : 6 ≤ h) :
    (1 / 8 : ℝ) ^ h ≤
      (1 - 1 / (h : ℝ)) * ((1 - Real.exp (-1)) * (1 / 4 : ℝ) * (1 - 1 / (h : ℝ))) ^ h := by
  -- (1 - 1 / h) ^ (h + 1) ≥ (5 / 6) ^ 7 for h ≥ 6!
  have hmono_h : (5 / 6 : ℝ) ^ 7 ≤ (1 - 1 / (h : ℝ)) ^ (h + 1) := by
    have hstep1 : (5 / 6 : ℝ) ^ 6 ≤ (1 - 1 / (h : ℝ)) ^ h := by
      induction h, hh using Nat.le_induction with
      | base => norm_num
      | succ m hm ih => exact ih.trans (one_sub_inv_pow_mono (by omega))
    have hstep2 : (5 / 6 : ℝ) ≤ 1 - 1 / (h : ℝ) := by
      have h6 : (6 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
      have : 1 / (h : ℝ) ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) h6
      linarith
    calc (5 / 6 : ℝ) ^ 7 = (5 / 6 : ℝ) ^ 6 * (5 / 6 : ℝ) := by norm_num
      _ ≤ (1 - 1 / (h : ℝ)) ^ h * (1 - 1 / (h : ℝ)) :=
          mul_le_mul hstep1 hstep2 (by norm_num) (by positivity)
      _ = (1 - 1 / (h : ℝ)) ^ (h + 1) := (pow_succ _ _).symm
  -- 8 * ((1 - exp (-1)) / 4) = 2 * (1 - exp (-1)) ≥ 1.264
  have hbase : (126 / 100 : ℝ) ≤ 8 * ((1 - Real.exp (-1)) * (1 / 4 : ℝ)) := by
    have he_gt : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hinv_lt : Real.exp (-1) < 1 / 2.718 := by
      rw [Real.exp_neg, one_div]
      exact inv_strictAnti₀ (by norm_num) he_gt
    linarith
  have hprod_ge1 : (1 : ℝ) ≤ (8 * ((1 - Real.exp (-1)) * (1 / 4 : ℝ))) ^ h *
      (1 - 1 / (h : ℝ)) ^ (h + 1) := by
    have hpow6 : (126 / 100 : ℝ) ^ 6 ≤ (8 * ((1 - Real.exp (-1)) * (1 / 4 : ℝ))) ^ h := by
      calc (126 / 100 : ℝ) ^ 6
          ≤ (126 / 100 : ℝ) ^ h := pow_le_pow_right₀ (by norm_num) hh
        _ ≤ (8 * ((1 - Real.exp (-1)) * (1 / 4 : ℝ))) ^ h :=
            pow_le_pow_left₀ (by norm_num) hbase h
    have hnum : (1 : ℝ) ≤ (126 / 100 : ℝ) ^ 6 * (5 / 6 : ℝ) ^ 7 := by norm_num
    exact hnum.trans (mul_le_mul hpow6 hmono_h (by positivity) (by positivity))
  have hrewrite :
      (1 - 1 / (h : ℝ)) * ((1 - Real.exp (-1)) * (1 / 4 : ℝ) * (1 - 1 / (h : ℝ))) ^ h =
        (1 / 8 : ℝ) ^ h *
          ((8 * ((1 - Real.exp (-1)) * (1 / 4 : ℝ))) ^ h * (1 - 1 / (h : ℝ)) ^ (h + 1)) := by
    calc (1 - 1 / (h : ℝ)) * ((1 - Real.exp (-1)) * (1 / 4 : ℝ) * (1 - 1 / (h : ℝ))) ^ h
        = (1 - 1 / (h : ℝ)) *
            (((1 / 8 : ℝ) * (8 * ((1 - Real.exp (-1)) * (1 / 4 : ℝ)))) *
              (1 - 1 / (h : ℝ))) ^ h := by congr 1; ring_nf
      _ = (1 / 8 : ℝ) ^ h *
            ((8 * ((1 - Real.exp (-1)) * (1 / 4 : ℝ))) ^ h * (1 - 1 / (h : ℝ)) ^ (h + 1)) := by
          rw [mul_pow, mul_pow, pow_succ']
          ring
  rw [hrewrite]
  have := mul_le_mul_of_nonneg_left hprod_ge1 (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8) h)
  linarith

/-- **Finite-sample w.h.p. correctness of the general `k`-edge motif sensitivity oracle**
(`main.tex:893-905`): for any `n ≥ 2`, `1 ≤ f ≤ k` with `motifProb k f ≤ 1 / 2`, any
`k`-edge motif family `M` on `E_G ⊆ E` with `(|E| + 1) ^ f ≤ n ^ (3 * f)`, and any
high-probability exponent `c' ≥ 0`, setting `c = c' + 4` yields probability at least
`1 - n ^ (-c')` that simultaneously for all `F ⊆ E` (`|F| ≤ f`), `queryMotifForestFound F`
returns `true` iff `G - F` contains a motif in `M`. -/
theorem motifForest_whp_correct {E : Type*} [Fintype E] [DecidableEq E]
    {M : Finset (Finset E)} (sel : MotifSelector M) {E_G : Finset E}
    {n k f : ℕ} {c' : ℝ}
    (hn : 2 ≤ n) (hf : 1 ≤ f) (hfk : f ≤ k) (hc' : 0 ≤ c')
    (hM_sub : ∀ P ∈ M, P ⊆ E_G ∧ P.card = k)
    (hp_half : ((motifProb k f : I) : ℝ) ≤ 1 / 2)
    (hE_bound : (Fintype.card E + 1 : ℝ) ^ f ≤ (n : ℝ) ^ (3 * f)) :
    let c := c' + 4
    let K := motifNumTrees c n k f
    let α := motifAlpha k f
    let h := motifHeight k f
    let p := motifProb k f
    1 - (n : ℝ) ^ (-c') ≤
      ((sampleMotifForest sel K α f h p E_G).toOuterMeasure
        {forest | ∀ F : Finset E, F.card ≤ f →
          (queryMotifForestFound F forest = true ↔ ∃ P ∈ M, P ⊆ E_G \ F)}).toReal := by
  classical
  intro c K α h p
  let μ := sampleMotifForest sel K α f h p E_G
  let goodEvent : Set (Fin K → MotifTree α E h) :=
    {forest | ∀ F : Finset E, F.card ≤ f →
      (queryMotifForestFound F forest = true ↔ ∃ P ∈ M, P ⊆ E_G \ F)}
  suffices hbad : (μ.toOuterMeasure goodEventᶜ).toReal ≤ (n : ℝ) ^ (-c') by
    linarith [toOuterMeasure_toReal_add_compl μ goodEvent]
  let failures : Finset (Finset E) :=
    Finset.univ.filter fun F : Finset E ↦ F.card ≤ f ∧ ∃ P ∈ M, P ⊆ E_G \ F
  have hsub :
      μ.toOuterMeasure goodEventᶜ ≤
        μ.toOuterMeasure (⋃ F ∈ failures, {forest | queryMotifForestFound F forest = false}) := by
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
    refine tsum_le_tsum fun forest ↦ ?_
    by_cases hsupp : forest ∈ μ.support
    · by_cases hmem : forest ∈ goodEventᶜ
      · have hex : ∃ F ∈ failures, queryMotifForestFound F forest = false := by
          simp only [goodEvent, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hmem
          rcases hmem with ⟨F, hFf, hnotiff⟩
          cases hq : queryMotifForestFound F forest with
          | true =>
            exfalso
            have hexP := motifForest_no_false_positives sel K α f h p E_G F hsupp hq
            exact hnotiff ⟨fun _ ↦ hexP, fun _ ↦ hq⟩
          | false =>
            have hexP : ∃ P ∈ M, P ⊆ E_G \ F := by
              by_contra hno
              exact hnotiff ⟨fun h ↦ Bool.noConfusion (hq.symm.trans h),
                fun h ↦ absurd h hno⟩
            exact ⟨F, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hFf, hexP⟩, hq⟩
        rcases hex with ⟨F, hF, hq⟩
        rw [Set.indicator_of_mem hmem,
          Set.indicator_of_mem (Set.mem_iUnion₂.mpr ⟨F, hF, hq⟩)]
      · rw [Set.indicator_of_notMem hmem]; exact bot_le
    · simp only [PMF.mem_support_iff, not_not] at hsupp
      simp [Set.indicator, hsupp]
  have hmono := (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) hsub).trans
    (toOuterMeasure_biUnion_toReal_le μ failures _)
  -- Single-failure miss probability ≤ n ^ (-c * f).
  have hsingle : ∀ F ∈ failures,
      (μ.toOuterMeasure {forest | queryMotifForestFound F forest = false}).toReal ≤
        (n : ℝ) ^ (-(c * (f : ℝ))) := by
    intro F hF
    have ⟨hFf, hexP⟩ := (Finset.mem_filter.mp hF).2
    have hsome := sel.complete (E_G \ F) hexP
    obtain ⟨P, hPsel⟩ := Option.isSome_iff_exists.mp hsome
    have ⟨hPM, _⟩ := sel.sound _ _ hPsel
    have ⟨hPE, hPcard⟩ := hM_sub P hPM
    have hh6 : 6 ≤ h := le_max_left 6 _
    have hp1_root : MotifP1 F E_G E_G := Finset.inter_subset_right
    have hp2_root : MotifP2 P E_G p (h - h) k := by
      simp only [MotifP2, Nat.sub_self, pow_zero, one_mul]
      have : P ∩ E_G = P := Finset.inter_eq_left.mpr hPE
      rw [this, hPcard]
    have htree_ge : (1 / 8 : ℝ) ^ h ≤
        ((sampleMotifTreeFrom sel α f h p h E_G E_G).toOuterMeasure
          {t | queryMotifTreeFound F t = true}).toReal :=
      (motif_single_tree_ge_eighth_pow hh6).trans
        (sampleMotifTreeFrom_found_prob sel hf (by omega) hp_half
          (motifProb_pow_height hf hfk) (one_le_motifAlpha_mul_motifProb_pow hf hfk)
          hFf hPsel le_rfl (Finset.Subset.refl E_G) hPE hp1_root hp2_root)
    have hmiss_set :
        {forest : Fin K → MotifTree α E h | queryMotifForestFound F forest = false} =
          {forest | ∀ i : Fin K, forest i ∈ {t | queryMotifTreeFound F t = true}ᶜ} := by
      ext forest
      simp [queryMotifForestFound]
    rw [hmiss_set]
    unfold μ sampleMotifForest
    rw [toOuterMeasure_iid_forall, ENNReal.toReal_pow]
    have hcompl := toOuterMeasure_toReal_add_compl
      (sampleMotifTreeFrom sel α f h p h E_G E_G) {t | queryMotifTreeFound F t = true}
    have hle1 : ((sampleMotifTreeFrom sel α f h p h E_G E_G).toOuterMeasure
        {t | queryMotifTreeFound F t = true}).toReal ≤ 1 := by
      have h1 := ENNReal.toReal_mono ENNReal.one_ne_top
        (toOuterMeasure_le_one (sampleMotifTreeFrom sel α f h p h E_G E_G)
          {t | queryMotifTreeFound F t = true})
      simpa only [ENNReal.toReal_one] using h1
    have hbase : ((sampleMotifTreeFrom sel α f h p h E_G E_G).toOuterMeasure
        {t | queryMotifTreeFound F t = true}ᶜ).toReal ≤ 1 - (1 / 8 : ℝ) ^ h := by linarith
    have hpow_le :
        (((sampleMotifTreeFrom sel α f h p h E_G E_G).toOuterMeasure
          {t | queryMotifTreeFound F t = true}ᶜ).toReal) ^ K ≤
        (1 - (1 / 8 : ℝ) ^ h) ^ K :=
      pow_le_pow_left₀ ENNReal.toReal_nonneg hbase K
    have hK_ge : c * (8 : ℝ) ^ h * (f : ℝ) * Real.log (n : ℝ) ≤ (K : ℝ) := Nat.le_ceil _
    have hKmul : c * (f : ℝ) * Real.log (n : ℝ) ≤ (K : ℝ) * (1 / 8 : ℝ) ^ h := by
      have h8 : (8 : ℝ) ^ h * (1 / 8 : ℝ) ^ h = 1 := by
        rw [← mul_pow]; norm_num
      have h1 : c * (f : ℝ) * Real.log (n : ℝ) =
          (c * (8 : ℝ) ^ h * (f : ℝ) * Real.log (n : ℝ)) * (1 / 8 : ℝ) ^ h := by
        calc c * (f : ℝ) * Real.log (n : ℝ)
            = c * (f : ℝ) * Real.log (n : ℝ) * ((8 : ℝ) ^ h * (1 / 8 : ℝ) ^ h) := by
              rw [h8, mul_one]
          _ = _ := by ring
      rw [h1]
      exact mul_le_mul_of_nonneg_right hK_ge (by positivity)
    have hexp := Real.one_sub_pow_le_exp (p := (1 / 8 : ℝ) ^ h)
      (c := c * (f : ℝ) * Real.log (n : ℝ)) (R := K)
      (pow_le_one₀ (by norm_num) (by norm_num)) hKmul
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hrpow : Real.exp (-(c * (f : ℝ) * Real.log (n : ℝ))) = (n : ℝ) ^ (-(c * (f : ℝ))) := by
      rw [Real.rpow_def_of_pos hn_pos]; congr 1; ring
    rw [hrpow] at hexp
    exact hpow_le.trans hexp
  have hcard_fail : (failures.card : ℝ) ≤ (n : ℝ) ^ (3 * (f : ℝ)) := by
    have hsub_f : failures ⊆ Finset.univ.filter (fun F : Finset E ↦ F.card ≤ f) := by
      intro F hF
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hF).2.1⟩
    have hcard_nat : failures.card ≤ (Fintype.card E + 1) ^ f :=
      (Finset.card_le_card hsub_f).trans (card_subsets_le_pow f)
    have hcard_r : (failures.card : ℝ) ≤ (Fintype.card E + 1 : ℝ) ^ f := by exact_mod_cast hcard_nat
    calc (failures.card : ℝ)
        ≤ (Fintype.card E + 1 : ℝ) ^ f := hcard_r
      _ ≤ (n : ℝ) ^ (3 * f) := hE_bound
      _ = (n : ℝ) ^ (3 * (f : ℝ)) := by rw [← Real.rpow_natCast]; push_cast; rfl
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hsum_le :
      ∑ F ∈ failures, (μ.toOuterMeasure {forest | queryMotifForestFound F forest = false}).toReal ≤
        (failures.card : ℝ) * (n : ℝ) ^ (-(c * (f : ℝ))) := by
    calc ∑ F ∈ failures,
            (μ.toOuterMeasure {forest | queryMotifForestFound F forest = false}).toReal
        ≤ ∑ _F ∈ failures, (n : ℝ) ^ (-(c * (f : ℝ))) := Finset.sum_le_sum hsingle
      _ = (failures.card : ℝ) * (n : ℝ) ^ (-(c * (f : ℝ))) := by simp [Finset.sum_const]
  refine hmono.trans (hsum_le.trans ?_)
  have hf1 : (1 : ℝ) ≤ (f : ℝ) := by exact_mod_cast hf
  calc (failures.card : ℝ) * (n : ℝ) ^ (-(c * (f : ℝ)))
      ≤ (n : ℝ) ^ (3 * (f : ℝ)) * (n : ℝ) ^ (-(c * (f : ℝ))) :=
        mul_le_mul_of_nonneg_right hcard_fail (Real.rpow_nonneg (le_of_lt hn_pos) _)
    _ = (n : ℝ) ^ (3 * (f : ℝ) + -(c * (f : ℝ))) := (Real.rpow_add hn_pos _ _).symm
    _ ≤ (n : ℝ) ^ (-c') :=
        Real.rpow_le_rpow_of_exponent_le hn_ge1 (by dsimp only [c]; nlinarith)

end Papers.arxiv_2412_17776

end
