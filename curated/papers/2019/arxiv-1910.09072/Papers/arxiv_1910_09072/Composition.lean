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
import Papers.arxiv_1910_09072.TokenFlow
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Composition of MSO ω-String Transducers (Courcelle's Fundamental Property)

This module proves that regular relations (`ω-NMSOT`) and regular functions (`ω-DMSOT`) over
finite alphabets are closed under relational composition (`main.tex`, Section 3.2):

## Main definitions

* `OmegaNMSOT.isOmegaChainFormula`: MSO formula asserting that the output graph defined by `T₁`
  on `(w, V₁)` is uniquely labeled and isomorphic to the ω-chain `(ℕ, succ)`.
* `OmegaNMSOT.pullback`: Courcelle's syntactic backward translation of an MSO formula over the
  output alphabet `B` into an MSO formula over the input alphabet `A`.
* `OmegaNMSOT.comp` and `OmegaDMSOT.comp`: explicit composition of two MSO ω-string transducers.

## Main results

* `OmegaNMSOT.comp_rel` and `IsRegularRelation.comp`: regular relations are closed under
  composition.
* `OmegaDMSOT.comp_rel` and `IsRegularFunction.comp`: regular functions are closed under
  composition.
-/

public section

open Set Cslib

namespace Papers.arxiv_1910_09072

universe u

section CourcellePullback

variable {A B : Type u}

/-! ### Active-Node and ω-Chain Formulas for an `ω-NMSOT` -/

/-- Unary MSO formula asserting that copy `c` at position `x` is active in `T`. -/
noncomputable def OmegaNMSOT.activeFormula [Fintype B] (T : OmegaNMSOT A B)
    (c : Fin T.copyCount) : OmegaMSOFormula A 1 T.paramCount :=
  .disjList ((Finset.univ : Finset B).toList.map fun b => T.node c b)

theorem realize_activeFormula [Fintype B] (T : OmegaNMSOT A B)
    (c : Fin T.copyCount) (w : ωSequence A) (t : ℕ) (V : Fin T.paramCount → Set ℕ) :
    (T.activeFormula c).Realize w ![t] V ↔ (c, t) ∈ T.ActiveNodes w V := by
  simp only [OmegaNMSOT.activeFormula, OmegaMSOFormula.realize_disjList, List.mem_map,
    Finset.mem_toList, Finset.mem_univ, true_and, OmegaNMSOT.mem_activeNodes]
  constructor
  · rintro ⟨_, ⟨b, rfl⟩, h⟩; exact ⟨b, h⟩
  · rintro ⟨b, h⟩; exact ⟨_, ⟨b, rfl⟩, h⟩

/-- Binary MSO formula asserting an active edge from `(c₁, v 0)` to `(c₂, v 1)` in `T`. -/
noncomputable def OmegaNMSOT.activeEdgeFormula [Fintype B] (T : OmegaNMSOT A B)
    (c₁ c₂ : Fin T.copyCount) : OmegaMSOFormula A 2 T.paramCount :=
  .and (.and ((T.activeFormula c₁).reindex ![0] id) ((T.activeFormula c₂).reindex ![1] id))
    (T.edge c₁ c₂)

private theorem realize_activeEdgeFormula [Fintype B] (T : OmegaNMSOT A B)
    (c₁ c₂ : Fin T.copyCount) (w : ωSequence A) (t₁ t₂ : ℕ) (V : Fin T.paramCount → Set ℕ) :
    (T.activeEdgeFormula c₁ c₂).Realize w ![t₁, t₂] V ↔
      (c₁, t₁) ∈ T.ActiveNodes w V ∧ (c₂, t₂) ∈ T.ActiveNodes w V ∧
        (T.edge c₁ c₂).Realize w ![t₁, t₂] V := by
  simp only [OmegaNMSOT.activeEdgeFormula, OmegaMSOFormula.realize_and,
    OmegaMSOFormula.realize_reindex]
  have h0 : ![t₁, t₂] ∘ ![0] = ![t₁] := by ext i; fin_cases i; rfl
  have h1 : ![t₁, t₂] ∘ ![1] = ![t₂] := by ext i; fin_cases i; rfl
  have hid : V ∘ id = V := rfl
  rw [h0, h1, hid, realize_activeFormula, realize_activeFormula]
  tauto

/-- MSO formula asserting that `(c, v 0)` is a root of the active output graph of `T` (active and
with no incoming active edges). -/
noncomputable def OmegaNMSOT.isRootFormula [Fintype B] (T : OmegaNMSOT A B)
    (c : Fin T.copyCount) : OmegaMSOFormula A 1 T.paramCount :=
  .and (T.activeFormula c)
    (.all (.conjList ((List.finRange T.copyCount).map fun c' =>
      OmegaMSOFormula.not ((T.activeEdgeFormula c' c).reindex ![1, 0] id))))

theorem realize_isRootFormula [Fintype B] (T : OmegaNMSOT A B)
    (c : Fin T.copyCount) (w : ωSequence A) (t : ℕ) (V : Fin T.paramCount → Set ℕ) :
    (T.isRootFormula c).Realize w ![t] V ↔
      (c, t) ∈ T.ActiveNodes w V ∧
        ∀ (c' : Fin T.copyCount) (t' : ℕ),
          (c', t') ∈ T.ActiveNodes w V → ¬ (T.edge c' c).Realize w ![t', t] V := by
  simp only [OmegaNMSOT.isRootFormula, OmegaMSOFormula.realize_and, realize_activeFormula,
    OmegaMSOFormula.realize_all, OmegaMSOFormula.realize_conjList, List.mem_map,
    List.mem_finRange, true_and]
  refine and_congr_right fun hact => ?_
  constructor
  · intro h c' t' hact' hedge
    have hnot := h t' _ ⟨c', rfl⟩
    simp only [OmegaMSOFormula.realize_not, OmegaMSOFormula.realize_reindex] at hnot
    have hv : Fin.snoc ![t] t' ∘ ![1, 0] = ![t', t] := by ext i; fin_cases i <;> simp
    rw [hv, show V ∘ id = V from rfl, realize_activeEdgeFormula] at hnot
    exact hnot ⟨hact', hact, hedge⟩
  · rintro h t' _ ⟨c', rfl⟩
    simp only [OmegaMSOFormula.realize_not, OmegaMSOFormula.realize_reindex]
    have hv : Fin.snoc ![t] t' ∘ ![1, 0] = ![t', t] := by ext i; fin_cases i <;> simp
    rw [hv, show V ∘ id = V from rfl, realize_activeEdgeFormula]
    rintro ⟨hact', _, hedge⟩
    exact h c' t' hact' hedge

/-- Helper equality formula on two nodes `(c₁, x)` and `(c₂, y)` of the copy-expanded graph. -/
private def nodeEqFormula {N m k : ℕ} (c₁ c₂ : Fin N) (x y : Fin m) : OmegaMSOFormula A m k :=
  if c₁ = c₂ then .eq x y else .bot

private theorem realize_nodeEqFormula {N m k : ℕ} (c₁ c₂ : Fin N) (x y : Fin m)
    (w : ωSequence A) (v : Fin m → ℕ) (V : Fin k → Set ℕ) :
    (nodeEqFormula c₁ c₂ x y : OmegaMSOFormula A m k).Realize w v V ↔
      (c₁, v x) = (c₂, v y) := by
  unfold nodeEqFormula
  split_ifs with hc
  · simp [hc]
  · simp [hc]

/-- MSO formula asserting that the output graph defined by `T` on `(w, V)` has unique node labels
and is isomorphic to `(ℕ, succ)`. -/
noncomputable def OmegaNMSOT.isOmegaChainFormula [Fintype B] (T : OmegaNMSOT A B) :
    OmegaMSOFormula A 0 T.paramCount :=
  let _ := Classical.propDecidable
  let N := T.copyCount
  let P := T.paramCount
  let uniqLabel : OmegaMSOFormula A 0 P :=
    .all (.conjList ((List.finRange N).flatMap fun c =>
      (Finset.univ : Finset (B × B)).toList.filterMap fun ⟨b₁, b₂⟩ =>
        if b₁ ≠ b₂ then some (OmegaMSOFormula.not (.and (T.node c b₁) (T.node c b₂)))
        else none))
  let hasRoot : OmegaMSOFormula A 0 P :=
    .ex (.disjList ((List.finRange N).map fun c => T.isRootFormula c))
  let uniqRoot : OmegaMSOFormula A 0 P :=
    .all (.all (.conjList ((List.finRange N).flatMap fun c₁ =>
      (List.finRange N).map fun c₂ =>
        .imp (.and ((T.isRootFormula c₁).reindex ![0] id) ((T.isRootFormula c₂).reindex ![1] id))
          (nodeEqFormula c₁ c₂ 0 1))))
  let inDegLe1 : OmegaMSOFormula A 0 P :=
    .all (.all (.all (.conjList ((List.finRange N).flatMap fun c₁ =>
      (List.finRange N).flatMap fun c₂ =>
        (List.finRange N).map fun c =>
          .imp (.and ((T.activeEdgeFormula c₁ c).reindex ![0, 2] id)
              ((T.activeEdgeFormula c₂ c).reindex ![1, 2] id))
            (nodeEqFormula c₁ c₂ 0 1)))))
  let outDegGe1 : OmegaMSOFormula A 0 P :=
    .all (.conjList ((List.finRange N).map fun c₁ =>
      .imp (T.activeFormula c₁)
        (.ex (.disjList ((List.finRange N).map fun c₂ => T.activeEdgeFormula c₁ c₂)))))
  let outDegLe1 : OmegaMSOFormula A 0 P :=
    .all (.all (.all (.conjList ((List.finRange N).flatMap fun c =>
      (List.finRange N).flatMap fun c₁ =>
        (List.finRange N).map fun c₂ =>
          .imp (.and ((T.activeEdgeFormula c c₁).reindex ![0, 1] id)
              ((T.activeEdgeFormula c c₂).reindex ![0, 2] id))
            (nodeEqFormula c₁ c₂ 1 2)))))
  let closedBody : OmegaMSOFormula A 0 (P + N) :=
    let rootInZ : OmegaMSOFormula A 0 (P + N) :=
      .all (.conjList ((List.finRange N).map fun c =>
        .imp ((T.isRootFormula c).reindex id (Fin.castAdd N)) (.mem 0 (Fin.natAdd P c))))
    let edgeClosed : OmegaMSOFormula A 0 (P + N) :=
      .all (.all (.conjList ((List.finRange N).flatMap fun c₁ =>
        (List.finRange N).map fun c₂ =>
          .imp (.and (.mem 0 (Fin.natAdd P c₁))
              ((T.activeEdgeFormula c₁ c₂).reindex id (Fin.castAdd N)))
            (.mem 1 (Fin.natAdd P c₂)))))
    let allInZ : OmegaMSOFormula A 0 (P + N) :=
      .all (.conjList ((List.finRange N).map fun c =>
        .imp ((T.activeFormula c).reindex id (Fin.castAdd N)) (.mem 0 (Fin.natAdd P c))))
    .and rootInZ (.and edgeClosed (OmegaMSOFormula.not allInZ))
  let connected : OmegaMSOFormula A 0 P := OmegaMSOFormula.not (exSetN N closedBody)
  .and uniqLabel (.and hasRoot (.and uniqRoot (.and inDegLe1 (.and outDegGe1
    (.and outDegLe1 connected)))))

theorem realize_isOmegaChainFormula [Fintype B] (T : OmegaNMSOT A B)
    (w : ωSequence A) (V : Fin T.paramCount → Set ℕ) :
    T.isOmegaChainFormula.Realize w Fin.elim0 V ↔
      (∀ (c : Fin T.copyCount) (t : ℕ) (b₁ b₂ : B),
        (T.node c b₁).Realize w ![t] V → (T.node c b₂).Realize w ![t] V → b₁ = b₂) ∧
      ∃ e : ℕ ≃ T.ActiveNodes w V,
        ∀ j₁ j₂ : ℕ,
          (T.edge (e j₁).1.1 (e j₂).1.1).Realize w ![(e j₁).1.2, (e j₂).1.2] V ↔ j₂ = j₁ + 1 := by
  classical
  let N := T.copyCount
  let P := T.paramCount
  have hsn1 : ∀ a : ℕ, Fin.snoc (α := fun _ => ℕ) Fin.elim0 a = ![a] := fun a => by
    ext i; fin_cases i; simp [Fin.snoc]
  have hsn2 : ∀ a b : ℕ,
      Fin.snoc (α := fun _ => ℕ) (Fin.snoc (α := fun _ => ℕ) Fin.elim0 a) b = ![a, b] :=
    fun a b => by ext i; fin_cases i <;> simp [Fin.snoc]
  have hsn3_01 : ∀ a b c : ℕ,
      Fin.snoc (α := fun _ => ℕ)
        (Fin.snoc (α := fun _ => ℕ) (Fin.snoc (α := fun _ => ℕ) Fin.elim0 a) b) c ∘ ![0, 1] =
        ![a, b] :=
    fun a b c => by ext i; fin_cases i <;> simp [Fin.snoc]
  have hsn3_02 : ∀ a b c : ℕ,
      Fin.snoc (α := fun _ => ℕ)
        (Fin.snoc (α := fun _ => ℕ) (Fin.snoc (α := fun _ => ℕ) Fin.elim0 a) b) c ∘ ![0, 2] =
        ![a, c] :=
    fun a b c => by ext i; fin_cases i <;> simp [Fin.snoc]
  have hsn3_12 : ∀ a b c : ℕ,
      Fin.snoc (α := fun _ => ℕ)
        (Fin.snoc (α := fun _ => ℕ) (Fin.snoc (α := fun _ => ℕ) Fin.elim0 a) b) c ∘ ![1, 2] =
        ![b, c] :=
    fun a b c => by ext i; fin_cases i <;> simp [Fin.snoc]
  have hsn3_v : ∀ a b c : ℕ,
      Fin.snoc (α := fun _ => ℕ)
        (Fin.snoc (α := fun _ => ℕ) (Fin.snoc (α := fun _ => ℕ) Fin.elim0 a) b) c (0 : Fin 3) =
          a ∧
      Fin.snoc (α := fun _ => ℕ)
        (Fin.snoc (α := fun _ => ℕ) (Fin.snoc (α := fun _ => ℕ) Fin.elim0 a) b) c (1 : Fin 3) =
          b ∧
      Fin.snoc (α := fun _ => ℕ)
        (Fin.snoc (α := fun _ => ℕ) (Fin.snoc (α := fun _ => ℕ) Fin.elim0 a) b) c (2 : Fin 3) =
          c :=
    fun _ _ _ => ⟨by simp [Fin.snoc], by simp [Fin.snoc], by simp [Fin.snoc]⟩
  have hcastAdd : ∀ Z : Fin T.copyCount → Set ℕ,
      Fin.append V Z ∘ Fin.castAdd T.copyCount = V := fun Z => by
    funext i; exact Fin.append_left V Z i
  have hsn12 : ∀ a b : ℕ, Fin.snoc (α := fun _ => ℕ) ![a] b = ![a, b] := fun a b => by
    ext i; fin_cases i <;> simp
  simp only [OmegaNMSOT.isOmegaChainFormula, OmegaMSOFormula.realize_and]
  constructor
  · rintro ⟨huniq, hhasR, huniqR, hin1, hout1, houtU, hconn⟩
    -- 1. Unique labels
    have huniqL : ∀ (c : Fin N) (t : ℕ) (b₁ b₂ : B),
        (T.node c b₁).Realize w ![t] V → (T.node c b₂).Realize w ![t] V → b₁ = b₂ := by
      intro c t b₁ b₂ h1 h2
      by_contra hne
      simp only [OmegaMSOFormula.realize_all, OmegaMSOFormula.realize_conjList, List.mem_flatMap,
        List.mem_finRange, true_and, List.mem_filterMap, Finset.mem_toList,
        Finset.mem_univ] at huniq
      have hf := huniq t (OmegaMSOFormula.not (.and (T.node c b₁) (T.node c b₂)))
        ⟨c, (b₁, b₂), by simp [hne]⟩
      rw [hsn1] at hf
      exact hf ⟨h1, h2⟩
    -- 2. Root existence
    simp only [OmegaMSOFormula.realize_ex, OmegaMSOFormula.realize_disjList, List.mem_map,
      List.mem_finRange, true_and] at hhasR
    rcases hhasR with ⟨t₀, _, ⟨c₀, rfl⟩, hroot0⟩
    rw [hsn1, realize_isRootFormula] at hroot0
    -- 3. Root uniqueness
    have hrootU : ∀ (c : Fin N) (t : ℕ),
        (T.isRootFormula c).Realize w ![t] V → (c, t) = (c₀, t₀) := by
      intro c t hr
      simp only [OmegaMSOFormula.realize_all, OmegaMSOFormula.realize_conjList, List.mem_flatMap,
        List.mem_map, List.mem_finRange, true_and] at huniqR
      have hf := huniqR t t₀ _ ⟨c, c₀, rfl⟩
      simp only [OmegaMSOFormula.realize_imp, OmegaMSOFormula.realize_and,
        OmegaMSOFormula.realize_reindex, realize_nodeEqFormula, hsn2] at hf
      have h0 : ![t, t₀] ∘ ![0] = ![t] := by ext i; fin_cases i; rfl
      have h1 : ![t, t₀] ∘ ![1] = ![t₀] := by ext i; fin_cases i; rfl
      rw [h0, h1, show V ∘ id = V from rfl] at hf
      exact hf ⟨hr, (realize_isRootFormula T c₀ w t₀ V).mpr hroot0⟩
    -- 4. In-degree ≤ 1
    have hinLe : ∀ {c₁ c₂ c : Fin N} {t₁ t₂ t : ℕ},
        (c₁, t₁) ∈ T.ActiveNodes w V → (c₂, t₂) ∈ T.ActiveNodes w V → (c, t) ∈ T.ActiveNodes w V →
        (T.edge c₁ c).Realize w ![t₁, t] V → (T.edge c₂ c).Realize w ![t₂, t] V →
        (c₁, t₁) = (c₂, t₂) := by
      intro c₁ c₂ c t₁ t₂ t ha1 ha2 ha he1 he2
      simp only [OmegaMSOFormula.realize_all, OmegaMSOFormula.realize_conjList, List.mem_flatMap,
        List.mem_map, List.mem_finRange, true_and] at hin1
      have hf := hin1 t₁ t₂ t _ ⟨c₁, c₂, c, rfl⟩
      simp only [OmegaMSOFormula.realize_imp, OmegaMSOFormula.realize_and,
        OmegaMSOFormula.realize_reindex, realize_nodeEqFormula, hsn3_02, hsn3_12,
        (hsn3_v t₁ t₂ t).1, (hsn3_v t₁ t₂ t).2.1] at hf
      rw [show V ∘ id = V from rfl, realize_activeEdgeFormula, realize_activeEdgeFormula] at hf
      exact hf ⟨⟨ha1, ha, he1⟩, ⟨ha2, ha, he2⟩⟩
    -- 5. Out-degree ≥ 1 and ≤ 1
    have houtEx : ∀ (p : T.ActiveNodes w V),
        ∃ q : T.ActiveNodes w V, (T.edge p.1.1 q.1.1).Realize w ![p.1.2, q.1.2] V := by
      rintro ⟨⟨c₁, t₁⟩, ha1⟩
      simp only [OmegaMSOFormula.realize_all, OmegaMSOFormula.realize_conjList, List.mem_map,
        List.mem_finRange, true_and] at hout1
      have hf := hout1 t₁ _ ⟨c₁, rfl⟩
      simp only [OmegaMSOFormula.realize_imp, OmegaMSOFormula.realize_ex,
        OmegaMSOFormula.realize_disjList, List.mem_map, List.mem_finRange, true_and, hsn1,
        realize_activeFormula] at hf
      rcases hf ha1 with ⟨t₂, _, ⟨c₂, rfl⟩, hedge⟩
      rw [hsn12, realize_activeEdgeFormula] at hedge
      exact ⟨⟨(c₂, t₂), hedge.2.1⟩, hedge.2.2⟩
    have houtLe : ∀ {c c₁ c₂ : Fin N} {t t₁ t₂ : ℕ},
        (c, t) ∈ T.ActiveNodes w V → (c₁, t₁) ∈ T.ActiveNodes w V → (c₂, t₂) ∈ T.ActiveNodes w V →
        (T.edge c c₁).Realize w ![t, t₁] V → (T.edge c c₂).Realize w ![t, t₂] V →
        (c₁, t₁) = (c₂, t₂) := by
      intro c c₁ c₂ t t₁ t₂ ha ha1 ha2 he1 he2
      simp only [OmegaMSOFormula.realize_all, OmegaMSOFormula.realize_conjList, List.mem_flatMap,
        List.mem_map, List.mem_finRange, true_and] at houtU
      have hf := houtU t t₁ t₂ _ ⟨c, c₁, c₂, rfl⟩
      simp only [OmegaMSOFormula.realize_imp, OmegaMSOFormula.realize_and,
        OmegaMSOFormula.realize_reindex, realize_nodeEqFormula, hsn3_01, hsn3_02,
        (hsn3_v t t₁ t₂).2.1, (hsn3_v t t₁ t₂).2.2] at hf
      rw [show V ∘ id = V from rfl, realize_activeEdgeFormula, realize_activeEdgeFormula] at hf
      exact hf ⟨⟨ha, ha1, he1⟩, ⟨ha, ha2, he2⟩⟩
    -- 6. Connectedness induction principle
    have hInd : ∀ Z : Fin N → Set ℕ,
        t₀ ∈ Z c₀ →
        (∀ (p q : T.ActiveNodes w V), p.1.2 ∈ Z p.1.1 →
          (T.edge p.1.1 q.1.1).Realize w ![p.1.2, q.1.2] V → q.1.2 ∈ Z q.1.1) →
        ∀ p : T.ActiveNodes w V, p.1.2 ∈ Z p.1.1 := by
      intro Z hz0 hcl
      by_contra hnot
      push Not at hnot
      simp only [OmegaMSOFormula.realize_not, realize_exSetN] at hconn
      apply hconn
      refine ⟨Z, ?_⟩
      simp only [OmegaMSOFormula.realize_and, OmegaMSOFormula.realize_not]
      refine ⟨?_, ?_, ?_⟩
      · simp only [OmegaMSOFormula.realize_all, OmegaMSOFormula.realize_conjList, List.mem_map,
          List.mem_finRange, true_and]
        rintro t _ ⟨c, rfl⟩
        simp only [OmegaMSOFormula.realize_imp, OmegaMSOFormula.realize_reindex,
          OmegaMSOFormula.realize_mem, hsn1, hcastAdd, Fin.append_right]
        intro hr
        have heq := hrootU c t hr
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact hz0
      · simp only [OmegaMSOFormula.realize_all, OmegaMSOFormula.realize_conjList, List.mem_flatMap,
          List.mem_map, List.mem_finRange, true_and]
        rintro t₁ t₂ _ ⟨c₁, c₂, rfl⟩
        simp only [OmegaMSOFormula.realize_imp, OmegaMSOFormula.realize_and,
          OmegaMSOFormula.realize_mem, OmegaMSOFormula.realize_reindex, Function.comp_id,
          hsn2, hcastAdd, Fin.append_right, realize_activeEdgeFormula]
        rintro ⟨hm1, ha1, ha2, hedge⟩
        exact hcl ⟨(c₁, t₁), ha1⟩ ⟨(c₂, t₂), ha2⟩ hm1 hedge
      · simp only [OmegaMSOFormula.realize_all, OmegaMSOFormula.realize_conjList, List.mem_map,
          List.mem_finRange, true_and]
        intro hall
        rcases hnot with ⟨⟨⟨c, t⟩, hact⟩, hnmem⟩
        have hf := hall t _ ⟨c, rfl⟩
        simp only [OmegaMSOFormula.realize_imp, OmegaMSOFormula.realize_reindex, Function.comp_id,
          OmegaMSOFormula.realize_mem, hsn1, hcastAdd, Fin.append_right,
          realize_activeFormula] at hf
        exact hnmem (hf hact)
    -- Build the bijection `f : ℕ → ActiveNodes` from root `r₀` via unique successor `succNode`.
    let r₀ : T.ActiveNodes w V := ⟨(c₀, t₀), hroot0.1⟩
    let succNode : T.ActiveNodes w V → T.ActiveNodes w V :=
      fun p => Classical.choose (houtEx p)
    have hsucc_edge : ∀ p : T.ActiveNodes w V,
        (T.edge p.1.1 (succNode p).1.1).Realize w ![p.1.2, (succNode p).1.2] V :=
      fun p => Classical.choose_spec (houtEx p)
    let f : ℕ → T.ActiveNodes w V := Nat.rec r₀ (fun _ p => succNode p)
    have hf_edge : ∀ n : ℕ,
        (T.edge (f n).1.1 (f (n + 1)).1.1).Realize w ![(f n).1.2, (f (n + 1)).1.2] V :=
      fun n => hsucc_edge (f n)
    have hf_inj : Function.Injective f := by
      intro j₁
      induction j₁ with
      | zero =>
        intro j₂ heq
        cases j₂ with
        | zero => rfl
        | succ k =>
          have hedge := hf_edge k
          rw [← heq] at hedge
          exact absurd hedge (hroot0.2 (f k).1.1 (f k).1.2 (f k).2)
      | succ k₁ ih =>
        intro j₂ heq
        cases j₂ with
        | zero =>
          have hedge := hf_edge k₁
          rw [heq] at hedge
          exact absurd hedge (hroot0.2 (f k₁).1.1 (f k₁).1.2 (f k₁).2)
        | succ k₂ =>
          have h1 := hf_edge k₁
          have h2 := hf_edge k₂
          rw [← heq] at h2
          have hpair := hinLe (f k₁).2 (f k₂).2 (f (k₁ + 1)).2 h1 h2
          have hfk : f k₁ = f k₂ := Subtype.ext hpair
          exact congrArg Nat.succ (ih hfk)
    have hf_surj : Function.Surjective f := by
      let Z : Fin N → Set ℕ := fun c => { t | ∃ n : ℕ, (f n).1 = (c, t) }
      have hz0 : t₀ ∈ Z c₀ := ⟨0, rfl⟩
      have hcl : ∀ (p q : T.ActiveNodes w V), p.1.2 ∈ Z p.1.1 →
          (T.edge p.1.1 q.1.1).Realize w ![p.1.2, q.1.2] V → q.1.2 ∈ Z q.1.1 := by
        rintro p q ⟨n, hn⟩ hedge
        have hp : p = f n := Subtype.ext hn.symm
        subst hp
        have hq : q.1 = (f (n + 1)).1 := houtLe (f n).2 q.2 (f (n + 1)).2 hedge (hf_edge n)
        exact ⟨n + 1, hq.symm⟩
      intro p
      obtain ⟨n, hn⟩ := hInd Z hz0 hcl p
      exact ⟨n, Subtype.ext hn⟩
    let e : ℕ ≃ T.ActiveNodes w V := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
    refine ⟨huniqL, e, fun j₁ j₂ => ⟨fun hedge => ?_, fun h => h ▸ hf_edge j₁⟩⟩
    have hpair := houtLe (f j₁).2 (f j₂).2 (f (j₁ + 1)).2 hedge (hf_edge j₁)
    exact hf_inj (Subtype.ext hpair)
  · rintro ⟨huniqL, e, hedge⟩
    have hroot_iff : ∀ (c : Fin N) (t : ℕ),
        (T.isRootFormula c).Realize w ![t] V ↔ (c, t) = (e 0).1 := by
      intro c t
      rw [realize_isRootFormula]
      constructor
      · rintro ⟨hact, hnoin⟩
        obtain ⟨j, hj⟩ := e.surjective ⟨(c, t), hact⟩
        cases j with
        | zero => exact congrArg Subtype.val hj.symm
        | succ k =>
          have he := (hedge k (k + 1)).mpr rfl
          have hpair : (e (k + 1)).1 = (c, t) := congrArg Subtype.val hj
          rw [hpair] at he
          exact absurd he (hnoin (e k).1.1 (e k).1.2 (e k).2)
      · intro heq
        refine ⟨heq.symm ▸ (e 0).2, fun c' t' hact' he => ?_⟩
        obtain ⟨k, hk⟩ := e.surjective ⟨(c', t'), hact'⟩
        have hpair : (e k).1 = (c', t') := congrArg Subtype.val hk
        have he' : (T.edge (e k).1.1 (e 0).1.1).Realize w ![(e k).1.2, (e 0).1.2] V := by
          rw [hpair, ← heq]; exact he
        have h0 := (hedge k 0).mp he'
        omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- `uniqLabel`
      simp only [OmegaMSOFormula.realize_all, OmegaMSOFormula.realize_conjList, List.mem_flatMap,
        List.mem_finRange, true_and, List.mem_filterMap, Finset.mem_toList, Finset.mem_univ]
      rintro t _ ⟨c, ⟨b₁, b₂⟩, hopt⟩
      simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hopt
      rcases hopt with ⟨hne, rfl⟩
      rw [hsn1]
      rintro ⟨h1, h2⟩
      exact hne (huniqL c t b₁ b₂ h1 h2)
    · -- `hasRoot`
      simp only [OmegaMSOFormula.realize_ex, OmegaMSOFormula.realize_disjList, List.mem_map,
        List.mem_finRange, true_and]
      refine ⟨(e 0).1.2, _, ⟨(e 0).1.1, rfl⟩, ?_⟩
      rw [hsn1, hroot_iff]
    · -- `uniqRoot`
      simp only [OmegaMSOFormula.realize_all, OmegaMSOFormula.realize_conjList, List.mem_flatMap,
        List.mem_map, List.mem_finRange, true_and]
      rintro t₁ t₂ _ ⟨c₁, c₂, rfl⟩
      simp only [OmegaMSOFormula.realize_imp, OmegaMSOFormula.realize_and,
        OmegaMSOFormula.realize_reindex, realize_nodeEqFormula, hsn2]
      have h0 : ![t₁, t₂] ∘ ![0] = ![t₁] := by ext i; fin_cases i; rfl
      have h1 : ![t₁, t₂] ∘ ![1] = ![t₂] := by ext i; fin_cases i; rfl
      rw [h0, h1, show V ∘ id = V from rfl, hroot_iff, hroot_iff]
      rintro ⟨h1', h2'⟩
      exact h1'.trans h2'.symm
    · -- `inDegLe1`
      simp only [OmegaMSOFormula.realize_all, OmegaMSOFormula.realize_conjList, List.mem_flatMap,
        List.mem_map, List.mem_finRange, true_and]
      rintro t₁ t₂ t _ ⟨c₁, c₂, c, rfl⟩
      simp only [OmegaMSOFormula.realize_imp, OmegaMSOFormula.realize_and,
        OmegaMSOFormula.realize_reindex, realize_nodeEqFormula, hsn3_02, hsn3_12,
        (hsn3_v t₁ t₂ t).1, (hsn3_v t₁ t₂ t).2.1]
      rw [show V ∘ id = V from rfl, realize_activeEdgeFormula, realize_activeEdgeFormula]
      rintro ⟨⟨ha1, ha, he1⟩, ⟨ha2, _, he2⟩⟩
      obtain ⟨j₁, hj₁⟩ := e.surjective ⟨(c₁, t₁), ha1⟩
      obtain ⟨j₂, hj₂⟩ := e.surjective ⟨(c₂, t₂), ha2⟩
      obtain ⟨j, hj⟩ := e.surjective ⟨(c, t), ha⟩
      have hp1 : (e j₁).1 = (c₁, t₁) := congrArg Subtype.val hj₁
      have hp2 : (e j₂).1 = (c₂, t₂) := congrArg Subtype.val hj₂
      have hp : (e j).1 = (c, t) := congrArg Subtype.val hj
      have hjeq1 : j = j₁ + 1 := (hedge j₁ j).mp (by rw [hp1, hp]; exact he1)
      have hjeq2 : j = j₂ + 1 := (hedge j₂ j).mp (by rw [hp2, hp]; exact he2)
      have hj12 : j₁ = j₂ := by omega
      rw [← hp1, ← hp2, hj12]
    · -- `outDegGe1`
      simp only [OmegaMSOFormula.realize_all, OmegaMSOFormula.realize_conjList, List.mem_map,
        List.mem_finRange, true_and]
      rintro t₁ _ ⟨c₁, rfl⟩
      simp only [OmegaMSOFormula.realize_imp, OmegaMSOFormula.realize_ex,
        OmegaMSOFormula.realize_disjList, List.mem_map, List.mem_finRange, true_and, hsn1,
        realize_activeFormula]
      intro ha1
      obtain ⟨j, hj⟩ := e.surjective ⟨(c₁, t₁), ha1⟩
      have hp : (e j).1 = (c₁, t₁) := congrArg Subtype.val hj
      refine ⟨(e (j + 1)).1.2, _, ⟨(e (j + 1)).1.1, rfl⟩, ?_⟩
      rw [hsn12, realize_activeEdgeFormula]
      refine ⟨ha1, (e (j + 1)).2, ?_⟩
      have := (hedge j (j + 1)).mpr rfl
      rwa [hp] at this
    · -- `outDegLe1`
      simp only [OmegaMSOFormula.realize_all, OmegaMSOFormula.realize_conjList, List.mem_flatMap,
        List.mem_map, List.mem_finRange, true_and]
      rintro t t₁ t₂ _ ⟨c, c₁, c₂, rfl⟩
      simp only [OmegaMSOFormula.realize_imp, OmegaMSOFormula.realize_and,
        OmegaMSOFormula.realize_reindex, realize_nodeEqFormula, hsn3_01, hsn3_02,
        (hsn3_v t t₁ t₂).2.1, (hsn3_v t t₁ t₂).2.2]
      rw [show V ∘ id = V from rfl, realize_activeEdgeFormula, realize_activeEdgeFormula]
      rintro ⟨⟨ha, ha1, he1⟩, ⟨_, ha2, he2⟩⟩
      obtain ⟨j, hj⟩ := e.surjective ⟨(c, t), ha⟩
      obtain ⟨j₁, hj₁⟩ := e.surjective ⟨(c₁, t₁), ha1⟩
      obtain ⟨j₂, hj₂⟩ := e.surjective ⟨(c₂, t₂), ha2⟩
      have hp : (e j).1 = (c, t) := congrArg Subtype.val hj
      have hp1 : (e j₁).1 = (c₁, t₁) := congrArg Subtype.val hj₁
      have hp2 : (e j₂).1 = (c₂, t₂) := congrArg Subtype.val hj₂
      have hjeq1 : j₁ = j + 1 := (hedge j j₁).mp (by rw [hp, hp1]; exact he1)
      have hjeq2 : j₂ = j + 1 := (hedge j j₂).mp (by rw [hp, hp2]; exact he2)
      rw [← hp1, ← hp2, hjeq1, hjeq2]
    · -- `connected`
      simp only [OmegaMSOFormula.realize_not, realize_exSetN]
      rintro ⟨Z, hZ0, hZcl, hnotAll⟩
      apply hnotAll
      have hmem_all : ∀ j : ℕ, (e j).1.2 ∈ Z (e j).1.1 := by
        intro j
        induction j with
        | zero =>
          simp only [OmegaMSOFormula.realize_all, OmegaMSOFormula.realize_conjList, List.mem_map,
            List.mem_finRange, true_and] at hZ0
          have hf := hZ0 (e 0).1.2 _ ⟨(e 0).1.1, rfl⟩
          simp only [OmegaMSOFormula.realize_imp, OmegaMSOFormula.realize_reindex,
            OmegaMSOFormula.realize_mem, hsn1, hcastAdd, Fin.append_right] at hf
          exact hf ((hroot_iff (e 0).1.1 (e 0).1.2).mpr rfl)
        | succ k ih =>
          simp only [OmegaMSOFormula.realize_all, OmegaMSOFormula.realize_conjList,
            List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hZcl
          have hf := hZcl (e k).1.2 (e (k + 1)).1.2 _ ⟨(e k).1.1, (e (k + 1)).1.1, rfl⟩
          simp only [OmegaMSOFormula.realize_imp, OmegaMSOFormula.realize_and,
            OmegaMSOFormula.realize_mem, OmegaMSOFormula.realize_reindex, Function.comp_id,
            hsn2, hcastAdd, Fin.append_right, realize_activeEdgeFormula] at hf
          exact hf ⟨ih, (e k).2, (e (k + 1)).2, (hedge k (k + 1)).mpr rfl⟩
      simp only [OmegaMSOFormula.realize_all, OmegaMSOFormula.realize_conjList, List.mem_map,
        List.mem_finRange, true_and]
      rintro t _ ⟨c, rfl⟩
      simp only [OmegaMSOFormula.realize_imp, OmegaMSOFormula.realize_reindex, Function.comp_id,
        OmegaMSOFormula.realize_mem, hsn1, hcastAdd, Fin.append_right, realize_activeFormula]
      intro hact
      obtain ⟨j, hj⟩ := e.surjective ⟨(c, t), hact⟩
      have hp : (e j).1 = (c, t) := congrArg Subtype.val hj
      have hm := hmem_all j
      rwa [hp] at hm

/-! ### Syntactic Backward Translation (`pullback`) -/

/-- Index of the `c`-th copy slice of the `X`-th second-order variable in `Fin (P + k * N)`. -/
private def soIdx {P k N : ℕ} (X : Fin k) (c : Fin N) : Fin (P + k * N) :=
  ⟨P + X.val * N + c.val, by
    have h1 : X.val * N + c.val < (X.val + 1) * N := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have h2 : (X.val + 1) * N ≤ k * N := Nat.mul_le_mul_right N X.isLt
    omega⟩

/-- MSO formula expressing strict precedence `e⁻¹(c₁, x) < e⁻¹(c₂, y)` in the ω-chain output of
`T` via edge-closure induction. -/
private noncomputable def chainLtFormula [Fintype B] (T : OmegaNMSOT A B)
    (c₁ c₂ : Fin T.copyCount) : OmegaMSOFormula A 2 T.paramCount :=
  let N := T.copyCount
  let P := T.paramCount
  let succInZ : OmegaMSOFormula A 2 (P + N) :=
    .all (.conjList ((List.finRange N).map fun c' =>
      .imp ((T.activeEdgeFormula c₁ c').reindex ![0, 2] (Fin.castAdd N))
        (.mem 2 (Fin.natAdd P c'))))
  let closedZ : OmegaMSOFormula A 2 (P + N) :=
    .all (.all (.conjList ((List.finRange N).flatMap fun a =>
      (List.finRange N).map fun b =>
        .imp (.and (.mem 2 (Fin.natAdd P a))
            ((T.activeEdgeFormula a b).reindex ![2, 3] (Fin.castAdd N)))
          (.mem 3 (Fin.natAdd P b)))))
  OmegaMSOFormula.not (exSetN N (.and succInZ (.and closedZ
    (OmegaMSOFormula.not (.mem 1 (Fin.natAdd P c₂))))))

private theorem realize_chainLtFormula [Fintype B] (T : OmegaNMSOT A B)
    (w : ωSequence A) (V : Fin T.paramCount → Set ℕ)
    (e : ℕ ≃ T.ActiveNodes w V)
    (hedge : ∀ j₁ j₂ : ℕ,
      (T.edge (e j₁).1.1 (e j₂).1.1).Realize w ![(e j₁).1.2, (e j₂).1.2] V ↔ j₂ = j₁ + 1)
    (j₁ j₂ : ℕ) :
    (chainLtFormula T (e j₁).1.1 (e j₂).1.1).Realize w ![(e j₁).1.2, (e j₂).1.2] V ↔
      j₁ < j₂ := by
  let N := T.copyCount
  let P := T.paramCount
  have hcastAdd : ∀ Z : Fin T.copyCount → Set ℕ,
      Fin.append V Z ∘ Fin.castAdd T.copyCount = V := fun Z => by
    funext i; exact Fin.append_left V Z i
  have hv3_02 : ∀ a b c : ℕ, Fin.snoc (α := fun _ => ℕ) ![a, b] c ∘ ![0, 2] = ![a, c] :=
    fun a b c => by ext i; fin_cases i <;> simp
  have hv3_2 : ∀ a b c : ℕ, Fin.snoc (α := fun _ => ℕ) ![a, b] c (2 : Fin 3) = c :=
    fun _ _ _ => by simp [Fin.snoc]
  have hv4_23 : ∀ a b c d : ℕ,
      Fin.snoc (α := fun _ => ℕ) (Fin.snoc (α := fun _ => ℕ) ![a, b] c) d ∘ ![2, 3] = ![c, d] :=
    fun a b c d => by ext i; fin_cases i <;> simp
  have hv4_2 : ∀ a b c d : ℕ,
      Fin.snoc (α := fun _ => ℕ) (Fin.snoc (α := fun _ => ℕ) ![a, b] c) d (2 : Fin 4) = c :=
    fun _ _ _ _ => by simp [Fin.snoc]
  have hv4_3 : ∀ a b c d : ℕ,
      Fin.snoc (α := fun _ => ℕ) (Fin.snoc (α := fun _ => ℕ) ![a, b] c) d (3 : Fin 4) = d :=
    fun _ _ _ _ => by simp [Fin.snoc]
  simp only [chainLtFormula, OmegaMSOFormula.realize_not, realize_exSetN]
  constructor
  · intro hno
    let Z : Fin N → Set ℕ := fun c => { t | ∃ j : ℕ, j₁ < j ∧ (e j).1 = (c, t) }
    by_contra hle
    apply hno
    refine ⟨Z, ?_, ?_, ?_⟩
    · simp only [OmegaMSOFormula.realize_all, OmegaMSOFormula.realize_conjList, List.mem_map,
        List.mem_finRange, true_and]
      rintro t' _ ⟨c', rfl⟩
      simp only [OmegaMSOFormula.realize_imp, OmegaMSOFormula.realize_reindex,
        OmegaMSOFormula.realize_mem, hv3_02, hv3_2, hcastAdd, Fin.append_right,
        realize_activeEdgeFormula]
      rintro ⟨_, hact', he⟩
      obtain ⟨j', hj'⟩ := e.surjective ⟨(c', t'), hact'⟩
      have hp' : (e j').1 = (c', t') := congrArg Subtype.val hj'
      have hjeq : j' = j₁ + 1 := (hedge j₁ j').mp (by rw [hp']; exact he)
      exact ⟨j', by omega, hp'⟩
    · simp only [OmegaMSOFormula.realize_all, OmegaMSOFormula.realize_conjList, List.mem_flatMap,
        List.mem_map, List.mem_finRange, true_and]
      rintro t₁ t₂ _ ⟨a, b, rfl⟩
      simp only [OmegaMSOFormula.realize_imp, OmegaMSOFormula.realize_and,
        OmegaMSOFormula.realize_mem, OmegaMSOFormula.realize_reindex, hv4_2, hv4_3, hv4_23,
        hcastAdd, Fin.append_right, realize_activeEdgeFormula]
      rintro ⟨⟨j, hjgt, hj⟩, _, ha2, he⟩
      obtain ⟨j', hj'⟩ := e.surjective ⟨(b, t₂), ha2⟩
      have hp' : (e j').1 = (b, t₂) := congrArg Subtype.val hj'
      have hjeq : j' = j + 1 := (hedge j j').mp (by rw [hj, hp']; exact he)
      exact ⟨j', by omega, hp'⟩
    · simp only [OmegaMSOFormula.realize_not, OmegaMSOFormula.realize_mem, Fin.append_right,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rintro ⟨j, hjgt, hj⟩
      have : j = j₂ := e.injective (Subtype.ext hj)
      omega
  · intro hlt
    rintro ⟨Z, hsucc, hcl, hnot2⟩
    have hmem : ∀ d : ℕ, (e (j₁ + 1 + d)).1.2 ∈ Z (e (j₁ + 1 + d)).1.1 := by
      intro d
      induction d with
      | zero =>
        simp only [OmegaMSOFormula.realize_all, OmegaMSOFormula.realize_conjList, List.mem_map,
          List.mem_finRange, true_and] at hsucc
        have hf := hsucc (e (j₁ + 1)).1.2 _ ⟨(e (j₁ + 1)).1.1, rfl⟩
        simp only [OmegaMSOFormula.realize_imp, OmegaMSOFormula.realize_reindex,
          OmegaMSOFormula.realize_mem, hv3_02, hv3_2, hcastAdd, Fin.append_right,
          realize_activeEdgeFormula] at hf
        simpa using hf ⟨(e j₁).2, (e (j₁ + 1)).2, (hedge j₁ (j₁ + 1)).mpr rfl⟩
      | succ d ih =>
        simp only [OmegaMSOFormula.realize_all, OmegaMSOFormula.realize_conjList, List.mem_flatMap,
          List.mem_map, List.mem_finRange, true_and] at hcl
        have hf := hcl (e (j₁ + 1 + d)).1.2 (e (j₁ + 1 + d + 1)).1.2 _
          ⟨(e (j₁ + 1 + d)).1.1, (e (j₁ + 1 + d + 1)).1.1, rfl⟩
        simp only [OmegaMSOFormula.realize_imp, OmegaMSOFormula.realize_and,
          OmegaMSOFormula.realize_mem, OmegaMSOFormula.realize_reindex, hv4_2, hv4_3, hv4_23,
          hcastAdd, Fin.append_right, realize_activeEdgeFormula] at hf
        exact hf ⟨ih, (e (j₁ + 1 + d)).2, (e (j₁ + 1 + d + 1)).2,
          (hedge (j₁ + 1 + d) (j₁ + 1 + d + 1)).mpr rfl⟩
    simp only [OmegaMSOFormula.realize_not, OmegaMSOFormula.realize_mem, Fin.append_right,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at hnot2
    have h2 := hmem (j₂ - (j₁ + 1))
    rw [show j₁ + 1 + (j₂ - (j₁ + 1)) = j₂ by omega] at h2
    exact hnot2 h2

/-- Courcelle's syntactic backward translation: given copy assignments `ρ : Fin m → Fin T.copyCount`
for the `m` free first-order variables, translates an MSO formula over `B` into an MSO formula
over `A` with `T.paramCount + k * T.copyCount` free second-order variables. -/
noncomputable def OmegaNMSOT.pullback [Fintype B] (T : OmegaNMSOT A B) :
    ∀ {m k : ℕ}, (Fin m → Fin T.copyCount) → OmegaMSOFormula B m k →
      OmegaMSOFormula A m (T.paramCount + k * T.copyCount)
  | _, k, ρ, .letter b x =>
      (T.node (ρ x) b).reindex (fun _ => x) (Fin.castAdd (k * T.copyCount))
  | _, k, ρ, .lt x y =>
      (chainLtFormula T (ρ x) (ρ y)).reindex ![x, y] (Fin.castAdd (k * T.copyCount))
  | _, _, ρ, .mem x X =>
      .mem x (soIdx X (ρ x))
  | _, _, ρ, .not φ =>
      .not (T.pullback ρ φ)
  | _, _, ρ, .and φ ψ =>
      .and (T.pullback ρ φ) (T.pullback ρ ψ)
  | _, _, ρ, .or φ ψ =>
      .or (T.pullback ρ φ) (T.pullback ρ ψ)
  | _, k, ρ, .ex φ =>
      .ex (.disjList ((List.finRange T.copyCount).map fun c =>
        .and ((T.activeFormula c).reindex (fun _ => Fin.last _) (Fin.castAdd (k * T.copyCount)))
          (T.pullback (Fin.snoc ρ c) φ)))
  | _, k, ρ, .exSet φ =>
      exSetN T.copyCount
        ((T.pullback ρ φ).reindex id (Fin.cast (by
          rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc])))

/-- Decode `k` second-order subsets of `ℕ` (output positions) from `P + k * N` subsets of input
positions via bijection `e : ℕ ≃ T.ActiveNodes w V`. -/
private def decodeSO {T : OmegaNMSOT A B} {w : ωSequence A} {V : Fin T.paramCount → Set ℕ}
    (e : ℕ ≃ T.ActiveNodes w V) {k : ℕ}
    (W : Fin (T.paramCount + k * T.copyCount) → Set ℕ) : Fin k → Set ℕ :=
  fun X => { j : ℕ | (e j).1.2 ∈ W (soIdx X (e j).1.1) }

private theorem realize_pullback [Fintype B] (T : OmegaNMSOT A B)
    (w : ωSequence A) (V : Fin T.paramCount → Set ℕ) (y : ωSequence B)
    (huniq : ∀ (n : Fin T.copyCount) (i : ℕ) (b₁ b₂ : B),
      (T.node n b₁).Realize w ![i] V → (T.node n b₂).Realize w ![i] V → b₁ = b₂)
    (e : ℕ ≃ T.ActiveNodes w V)
    (hlab : ∀ j : ℕ, (T.node (e j).1.1 (y j)).Realize w ![(e j).1.2] V)
    (hedge : ∀ j₁ j₂ : ℕ,
      (T.edge (e j₁).1.1 (e j₂).1.1).Realize w ![(e j₁).1.2, (e j₂).1.2] V ↔ j₂ = j₁ + 1) :
    ∀ {m k : ℕ} (φ : OmegaMSOFormula B m k) (v_y : Fin m → ℕ)
      (W : Fin (T.paramCount + k * T.copyCount) → Set ℕ),
      (∀ p : Fin T.paramCount, W (Fin.castAdd (k * T.copyCount) p) = V p) →
      ((T.pullback (fun a => (e (v_y a)).1.1) φ).Realize w (fun a => (e (v_y a)).1.2) W ↔
        φ.Realize y v_y (decodeSO e W))
  | _, k, .letter b x, v_y, W, hW => by
    simp only [OmegaNMSOT.pullback, OmegaMSOFormula.realize_reindex, OmegaMSOFormula.realize_letter]
    have hv : (fun a => (e (v_y a)).1.2) ∘ (fun _ : Fin 1 => x) = ![(e (v_y x)).1.2] := by
      ext i; fin_cases i; rfl
    have hWV : W ∘ Fin.castAdd (k * T.copyCount) = V := funext hW
    rw [hv, hWV]
    exact ⟨fun h => huniq _ _ _ _ (hlab (v_y x)) h, fun h => h ▸ hlab (v_y x)⟩
  | _, k, .lt x y', v_y, W, hW => by
    simp only [OmegaNMSOT.pullback, OmegaMSOFormula.realize_reindex, OmegaMSOFormula.realize_lt]
    have hv : (fun a => (e (v_y a)).1.2) ∘ ![x, y'] = ![(e (v_y x)).1.2, (e (v_y y')).1.2] := by
      ext i; fin_cases i <;> rfl
    have hWV : W ∘ Fin.castAdd (k * T.copyCount) = V := funext hW
    rw [hv, hWV]
    exact realize_chainLtFormula T w V e hedge (v_y x) (v_y y')
  | _, _, .mem x X, v_y, W, _ => by
    simp [OmegaNMSOT.pullback, decodeSO]
  | _, _, .not φ, v_y, W, hW => by
    simp only [OmegaNMSOT.pullback, OmegaMSOFormula.realize_not]
    exact not_congr (realize_pullback T w V y huniq e hlab hedge φ v_y W hW)
  | _, _, .and φ ψ, v_y, W, hW => by
    simp only [OmegaNMSOT.pullback, OmegaMSOFormula.realize_and]
    exact and_congr (realize_pullback T w V y huniq e hlab hedge φ v_y W hW)
      (realize_pullback T w V y huniq e hlab hedge ψ v_y W hW)
  | _, _, .or φ ψ, v_y, W, hW => by
    simp only [OmegaNMSOT.pullback, OmegaMSOFormula.realize_or]
    exact or_congr (realize_pullback T w V y huniq e hlab hedge φ v_y W hW)
      (realize_pullback T w V y huniq e hlab hedge ψ v_y W hW)
  | m, k, .ex φ, v_y, W, hW => by
    simp only [OmegaNMSOT.pullback, OmegaMSOFormula.realize_ex, OmegaMSOFormula.realize_disjList,
      List.mem_map, List.mem_finRange, true_and]
    have hWV : W ∘ Fin.castAdd (k * T.copyCount) = V := funext hW
    constructor
    · rintro ⟨t, _, ⟨c, rfl⟩, hreal⟩
      simp only [OmegaMSOFormula.realize_and, OmegaMSOFormula.realize_reindex] at hreal
      rcases hreal with ⟨hact, hφ⟩
      have hv1 : Fin.snoc (α := fun _ => ℕ) (fun a => (e (v_y a)).1.2) t ∘
          (fun _ : Fin 1 => Fin.last m) = ![t] := by
        ext i; fin_cases i; simp [Fin.snoc]
      rw [hv1, hWV, realize_activeFormula] at hact
      obtain ⟨j, hj⟩ := e.surjective ⟨(c, t), hact⟩
      have hpair : (e j).1 = (c, t) := congrArg Subtype.val hj
      refine ⟨j, ?_⟩
      have hρ : Fin.snoc (α := fun _ => Fin T.copyCount) (fun a => (e (v_y a)).1.1) c =
          fun a => (e (Fin.snoc (α := fun _ => ℕ) v_y j a)).1.1 := by
        ext a
        refine Fin.lastCases ?_ ?_ a
        · simp [Fin.snoc, hpair]
        · intro a'; simp [Fin.snoc]
      have hv : Fin.snoc (α := fun _ => ℕ) (fun a => (e (v_y a)).1.2) t =
          fun a => (e (Fin.snoc (α := fun _ => ℕ) v_y j a)).1.2 := by
        ext a
        refine Fin.lastCases ?_ ?_ a
        · simp [Fin.snoc, hpair]
        · intro a'; simp [Fin.snoc]
      rw [hρ, hv] at hφ
      exact (realize_pullback T w V y huniq e hlab hedge φ (Fin.snoc v_y j) W hW).mp hφ
    · rintro ⟨j, hφ⟩
      refine ⟨(e j).1.2, _, ⟨(e j).1.1, rfl⟩, ?_⟩
      simp only [OmegaMSOFormula.realize_and, OmegaMSOFormula.realize_reindex]
      have hv1 : Fin.snoc (α := fun _ => ℕ) (fun a => (e (v_y a)).1.2) (e j).1.2 ∘
          (fun _ : Fin 1 => Fin.last m) = ![(e j).1.2] := by
        ext i; fin_cases i; simp [Fin.snoc]
      refine ⟨by rw [hv1, hWV, realize_activeFormula]; exact (e j).2, ?_⟩
      have hρ : Fin.snoc (α := fun _ => Fin T.copyCount) (fun a => (e (v_y a)).1.1) (e j).1.1 =
          fun a => (e (Fin.snoc (α := fun _ => ℕ) v_y j a)).1.1 := by
        ext a
        refine Fin.lastCases ?_ ?_ a
        · simp [Fin.snoc]
        · intro a'; simp [Fin.snoc]
      have hv : Fin.snoc (α := fun _ => ℕ) (fun a => (e (v_y a)).1.2) (e j).1.2 =
          fun a => (e (Fin.snoc (α := fun _ => ℕ) v_y j a)).1.2 := by
        ext a
        refine Fin.lastCases ?_ ?_ a
        · simp [Fin.snoc]
        · intro a'; simp [Fin.snoc]
      rw [hρ, hv]
      exact (realize_pullback T w V y huniq e hlab hedge φ (Fin.snoc v_y j) W hW).mpr hφ
  | m, k, .exSet φ, v_y, W, hW => by
    simp only [OmegaNMSOT.pullback, realize_exSetN, OmegaMSOFormula.realize_reindex,
      OmegaMSOFormula.realize_exSet, Function.comp_id]
    have hcast_eq : T.paramCount + (k + 1) * T.copyCount =
        T.paramCount + k * T.copyCount + T.copyCount := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    have hW_ext : ∀ Z : Fin T.copyCount → Set ℕ,
        ∀ p : Fin T.paramCount,
          (Fin.append W Z ∘ Fin.cast hcast_eq) (Fin.castAdd ((k + 1) * T.copyCount) p) = V p := by
      intro Z p
      have hc : Fin.cast hcast_eq (Fin.castAdd ((k + 1) * T.copyCount) p) =
          Fin.castAdd T.copyCount (Fin.castAdd (k * T.copyCount) p) := Fin.ext rfl
      simp only [Function.comp_apply, hc, Fin.append_left]
      exact hW p
    have hdecode_snoc : ∀ Z : Fin T.copyCount → Set ℕ,
        decodeSO e (Fin.append W Z ∘ Fin.cast hcast_eq) =
          Fin.snoc (decodeSO e W) { j : ℕ | (e j).1.2 ∈ Z (e j).1.1 } := by
      intro Z
      funext X
      refine Fin.lastCases ?_ ?_ X
      · ext j
        simp only [decodeSO, Fin.snoc_last, Function.comp_apply, Set.mem_ofPred_eq]
        have hc : Fin.cast hcast_eq (soIdx (P := T.paramCount) (Fin.last k) (e j).1.1) =
            Fin.natAdd (T.paramCount + k * T.copyCount) (e j).1.1 := Fin.ext (by simp [soIdx])
        rw [hc, Fin.append_right]
      · intro X'
        ext j
        simp only [decodeSO, Fin.snoc_castSucc, Function.comp_apply, Set.mem_ofPred_eq]
        have hc : Fin.cast hcast_eq (soIdx (P := T.paramCount) X'.castSucc (e j).1.1) =
            Fin.castAdd T.copyCount (soIdx (P := T.paramCount) X' (e j).1.1) :=
          Fin.ext (by simp [soIdx])
        rw [hc, Fin.append_left]
    constructor
    · rintro ⟨Z, hreal⟩
      rw [realize_pullback T w V y huniq e hlab hedge φ v_y _ (hW_ext Z), hdecode_snoc Z] at hreal
      exact ⟨{ j : ℕ | (e j).1.2 ∈ Z (e j).1.1 }, hreal⟩
    · rintro ⟨S, hreal⟩
      let Z : Fin T.copyCount → Set ℕ := fun c => { t | ∃ j ∈ S, (e j).1 = (c, t) }
      have hZS : { j : ℕ | (e j).1.2 ∈ Z (e j).1.1 } = S := by
        ext j
        simp only [Z, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨j', hj', heq⟩
          have : j' = j := e.injective (Subtype.ext heq)
          rwa [← this]
        · intro hj; exact ⟨j, hj, rfl⟩
      refine ⟨Z, ?_⟩
      rw [realize_pullback T w V y huniq e hlab hedge φ v_y _ (hW_ext Z), hdecode_snoc Z, hZS]
      exact hreal

end CourcellePullback

/-! ### Composition of `ω-NMSOT` and `ω-DMSOT` -/

section CompositionMain

variable {A B C : Type u}

/-- Syntactic composition `T₂ ∘ T₁` of two MSO ω-string transducers (`relComp T₂.rel T₁.rel`). -/
noncomputable def OmegaNMSOT.comp [Fintype B] (T₂ : OmegaNMSOT B C) (T₁ : OmegaNMSOT A B) :
    OmegaNMSOT A C where
  copyCount := T₁.copyCount * T₂.copyCount
  paramCount := T₁.paramCount + T₂.paramCount * T₁.copyCount
  dom :=
    .and (T₁.dom.reindex id (Fin.castAdd (T₂.paramCount * T₁.copyCount)))
      (.and (T₁.isOmegaChainFormula.reindex id (Fin.castAdd (T₂.paramCount * T₁.copyCount)))
        (T₁.pullback Fin.elim0 T₂.dom))
  node c b :=
    let p := finProdFinEquiv.symm c
    .and ((T₁.activeFormula p.1).reindex id (Fin.castAdd (T₂.paramCount * T₁.copyCount)))
      (T₁.pullback ![p.1] (T₂.node p.2 b))
  edge c c' :=
    let p := finProdFinEquiv.symm c
    let q := finProdFinEquiv.symm c'
    .and
      (.and ((T₁.activeFormula p.1).reindex ![0] (Fin.castAdd (T₂.paramCount * T₁.copyCount)))
        ((T₁.activeFormula q.1).reindex ![1] (Fin.castAdd (T₂.paramCount * T₁.copyCount))))
      (T₁.pullback ![p.1, q.1] (T₂.edge p.2 q.2))

/-- Correctness of `OmegaNMSOT.comp`: `(T₂.comp T₁).rel = relComp T₂.rel T₁.rel`. -/
theorem OmegaNMSOT.comp_rel [Fintype B] (T₂ : OmegaNMSOT B C) (T₁ : OmegaNMSOT A B) :
    (T₂.comp T₁).rel = relComp T₂.rel T₁.rel := by
  classical
  ext ⟨w, z⟩
  simp only [OmegaNMSOT.mem_rel, mem_relComp]
  constructor
  · rintro ⟨W, ⟨hdom1, hchain1, hdom2⟩, huniq, e, hlab, hedge⟩
    let W' : Fin (T₁.paramCount + T₂.paramCount * T₁.copyCount) → Set ℕ := W
    let V₁ : Fin T₁.paramCount → Set ℕ := W' ∘ Fin.castAdd (T₂.paramCount * T₁.copyCount)
    change (T₁.dom.reindex id (Fin.castAdd (T₂.paramCount * T₁.copyCount))).Realize w Fin.elim0 W'
      at hdom1
    change (T₁.isOmegaChainFormula.reindex id (Fin.castAdd (T₂.paramCount * T₁.copyCount))).Realize
      w Fin.elim0 W' at hchain1
    rw [OmegaMSOFormula.realize_reindex] at hdom1 hchain1
    rw [Function.comp_id] at hdom1 hchain1
    obtain ⟨huniq1, e₁, hedge1⟩ := (realize_isOmegaChainFormula T₁ w V₁).mp hchain1
    have hlab1_ex : ∀ j : ℕ, ∃ b : B, (T₁.node (e₁ j).1.1 b).Realize w ![(e₁ j).1.2] V₁ :=
      fun j => (e₁ j).2
    choose y hy using hlab1_ex
    let yseq : ωSequence B := ⟨y⟩
    have hR1 : T₁.RealizesOn w V₁ yseq := ⟨hdom1, huniq1, e₁, hy, hedge1⟩
    let V₂ : Fin T₂.paramCount → Set ℕ := decodeSO e₁ W
    have hW_ag : ∀ p : Fin T₁.paramCount, W (Fin.castAdd (T₂.paramCount * T₁.copyCount) p) = V₁ p :=
      fun _ => rfl
    have hdom2' : T₂.dom.Realize yseq Fin.elim0 V₂ := by
      have h0 := (realize_pullback T₁ w V₁ yseq huniq1 e₁ hy hedge1 T₂.dom Fin.elim0 W hW_ag).mp
      have hρ : (fun a : Fin 0 => (e₁ (Fin.elim0 a)).1.1) = Fin.elim0 := funext fun i => Fin.elim0 i
      have hv : (fun a : Fin 0 => (e₁ (Fin.elim0 a)).1.2) = Fin.elim0 := funext fun i => Fin.elim0 i
      rw [hρ, hv] at h0
      exact h0 hdom2
    have hnode_iff : ∀ (c₁ : Fin T₁.copyCount) (c₂ : Fin T₂.copyCount) (t : ℕ) (b : C),
        ((T₂.comp T₁).node (finProdFinEquiv (c₁, c₂)) b).Realize w ![t] W ↔
          ∃ h : (c₁, t) ∈ T₁.ActiveNodes w V₁,
            (T₂.node c₂ b).Realize yseq ![e₁.symm ⟨(c₁, t), h⟩] V₂ := by
      intro c₁ c₂ t b
      change (((T₁.activeFormula (finProdFinEquiv.symm (finProdFinEquiv (c₁, c₂))).1).reindex id
          (Fin.castAdd (T₂.paramCount * T₁.copyCount))).and
        (T₁.pullback ![(finProdFinEquiv.symm (finProdFinEquiv (c₁, c₂))).1]
          (T₂.node (finProdFinEquiv.symm (finProdFinEquiv (c₁, c₂))).2 b))).Realize w ![t] W' ↔ _
      simp only [Equiv.symm_apply_apply, OmegaMSOFormula.realize_and,
        OmegaMSOFormula.realize_reindex, Function.comp_id, realize_activeFormula]
      constructor
      · rintro ⟨hact, hpb⟩
        refine ⟨hact, ?_⟩
        let j := e₁.symm ⟨(c₁, t), hact⟩
        have hj : (e₁ j).1 = (c₁, t) := congrArg Subtype.val (e₁.apply_symm_apply _)
        have hρ : (fun a : Fin 1 => (e₁ (![j] a)).1.1) = ![c₁] := by
          ext i; fin_cases i; simp [hj]
        have hv : (fun a : Fin 1 => (e₁ (![j] a)).1.2) = ![t] := by
          ext i; fin_cases i; simp [hj]
        have := (realize_pullback T₁ w V₁ yseq huniq1 e₁ hy hedge1 (T₂.node c₂ b) ![j] W hW_ag).mp
        rw [hρ, hv] at this
        exact this hpb
      · rintro ⟨hact, hreal⟩
        refine ⟨hact, ?_⟩
        let j := e₁.symm ⟨(c₁, t), hact⟩
        have hj : (e₁ j).1 = (c₁, t) := congrArg Subtype.val (e₁.apply_symm_apply _)
        have hρ : (fun a : Fin 1 => (e₁ (![j] a)).1.1) = ![c₁] := by
          ext i; fin_cases i; simp [hj]
        have hv : (fun a : Fin 1 => (e₁ (![j] a)).1.2) = ![t] := by
          ext i; fin_cases i; simp [hj]
        have := (realize_pullback T₁ w V₁ yseq huniq1 e₁ hy hedge1 (T₂.node c₂ b) ![j] W hW_ag).mpr
        rw [hρ, hv] at this
        exact this hreal
    have huniq2 : ∀ (c₂ : Fin T₂.copyCount) (j : ℕ) (b₁ b₂ : C),
        (T₂.node c₂ b₁).Realize yseq ![j] V₂ → (T₂.node c₂ b₂).Realize yseq ![j] V₂ → b₁ = b₂ := by
      intro c₂ j b₁ b₂ h1 h2
      have h1' := (hnode_iff (e₁ j).1.1 c₂ (e₁ j).1.2 b₁).mpr
        ⟨(e₁ j).2, by simpa using h1⟩
      have h2' := (hnode_iff (e₁ j).1.1 c₂ (e₁ j).1.2 b₂).mpr
        ⟨(e₁ j).2, by simpa using h2⟩
      exact huniq (finProdFinEquiv ((e₁ j).1.1, c₂)) (e₁ j).1.2 b₁ b₂ h1' h2'
    -- Equivalence between `(T₂.comp T₁).ActiveNodes w W` and `T₂.ActiveNodes yseq V₂`.
    let toAct2 : (T₂.comp T₁).ActiveNodes w W → T₂.ActiveNodes yseq V₂ := fun p =>
      let c₁ := (finProdFinEquiv.symm p.1.1).1
      let c₂ := (finProdFinEquiv.symm p.1.1).2
      have hp : p.1.1 = finProdFinEquiv (c₁, c₂) := (finProdFinEquiv.apply_symm_apply p.1.1).symm
      have hex : ∃ b : C, ∃ h : (c₁, p.1.2) ∈ T₁.ActiveNodes w V₁,
          (T₂.node c₂ b).Realize yseq ![e₁.symm ⟨(c₁, p.1.2), h⟩] V₂ := by
        rcases p.2 with ⟨b, hb⟩
        rw [hp, hnode_iff] at hb
        exact ⟨b, hb⟩
      have hact1 : (c₁, p.1.2) ∈ T₁.ActiveNodes w V₁ := (Classical.choose_spec hex).1
      ⟨(c₂, e₁.symm ⟨(c₁, p.1.2), hact1⟩),
        ⟨Classical.choose hex, (Classical.choose_spec hex).2⟩⟩
    let ofAct2 : T₂.ActiveNodes yseq V₂ → (T₂.comp T₁).ActiveNodes w W := fun q =>
      ⟨(finProdFinEquiv ((e₁ q.1.2).1.1, q.1.1), (e₁ q.1.2).1.2), by
        rcases q.2 with ⟨b, hb⟩
        exact ⟨b, (hnode_iff _ _ _ _).mpr ⟨(e₁ q.1.2).2, by simpa using hb⟩⟩⟩
    let hactEquiv : (T₂.comp T₁).ActiveNodes w W ≃ T₂.ActiveNodes yseq V₂ :=
      { toFun := toAct2
        invFun := ofAct2
        left_inv := by
          rintro ⟨⟨c, t⟩, hact⟩
          apply Subtype.ext
          dsimp only [toAct2, ofAct2]
          rw [Equiv.apply_symm_apply]
          exact Prod.ext (finProdFinEquiv.apply_symm_apply c) rfl
        right_inv := by
          rintro ⟨⟨c₂, j⟩, hact⟩
          apply Subtype.ext
          dsimp only [toAct2, ofAct2]
          simp }
    let e₂ : ℕ ≃ T₂.ActiveNodes yseq V₂ := e.trans hactEquiv
    refine ⟨yseq, ⟨V₁, hR1⟩, ⟨V₂, hdom2', huniq2, e₂, ?_, ?_⟩⟩
    · intro j
      have hj := hlab j
      let c₁ := (finProdFinEquiv.symm (e j).1.1).1
      let c₂ := (finProdFinEquiv.symm (e j).1.1).2
      have hpe : (e j).1.1 = finProdFinEquiv (c₁, c₂) :=
        (finProdFinEquiv.apply_symm_apply (e j).1.1).symm
      rw [hpe, hnode_iff] at hj
      exact hj.2
    · intro j₁ j₂
      have he := hedge j₁ j₂
      let c₁ := (finProdFinEquiv.symm (e j₁).1.1).1
      let c₂ := (finProdFinEquiv.symm (e j₁).1.1).2
      let c₁' := (finProdFinEquiv.symm (e j₂).1.1).1
      let c₂' := (finProdFinEquiv.symm (e j₂).1.1).2
      have ha1 : (c₁, (e j₁).1.2) ∈ T₁.ActiveNodes w V₁ := by
        rcases (e j₁).2 with ⟨b, hb⟩
        rw [← finProdFinEquiv.apply_symm_apply (e j₁).1.1, hnode_iff] at hb
        exact hb.1
      have ha2 : (c₁', (e j₂).1.2) ∈ T₁.ActiveNodes w V₁ := by
        rcases (e j₂).2 with ⟨b, hb⟩
        rw [← finProdFinEquiv.apply_symm_apply (e j₂).1.1, hnode_iff] at hb
        exact hb.1
      let k₁ := e₁.symm ⟨(c₁, (e j₁).1.2), ha1⟩
      let k₂ := e₁.symm ⟨(c₁', (e j₂).1.2), ha2⟩
      have hk1 : (e₁ k₁).1 = (c₁, (e j₁).1.2) := congrArg Subtype.val (e₁.apply_symm_apply _)
      have hk2 : (e₁ k₂).1 = (c₁', (e j₂).1.2) := congrArg Subtype.val (e₁.apply_symm_apply _)
      have he2_1 : (e₂ j₁).1 = (c₂, k₁) := rfl
      have he2_2 : (e₂ j₂).1 = (c₂', k₂) := rfl
      rw [he2_1, he2_2]
      dsimp only
      rw [← he]
      change _ ↔ ((((T₁.activeFormula c₁).reindex ![0]
          (Fin.castAdd (T₂.paramCount * T₁.copyCount))).and
        ((T₁.activeFormula c₁').reindex ![1]
          (Fin.castAdd (T₂.paramCount * T₁.copyCount)))).and
        (T₁.pullback ![c₁, c₁'] (T₂.edge c₂ c₂'))).Realize w ![(e j₁).1.2, (e j₂).1.2] W'
      simp only [OmegaMSOFormula.realize_and, OmegaMSOFormula.realize_reindex]
      have hv0 : ![(e j₁).1.2, (e j₂).1.2] ∘ ![0] = ![(e j₁).1.2] := by ext i; fin_cases i; rfl
      have hv1 : ![(e j₁).1.2, (e j₂).1.2] ∘ ![1] = ![(e j₂).1.2] := by ext i; fin_cases i; rfl
      rw [hv0, hv1, realize_activeFormula, realize_activeFormula]
      have hρ : (fun a : Fin 2 => (e₁ (![k₁, k₂] a)).1.1) = ![c₁, c₁'] := by
        ext i; fin_cases i <;> simp [hk1, hk2]
      have hv : (fun a : Fin 2 => (e₁ (![k₁, k₂] a)).1.2) = ![(e j₁).1.2, (e j₂).1.2] := by
        ext i; fin_cases i <;> simp [hk1, hk2]
      have hpb := realize_pullback T₁ w V₁ yseq huniq1 e₁ hy hedge1 (T₂.edge c₂ c₂') ![k₁, k₂] W'
        hW_ag
      rw [hρ, hv] at hpb
      exact ⟨fun h => ⟨⟨ha1, ha2⟩, hpb.mpr h⟩, fun h => hpb.mp h.2⟩
  · rintro ⟨y, ⟨V₁, hdom1, huniq1, e₁, hlab1, hedge1⟩, ⟨V₂, hdom2, huniq2, e₂, hlab2, hedge2⟩⟩
    let W : Fin (T₁.paramCount + T₂.paramCount * T₁.copyCount) → Set ℕ := fun idx =>
      if h : idx.val < T₁.paramCount then V₁ ⟨idx.val, h⟩
      else
        let off := idx.val - T₁.paramCount
        if hN : 0 < T₁.copyCount then
          { t : ℕ | ∃ j ∈ V₂ ⟨off / T₁.copyCount,
              Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)⟩,
              (e₁ j).1 = (⟨off % T₁.copyCount, Nat.mod_lt _ hN⟩, t) }
        else ∅
    have hW_ag : ∀ p : Fin T₁.paramCount,
        W (Fin.castAdd (T₂.paramCount * T₁.copyCount) p) = V₁ p := by
      intro p; simp [W, p.isLt]
    have hdecode : decodeSO e₁ W = V₂ := by
      funext X
      ext j
      simp only [decodeSO, Set.mem_ofPred_eq, W, soIdx]
      have hN : 0 < T₁.copyCount := Nat.pos_of_ne_zero fun h0 => Fin.elim0 (h0 ▸ (e₁ j).1.1)
      have hnotlt : ¬ (T₁.paramCount + X.val * T₁.copyCount + (e₁ j).1.1.val < T₁.paramCount) := by
        omega
      simp only [hnotlt, ↓reduceDIte, hN, Set.mem_ofPred_eq]
      have hoff : T₁.paramCount + X.val * T₁.copyCount + (e₁ j).1.1.val - T₁.paramCount =
          (e₁ j).1.1.val + X.val * T₁.copyCount := by omega
      have hdiv : ((e₁ j).1.1.val + X.val * T₁.copyCount) / T₁.copyCount = X.val := by
        rw [Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt (e₁ j).1.1.isLt, Nat.zero_add]
      have hmod : ((e₁ j).1.1.val + X.val * T₁.copyCount) % T₁.copyCount = (e₁ j).1.1.val := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (e₁ j).1.1.isLt]
      have hXlt : (T₁.paramCount + X.val * T₁.copyCount + (e₁ j).1.1.val - T₁.paramCount) /
          T₁.copyCount < T₂.paramCount := by
        rw [hoff, hdiv]; exact X.isLt
      have hXeq : (⟨(T₁.paramCount + X.val * T₁.copyCount + (e₁ j).1.1.val - T₁.paramCount) /
          T₁.copyCount, hXlt⟩ : Fin T₂.paramCount) = X := Fin.ext (by dsimp; rw [hoff, hdiv])
      have hceq : (⟨(T₁.paramCount + X.val * T₁.copyCount + (e₁ j).1.1.val - T₁.paramCount) %
          T₁.copyCount, Nat.mod_lt _ hN⟩ : Fin T₁.copyCount) = (e₁ j).1.1 :=
        Fin.ext (by dsimp; rw [hoff, hmod])
      rw [hXeq, hceq]
      constructor
      · rintro ⟨j', hj', heq⟩
        have : j' = j := e₁.injective (Subtype.ext heq)
        rwa [← this]
      · intro hj; exact ⟨j, hj, rfl⟩
    have hnode_iff : ∀ (c₁ : Fin T₁.copyCount) (c₂ : Fin T₂.copyCount) (t : ℕ) (b : C),
        ((T₂.comp T₁).node (finProdFinEquiv (c₁, c₂)) b).Realize w ![t] W ↔
          ∃ h : (c₁, t) ∈ T₁.ActiveNodes w V₁,
            (T₂.node c₂ b).Realize y ![e₁.symm ⟨(c₁, t), h⟩] V₂ := by
      intro c₁ c₂ t b
      simp only [OmegaNMSOT.comp, Equiv.symm_apply_apply, OmegaMSOFormula.realize_and,
        OmegaMSOFormula.realize_reindex, Function.comp_id,
        show W ∘ Fin.castAdd _ = V₁ from funext hW_ag, realize_activeFormula]
      constructor
      · rintro ⟨hact, hpb⟩
        refine ⟨hact, ?_⟩
        let j := e₁.symm ⟨(c₁, t), hact⟩
        have hj : (e₁ j).1 = (c₁, t) := congrArg Subtype.val (e₁.apply_symm_apply _)
        have hρ : (fun a : Fin 1 => (e₁ (![j] a)).1.1) = ![c₁] := by ext i; fin_cases i; simp [hj]
        have hv : (fun a : Fin 1 => (e₁ (![j] a)).1.2) = ![t] := by ext i; fin_cases i; simp [hj]
        have := (realize_pullback T₁ w V₁ y huniq1 e₁ hlab1 hedge1 (T₂.node c₂ b) ![j] W hW_ag).mp
        rw [hρ, hv, hdecode] at this
        exact this hpb
      · rintro ⟨hact, hreal⟩
        refine ⟨hact, ?_⟩
        let j := e₁.symm ⟨(c₁, t), hact⟩
        have hj : (e₁ j).1 = (c₁, t) := congrArg Subtype.val (e₁.apply_symm_apply _)
        have hρ : (fun a : Fin 1 => (e₁ (![j] a)).1.1) = ![c₁] := by ext i; fin_cases i; simp [hj]
        have hv : (fun a : Fin 1 => (e₁ (![j] a)).1.2) = ![t] := by ext i; fin_cases i; simp [hj]
        have := (realize_pullback T₁ w V₁ y huniq1 e₁ hlab1 hedge1 (T₂.node c₂ b) ![j] W hW_ag).mpr
        rw [hρ, hv, hdecode] at this
        exact this hreal
    let ofAct2 : T₂.ActiveNodes y V₂ → (T₂.comp T₁).ActiveNodes w W := fun q =>
      ⟨(finProdFinEquiv ((e₁ q.1.2).1.1, q.1.1), (e₁ q.1.2).1.2), by
        rcases q.2 with ⟨b, hb⟩
        exact ⟨b, (hnode_iff _ _ _ _).mpr ⟨(e₁ q.1.2).2, by simpa using hb⟩⟩⟩
    let toAct2 : (T₂.comp T₁).ActiveNodes w W → T₂.ActiveNodes y V₂ := fun p =>
      let c₁ := (finProdFinEquiv.symm p.1.1).1
      let c₂ := (finProdFinEquiv.symm p.1.1).2
      have hp : p.1.1 = finProdFinEquiv (c₁, c₂) := (finProdFinEquiv.apply_symm_apply p.1.1).symm
      have hex : ∃ b : C, ∃ h : (c₁, p.1.2) ∈ T₁.ActiveNodes w V₁,
          (T₂.node c₂ b).Realize y ![e₁.symm ⟨(c₁, p.1.2), h⟩] V₂ := by
        rcases p.2 with ⟨b, hb⟩
        rw [hp, hnode_iff] at hb
        exact ⟨b, hb⟩
      have hact1 : (c₁, p.1.2) ∈ T₁.ActiveNodes w V₁ := (Classical.choose_spec hex).1
      ⟨(c₂, e₁.symm ⟨(c₁, p.1.2), hact1⟩),
        ⟨Classical.choose hex, (Classical.choose_spec hex).2⟩⟩
    let hactEquiv : T₂.ActiveNodes y V₂ ≃ (T₂.comp T₁).ActiveNodes w W :=
      { toFun := ofAct2
        invFun := toAct2
        left_inv := by
          rintro ⟨⟨c₂, j⟩, hact⟩
          apply Subtype.ext
          dsimp only [ofAct2, toAct2]
          simp
        right_inv := by
          rintro ⟨⟨c, t⟩, hact⟩
          apply Subtype.ext
          dsimp only [ofAct2, toAct2]
          rw [Equiv.apply_symm_apply]
          exact Prod.ext (finProdFinEquiv.apply_symm_apply c) rfl }
    let e : ℕ ≃ (T₂.comp T₁).ActiveNodes w W := e₂.trans hactEquiv
    refine ⟨W, ?_, ?_, e, ?_, ?_⟩
    · -- `dom`
      refine ⟨?_, ?_, ?_⟩
      · change (T₁.dom.reindex id (Fin.castAdd (T₂.paramCount * T₁.copyCount))).Realize w
          Fin.elim0 W
        rw [OmegaMSOFormula.realize_reindex, Function.comp_id,
          show W ∘ Fin.castAdd _ = V₁ from funext hW_ag]
        exact hdom1
      · change (T₁.isOmegaChainFormula.reindex id
          (Fin.castAdd (T₂.paramCount * T₁.copyCount))).Realize w Fin.elim0 W
        rw [OmegaMSOFormula.realize_reindex, Function.comp_id,
          show W ∘ Fin.castAdd _ = V₁ from funext hW_ag, realize_isOmegaChainFormula]
        exact ⟨huniq1, e₁, hedge1⟩
      · have h0 := (realize_pullback T₁ w V₁ y huniq1 e₁ hlab1 hedge1 T₂.dom Fin.elim0 W hW_ag).mpr
        have hρ : (fun a : Fin 0 => (e₁ (Fin.elim0 a)).1.1) = Fin.elim0 :=
          funext fun i => Fin.elim0 i
        have hv : (fun a : Fin 0 => (e₁ (Fin.elim0 a)).1.2) = Fin.elim0 :=
          funext fun i => Fin.elim0 i
        rw [hρ, hv, hdecode] at h0
        exact h0 hdom2
    · -- `uniqLabel`
      intro c t b₁ b₂ h1 h2
      rw [← finProdFinEquiv.apply_symm_apply c, hnode_iff] at h1 h2
      exact huniq2 _ _ b₁ b₂ h1.2 h2.2
    · -- `lab`
      intro j
      change ((T₂.comp T₁).node (finProdFinEquiv ((e₁ (e₂ j).1.2).1.1, (e₂ j).1.1)) (z j)).Realize
        w ![(e₁ (e₂ j).1.2).1.2] W
      rw [hnode_iff]
      exact ⟨(e₁ (e₂ j).1.2).2, by simpa using hlab2 j⟩
    · -- `edge`
      intro j₁ j₂
      let k₁ := (e₂ j₁).1.2
      let k₂ := (e₂ j₂).1.2
      let c₂ := (e₂ j₁).1.1
      let c₂' := (e₂ j₂).1.1
      change ((T₂.comp T₁).edge (finProdFinEquiv ((e₁ k₁).1.1, c₂))
          (finProdFinEquiv ((e₁ k₂).1.1, c₂'))).Realize w ![(e₁ k₁).1.2, (e₁ k₂).1.2] W ↔
        j₂ = j₁ + 1
      simp only [OmegaNMSOT.comp, Equiv.symm_apply_apply, OmegaMSOFormula.realize_and,
        OmegaMSOFormula.realize_reindex]
      have hv0 : ![(e₁ k₁).1.2, (e₁ k₂).1.2] ∘ ![0] = ![(e₁ k₁).1.2] := by ext i; fin_cases i; rfl
      have hv1 : ![(e₁ k₁).1.2, (e₁ k₂).1.2] ∘ ![1] = ![(e₁ k₂).1.2] := by ext i; fin_cases i; rfl
      rw [hv0, hv1, show W ∘ Fin.castAdd _ = V₁ from funext hW_ag, realize_activeFormula,
        realize_activeFormula]
      have hρ : (fun a : Fin 2 => (e₁ (![k₁, k₂] a)).1.1) = ![(e₁ k₁).1.1, (e₁ k₂).1.1] := by
        ext i; fin_cases i <;> rfl
      have hv : (fun a : Fin 2 => (e₁ (![k₁, k₂] a)).1.2) = ![(e₁ k₁).1.2, (e₁ k₂).1.2] := by
        ext i; fin_cases i <;> rfl
      have hpb := realize_pullback T₁ w V₁ y huniq1 e₁ hlab1 hedge1 (T₂.edge c₂ c₂') ![k₁, k₂]
        W hW_ag
      rw [hρ, hv, hdecode] at hpb
      rw [hpb, hedge2 j₁ j₂]
      exact ⟨fun h => h.2, fun h => ⟨⟨(e₁ k₁).2, (e₁ k₂).2⟩, h⟩⟩

/-- Composition of two deterministic MSO ω-string transducers (`ω-DMSOT`). -/
noncomputable def OmegaDMSOT.comp [Fintype B] (D₂ : OmegaDMSOT B C) (D₁ : OmegaDMSOT A B) :
    OmegaDMSOT A C :=
  let M := D₂.toNMSOT.comp D₁.toNMSOT
  { copyCount := M.copyCount
    dom := M.dom.reindex id (Fin.cast (by simp [M, OmegaNMSOT.comp, OmegaDMSOT.toNMSOT_paramCount]))
    node := fun c b =>
      (M.node c b).reindex id
        (Fin.cast (by simp [M, OmegaNMSOT.comp, OmegaDMSOT.toNMSOT_paramCount]))
    edge := fun c₁ c₂ =>
      (M.edge c₁ c₂).reindex id
        (Fin.cast (by simp [M, OmegaNMSOT.comp, OmegaDMSOT.toNMSOT_paramCount])) }

theorem OmegaDMSOT.comp_rel [Fintype B] (D₂ : OmegaDMSOT B C) (D₁ : OmegaDMSOT A B) :
    (D₂.comp D₁).rel = relComp D₂.rel D₁.rel := by
  let M := D₂.toNMSOT.comp D₁.toNMSOT
  have hM : M.rel = relComp D₂.rel D₁.rel := OmegaNMSOT.comp_rel D₂.toNMSOT D₁.toNMSOT
  rw [← hM]
  ext ⟨w, z⟩
  simp only [OmegaDMSOT.mem_rel, OmegaNMSOT.mem_rel]
  have hP0 : M.paramCount = 0 := by simp [M, OmegaNMSOT.comp, OmegaDMSOT.toNMSOT_paramCount]
  constructor
  · rintro ⟨V, hdom, huniq, e, hlab, hedge⟩
    have hV : V = Fin.elim0 := funext fun i => Fin.elim0 i
    subst hV
    refine ⟨(Fin.elim0 : Fin 0 → Set ℕ) ∘ Fin.cast hP0, ?_, ?_, ?_⟩
    · change (M.dom.reindex id (Fin.cast hP0)).Realize w Fin.elim0 Fin.elim0 at hdom
      rwa [OmegaMSOFormula.realize_reindex, Function.comp_id] at hdom
    · intro c t b₁ b₂ h1 h2
      have hr1 : ((M.node c b₁).reindex id (Fin.cast hP0)).Realize w ![t] Fin.elim0 := by
        rwa [OmegaMSOFormula.realize_reindex, Function.comp_id]
      have hr2 : ((M.node c b₂).reindex id (Fin.cast hP0)).Realize w ![t] Fin.elim0 := by
        rwa [OmegaMSOFormula.realize_reindex, Function.comp_id]
      exact huniq c t b₁ b₂ hr1 hr2
    · let eqv : (D₂.comp D₁).toNMSOT.ActiveNodes w Fin.elim0 ≃
          M.ActiveNodes w ((Fin.elim0 : Fin 0 → Set ℕ) ∘ Fin.cast hP0) :=
        Equiv.subtypeEquivRight fun p : Fin M.copyCount × ℕ =>
          exists_congr fun b => by
            change ((M.node p.1 b).reindex id (Fin.cast hP0)).Realize w ![p.2] Fin.elim0 ↔ _
            rw [OmegaMSOFormula.realize_reindex, Function.comp_id]
      refine ⟨e.trans eqv, fun j => by
          have hl := hlab j
          change ((M.node (e j).1.1 (z j)).reindex id (Fin.cast hP0)).Realize w ![(e j).1.2]
            Fin.elim0 at hl
          rwa [OmegaMSOFormula.realize_reindex, Function.comp_id] at hl,
        fun j₁ j₂ => by
          have he := hedge j₁ j₂
          change ((M.edge (e j₁).1.1 (e j₂).1.1).reindex id (Fin.cast hP0)).Realize w
            ![(e j₁).1.2, (e j₂).1.2] Fin.elim0 ↔ j₂ = j₁ + 1 at he
          rwa [OmegaMSOFormula.realize_reindex, Function.comp_id] at he⟩
  · rintro ⟨V, hdom, huniq, e, hlab, hedge⟩
    have hV : V = (Fin.elim0 : Fin 0 → Set ℕ) ∘ Fin.cast hP0 :=
      funext fun i => Fin.elim0 (hP0 ▸ i)
    subst hV
    refine ⟨Fin.elim0, ?_, ?_, ?_⟩
    · change (M.dom.reindex id (Fin.cast hP0)).Realize w Fin.elim0 Fin.elim0
      rwa [OmegaMSOFormula.realize_reindex, Function.comp_id]
    · intro c t b₁ b₂ h1 h2
      change ((M.node c b₁).reindex id (Fin.cast hP0)).Realize w ![t] Fin.elim0 at h1
      change ((M.node c b₂).reindex id (Fin.cast hP0)).Realize w ![t] Fin.elim0 at h2
      rw [OmegaMSOFormula.realize_reindex, Function.comp_id] at h1 h2
      exact huniq c t b₁ b₂ h1 h2
    · let eqv : M.ActiveNodes w ((Fin.elim0 : Fin 0 → Set ℕ) ∘ Fin.cast hP0) ≃
          (D₂.comp D₁).toNMSOT.ActiveNodes w Fin.elim0 :=
        Equiv.subtypeEquivRight fun p : Fin M.copyCount × ℕ =>
          exists_congr fun b => by
            change _ ↔ ((M.node p.1 b).reindex id (Fin.cast hP0)).Realize w ![p.2] Fin.elim0
            rw [OmegaMSOFormula.realize_reindex, Function.comp_id]
      refine ⟨e.trans eqv, fun j => by
          change ((M.node (e j).1.1 (z j)).reindex id (Fin.cast hP0)).Realize w ![(e j).1.2]
            Fin.elim0
          rw [OmegaMSOFormula.realize_reindex, Function.comp_id]
          exact hlab j,
        fun j₁ j₂ => by
          change ((M.edge (e j₁).1.1 (e j₂).1.1).reindex id (Fin.cast hP0)).Realize w
            ![(e j₁).1.2, (e j₂).1.2] Fin.elim0 ↔ j₂ = j₁ + 1
          rw [OmegaMSOFormula.realize_reindex, Function.comp_id]
          exact hedge j₁ j₂⟩

/-- Regular relations (`ω-NMSOT`) over finite alphabets are closed under relational composition. -/
theorem IsRegularRelation.comp [Finite B]
    {R₂ : Set (ωSequence B × ωSequence C)} {R₁ : Set (ωSequence A × ωSequence B)}
    (h₂ : IsRegularRelation R₂) (h₁ : IsRegularRelation R₁) :
    IsRegularRelation (relComp R₂ R₁) := by
  have : Fintype B := Fintype.ofFinite B
  rcases h₂ with ⟨T₂, rfl⟩
  rcases h₁ with ⟨T₁, rfl⟩
  exact ⟨T₂.comp T₁, OmegaNMSOT.comp_rel T₂ T₁⟩

/-- Regular functions (`ω-DMSOT`) over finite alphabets are closed under relational composition. -/
theorem IsRegularFunction.comp [Finite B]
    {R₂ : Set (ωSequence B × ωSequence C)} {R₁ : Set (ωSequence A × ωSequence B)}
    (h₂ : IsRegularFunction R₂) (h₁ : IsRegularFunction R₁) :
    IsRegularFunction (relComp R₂ R₁) := by
  have : Fintype B := Fintype.ofFinite B
  rcases h₂ with ⟨D₂, rfl⟩
  rcases h₁ with ⟨D₁, rfl⟩
  exact ⟨D₂.comp D₁, OmegaDMSOT.comp_rel D₂ D₁⟩

end CompositionMain

end Papers.arxiv_1910_09072
