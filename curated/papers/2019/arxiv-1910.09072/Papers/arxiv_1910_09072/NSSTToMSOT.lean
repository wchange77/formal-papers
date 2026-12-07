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
public import Papers.arxiv_1910_09072.BuchiMuller
public import Papers.arxiv_1910_09072.Relabeling
import Papers.arxiv_1910_09072.TokenFlow
import Papers.arxiv_1910_09072.MSOTypes

/-!
# Translating Streaming ω-String Transducers into MSO ω-String Transducers

This module establishes the inclusion `ω-NSST ⊆ ω-NMSOT` (one direction of Theorem 1):

## Main definitions

* `evalUpdatesDMSOT`: an explicit `ω-DMSOT` over any finite alphabet of copyless, append-only
  variable updates evaluating the converged output ω-string via MSO data-flow reachability.

## Main results

* `evalUpdatesDMSOT_rel`: `evalUpdatesDMSOT val f` defines the exact update-evaluation relation.
* `isRegularRelation_of_isNBTDefinable` and `isRegularRelation_of_isNMTDefinable`: every
  `ω-NSST`-definable relation is `ω-NMSOT`-definable.
-/

public section

open Filter Set Cslib

namespace Papers.arxiv_1910_09072

universe u

private theorem elim0_comp_elim0 {α : Sort*} :
    (Fin.elim0 : Fin 0 → α) ∘ (Fin.elim0 : Fin 0 → Fin 0) = Fin.elim0 :=
  funext fun i => Fin.elim0 i

private theorem snoc_elim0_zero (a : ℕ) :
    Fin.snoc (α := fun _ => ℕ) Fin.elim0 a (0 : Fin 1) = a := by
  simp [Fin.snoc]

private theorem snoc2_elim0_zero (a b : ℕ) :
    Fin.snoc (α := fun _ => ℕ) (Fin.snoc (α := fun _ => ℕ) Fin.elim0 a) b (0 : Fin 2) = a := by
  simp [Fin.snoc]

private theorem snoc2_elim0_one (a b : ℕ) :
    Fin.snoc (α := fun _ => ℕ) (Fin.snoc (α := fun _ => ℕ) Fin.elim0 a) b (1 : Fin 2) = b := by
  simp [Fin.snoc]

/-! ### MSO Definability of `Flows`, `TokenAtSlot`, `TokenLt`, and `evalUpdatesDMSOT` -/

section EvalUpdatesDMSOT

variable {X B U : Type u}

private noncomputable def flowsFormula [Fintype X] [DecidableEq X] [Fintype U]
    (val : U → VarUpdate X B) (x y : X) : OmegaMSOFormula U 2 0 :=
  let nX := Fintype.card X
  let eX : X ≃ Fin nX := Fintype.equivFin X
  let t₁ : Fin 2 := 0
  let t₂ : Fin 2 := 1
  let partAt : OmegaMSOFormula U 3 nX :=
    .imp (.and (leFormula t₁.castSucc 2) (leFormula 2 t₂.castSucc))
      (.disjList ((Finset.univ : Finset X).toList.map fun q =>
        .and (.mem 2 (eX q))
          (.conjList ((Finset.univ.erase q).toList.map fun q' =>
            OmegaMSOFormula.not (.mem 2 (eX q'))))))
  let stepAt : OmegaMSOFormula U 4 nX :=
    .imp (.and (.and (leFormula (Fin.castAdd 2 t₁) 2) (.lt 2 (Fin.castAdd 2 t₂))) (.prec 2 3))
      (.disjList ((Finset.univ : Finset (X × X)).toList.map fun ⟨q₁, q₂⟩ =>
        .and (.and (.mem 2 (eX q₁)) (.mem 3 (eX q₂)))
          (let _ := Classical.propDecidable
           finPredFormula (fun u : U => Sum.inl q₁ ∈ val u q₂) 3)))
  let body : OmegaMSOFormula U 2 nX :=
    .and (leFormula t₁ t₂)
      (.and (.and (.mem t₁ (eX x)) (.mem t₂ (eX y)))
        (.and (.all partAt) (.all (.all stepAt))))
  exSetN nX (body.reindex id (Fin.cast (Nat.zero_add nX).symm))

private theorem realize_flowsFormula [Fintype X] [DecidableEq X] [Fintype U]
    (val : U → VarUpdate X B) (x y : X) (us : ωSequence U) (t₁ t₂ : ℕ) :
    (flowsFormula val x y).Realize us ![t₁, t₂] Fin.elim0 ↔ Flows val us t₁ x t₂ y := by
  classical
  let nX := Fintype.card X
  let eX : X ≃ Fin nX := Fintype.equivFin X
  simp only [flowsFormula, realize_exSetN, OmegaMSOFormula.realize_reindex]
  have happ : ∀ W : Fin nX → Set ℕ,
      (Fin.append (Fin.elim0 : Fin 0 → Set ℕ) W) ∘ Fin.cast (Nat.zero_add nX).symm = W := by
    intro W
    ext j
    have hj : Fin.cast (Nat.zero_add nX).symm j = Fin.natAdd 0 j := Fin.ext (by simp)
    simp only [Function.comp_apply, hj, Fin.append_right]
  have hsn3 : ∀ (r : ℕ),
      Fin.snoc (α := fun _ => ℕ) (![t₁, t₂] ∘ id) r (Fin.castSucc (0 : Fin 2)) = t₁ ∧
      Fin.snoc (α := fun _ => ℕ) (![t₁, t₂] ∘ id) r (Fin.castSucc (1 : Fin 2)) = t₂ ∧
      Fin.snoc (α := fun _ => ℕ) (![t₁, t₂] ∘ id) r (2 : Fin 3) = r := by
    intro r
    exact ⟨by simp [Fin.snoc], by simp [Fin.snoc], by simp [Fin.snoc]⟩
  have hsn4 : ∀ (r r' : ℕ),
      Fin.snoc (α := fun _ => ℕ) (Fin.snoc (α := fun _ => ℕ) (![t₁, t₂] ∘ id) r) r'
        (Fin.castAdd 2 (0 : Fin 2)) = t₁ ∧
      Fin.snoc (α := fun _ => ℕ) (Fin.snoc (α := fun _ => ℕ) (![t₁, t₂] ∘ id) r) r'
        (Fin.castAdd 2 (1 : Fin 2)) = t₂ ∧
      Fin.snoc (α := fun _ => ℕ) (Fin.snoc (α := fun _ => ℕ) (![t₁, t₂] ∘ id) r) r' (2 : Fin 4) =
        r ∧
      Fin.snoc (α := fun _ => ℕ) (Fin.snoc (α := fun _ => ℕ) (![t₁, t₂] ∘ id) r) r' (3 : Fin 4) =
        r' := by
    intro r r'
    exact ⟨by simp [Fin.snoc], by simp [Fin.snoc], by simp [Fin.snoc], by simp [Fin.snoc]⟩
  constructor
  · rintro ⟨W, hbody⟩
    rw [happ W] at hbody
    simp only [OmegaMSOFormula.realize_and, realize_leFormula, OmegaMSOFormula.realize_mem,
      OmegaMSOFormula.realize_all, OmegaMSOFormula.realize_imp, OmegaMSOFormula.realize_disjList,
      OmegaMSOFormula.realize_lt, OmegaMSOFormula.realize_prec, List.mem_map, Finset.mem_toList,
      Finset.mem_univ, true_and] at hbody
    rcases hbody with ⟨hle, ⟨hx, hy⟩, hpart, hstep⟩
    have hle' : t₁ ≤ t₂ := hle
    have hx' : t₁ ∈ W (eX x) := hx
    have hy' : t₂ ∈ W (eX y) := hy
    have hex_q : ∀ r, t₁ ≤ r → r ≤ t₂ →
        ∃ q : X, r ∈ W (eX q) ∧ ∀ q' : X, q' ≠ q → r ∉ W (eX q') := by
      intro r hr1 hr2
      obtain ⟨h0, h1, h2⟩ := hsn3 r
      have hp := hpart r ⟨by rw [h0, h2]; exact hr1, by rw [h2, h1]; exact hr2⟩
      rcases hp with ⟨_, ⟨q, rfl⟩, hreal⟩
      simp only [OmegaMSOFormula.realize_and, OmegaMSOFormula.realize_mem,
        OmegaMSOFormula.realize_conjList, List.mem_map,
        Finset.mem_toList, Finset.mem_erase, h2] at hreal
      exact ⟨q, hreal.1, fun q' hne => hreal.2 _ ⟨q', ⟨hne, Finset.mem_univ q'⟩, rfl⟩⟩
    have hpath_ex : ∀ r : ℕ, ∃ q : X, (t₁ ≤ r → r ≤ t₂ → r ∈ W (eX q) ∧
        ∀ q' : X, q' ≠ q → r ∉ W (eX q')) := by
      intro r
      by_cases hr : t₁ ≤ r ∧ r ≤ t₂
      · obtain ⟨q, h1, h2⟩ := hex_q r hr.1 hr.2
        exact ⟨q, fun _ _ => ⟨h1, h2⟩⟩
      · exact ⟨x, fun h1 h2 => absurd ⟨h1, h2⟩ hr⟩
    choose path hpath using hpath_ex
    have huniq_at : ∀ r q, t₁ ≤ r → r ≤ t₂ → r ∈ W (eX q) → path r = q := by
      intro r q hr1 hr2 hmem
      by_contra hne
      exact (hpath r hr1 hr2).2 q (Ne.symm hne) hmem
    refine ⟨hle', path, huniq_at t₁ x le_rfl hle' hx', huniq_at t₂ y hle' le_rfl hy', ?_⟩
    intro r hr1 hr2
    obtain ⟨h0, h1, h2, h3⟩ := hsn4 r (r + 1)
    have hst := hstep r (r + 1) ⟨⟨by rw [h0, h2]; exact hr1, by rw [h2, h1]; exact hr2⟩,
      by rw [h2, h3]⟩
    rcases hst with ⟨_, ⟨⟨q₁, q₂⟩, rfl⟩, hreal⟩
    simp only [OmegaMSOFormula.realize_and, OmegaMSOFormula.realize_mem, realize_finPredFormula,
      h2, h3] at hreal
    have hq1 : path r = q₁ := huniq_at r q₁ hr1 (by omega) hreal.1.1
    have hq2 : path (r + 1) = q₂ := huniq_at (r + 1) q₂ (by omega) (by omega) hreal.1.2
    simpa [hq1, hq2] using hreal.2
  · rintro ⟨hle, path, hp1, hp2, htr⟩
    let W : Fin nX → Set ℕ := fun j => { r | t₁ ≤ r ∧ r ≤ t₂ ∧ path r = eX.symm j }
    refine ⟨W, ?_⟩
    rw [happ W]
    simp only [OmegaMSOFormula.realize_and, realize_leFormula, OmegaMSOFormula.realize_mem,
      OmegaMSOFormula.realize_all, OmegaMSOFormula.realize_imp, OmegaMSOFormula.realize_disjList,
      OmegaMSOFormula.realize_lt, OmegaMSOFormula.realize_prec, List.mem_map, Finset.mem_toList,
      Finset.mem_univ, true_and]
    refine ⟨hle, ⟨?_, ?_⟩, ?_, ?_⟩
    · change t₁ ≤ t₁ ∧ t₁ ≤ t₂ ∧ path t₁ = eX.symm (eX x)
      simp [hle, hp1]
    · change t₁ ≤ t₂ ∧ t₂ ≤ t₂ ∧ path t₂ = eX.symm (eX y)
      simp [hle, hp2]
    · rintro r ⟨hr1, hr2⟩
      obtain ⟨h0, h1, h2⟩ := hsn3 r
      rw [h0, h2] at hr1
      rw [h2, h1] at hr2
      refine ⟨_, ⟨path r, rfl⟩, ?_⟩
      simp only [OmegaMSOFormula.realize_and, OmegaMSOFormula.realize_mem,
        OmegaMSOFormula.realize_conjList, List.mem_map,
        Finset.mem_toList, Finset.mem_erase, h2]
      refine ⟨?_, ?_⟩
      · change t₁ ≤ r ∧ r ≤ t₂ ∧ path r = eX.symm (eX (path r))
        simp [hr1, hr2]
      · rintro _ ⟨q', ⟨hne, _⟩, rfl⟩ hmem
        change t₁ ≤ r ∧ r ≤ t₂ ∧ path r = eX.symm (eX q') at hmem
        rw [Equiv.symm_apply_apply] at hmem
        exact hne hmem.2.2.symm
    · rintro r r' ⟨⟨hr1, hr2⟩, hprec⟩
      obtain ⟨h0, h1, h2, h3⟩ := hsn4 r r'
      rw [h0, h2] at hr1
      rw [h2, h1] at hr2
      rw [h2, h3] at hprec
      have hr' : r' = r + 1 := hprec
      subst hr'
      refine ⟨_, ⟨(path r, path (r + 1)), rfl⟩, ?_⟩
      simp only [OmegaMSOFormula.realize_and, OmegaMSOFormula.realize_mem, realize_finPredFormula,
        h2, h3]
      refine ⟨⟨?_, ?_⟩, htr r hr1 hr2⟩
      · change t₁ ≤ r ∧ r ≤ t₂ ∧ path r = eX.symm (eX (path r))
        simp [hr1, show r ≤ t₂ by omega]
      · change t₁ ≤ r + 1 ∧ r + 1 ≤ t₂ ∧ path (r + 1) = eX.symm (eX (path (r + 1)))
        simp [show t₁ ≤ r + 1 by omega, show r + 1 ≤ t₂ by omega]

private noncomputable def tokenAtSlotFormula [Fintype X] [DecidableEq X] [Fintype U]
    (val : U → VarUpdate X B) (y : X) (i : Fin (maxRhsBound val))
    (w : X) (k : Fin (maxRhsBound val)) : OmegaMSOFormula U 2 0 :=
  let inrCase : OmegaMSOFormula U 2 0 :=
    if y = w ∧ i = k then
      .and (.eq 0 1)
        (let _ := Classical.propDecidable
         finPredFormula (fun u : U =>
           ∃ h : k.val < (val u w).length, ∃ b, (val u w)[k.val] = Sum.inr b) 1)
    else .bot
  let inlCase : OmegaMSOFormula U 2 0 :=
    .ex (.and (.prec 2 1)
      (.disjList ((Finset.univ : Finset X).toList.map fun x =>
        .and (let _ := Classical.propDecidable
              finPredFormula (fun u : U =>
                ∃ h : k.val < (val u w).length, (val u w)[k.val] = Sum.inl x) 1)
          ((flowsFormula val y x).reindex ![0, 2] Fin.elim0))))
  .or inrCase inlCase

private theorem realize_tokenAtSlotFormula [Fintype X] [DecidableEq X] [Fintype U]
    (val : U → VarUpdate X B) (y : X) (i : Fin (maxRhsBound val))
    (w : X) (k : Fin (maxRhsBound val)) (us : ωSequence U) (t r : ℕ) :
    (tokenAtSlotFormula val y i w k).Realize us ![t, r] Fin.elim0 ↔
      TokenAtSlot val us (y, i, t) r w k.val := by
  classical
  have hsn : ∀ r' : ℕ,
      Fin.snoc (α := fun _ => ℕ) ![t, r] r' (0 : Fin 3) = t ∧
      Fin.snoc (α := fun _ => ℕ) ![t, r] r' (1 : Fin 3) = r ∧
      Fin.snoc (α := fun _ => ℕ) ![t, r] r' (2 : Fin 3) = r' := by
    intro r'; exact ⟨by simp [Fin.snoc], by simp [Fin.snoc], by simp [Fin.snoc]⟩
  simp only [tokenAtSlotFormula, OmegaMSOFormula.realize_or, OmegaMSOFormula.realize_ex,
    OmegaMSOFormula.realize_and, OmegaMSOFormula.realize_prec, OmegaMSOFormula.realize_disjList,
    List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and]
  constructor
  · rintro (h1 | ⟨r', hr', _, ⟨x, rfl⟩, hreal⟩)
    · split_ifs at h1 with hyi
      · rcases hyi with ⟨rfl, rfl⟩
        simp only [OmegaMSOFormula.realize_and, OmegaMSOFormula.realize_eq,
          realize_finPredFormula, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one] at h1
        rcases h1 with ⟨rfl, hk, b, hget⟩
        exact ⟨hk, by simp [hget]⟩
      · simp at h1
    · obtain ⟨_, h1, h2⟩ := hsn r'
      rw [h1, h2] at hr'
      simp only [OmegaMSOFormula.realize_and, realize_finPredFormula,
        OmegaMSOFormula.realize_reindex, h1, elim0_comp_elim0] at hreal
      rcases hreal with ⟨⟨hk, hget⟩, hfl⟩
      have hvec : Fin.snoc ![t, r] r' ∘ ![0, 2] = ![t, r'] := by
        ext j; fin_cases j <;> simp
      rw [hvec, realize_flowsFormula] at hfl
      refine ⟨hk, ?_⟩
      simp only [hget, show 0 < r by omega, show r - 1 = r' by omega, true_and]
      exact hfl
  · rintro ⟨hk, hmatch⟩
    cases hget : (val (us r) w)[k.val]'hk with
    | inr b =>
      simp only [hget] at hmatch
      rcases hmatch with ⟨ht, hw, hi⟩
      have hi' : i = k := Fin.ext hi
      left
      simp only [hw, hi', and_self, ↓reduceIte, OmegaMSOFormula.realize_and,
        OmegaMSOFormula.realize_eq, realize_finPredFormula, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact ⟨ht, hk, b, hget⟩
    | inl x =>
      simp only [hget] at hmatch
      rcases hmatch with ⟨hrpos, hfl⟩
      obtain ⟨_, h1, h2⟩ := hsn (r - 1)
      right
      refine ⟨r - 1, by rw [h1, h2]; omega, _, ⟨x, rfl⟩, ?_⟩
      simp only [OmegaMSOFormula.realize_and, realize_finPredFormula,
        OmegaMSOFormula.realize_reindex, h1, elim0_comp_elim0]
      refine ⟨⟨hk, hget⟩, ?_⟩
      have hvec : Fin.snoc ![t, r] (r - 1) ∘ ![0, 2] = ![t, r - 1] := by
        ext j; fin_cases j <;> simp
      rw [hvec, realize_flowsFormula]
      exact hfl

private noncomputable def tokenLtFormula [Fintype X] [DecidableEq X] [Fintype U]
    (val : U → VarUpdate X B) (y₁ : X) (i₁ : Fin (maxRhsBound val))
    (y₂ : X) (i₂ : Fin (maxRhsBound val)) : OmegaMSOFormula U 2 0 :=
  let SlotTriple := X × Fin (maxRhsBound val) × Fin (maxRhsBound val)
  .ex (.disjList ((Finset.univ : Finset SlotTriple).toList.filterMap fun ⟨w, k₁, k₂⟩ =>
    if k₁.val < k₂.val then
      some (.and ((tokenAtSlotFormula val y₁ i₁ w k₁).reindex ![0, 2] Fin.elim0)
        ((tokenAtSlotFormula val y₂ i₂ w k₂).reindex ![1, 2] Fin.elim0))
    else none))

private theorem realize_tokenLtFormula [Fintype X] [DecidableEq X] [Fintype U]
    (val : U → VarUpdate X B) (y₁ : X) (i₁ : Fin (maxRhsBound val))
    (y₂ : X) (i₂ : Fin (maxRhsBound val)) (us : ωSequence U) (t₁ t₂ : ℕ) :
    (tokenLtFormula val y₁ i₁ y₂ i₂).Realize us ![t₁, t₂] Fin.elim0 ↔
      TokenLt val us (y₁, i₁, t₁) (y₂, i₂, t₂) := by
  simp only [tokenLtFormula, OmegaMSOFormula.realize_ex, OmegaMSOFormula.realize_disjList,
    List.mem_filterMap, Finset.mem_toList, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨r, _, ⟨⟨w, k₁, k₂⟩, hopt⟩, hreal⟩
    simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hopt
    rcases hopt with ⟨hlt, rfl⟩
    simp only [OmegaMSOFormula.realize_and, OmegaMSOFormula.realize_reindex,
      elim0_comp_elim0] at hreal
    have hv1 : Fin.snoc ![t₁, t₂] r ∘ ![0, 2] = ![t₁, r] := by ext j; fin_cases j <;> rfl
    have hv2 : Fin.snoc ![t₁, t₂] r ∘ ![1, 2] = ![t₂, r] := by ext j; fin_cases j <;> rfl
    rw [hv1, hv2, realize_tokenAtSlotFormula, realize_tokenAtSlotFormula] at hreal
    exact ⟨r, w, k₁.val, k₂.val, hlt, hreal.1, hreal.2⟩
  · rintro ⟨r, w, k₁, k₂, hlt, hs1, hs2⟩
    have hk₁ : k₁ < maxRhsBound val := lt_trans hs1.1 (length_lt_maxRhsBound val (us r) w)
    have hk₂ : k₂ < maxRhsBound val := lt_trans hs2.1 (length_lt_maxRhsBound val (us r) w)
    refine ⟨r, _, ⟨(w, ⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩), by simp only [hlt, ↓reduceIte]; rfl⟩, ?_⟩
    simp only [OmegaMSOFormula.realize_and, OmegaMSOFormula.realize_reindex, elim0_comp_elim0]
    have hv1 : Fin.snoc ![t₁, t₂] r ∘ ![0, 2] = ![t₁, r] := by ext j; fin_cases j <;> rfl
    have hv2 : Fin.snoc ![t₁, t₂] r ∘ ![1, 2] = ![t₂, r] := by ext j; fin_cases j <;> rfl
    rw [hv1, hv2, realize_tokenAtSlotFormula, realize_tokenAtSlotFormula]
    exact ⟨hs1, hs2⟩

private noncomputable def aliveLabelFormula [Fintype X] [DecidableEq X] [Fintype U]
    (val : U → VarUpdate X B) (f : X) (y : X) (i : Fin (maxRhsBound val)) (b : B) :
    OmegaMSOFormula U 1 0 :=
  .and
    (let _ := Classical.propDecidable
     finPredFormula (fun u : U =>
       ∃ h : i.val < (val u y).length, (val u y)[i.val] = Sum.inr b) 0)
    (.ex (flowsFormula val y f))

private theorem realize_aliveLabelFormula [Fintype X] [DecidableEq X] [Fintype U]
    (val : U → VarUpdate X B) (f : X) (y : X) (i : Fin (maxRhsBound val)) (b : B)
    (us : ωSequence U) (t : ℕ) :
    (aliveLabelFormula val f y i b).Realize us ![t] Fin.elim0 ↔
      tokenLabel val us y i t = some b ∧ ∃ n : ℕ, (y, i, t) ∈ evalTokens val us (n + 1) f := by
  classical
  simp only [aliveLabelFormula, OmegaMSOFormula.realize_and, realize_finPredFormula,
    OmegaMSOFormula.realize_ex]
  have hsn : ∀ n : ℕ, Fin.snoc ![t] n = ![t, n] := fun n => by ext j; fin_cases j <;> rfl
  constructor
  · rintro ⟨⟨hi, hget⟩, n, hfl⟩
    rw [hsn n, realize_flowsFormula] at hfl
    have hlab : tokenLabel val us y i t = some b :=
      (tokenLabel_eq_some_iff val us y i t b).mpr ⟨hi, hget⟩
    exact ⟨hlab, n, (mem_evalTokens_iff_flows val us n f y i t).mpr ⟨⟨b, hlab⟩, hfl⟩⟩
  · rintro ⟨hlab, n, hmem⟩
    obtain ⟨_, hfl⟩ := (mem_evalTokens_iff_flows val us n f y i t).mp hmem
    obtain ⟨hi, hget⟩ := (tokenLabel_eq_some_iff val us y i t b).mp hlab
    exact ⟨⟨hi, hget⟩, n, by rw [hsn n, realize_flowsFormula]; exact hfl⟩

private noncomputable def aliveAnyFormula [Fintype X] [DecidableEq X] [Fintype U]
    [Fintype B] (val : U → VarUpdate X B) (f : X) (y : X)
    (i : Fin (maxRhsBound val)) : OmegaMSOFormula U 1 0 :=
  .disjList ((Finset.univ : Finset B).toList.map fun b => aliveLabelFormula val f y i b)

/-- Explicit `ω-DMSOT` evaluating any finite alphabet `U` of copyless, `f`-append-only updates. -/
noncomputable def evalUpdatesDMSOT [Fintype X] [DecidableEq X] [Fintype U]
    [Fintype B] (val : U → VarUpdate X B) (f : X) : OmegaDMSOT U B :=
  let Copy := X × Fin (maxRhsBound val)
  let eC : Copy ≃ Fin (Fintype.card Copy) := Fintype.equivFin Copy
  { copyCount := Fintype.card Copy
    dom :=
      .all (.ex (.and (.lt 0 1)
        (.disjList ((Finset.univ : Finset Copy).toList.map fun ⟨y, i⟩ =>
          (aliveAnyFormula val f y i).reindex ![1] Fin.elim0))))
    node := fun c b =>
      let ⟨y, i⟩ := eC.symm c
      aliveLabelFormula val f y i b
    edge := fun c₁ c₂ =>
      let ⟨y₁, i₁⟩ := eC.symm c₁
      let ⟨y₂, i₂⟩ := eC.symm c₂
      .and (.and ((aliveAnyFormula val f y₁ i₁).reindex ![0] Fin.elim0)
          ((aliveAnyFormula val f y₂ i₂).reindex ![1] Fin.elim0))
        (.and (tokenLtFormula val y₁ i₁ y₂ i₂)
          (.not (.ex (.disjList ((Finset.univ : Finset Copy).toList.map fun ⟨y₃, i₃⟩ =>
            .and ((aliveAnyFormula val f y₃ i₃).reindex ![2] Fin.elim0)
              (.and ((tokenLtFormula val y₁ i₁ y₃ i₃).reindex ![0, 2] Fin.elim0)
                ((tokenLtFormula val y₃ i₃ y₂ i₂).reindex ![2, 1] Fin.elim0))))))) }

/-- `evalUpdatesDMSOT val f` defines the exact relation `(us, w')` where `runVal (us.map val) n f`
converges to `w'`. -/
theorem evalUpdatesDMSOT_rel [Fintype X] [DecidableEq X] [Fintype U]
    [Fintype B] (val : U → VarUpdate X B) (f : X)
    (hcop : ∀ u : U, (val u).IsCopyless) (happ : ∀ u : U, (val u).IsAppendOnly f) :
    (evalUpdatesDMSOT val f).rel =
      { p : ωSequence U × ωSequence B | ConvergesTo (fun n => runVal (p.1.map val) n f) p.2 } := by
  classical
  let Copy := X × Fin (maxRhsBound val)
  let eC : Copy ≃ Fin (Fintype.card Copy) := Fintype.equivFin Copy
  let D := evalUpdatesDMSOT val f
  have halive_iff : ∀ (us : ωSequence U) (y : X) (i : Fin (maxRhsBound val)) (t : ℕ),
      (aliveAnyFormula val f y i).Realize us ![t] Fin.elim0 ↔
        ∃ n : ℕ, (y, i, t) ∈ evalTokens val us (n + 1) f := by
    intro us y i t
    simp only [aliveAnyFormula, OmegaMSOFormula.realize_disjList, List.mem_map,
      Finset.mem_toList, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨b, rfl⟩, hreal⟩
      exact ((realize_aliveLabelFormula val f y i b us t).mp hreal).2
    · rintro ⟨n, hmem⟩
      obtain ⟨_, b, hb⟩ := evalTokens_spec val us (n + 1) f (y, i, t) hmem
      exact ⟨_, ⟨b, rfl⟩, (realize_aliveLabelFormula val f y i b us t).mpr ⟨hb, n, hmem⟩⟩
  have hdom_iff : ∀ us : ωSequence U,
      D.dom.Realize us Fin.elim0 Fin.elim0 ↔
        ∀ k : ℕ, ∃ n : ℕ, k ≤ (runVal (us.map val) n f).length := by
    intro us
    have hdom_unfold : D.dom.Realize us Fin.elim0 Fin.elim0 ↔
        ∀ t₀ : ℕ, ∃ t : ℕ, t₀ < t ∧ ∃ (y : X) (i : Fin (maxRhsBound val)) (n : ℕ),
          (y, i, t) ∈ evalTokens val us (n + 1) f := by
      simp only [D, evalUpdatesDMSOT, OmegaMSOFormula.realize_all, OmegaMSOFormula.realize_ex,
        OmegaMSOFormula.realize_and, OmegaMSOFormula.realize_lt, OmegaMSOFormula.realize_disjList,
        List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and]
      refine forall_congr' fun t₀ => exists_congr fun t => ?_
      have hv : Fin.snoc (Fin.snoc (α := fun _ => ℕ) Fin.elim0 t₀) t ∘ ![1] = ![t] := by
        ext j; fin_cases j; simp [Fin.snoc]
      rw [snoc2_elim0_zero, snoc2_elim0_one]
      refine and_congr_right fun _ => ?_
      constructor
      · rintro ⟨_, ⟨⟨y, i⟩, rfl⟩, hr⟩
        rw [OmegaMSOFormula.realize_reindex, hv, elim0_comp_elim0, halive_iff] at hr
        exact ⟨y, i, hr⟩
      · rintro ⟨y, i, n, hmem⟩
        refine ⟨_, ⟨(y, i), rfl⟩, ?_⟩
        rw [OmegaMSOFormula.realize_reindex, hv, elim0_comp_elim0, halive_iff]
        exact ⟨n, hmem⟩
    rw [hdom_unfold]
    constructor
    · intro hinf k
      induction k with
      | zero => exact ⟨0, by simp⟩
      | succ k ih =>
        obtain ⟨n, hn⟩ := ih
        obtain ⟨t, ht, y, i, m, hmem⟩ := hinf n
        let N := max n (m + 1)
        have hpref_n : evalTokens val us n f <+: evalTokens val us N f :=
          evalTokens_prefix_le val f happ us (le_max_left _ _)
        have hpref_m : evalTokens val us (m + 1) f <+: evalTokens val us N f :=
          evalTokens_prefix_le val f happ us (le_max_right _ _)
        have hmemN : (y, i, t) ∈ evalTokens val us N f := hpref_m.subset hmem
        have hnotn : (y, i, t) ∉ evalTokens val us n f := fun h => by
          have hlt := (evalTokens_spec val us n f (y, i, t) h).1
          dsimp only at hlt
          omega
        rcases hpref_n with ⟨suf, hsuf⟩
        have hsuf_ne : suf ≠ [] := by
          intro hnil; rw [hnil, List.append_nil] at hsuf
          exact hnotn (hsuf ▸ hmemN)
        have hlenN : (evalTokens val us n f).length + 1 ≤ (evalTokens val us N f).length := by
          rw [← hsuf, List.length_append]
          have := List.length_pos_iff.mpr hsuf_ne; omega
        refine ⟨N, ?_⟩
        rw [← evalTokens_length_eq] at hn ⊢
        omega
    · intro hgrow t₀
      let B0 : ℕ := (t₀ + 1) * Fintype.card Copy
      obtain ⟨n, hn⟩ := hgrow (B0 + 1)
      rw [← evalTokens_length_eq] at hn
      by_contra hno
      push Not at hno
      have hsub : (evalTokens val us n f).toFinset ⊆
          (Finset.univ : Finset Copy).biUnion fun c =>
            (Finset.range (t₀ + 1)).image fun t => (c.1, c.2, t) := by
        intro p hp
        rw [List.mem_toFinset] at hp
        have hle : p.2.2 ≤ t₀ := by
          by_contra hgt
          cases n with
          | zero => simp [evalTokens_zero] at hp
          | succ m => exact hno p.2.2 (by omega) p.1 p.2.1 m hp
        exact Finset.mem_biUnion.mpr ⟨(p.1, p.2.1), Finset.mem_univ _,
          Finset.mem_image.mpr ⟨p.2.2, Finset.mem_range.mpr (by omega), rfl⟩⟩
      have hcard_le : (evalTokens val us n f).length ≤ B0 := by
        rw [← List.toFinset_card_of_nodup ((evalTokens_nodup_disjoint val hcop us n).1 f)]
        calc ((evalTokens val us n f).toFinset).card
            ≤ ((Finset.univ : Finset Copy).biUnion fun c =>
                (Finset.range (t₀ + 1)).image fun t => (c.1, c.2, t)).card :=
              Finset.card_le_card hsub
          _ ≤ ∑ c : Copy, ((Finset.range (t₀ + 1)).image fun t => (c.1, c.2, t)).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _c : Copy, (t₀ + 1) := by
              refine Finset.sum_le_sum fun c _ => ?_
              exact le_trans Finset.card_image_le (by simp)
          _ = B0 := by simp [B0, Nat.mul_comm]
      omega
  have hrealize_grow : ∀ (us : ωSequence U)
      (hgrow : ∀ k : ℕ, ∃ n : ℕ, k ≤ (runVal (us.map val) n f).length),
      ∃ w' : ωSequence B,
        ConvergesTo (fun n => runVal (us.map val) n f) w' ∧
        D.toNMSOT.RealizesOn us Fin.elim0 w' := by
    intro us hgrow
    have htok_len : ∀ k : ℕ, ∃ n : ℕ, k < (evalTokens val us n f).length := by
      intro k
      obtain ⟨n, hn⟩ := hgrow (k + 1)
      rw [← evalTokens_length_eq] at hn
      exact ⟨n, by omega⟩
    let stepOf : ℕ → ℕ := fun j => Nat.find (htok_len j)
    have hstep_lt : ∀ j : ℕ, j < (evalTokens val us (stepOf j) f).length :=
      fun j => Nat.find_spec (htok_len j)
    let tok : ℕ → X × Fin (maxRhsBound val) × ℕ :=
      fun j => (evalTokens val us (stepOf j) f)[j]'(hstep_lt j)
    have htok_at : ∀ (j n : ℕ) (hj : j < (evalTokens val us n f).length),
        (evalTokens val us n f)[j]'hj = tok j := by
      intro j n hj
      let M := max n (stepOf j)
      rcases evalTokens_prefix_le val f happ us (le_max_left n (stepOf j)) with ⟨s1, hs1⟩
      rcases evalTokens_prefix_le val f happ us (le_max_right n (stepOf j)) with ⟨s2, hs2⟩
      have hM1 : evalTokens val us M f = evalTokens val us n f ++ s1 := hs1.symm
      have hM2 : evalTokens val us M f = evalTokens val us (stepOf j) f ++ s2 := hs2.symm
      have h1 : (evalTokens val us n f)[j]'hj =
          (evalTokens val us M f)[j]'(lt_of_lt_of_le hj
            (by rw [hM1, List.length_append]; omega)) := by
        simp [hM1, List.getElem_append_left hj]
      have h2 : tok j =
          (evalTokens val us M f)[j]'(lt_of_lt_of_le (hstep_lt j)
            (by rw [hM2, List.length_append]; omega)) := by
        simp [tok, hM2, List.getElem_append_left (hstep_lt j)]
      exact h1.trans h2.symm
    let w' : ωSequence B :=
      ⟨fun j => (runVal (us.map val) (stepOf j) f)[j]'(by
        rw [← evalTokens_length_eq]; exact hstep_lt j)⟩
    have hconv : ConvergesTo (fun n => runVal (us.map val) n f) w' := by
      refine ⟨fun n => ?_, hgrow⟩
      apply List.ext_getElem (by simp)
      intro j hj _
      have hj' : j < (evalTokens val us n f).length := by rwa [evalTokens_length_eq]
      have hlab1 := evalTokens_getElem_label val us n f j hj'
      have hlab2 := evalTokens_getElem_label val us (stepOf j) f j (hstep_lt j)
      rw [htok_at j n hj'] at hlab1
      have hsome := hlab1.symm.trans hlab2
      simpa [w'] using Option.some.inj hsome
    have hact_iff : ∀ (c : Fin (Fintype.card Copy)) (t : ℕ),
        (c, t) ∈ D.toNMSOT.ActiveNodes us Fin.elim0 ↔
          ∃ n : ℕ, ((eC.symm c).1, (eC.symm c).2, t) ∈ evalTokens val us (n + 1) f := by
      intro c t
      change (∃ b : B, (aliveLabelFormula val f (eC.symm c).1 (eC.symm c).2 b).Realize us
        ![t] Fin.elim0) ↔ _
      constructor
      · rintro ⟨b, hreal⟩
        exact ((realize_aliveLabelFormula val f _ _ b us t).mp hreal).2
      · rintro ⟨n, hmem⟩
        obtain ⟨_, b, hb⟩ := evalTokens_spec val us (n + 1) f _ hmem
        exact ⟨b, (realize_aliveLabelFormula val f _ _ b us t).mpr ⟨hb, n, hmem⟩⟩
    have htok_mem : ∀ j : ℕ, ∃ n : ℕ, tok j ∈ evalTokens val us (n + 1) f := by
      intro j
      have hpos : 0 < stepOf j := by
        by_contra h0
        have h0' : stepOf j = 0 := by omega
        have hlt := hstep_lt j
        rw [h0', evalTokens_zero] at hlt
        simp at hlt
      refine ⟨stepOf j - 1, ?_⟩
      rw [show stepOf j - 1 + 1 = stepOf j by omega]
      exact List.getElem_mem (hstep_lt j)
    have htok_act : ∀ j : ℕ,
        (eC ((tok j).1, (tok j).2.1), (tok j).2.2) ∈ D.toNMSOT.ActiveNodes us Fin.elim0 := by
      intro j
      rw [hact_iff]
      simp only [Equiv.symm_apply_apply]
      exact htok_mem j
    have htok_inj : Function.Injective tok := by
      intro j₁ j₂ heq
      let M := max (stepOf j₁) (stepOf j₂)
      have hlt1 : j₁ < (evalTokens val us M f).length :=
        lt_of_lt_of_le (hstep_lt j₁)
          (evalTokens_prefix_le val f happ us (le_max_left _ _)).length_le
      have hlt2 : j₂ < (evalTokens val us M f).length :=
        lt_of_lt_of_le (hstep_lt j₂)
          (evalTokens_prefix_le val f happ us (le_max_right _ _)).length_le
      have h1 := htok_at j₁ M hlt1
      have h2 := htok_at j₂ M hlt2
      exact (List.Nodup.getElem_inj_iff ((evalTokens_nodup_disjoint val hcop us M).1 f)).mp
        (h1.trans (heq.trans h2.symm))
    have htok_surj : ∀ (p : D.toNMSOT.ActiveNodes us Fin.elim0),
        ∃ j : ℕ, (eC ((tok j).1, (tok j).2.1), (tok j).2.2) = p.1 := by
      rintro ⟨⟨c, t⟩, hact⟩
      obtain ⟨n, hmem⟩ := (hact_iff c t).mp hact
      obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hmem
      refine ⟨j, ?_⟩
      have htokj : tok j = ((eC.symm c).1, (eC.symm c).2, t) :=
        (htok_at j (n + 1) hj).symm.trans hget
      rw [htokj]
      exact Prod.ext (eC.apply_symm_apply c) rfl
    let eFun : ℕ → D.toNMSOT.ActiveNodes us Fin.elim0 :=
      fun j => ⟨(eC ((tok j).1, (tok j).2.1), (tok j).2.2), htok_act j⟩
    have he_bij : Function.Bijective eFun := by
      constructor
      · intro j₁ j₂ h
        have h1 : eC ((tok j₁).1, (tok j₁).2.1) = eC ((tok j₂).1, (tok j₂).2.1) :=
          congrArg (fun x => x.1.1) h
        have h2 : (tok j₁).2.2 = (tok j₂).2.2 := congrArg (fun x => x.1.2) h
        have hc : ((tok j₁).1, (tok j₁).2.1) = ((tok j₂).1, (tok j₂).2.1) := eC.injective h1
        rcases Prod.mk.inj hc with ⟨hfst, hsnd⟩
        have htok_eq : tok j₁ = tok j₂ := Prod.ext hfst (Prod.ext hsnd h2)
        exact htok_inj htok_eq
      · intro p
        obtain ⟨j, hj⟩ := htok_surj p
        exact ⟨j, Subtype.ext hj⟩
    let e : ℕ ≃ D.toNMSOT.ActiveNodes us Fin.elim0 := Equiv.ofBijective eFun he_bij
    have hlt_tok : ∀ j₁ j₂ : ℕ, TokenLt val us (tok j₁) (tok j₂) ↔ j₁ < j₂ := by
      intro j₁ j₂
      let M := max (stepOf j₁) (stepOf j₂) + 1
      have hlt1 : j₁ < (evalTokens val us M f).length :=
        lt_of_lt_of_le (hstep_lt j₁)
          (evalTokens_prefix_le val f happ us (by omega : stepOf j₁ ≤ M)).length_le
      have hlt2 : j₂ < (evalTokens val us M f).length :=
        lt_of_lt_of_le (hstep_lt j₂)
          (evalTokens_prefix_le val f happ us (by omega : stepOf j₂ ≤ M)).length_le
      have hmem1 : tok j₁ ∈ evalTokens val us M f := (htok_at j₁ M hlt1) ▸ List.getElem_mem hlt1
      have hmem2 : tok j₂ ∈ evalTokens val us M f := (htok_at j₂ M hlt2) ▸ List.getElem_mem hlt2
      rw [← appearsBefore_evalTokens_iff val hcop us (max (stepOf j₁) (stepOf j₂)) f hmem1 hmem2]
      have hnodup := (evalTokens_nodup_disjoint val hcop us M).1 f
      constructor
      · rintro ⟨a, b, ha, hb, hab, hga, hgb⟩
        have ha' : a = j₁ :=
          (List.Nodup.getElem_inj_iff hnodup).mp (hga.trans (htok_at j₁ M hlt1).symm)
        have hb' : b = j₂ :=
          (List.Nodup.getElem_inj_iff hnodup).mp (hgb.trans (htok_at j₂ M hlt2).symm)
        omega
      · intro hlt
        exact ⟨j₁, j₂, hlt1, hlt2, hlt, htok_at j₁ M hlt1, htok_at j₂ M hlt2⟩
    refine ⟨w', hconv, (hdom_iff us).mpr hgrow, ?_, e, ?_, ?_⟩
    · intro c t b₁ b₂ h1 h2
      have h1' := ((realize_aliveLabelFormula val f _ _ b₁ us t).mp h1).1
      have h2' := ((realize_aliveLabelFormula val f _ _ b₂ us t).mp h2).1
      exact Option.some.inj (h1'.symm.trans h2')
    · intro j
      have hej : (e j).1 = (eC ((tok j).1, (tok j).2.1), (tok j).2.2) := rfl
      change (aliveLabelFormula val f (eC.symm (e j).1.1).1 (eC.symm (e j).1.1).2 (w' j)).Realize
        us ![(e j).1.2] Fin.elim0
      rw [hej]
      dsimp only
      rw [Equiv.symm_apply_apply, realize_aliveLabelFormula]
      have hmem : tok j ∈ evalTokens val us (stepOf j) f := List.getElem_mem (hstep_lt j)
      exact ⟨evalTokens_getElem_label val us (stepOf j) f j (hstep_lt j), htok_mem j⟩
    · intro j₁ j₂
      change (D.edge (e j₁).1.1 (e j₂).1.1).Realize us ![(e j₁).1.2, (e j₂).1.2] Fin.elim0 ↔
        j₂ = j₁ + 1
      have he1 : (e j₁).1 = (eC ((tok j₁).1, (tok j₁).2.1), (tok j₁).2.2) := rfl
      have he2 : (e j₂).1 = (eC ((tok j₂).1, (tok j₂).2.1), (tok j₂).2.2) := rfl
      rw [he1, he2]
      dsimp only [D, evalUpdatesDMSOT]
      change ((((aliveAnyFormula val f (eC.symm (eC ((tok j₁).1, (tok j₁).2.1))).1
              (eC.symm (eC ((tok j₁).1, (tok j₁).2.1))).2).reindex ![0] Fin.elim0).and
            ((aliveAnyFormula val f (eC.symm (eC ((tok j₂).1, (tok j₂).2.1))).1
              (eC.symm (eC ((tok j₂).1, (tok j₂).2.1))).2).reindex ![1] Fin.elim0)).and
          ((tokenLtFormula val (eC.symm (eC ((tok j₁).1, (tok j₁).2.1))).1
              (eC.symm (eC ((tok j₁).1, (tok j₁).2.1))).2
              (eC.symm (eC ((tok j₂).1, (tok j₂).2.1))).1
              (eC.symm (eC ((tok j₂).1, (tok j₂).2.1))).2).and
            (.not (.ex (.disjList ((Finset.univ : Finset Copy).toList.map fun ⟨y₃, i₃⟩ =>
              .and ((aliveAnyFormula val f y₃ i₃).reindex ![2] Fin.elim0)
                (.and ((tokenLtFormula val (eC.symm (eC ((tok j₁).1, (tok j₁).2.1))).1
                    (eC.symm (eC ((tok j₁).1, (tok j₁).2.1))).2 y₃ i₃).reindex ![0, 2] Fin.elim0)
                  ((tokenLtFormula val y₃ i₃ (eC.symm (eC ((tok j₂).1, (tok j₂).2.1))).1
                    (eC.symm (eC ((tok j₂).1, (tok j₂).2.1))).2).reindex
                      ![2, 1] Fin.elim0)))))))).Realize us
          ![(tok j₁).2.2, (tok j₂).2.2] Fin.elim0 ↔ j₂ = j₁ + 1
      simp only [Equiv.symm_apply_apply, OmegaMSOFormula.realize_and,
        OmegaMSOFormula.realize_reindex, OmegaMSOFormula.realize_not, OmegaMSOFormula.realize_ex,
        OmegaMSOFormula.realize_disjList, List.mem_map, Finset.mem_toList, Finset.mem_univ,
        true_and, elim0_comp_elim0]
      have h0 : ![(tok j₁).2.2, (tok j₂).2.2] ∘ ![0] = ![(tok j₁).2.2] := by
        ext r; fin_cases r; rfl
      have h1 : ![(tok j₁).2.2, (tok j₂).2.2] ∘ ![1] = ![(tok j₂).2.2] := by
        ext r; fin_cases r; rfl
      rw [h0, h1, halive_iff, halive_iff, realize_tokenLtFormula, hlt_tok]
      have hmid_iff : (∃ t₃ : ℕ, ∃ φ', (∃ c₃ : Copy,
          ((aliveAnyFormula val f c₃.1 c₃.2).reindex ![2] Fin.elim0).and
            (((tokenLtFormula val (tok j₁).1 (tok j₁).2.1 c₃.1 c₃.2).reindex
                ![0, 2] Fin.elim0).and
              ((tokenLtFormula val c₃.1 c₃.2 (tok j₂).1 (tok j₂).2.1).reindex ![2, 1] Fin.elim0))
            = φ') ∧ φ'.Realize us (Fin.snoc ![(tok j₁).2.2, (tok j₂).2.2] t₃) Fin.elim0) ↔
          ∃ j₃ : ℕ, j₁ < j₃ ∧ j₃ < j₂ := by
        constructor
        · rintro ⟨t₃, _, ⟨⟨y₃, i₃⟩, rfl⟩, hreal⟩
          simp only [OmegaMSOFormula.realize_and, OmegaMSOFormula.realize_reindex,
            elim0_comp_elim0] at hreal
          have hv2 : Fin.snoc ![(tok j₁).2.2, (tok j₂).2.2] t₃ ∘ ![2] = ![t₃] := by
            ext r; fin_cases r; rfl
          have hv02 : Fin.snoc ![(tok j₁).2.2, (tok j₂).2.2] t₃ ∘ ![0, 2] =
              ![(tok j₁).2.2, t₃] := by ext r; fin_cases r <;> rfl
          have hv21 : Fin.snoc ![(tok j₁).2.2, (tok j₂).2.2] t₃ ∘ ![2, 1] =
              ![t₃, (tok j₂).2.2] := by ext r; fin_cases r <;> rfl
          rw [hv2, hv02, hv21, halive_iff, realize_tokenLtFormula, realize_tokenLtFormula] at hreal
          rcases hreal with ⟨hal3, hlt13, hlt32⟩
          have hact3 : (eC (y₃, i₃), t₃) ∈ D.toNMSOT.ActiveNodes us Fin.elim0 := by
            rw [hact_iff]; simpa using hal3
          obtain ⟨j₃, hj₃⟩ := htok_surj ⟨(eC (y₃, i₃), t₃), hact3⟩
          have htok3 : tok j₃ = (y₃, i₃, t₃) := by
            have h1' : ((tok j₃).1, (tok j₃).2.1) = (y₃, i₃) :=
              eC.injective (congrArg Prod.fst hj₃)
            have h2' : (tok j₃).2.2 = t₃ := congrArg Prod.snd hj₃
            rcases Prod.mk.inj h1' with ⟨hfst, hsnd⟩
            exact Prod.ext hfst (Prod.ext hsnd h2')
          rw [← htok3] at hlt13 hlt32
          exact ⟨j₃, (hlt_tok j₁ j₃).mp hlt13, (hlt_tok j₃ j₂).mp hlt32⟩
        · rintro ⟨j₃, h13, h32⟩
          refine ⟨(tok j₃).2.2, _, ⟨((tok j₃).1, (tok j₃).2.1), rfl⟩, ?_⟩
          simp only [OmegaMSOFormula.realize_and, OmegaMSOFormula.realize_reindex, elim0_comp_elim0]
          have hv2 : Fin.snoc ![(tok j₁).2.2, (tok j₂).2.2] (tok j₃).2.2 ∘ ![2] =
              ![(tok j₃).2.2] := by ext r; fin_cases r; rfl
          have hv02 : Fin.snoc ![(tok j₁).2.2, (tok j₂).2.2] (tok j₃).2.2 ∘ ![0, 2] =
              ![(tok j₁).2.2, (tok j₃).2.2] := by ext r; fin_cases r <;> rfl
          have hv21 : Fin.snoc ![(tok j₁).2.2, (tok j₂).2.2] (tok j₃).2.2 ∘ ![2, 1] =
              ![(tok j₃).2.2, (tok j₂).2.2] := by ext r; fin_cases r <;> rfl
          rw [hv2, hv02, hv21, halive_iff, realize_tokenLtFormula, realize_tokenLtFormula]
          exact ⟨htok_mem j₃, (hlt_tok j₁ j₃).mpr h13, (hlt_tok j₃ j₂).mpr h32⟩
      rw [hmid_iff]
      constructor
      · rintro ⟨_, hlt, hno⟩
        by_contra hne
        exact hno ⟨j₁ + 1, by omega, by omega⟩
      · rintro rfl
        exact ⟨⟨htok_mem j₁, htok_mem (j₁ + 1)⟩, by omega, fun ⟨j₃, h1, h2⟩ => by omega⟩
  ext ⟨us, w'⟩
  simp only [OmegaDMSOT.mem_rel]
  constructor
  · rintro ⟨V, hreal⟩
    have hV : V = Fin.elim0 := funext fun i => Fin.elim0 i
    subst hV
    have hgrow := (hdom_iff us).mp hreal.1
    obtain ⟨w₀, hconv₀, hreal₀⟩ := hrealize_grow us hgrow
    have hw : w' = w₀ := D.toNMSOT.realizesOn_unique hreal hreal₀
    rwa [hw]
  · intro hconv
    obtain ⟨w₀, hconv₀, hreal₀⟩ := hrealize_grow us hconv.2
    have hw : w' = w₀ := hconv.unique hconv₀
    exact ⟨Fin.elim0, hw ▸ hreal₀⟩

end EvalUpdatesDMSOT

/-! ### Inclusion `ω-NSST ⊆ ω-NMSOT` -/

section NSSTToMSOTInclusion

/-- Every `ω-NBT`-definable relation over finite alphabets is a regular relation (`ω-NMSOT`). -/
theorem isRegularRelation_of_isNBTDefinable {A B : Type u} [Finite A] [Finite B]
    {R : Set (ωSequence A × ωSequence B)} (hR : IsNBTDefinable R) :
    IsRegularRelation R := by
  classical
  rcases hR with ⟨S, X, hS, hX, T, hU, rfl⟩
  have : Fintype A := Fintype.ofFinite A
  have : Fintype B := Fintype.ofFinite B
  have : Fintype S := Fintype.ofFinite S
  have : Fintype X := Fintype.ofFinite X
  let U := T.updates
  have : Finite U := hU.to_subtype
  have : Fintype U := Fintype.ofFinite U
  let C := A × S × U × S
  let projU : C → U := fun c => c.2.2.1
  let E := evalUpdatesDMSOT (val := fun u : U => u.1) T.outVar
  let validRun : OmegaMSOFormula C 0 0 :=
    .and (.ex (.and (.first 0) (finPredFormula (fun c : C => c.2.1 ∈ T.init) 0)))
      (.and
        (.all (finPredFormula (fun c : C => (c.2.2.1.1, c.2.2.2) ∈ T.trans c.2.1 c.1) 0))
        (.and
          (.all (.all (.imp (.prec 0 1)
            (.disjList ((Finset.univ : Finset S).toList.map fun s =>
              .and (finPredFormula (fun c : C => c.2.2.2 = s) 0)
                (finPredFormula (fun c : C => c.2.1 = s) 1))))))
          (.all (.ex (.and (.lt 0 1) (finPredFormula (fun c : C => c.2.1 ∈ T.accept) 1))))))
  have hvalidRun : ∀ v : ωSequence C,
      validRun.Realize v Fin.elim0 Fin.elim0 ↔
        let w : ωSequence A := v.map Prod.fst
        let ss : ωSequence S := v.map fun c => c.2.1
        let us : ωSequence (VarUpdate X B) := v.map fun c => c.2.2.1.1
        T.AcceptsRun w ss us ∧ ∀ t : ℕ, (v t).2.2.2 = (v (t + 1)).2.1 := by
    intro v
    simp only [validRun, OmegaMSOFormula.realize_and, OmegaMSOFormula.realize_ex,
      OmegaMSOFormula.realize_first, OmegaMSOFormula.realize_all, OmegaMSOFormula.realize_imp,
      OmegaMSOFormula.realize_prec, OmegaMSOFormula.realize_lt, OmegaMSOFormula.realize_disjList,
      List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and, realize_finPredFormula]
    constructor
    · rintro ⟨⟨t₀, ht₀, hinit⟩, htr, hlink, hacc⟩
      rw [snoc_elim0_zero] at ht₀ hinit
      subst ht₀
      have hlnk : ∀ t : ℕ, (v t).2.2.2 = (v (t + 1)).2.1 := by
        intro t
        have h := hlink t (t + 1) (by rw [snoc2_elim0_zero, snoc2_elim0_one])
        rcases h with ⟨_, ⟨s, rfl⟩, hreal⟩
        simp only [OmegaMSOFormula.realize_and, realize_finPredFormula,
          snoc2_elim0_zero, snoc2_elim0_one] at hreal
        exact hreal.1.trans hreal.2.symm
      refine ⟨⟨⟨hinit, fun k => ?_⟩, ?_⟩, hlnk⟩
      · have htk := htr k
        rw [snoc_elim0_zero] at htk
        change ((v k).2.2.1.1, (v (k + 1)).2.1) ∈ T.trans (v k).2.1 (v k).1
        rw [← hlnk k]; exact htk
      · have hfreq : ∃ᶠ t in Filter.atTop, (v.map fun c => c.2.1) t ∈ T.accept := by
          rw [Filter.frequently_atTop]; intro N
          obtain ⟨t, hlt, ha⟩ := hacc N
          rw [snoc2_elim0_zero, snoc2_elim0_one] at hlt
          rw [snoc2_elim0_one] at ha
          exact ⟨t, by omega, ha⟩
        obtain ⟨s, hsacc, hsinf⟩ := ωSequence.frequently_in_finite_type.mp hfreq
        exact ⟨s, hsinf, hsacc⟩
    · rintro ⟨⟨⟨hinit, hstep⟩, hacc⟩, hlnk⟩
      refine ⟨⟨0, by rw [snoc_elim0_zero], by rw [snoc_elim0_zero]; exact hinit⟩, fun k => ?_,
        fun a b hab => ?_, fun N => ?_⟩
      · rw [snoc_elim0_zero, hlnk k]; exact hstep k
      · rw [snoc2_elim0_zero, snoc2_elim0_one] at hab; subst hab
        refine ⟨_, ⟨(v a).2.2.2, rfl⟩, ?_⟩
        simp [snoc_elim0_zero, snoc2_elim0_one, realize_finPredFormula, hlnk a]
      · rcases hacc with ⟨s, hsinf, hsacc⟩
        obtain ⟨t, ht, hvt⟩ := exists_ge_of_mem_infOcc hsinf (N + 1)
        change (v t).2.1 = s at hvt
        exact ⟨t, by rw [snoc2_elim0_zero, snoc2_elim0_one]; omega,
          by rw [snoc2_elim0_one, hvt]; exact hsacc⟩
  let D : OmegaDMSOT C B :=
    { copyCount := E.copyCount
      dom := .and validRun (E.dom.liftAlphabet projU)
      node := fun n b => (E.node n b).liftAlphabet projU
      edge := fun n m => (E.edge n m).liftAlphabet projU }
  let ρ : Set (ωSequence A × ωSequence C) := relabelingLift { p : A × C | p.2.1 = p.1 }
  have hD_rel : D.rel = { p : ωSequence C × ωSequence B |
      validRun.Realize p.1 Fin.elim0 Fin.elim0 ∧ (p.1.map projU, p.2) ∈ E.rel } := by
    ext ⟨v, w'⟩
    simp only [OmegaDMSOT.mem_rel]
    constructor
    · rintro ⟨V, hdom, huniq, e, hlab, hedge⟩
      have hV : V = Fin.elim0 := funext fun i => Fin.elim0 i
      subst hV
      rcases hdom with ⟨hval, hdomE⟩
      change (E.dom.liftAlphabet projU).Realize v Fin.elim0 Fin.elim0 at hdomE
      rw [realize_liftAlphabet] at hdomE
      refine ⟨hval, Fin.elim0, hdomE, ?_, ?_⟩
      · intro n i b₁ b₂ h1 h2
        exact huniq n i b₁ b₂ ((realize_liftAlphabet projU v _ _ _).mpr h1)
          ((realize_liftAlphabet projU v _ _ _).mpr h2)
      · let eqv := Equiv.subtypeEquivRight fun p : Fin E.copyCount × ℕ =>
          exists_congr fun b => realize_liftAlphabet projU v (E.node p.1 b) ![p.2] Fin.elim0
        refine ⟨e.trans eqv, fun j => (realize_liftAlphabet projU v _ _ _).mp (hlab j),
          fun j₁ j₂ => ((realize_liftAlphabet projU v _ _ _).symm).trans (hedge j₁ j₂)⟩
    · rintro ⟨hval, V, hdomE, huniq, e, hlab, hedge⟩
      have hV : V = Fin.elim0 := funext fun i => Fin.elim0 i
      subst hV
      refine ⟨Fin.elim0, ⟨hval, (realize_liftAlphabet projU v _ _ _).mpr hdomE⟩, ?_, ?_⟩
      · intro n i b₁ b₂ h1 h2
        exact huniq n i b₁ b₂ ((realize_liftAlphabet projU v _ _ _).mp h1)
          ((realize_liftAlphabet projU v _ _ _).mp h2)
      · let eqv := Equiv.subtypeEquivRight fun p : Fin E.copyCount × ℕ =>
          exists_congr fun b => (realize_liftAlphabet projU v (E.node p.1 b) ![p.2] Fin.elim0).symm
        refine ⟨e.trans eqv, fun j => (realize_liftAlphabet projU v _ _ _).mpr (hlab j),
          fun j₁ j₂ => (realize_liftAlphabet projU v _ _ _).trans (hedge j₁ j₂)⟩
  have hE_rel : E.rel =
      { p : ωSequence U × ωSequence B |
        ConvergesTo (fun n => runVal (p.1.map fun u : U => u.1) n T.outVar) p.2 } :=
    evalUpdatesDMSOT_rel (val := fun u : U => u.1) T.outVar
      (fun u => T.copyless u.1 u.2) (fun u => T.appendOnly u.1 u.2)
  have hEq : T.rel = relComp D.rel ρ := by
    ext ⟨w, w'⟩
    simp only [mem_relComp, hD_rel, hE_rel, Set.mem_ofPred_eq, ρ, mem_relabelingLift]
    constructor
    · rintro ⟨ss, us, hacc, hconv⟩
      let v : ωSequence C :=
        ⟨fun t => (w t, ss t, ⟨us t, T.trans_mem_updates _ _ _ _ (hacc.1.step t)⟩, ss (t + 1))⟩
      have hv1 : ∀ t, (v t).1 = w t := fun _ => rfl
      have hval : validRun.Realize v Fin.elim0 Fin.elim0 := by
        rw [hvalidRun]
        exact ⟨hacc, fun _ => rfl⟩
      have hmap : (v.map projU).map (fun u : U => u.1) = us := rfl
      exact ⟨v, hv1, hval, by rwa [hmap]⟩
    · rintro ⟨v, hv1, hval, hconv⟩
      obtain ⟨hacc, _⟩ := (hvalidRun v).mp hval
      have hw : v.map Prod.fst = w := by ext t; exact hv1 t
      rw [hw] at hacc
      have hconv' : ConvergesTo (T.outputSeq (v.map fun c => c.2.2.1.1)) w' := hconv
      exact ⟨v.map fun c => c.2.1, v.map fun c => c.2.2.1.1, hacc, hconv'⟩
  exact (isRegularRelation_iff_dmsot_comp_relabeling T.rel).mpr
    ⟨C, inferInstance, D.rel, ρ, ⟨D, rfl⟩, ⟨_, rfl⟩, hEq⟩

/-- Every `ω-NMT`-definable relation over finite alphabets is a regular relation (`ω-NMSOT`). -/
theorem isRegularRelation_of_isNMTDefinable {A B : Type u} [Finite A] [Finite B]
    {R : Set (ωSequence A × ωSequence B)} (hR : IsNMTDefinable R) :
    IsRegularRelation R :=
  isRegularRelation_of_isNBTDefinable ((isNBTDefinable_iff_isNMTDefinable R).mpr hR)

end NSSTToMSOTInclusion

end Papers.arxiv_1910_09072
