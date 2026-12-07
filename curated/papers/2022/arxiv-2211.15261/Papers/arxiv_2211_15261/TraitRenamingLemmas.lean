module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Runge, Tabea Bordis, Alex Potanin,
   Thomas Thüm, Ina Schaefer, "Flexible Correct-by-Construction Programming", arXiv:2211.15261,
   https://arxiv.org/abs/2211.15261v2, DOI: https://doi.org/10.46298/lmcs-19(2:16)2023. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Mathlib.Data.List.Nodup
public import Papers.arxiv_2211_15261.TraitSyntaxAndTyping

/-!
# Parameter α-Renaming and Expression-Typing Renaming Infrastructure

Internal auxiliary lemmas for `TraitCbC` flattening soundness: list-lookup helpers, fresh-variable
allocation, `applyRenamePairs`/`paramRenameMap`/`callRenameMap` laws, preorder properties of
`RefinesSpec`/`RefinesMethod`/`RefinesBody` up to parameter α-renaming, and variable-renaming
invariance of `ExprHasTypeWith` and `ExprHasTypeListWith`.
-/

public section

namespace Papers.arxiv_2211_15261

universe u

section RenamingAndRefinementHelpers

variable {Formula : Type u}

/-- If `l.find? p = some a`, then `p a = true`. -/
theorem find?_pred_true {α : Type*} (p : α → Bool) :
    ∀ {l : List α} {a : α}, l.find? p = some a → p a = true
  | [], _, h => by simp at h
  | x :: xs, a, h => by
      simp only [List.find?] at h
      cases hpx : p x with
      | true =>
          simp only [hpx] at h
          cases h
          exact hpx
      | false =>
          simp only [hpx] at h
          exact find?_pred_true p h

/-- If `l.find? p = some a`, then `a ∈ l`. -/
theorem mem_of_find?_some {α : Type*} (p : α → Bool) :
    ∀ {l : List α} {a : α}, l.find? p = some a → a ∈ l
  | [], _, h => by simp at h
  | x :: xs, a, h => by
      simp only [List.find?] at h
      cases hpx : p x with
      | true =>
          simp only [hpx] at h
          cases h
          exact List.mem_cons_self
      | false =>
          simp only [hpx] at h
          exact List.mem_cons_of_mem _ (mem_of_find?_some p h)

private theorem foldl_max_length_le :
    ∀ (xs : List String) (acc : Nat),
      (acc ≤ xs.foldl (fun a s ↦ max a s.length) acc) ∧
      ∀ s ∈ xs, s.length ≤ xs.foldl (fun a s ↦ max a s.length) acc
  | [], acc => ⟨Nat.le_refl acc, fun _ h ↦ False.elim (List.not_mem_nil h)⟩
  | x :: xs, acc => by
      have ih := foldl_max_length_le xs (max acc x.length)
      refine ⟨Nat.le_trans (Nat.le_max_left _ _) ih.1, fun s hs ↦ ?_⟩
      rcases List.mem_cons.1 hs with rfl | hmem
      · exact Nat.le_trans (Nat.le_max_right _ _) ih.1
      · exact ih.2 s hmem

/-- Allocates `n` distinct variable names disjoint from `avoid`. -/
theorem exists_fresh_vars (avoid : List VarName) (n : Nat) :
    ∃ ws : List VarName, ws.length = n ∧ ws.Nodup ∧ ∀ w ∈ ws, w ∉ avoid := by
  let maxLen := avoid.foldl (fun a s ↦ max a s.length) 0
  let mkVar : Nat → VarName := fun k ↦ String.ofList (List.replicate (maxLen + 1 + k) 'v')
  have hlen_mk : ∀ k, (mkVar k).length = maxLen + 1 + k := fun k ↦ by
    simp [mkVar]
  refine ⟨(List.range n).map mkVar, by simp, ?_, ?_⟩
  · refine (List.nodup_map_iff_inj_on List.nodup_range).2 ?_
    intro k₁ _ k₂ _ heq
    have hlen := congrArg String.length heq
    rw [hlen_mk k₁, hlen_mk k₂] at hlen
    omega
  · intro w hw hmem
    rcases List.mem_map.1 hw with ⟨k, _, rfl⟩
    have hle : (mkVar k).length ≤ maxLen := (foldl_max_length_le avoid 0).2 _ hmem
    rw [hlen_mk k] at hle
    omega

/-- Range dichotomy for `applyRenamePairs (List.zip xs ys) v`. -/
theorem applyRenamePairs_mem_right :
    ∀ (xs ys : List VarName) (v : VarName),
      applyRenamePairs (List.zip xs ys) v ∈ ys ∨
      applyRenamePairs (List.zip xs ys) v = v
  | [], _, _ => Or.inr rfl
  | _ :: _, [], _ => Or.inr rfl
  | x :: xs, y :: ys, v => by
      simp only [List.zip_cons_cons, applyRenamePairs, List.find?]
      cases hcmp : (x == v) with
      | true => exact Or.inl List.mem_cons_self
      | false =>
          rcases applyRenamePairs_mem_right xs ys v with hm | heq
          · exact Or.inl (List.mem_cons_of_mem _ hm)
          · exact Or.inr heq

/-- If `u ∉ xs`, then `applyRenamePairs (List.zip xs ys) u = u`. -/
theorem applyRenamePairs_not_mem_fst :
    ∀ {xs ys : List VarName} {u : VarName}, u ∉ xs → applyRenamePairs (List.zip xs ys) u = u
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | a :: xs, _ :: ys, u, hu => by
      simp only [List.mem_cons, not_or] at hu
      have hcmp : (a == u) = false := beq_false_of_ne (Ne.symm hu.1)
      simpa [List.zip_cons_cons, applyRenamePairs_def, List.find?, hcmp] using
        applyRenamePairs_not_mem_fst hu.2

/-- If `xs.length = ys.length` and `u ∈ xs`, then `applyRenamePairs (List.zip xs ys) u ∈ ys`. -/
theorem applyRenamePairs_mem_right_of_mem :
    ∀ {xs ys : List VarName}, xs.length = ys.length →
      ∀ {u : VarName}, u ∈ xs → applyRenamePairs (List.zip xs ys) u ∈ ys
  | [], _, _, _, hu => False.elim (List.not_mem_nil hu)
  | _ :: _, [], hlen, _, _ => by simp at hlen
  | x :: xs, y :: ys, hlen, u, hu => by
      simp only [List.zip_cons_cons, applyRenamePairs, List.find?]
      cases hcmp : (x == u) with
      | true => exact List.mem_cons_self
      | false =>
          have hu_xs : u ∈ xs := by
            rcases List.mem_cons.1 hu with rfl | ht
            · simp at hcmp
            · exact ht
          exact List.mem_cons_of_mem _
            (applyRenamePairs_mem_right_of_mem (Nat.succ.inj hlen) hu_xs)

/-- When `ys.Nodup` and `xs.length = ys.length`, `applyRenamePairs (List.zip xs ys)` is
injective on `xs`. -/
theorem applyRenamePairs_inj_on :
    ∀ {xs ys : List VarName}, ys.Nodup → xs.length = ys.length →
      ∀ {a b : VarName}, a ∈ xs → b ∈ xs →
        applyRenamePairs (List.zip xs ys) a = applyRenamePairs (List.zip xs ys) b →
        a = b
  | [], _, _, _, a, _, ha, _, _ => False.elim (List.not_mem_nil ha)
  | _ :: _, [], _, hlen, _, _, _, _, _ => by simp at hlen
  | x :: xs, y :: ys, hndy, hlen, a, b, ha, hb, heq => by
      simp only [List.nodup_cons] at hndy
      simp only [List.zip_cons_cons, applyRenamePairs, List.find?] at heq
      cases hca : (x == a) with
      | true =>
          cases hcb : (x == b) with
          | true => exact (beq_iff_eq.1 hca).symm.trans (beq_iff_eq.1 hcb)
          | false =>
              simp only [hca, hcb] at heq
              have hb_xs : b ∈ xs := by
                rcases List.mem_cons.1 hb with rfl | ht
                · simp at hcb
                · exact ht
              have hmem := applyRenamePairs_mem_right_of_mem (Nat.succ.inj hlen) hb_xs
              exact False.elim (hndy.1 (heq ▸ hmem))
      | false =>
          cases hcb : (x == b) with
          | true =>
              simp only [hca, hcb] at heq
              have ha_xs : a ∈ xs := by
                rcases List.mem_cons.1 ha with rfl | ht
                · simp at hca
                · exact ht
              have hmem := applyRenamePairs_mem_right_of_mem (Nat.succ.inj hlen) ha_xs
              exact False.elim (hndy.1 (heq.symm ▸ hmem))
          | false =>
              simp only [hca, hcb] at heq
              have ha_xs : a ∈ xs := by
                rcases List.mem_cons.1 ha with rfl | ht
                · simp at hca
                · exact ht
              have hb_xs : b ∈ xs := by
                rcases List.mem_cons.1 hb with rfl | ht
                · simp at hcb
                · exact ht
              exact applyRenamePairs_inj_on hndy.2 (Nat.succ.inj hlen) ha_xs hb_xs heq

/-- Sequential composition of two `applyRenamePairs` maps through a nodup intermediate tuple. -/
theorem applyRenamePairs_zip_comp :
    ∀ {xs ys zs : List VarName},
      xs.length = ys.length → ys.length = zs.length → ys.Nodup →
      ∀ {v : VarName}, v ∉ ys →
        applyRenamePairs (List.zip ys zs) (applyRenamePairs (List.zip xs ys) v) =
          applyRenamePairs (List.zip xs zs) v
  | [], [], [], _, _, _, _, _ => rfl
  | x :: xs, y :: ys, z :: zs, h₁, h₂, hnd, v, hv => by
      simp only [List.nodup_cons] at hnd
      simp only [List.mem_cons, not_or] at hv
      simp only [List.zip_cons_cons, applyRenamePairs, List.find?]
      cases hcmp : (x == v) with
      | true =>
          have hyy : (y == y) = true := beq_self_eq_true y
          simp only [hyy]
      | false =>
          have hne_y : applyRenamePairs (List.zip xs ys) v ≠ y := by
            rcases applyRenamePairs_mem_right xs ys v with hm | heq
            · exact fun h ↦ hnd.1 (h ▸ hm)
            · rw [heq]; exact hv.1
          have hcmp_y : (y == applyRenamePairs (List.zip xs ys) v) = false :=
            beq_false_of_ne hne_y.symm
          change (match match y == applyRenamePairs (xs.zip ys) v with
              | true => some (y, z)
              | false => List.find? (fun p ↦ p.1 == applyRenamePairs (xs.zip ys) v) (ys.zip zs) with
            | some p => p.2
            | none => applyRenamePairs (xs.zip ys) v) = applyRenamePairs (xs.zip zs) v
          rw [hcmp_y]
          exact applyRenamePairs_zip_comp (Nat.succ.inj h₁) (Nat.succ.inj h₂) hnd.2 hv.2

/-- Mapping the target list `ys` under `f` in `applyRenamePairs (List.zip xs ys)`. -/
theorem applyRenamePairs_zip_map (f : VarName → VarName) :
    ∀ (xs ys : List VarName) (v : VarName),
      xs.length = ys.length →
      applyRenamePairs (List.zip xs (ys.map f)) v =
        if v ∈ xs then f (applyRenamePairs (List.zip xs ys) v) else v
  | [], [], _, _ => by simp [applyRenamePairs]
  | x :: xs, y :: ys, v, hlen => by
      simp only [List.map_cons, List.zip_cons_cons, applyRenamePairs, List.find?, List.mem_cons]
      cases hcmp : (x == v) with
      | true =>
          have hv : v = x := (beq_iff_eq.1 hcmp).symm
          simp [hv]
      | false =>
          have hne : v ≠ x := fun h ↦ by simp [h] at hcmp
          have ih := applyRenamePairs_zip_map f xs ys v (Nat.succ.inj hlen)
          simpa [applyRenamePairs_def, hne] using ih

/-- Sequential composition of `applyRenamePairs (List.zip ws zs)` after `paramRenameMap`. -/
theorem paramRenameMap_zip_comp
    {params : List ParamDecl} {ws zs : List VarName}
    (h₁ : params.length = ws.length) (h₂ : ws.length = zs.length) (hnd : ws.Nodup)
    (hnt : ∀ w ∈ ws, w ≠ thisVar)
    {v : VarName} (hv : v ∉ ws) :
    applyRenamePairs (List.zip ws zs) (paramRenameMap params ws v) =
      paramRenameMap params zs v := by
  simp only [paramRenameMap_def]
  by_cases hv_this : v = thisVar
  · subst hv_this
    have hnot : thisVar ∉ ws := fun hm ↦ hnt thisVar hm rfl
    simp only [↓reduceIte]
    exact applyRenamePairs_not_mem_fst hnot
  · simp only [hv_this, ↓reduceIte]
    exact applyRenamePairs_zip_comp (by simp [h₁]) h₂ hnd hv

/-- Decomposition of `callRenameMap` as `substOneVar thisVar x'₀ ∘ paramRenameMap params xs'`. -/
theorem callRenameMap_eq_comp_paramRenameMap (x'₀ : VarName)
    (params : List ParamDecl) (xs' : List VarName) (hnt : ∀ w ∈ xs', w ≠ thisVar) (v : VarName) :
    callRenameMap x'₀ params xs' v = substOneVar thisVar x'₀ (paramRenameMap params xs' v) := by
  simp only [callRenameMap_def, paramRenameMap_def, substOneVar_def]
  by_cases hv : v = thisVar
  · subst hv; simp
  · simp only [hv, ↓reduceIte]
    have hne : applyRenamePairs (List.zip (params.map ParamDecl.paramName) xs') v ≠ thisVar := by
      rcases applyRenamePairs_mem_right (params.map ParamDecl.paramName) xs' v with hm | heq
      · exact hnt _ hm
      · rw [heq]; exact hv
    exact (ite_eq_right hne).symm

/-- Reflexivity of `RefinesSpec`. -/
theorem refinesSpec_refl [AssertionLogic Formula] (Ds : DeclTable Formula)
    (S : MethodSpecPair Formula) : RefinesSpec Ds S S :=
  ⟨AssertionLogic.entails_refl Ds S.pre, AssertionLogic.entails_refl Ds S.post⟩

/-- Transitivity of `RefinesSpec`. -/
theorem refinesSpec_trans [AssertionLogic Formula] (Ds : DeclTable Formula)
    {S₁ S₂ S₃ : MethodSpecPair Formula}
    (h₁₂ : RefinesSpec Ds S₁ S₂) (h₂₃ : RefinesSpec Ds S₂ S₃) : RefinesSpec Ds S₁ S₃ :=
  ⟨AssertionLogic.entails_trans h₁₂.1 h₂₃.1, AssertionLogic.entails_trans h₂₃.2 h₁₂.2⟩

/-- Reflexivity of `RefinesMethod`. -/
theorem refinesMethod_refl [AssertionLogic Formula] (Ds : DeclTable Formula)
    (m : MethodDecl Formula) : RefinesMethod Ds m m :=
  ⟨rfl, rfl, rfl, fun _ _ _ _ ↦ refinesSpec_refl Ds _⟩

/-- Transitivity of `RefinesMethod` via intermediate fresh parameter renaming. -/
theorem refinesMethod_trans [AssertionLogic Formula] (Ds : DeclTable Formula)
    {m₁ m₂ m₃ : MethodDecl Formula}
    (h₁₂ : RefinesMethod Ds m₁ m₂) (h₂₃ : RefinesMethod Ds m₂ m₃) : RefinesMethod Ds m₁ m₃ := by
  refine ⟨h₁₂.1.trans h₂₃.1, h₁₂.2.1.trans h₂₃.2.1, h₁₂.2.2.1.trans h₂₃.2.2.1,
    fun ws hlen hnd hfresh ↦ ?_⟩
  let avoid : List VarName :=
    thisVar :: resultVar :: ws ++
    AssertionSyntax.vars m₁.header.spec.pre ++ AssertionSyntax.vars m₁.header.spec.post ++
    AssertionSyntax.vars m₂.header.spec.pre ++ AssertionSyntax.vars m₂.header.spec.post ++
    AssertionSyntax.vars m₃.header.spec.pre ++ AssertionSyntax.vars m₃.header.spec.post
  obtain ⟨ws', hlen', hnd', hdisj⟩ := exists_fresh_vars avoid m₁.header.params.length
  have ha_sub : ∀ {w}, w ∉ avoid →
      w ≠ thisVar ∧ w ≠ resultVar ∧ w ∉ ws ∧
      w ∉ AssertionSyntax.vars m₁.header.spec.pre ∧
      w ∉ AssertionSyntax.vars m₁.header.spec.post ∧
      w ∉ AssertionSyntax.vars m₂.header.spec.pre ∧
      w ∉ AssertionSyntax.vars m₂.header.spec.post ∧
      w ∉ AssertionSyntax.vars m₃.header.spec.pre ∧
      w ∉ AssertionSyntax.vars m₃.header.spec.post := by
    intro w hw
    have hmem : ∀ h : w ∈ avoid, False := hw
    refine ⟨fun h ↦ hmem (by simp [avoid, h]), fun h ↦ hmem (by simp [avoid, h]),
      fun h ↦ hmem (by simp [avoid, h]), fun h ↦ hmem (by simp [avoid, h]),
      fun h ↦ hmem (by simp [avoid, h]), fun h ↦ hmem (by simp [avoid, h]),
      fun h ↦ hmem (by simp [avoid, h]), fun h ↦ hmem (by simp [avoid, h]),
      fun h ↦ hmem (by simp [avoid, h])⟩
  have hdisj_sub : ∀ w ∈ ws', w ≠ thisVar ∧ w ≠ resultVar ∧
      w ∉ AssertionSyntax.vars m₁.header.spec.pre ∧
      w ∉ AssertionSyntax.vars m₁.header.spec.post ∧
      w ∉ AssertionSyntax.vars m₂.header.spec.pre ∧
      w ∉ AssertionSyntax.vars m₂.header.spec.post := by
    intro w hw
    obtain ⟨h1, h2, _, h4, h5, h6, h7, _, _⟩ := ha_sub (hdisj w hw)
    exact ⟨h1, h2, h4, h5, h6, h7⟩
  have hlen₂ : ws'.length = m₂.header.params.length := by
    have hp₁₂ := congrArg List.length h₁₂.2.2.1
    simp only [MethodHeader.paramTypes_def, List.length_map] at hp₁₂
    exact hlen'.trans hp₁₂
  have hdisj_sub₂ : ∀ w ∈ ws', w ≠ thisVar ∧ w ≠ resultVar ∧
      w ∉ AssertionSyntax.vars m₂.header.spec.pre ∧
      w ∉ AssertionSyntax.vars m₂.header.spec.post ∧
      w ∉ AssertionSyntax.vars m₃.header.spec.pre ∧
      w ∉ AssertionSyntax.vars m₃.header.spec.post := by
    intro w hw
    obtain ⟨h1, h2, _, _, _, h6, h7, h8, h9⟩ := ha_sub (hdisj w hw)
    exact ⟨h1, h2, h6, h7, h8, h9⟩
  have hr₁₃ := refinesSpec_trans Ds
    (h₁₂.2.2.2 ws' hlen' hnd' hdisj_sub) (h₂₃.2.2.2 ws' hlen₂ hnd' hdisj_sub₂)
  let τ := applyRenamePairs (List.zip ws' ws)
  have hpre : AssertionEntails.entails Ds
      (AssertionSyntax.rename τ
        (AssertionSyntax.rename (paramRenameMap m₁.header.params ws') m₁.header.spec.pre))
      (AssertionSyntax.rename τ
        (AssertionSyntax.rename (paramRenameMap m₃.header.params ws') m₃.header.spec.pre)) :=
    AssertionLogic.entails_rename τ hr₁₃.1
  have hpost : AssertionEntails.entails Ds
      (AssertionSyntax.rename τ
        (AssertionSyntax.rename (paramRenameMap m₃.header.params ws') m₃.header.spec.post))
      (AssertionSyntax.rename τ
        (AssertionSyntax.rename (paramRenameMap m₁.header.params ws') m₁.header.spec.post)) :=
    AssertionLogic.entails_rename τ hr₁₃.2
  have hlen_p₃ : m₃.header.params.length = ws'.length := by
    have hp₁₃ := congrArg List.length (h₁₂.2.2.1.trans h₂₃.2.2.1)
    simp only [MethodHeader.paramTypes_def, List.length_map] at hp₁₃
    omega
  have hnt' : ∀ w ∈ ws', w ≠ thisVar := fun w hw ↦ (hdisj_sub w hw).1
  have hnot_pre₁ : ∀ v ∈ AssertionSyntax.vars m₁.header.spec.pre, v ∉ ws' := fun v hv hm ↦
    (ha_sub (hdisj v hm)).2.2.2.1 hv
  have hnot_post₁ : ∀ v ∈ AssertionSyntax.vars m₁.header.spec.post, v ∉ ws' := fun v hv hm ↦
    (ha_sub (hdisj v hm)).2.2.2.2.1 hv
  have hnot_pre₃ : ∀ v ∈ AssertionSyntax.vars m₃.header.spec.pre, v ∉ ws' := fun v hv hm ↦
    (ha_sub (hdisj v hm)).2.2.2.2.2.2.2.1 hv
  have hnot_post₃ : ∀ v ∈ AssertionSyntax.vars m₃.header.spec.post, v ∉ ws' := fun v hv hm ↦
    (ha_sub (hdisj v hm)).2.2.2.2.2.2.2.2 hv
  rw [AssertionLogic.rename_comp, AssertionLogic.rename_comp] at hpre hpost
  rw [AssertionLogic.rename_congr_vars
    (ρ₁ := τ ∘ paramRenameMap m₁.header.params ws') (ρ₂ := paramRenameMap m₁.header.params ws)
    (fun v hv ↦ paramRenameMap_zip_comp hlen'.symm (hlen'.trans hlen.symm)
      hnd' hnt' (hnot_pre₁ v hv))] at hpre
  rw [AssertionLogic.rename_congr_vars
    (ρ₁ := τ ∘ paramRenameMap m₃.header.params ws') (ρ₂ := paramRenameMap m₃.header.params ws)
    (fun v hv ↦ paramRenameMap_zip_comp hlen_p₃ (hlen'.trans hlen.symm)
      hnd' hnt' (hnot_pre₃ v hv))] at hpre
  rw [AssertionLogic.rename_congr_vars
    (ρ₁ := τ ∘ paramRenameMap m₃.header.params ws') (ρ₂ := paramRenameMap m₃.header.params ws)
    (fun v hv ↦ paramRenameMap_zip_comp hlen_p₃ (hlen'.trans hlen.symm)
      hnd' hnt' (hnot_post₃ v hv))] at hpost
  rw [AssertionLogic.rename_congr_vars
    (ρ₁ := τ ∘ paramRenameMap m₁.header.params ws') (ρ₂ := paramRenameMap m₁.header.params ws)
    (fun v hv ↦ paramRenameMap_zip_comp hlen'.symm (hlen'.trans hlen.symm)
      hnd' hnt' (hnot_post₁ v hv))] at hpost
  exact ⟨hpre, hpost⟩

/-- Reflexivity of `RefinesBody`. -/
theorem refinesBody_refl [AssertionLogic Formula] (Ds : DeclTable Formula)
    (b : TraitBody Formula) : RefinesBody Ds b b :=
  ⟨fun _ hc ↦ hc, fun m hm ↦ ⟨m, hm, refinesMethod_refl Ds m⟩⟩

/-- Transitivity of `RefinesBody`. -/
theorem refinesBody_trans [AssertionLogic Formula] (Ds : DeclTable Formula)
    {b₃ b₂ b₁ : TraitBody Formula}
    (h₃₂ : RefinesBody Ds b₃ b₂) (h₂₁ : RefinesBody Ds b₂ b₁) : RefinesBody Ds b₃ b₁ :=
  ⟨fun c hc ↦ h₃₂.1 c (h₂₁.1 c hc), fun m₁ hm₁ ↦ by
    obtain ⟨m₂, hm₂, hr₁₂⟩ := h₂₁.2 m₁ hm₁
    obtain ⟨m₃, hm₃, hr₂₃⟩ := h₃₂.2 m₂ hm₂
    exact ⟨m₃, hm₃, refinesMethod_trans Ds hr₁₂ hr₂₃⟩⟩

end RenamingAndRefinementHelpers

section ExprRenamingInfrastructure

variable {Formula : Type u} [AssertionLogic Formula]

/-- List of all variables occurring in any method specification in `Ds`. -/
@[expose]
def allSpecVars (Ds : DeclTable Formula) : List VarName :=
  Ds.flatMap fun item ↦ item.body.methods.flatMap fun d ↦
    AssertionSyntax.vars d.header.spec.pre ++ AssertionSyntax.vars d.header.spec.post

/-- Every variable appearing in a method looked up in `Ds` belongs to `allSpecVars Ds`. -/
theorem mem_allSpecVars_of_lookupMethod? {Ds : DeclTable Formula} {C₀ : DeclName}
    {m : MethodName} {decl : MethodDecl Formula} (hlook : Ds.lookupMethod? C₀ m = some decl)
    {v : VarName}
    (hv : v ∈ AssertionSyntax.vars decl.header.spec.pre ∨
      v ∈ AssertionSyntax.vars decl.header.spec.post) :
    v ∈ allSpecVars Ds := by
  simp only [DeclTable.lookupMethod?_def, Option.bind_eq_some_iff] at hlook
  rcases hlook with ⟨b, hb_look, hm_look⟩
  rw [DeclTable.lookupBody?_def, Option.map_eq_some_iff] at hb_look
  rcases hb_look with ⟨item, hfind, rfl⟩
  have hitem_mem := mem_of_find?_some (fun d : FlatDeclItem Formula ↦ d.name == C₀) hfind
  have hdecl_mem := mem_of_find?_some (fun d : MethodDecl Formula ↦ d.header.name == m) hm_look
  simp only [allSpecVars, List.mem_flatMap, List.mem_append]
  exact ⟨item, hitem_mem, decl, hdecl_mem, hv⟩

/-- Every variable appearing in a getter specification looked up in `Ds` belongs to
`allSpecVars Ds`. -/
theorem mem_allSpecVars_of_getter {Ds : DeclTable Formula} {C : ClassName}
    {b : TraitBody Formula} (hlook : Ds.lookupBody? (Sum.inr C) = some b)
    {g : MethodHeader Formula} (hg : g ∈ b.getters)
    {v : VarName}
    (hv : v ∈ AssertionSyntax.vars g.spec.pre ∨ v ∈ AssertionSyntax.vars g.spec.post) :
    v ∈ allSpecVars Ds := by
  rw [DeclTable.lookupBody?_def, Option.map_eq_some_iff] at hlook
  rcases hlook with ⟨item, hfind, rfl⟩
  have hitem_mem := mem_of_find?_some
    (fun d : FlatDeclItem Formula ↦ d.name == Sum.inr C) hfind
  simp only [TraitBody.getters_def, List.mem_filter, TraitBody.absMethods_def,
    List.mem_filterMap] at hg
  rcases hg.1 with ⟨d, hd, hmatch⟩
  split_ifs at hmatch
  cases hmatch
  simp only [allSpecVars, List.mem_flatMap, List.mem_append]
  exact ⟨item, hitem_mem, d, hd, hv⟩

private theorem nodup_append_disj {α : Type*} {l₁ l₂ : List α}
    (h₁ : l₁.Nodup) (h₂ : l₂.Nodup) (hd : ∀ x ∈ l₁, x ∉ l₂) : (l₁ ++ l₂).Nodup :=
  List.Nodup.append h₁ h₂ hd

mutual
  /-- Fresh variable lists tracked by `ExprHasTypeWith` are duplicate-free and disjoint from `this`,
  `result`, and `Γ.vars`. -/
  theorem exprHasTypeWith_fresh_props (Ds : DeclTable Formula) {Γ : TypeEnv} :
      ∀ {e : TraitExprSyntax} {C : DeclName} {P P' : Formula} {fresh : List VarName},
        ExprHasTypeWith Ds Γ e C P P' fresh →
        fresh.Nodup ∧ ∀ v ∈ fresh, v ≠ thisVar ∧ v ≠ resultVar ∧ v ∉ Γ.vars
    | _, _, _, _, _, .var _ _ _ _ =>
        ⟨List.nodup_nil, fun _ h ↦ False.elim (List.not_mem_nil h)⟩
    | _, _, _, _, _, .method _ _ _ _ _ _ _ _ _ _ _ _ f₀ fargs
        _ he₀ heargs _ hnodup hfresh hf₀ _ => by
        obtain ⟨hn₀, hp₀⟩ := exprHasTypeWith_fresh_props Ds he₀
        obtain ⟨hna, hpa⟩ := exprHasTypeListWith_fresh_props Ds heargs
        have hxf₀ : (_ ++ f₀).Nodup :=
          nodup_append_disj hnodup hn₀ (fun v hv ↦ (hfresh v hv).2.2.2.1)
        refine ⟨nodup_append_disj hxf₀ hna ?_, ?_⟩
        · intro v hv
          rcases List.mem_append.1 hv with hx | hf₀m
          · exact (hfresh v hx).2.2.2.2.1
          · exact (hf₀ v hf₀m).1
        · intro v hv
          simp only [List.mem_append] at hv
          rcases hv with (hv₁ | hv₂) | hv₃
          · exact ⟨(hfresh v hv₁).1, (hfresh v hv₁).2.1, (hfresh v hv₁).2.2.1⟩
          · exact hp₀ v hv₂
          · exact hpa v hv₃
    | _, _, _, _, _, .new _ _ _ _ _ _ xs' fargs _ heargs _ hnodup hfresh _ => by
        obtain ⟨hna, hpa⟩ := exprHasTypeListWith_fresh_props Ds heargs
        refine ⟨nodup_append_disj hnodup hna (fun v hv ↦ (hfresh v hv).2.2.2.1), ?_⟩
        intro v hv
        rcases List.mem_append.1 hv with hv₁ | hv₂
        · exact ⟨(hfresh v hv₁).1, (hfresh v hv₁).2.1, (hfresh v hv₁).2.2.1⟩
        · exact hpa v hv₂
    | _, _, _, _, _, .sub _ _ _ _ _ _ _ he _ =>
        exprHasTypeWith_fresh_props Ds he

  /-- List-valued fresh-variable hygiene invariant for `ExprHasTypeListWith`. -/
  theorem exprHasTypeListWith_fresh_props (Ds : DeclTable Formula) {Γ : TypeEnv} :
      ∀ {es : List TraitExprSyntax} {Ts : List DeclName}
        {Ps P's : List Formula} {fresh : List VarName},
        ExprHasTypeListWith Ds Γ es Ts Ps P's fresh →
        fresh.Nodup ∧ ∀ v ∈ fresh, v ≠ thisVar ∧ v ≠ resultVar ∧ v ∉ Γ.vars
    | _, _, _, _, _, .nil _ =>
        ⟨List.nodup_nil, fun _ h ↦ False.elim (List.not_mem_nil h)⟩
    | _, _, _, _, _, .cons he hes hf₀ _ => by
        obtain ⟨hn₀, hp₀⟩ := exprHasTypeWith_fresh_props Ds he
        obtain ⟨hnr, hpr⟩ := exprHasTypeListWith_fresh_props Ds hes
        refine ⟨nodup_append_disj hn₀ hnr (fun v hv ↦ (hf₀ v hv).1), ?_⟩
        intro v hv
        rcases List.mem_append.1 hv with hv₁ | hv₂
        · exact hp₀ v hv₁
        · exact hpr v hv₂
end

/-- Length preservation for `ExprHasTypeListWith`. -/
theorem exprHasTypeListWith_length {Ds : DeclTable Formula} :
    ∀ {Γ : TypeEnv} {es : List TraitExprSyntax} {Ts : List DeclName}
      {Ps P's : List Formula} {fresh : List VarName},
      ExprHasTypeListWith Ds Γ es Ts Ps P's fresh →
      es.length = Ts.length ∧ Ps.length = es.length ∧ P's.length = es.length
  | _, _, _, _, _, _, .nil _ => ⟨rfl, rfl, rfl⟩
  | _, _, _, _, _, _, .cons _ hes _ _ => by
      obtain ⟨h₁, h₂, h₃⟩ := exprHasTypeListWith_length hes
      exact ⟨congrArg Nat.succ h₁, congrArg Nat.succ h₂, congrArg Nat.succ h₃⟩

private theorem rename_substOneVar_comm (σ : VarName → VarName) (x y : VarName)
    (hres : σ x = x) (P : Formula)
    (hfix : ∀ u ∈ AssertionSyntax.vars P, u ≠ x → σ u ≠ x) :
    AssertionSyntax.rename σ (AssertionSyntax.rename (substOneVar x y) P) =
      AssertionSyntax.rename (substOneVar x (σ y)) (AssertionSyntax.rename σ P) := by
  rw [AssertionLogic.rename_comp, AssertionLogic.rename_comp]
  apply AssertionLogic.rename_congr_vars
  intro u hu
  simp only [Function.comp_apply, substOneVar_def]
  by_cases hux : u = x
  · subst hux; simp [hres]
  · simp [hux, hfix u hu hux]

private theorem rename_foldAnd (σ : VarName → VarName) :
    ∀ Ps : List Formula,
      AssertionSyntax.rename σ (foldAnd Ps) = foldAnd (Ps.map (AssertionSyntax.rename σ))
  | [] => AssertionLogic.rename_top σ
  | P :: Ps => by
      simp only [foldAnd_cons, List.map_cons, AssertionLogic.rename_and, rename_foldAnd σ Ps]

private theorem rename_renameArgKnowledge (σ : VarName → VarName) (hres : σ resultVar = resultVar) :
    ∀ {Ps : List Formula} {xs' : List VarName},
      Ps.length = xs'.length →
      (∀ P ∈ Ps, ∀ u ∈ AssertionSyntax.vars P, u ≠ resultVar → σ u ≠ resultVar) →
      foldAnd (renameArgKnowledge (Ps.map (AssertionSyntax.rename σ)) (xs'.map σ)) =
        AssertionSyntax.rename σ (foldAnd (renameArgKnowledge Ps xs'))
  | [], [], _, _ => by simp [renameArgKnowledge_def, AssertionLogic.rename_top]
  | P :: Ps, x' :: xs', hlen, hfix => by
      simp only [List.map_cons, renameArgKnowledge_def, List.zipWith_cons_cons, foldAnd_cons,
        AssertionLogic.rename_and]
      have hhd : AssertionSyntax.rename (substOneVar resultVar (σ x'))
            (AssertionSyntax.rename σ P) =
          AssertionSyntax.rename σ (AssertionSyntax.rename (substOneVar resultVar x') P) :=
        (rename_substOneVar_comm σ resultVar x' hres P
          (hfix P List.mem_cons_self)).symm
      exact congrArg₂ AssertionSyntax.and hhd
        (rename_renameArgKnowledge σ hres (Nat.succ.inj hlen)
          (fun Q hQ ↦ hfix Q (List.mem_cons_of_mem _ hQ)))

private theorem rename_newConstructorKnowledge (σ : VarName → VarName)
    (hσ_this : σ thisVar = thisVar) (hσ_res : σ resultVar = resultVar) :
    ∀ {gs : List (MethodHeader Formula)} {Ps : List Formula} {xs' : List VarName},
      gs.length = Ps.length → Ps.length = xs'.length →
      (∀ g ∈ gs, ∀ u ∈ AssertionSyntax.vars g.spec.pre, u ≠ thisVar → σ u = u) →
      (∀ P ∈ Ps, ∀ u ∈ AssertionSyntax.vars P, u ≠ resultVar → σ u ≠ resultVar) →
      foldAnd (newConstructorKnowledge gs (Ps.map (AssertionSyntax.rename σ)) (xs'.map σ)) =
        AssertionSyntax.rename σ (foldAnd (newConstructorKnowledge gs Ps xs'))
  | [], _, _, _, _, _, _ => by
      simp only [newConstructorKnowledge_nil_fst, foldAnd_nil, AssertionLogic.rename_top]
  | g :: gs, P :: Ps, x' :: xs', h₁, h₂, hg_fix, hP_fix => by
      simp only [List.map_cons, newConstructorKnowledge_cons, foldAnd_cons,
        AssertionLogic.rename_and, AssertionLogic.rename_imp, AssertionLogic.rename_getterEq]
      have hP : AssertionSyntax.rename (substOneVar resultVar (σ x'))
            (AssertionSyntax.rename σ P) =
          AssertionSyntax.rename σ (AssertionSyntax.rename (substOneVar resultVar x') P) :=
        (rename_substOneVar_comm σ resultVar x' hσ_res P
          (hP_fix P List.mem_cons_self)).symm
      have hgpre : AssertionSyntax.rename σ
          (AssertionSyntax.rename (substOneVar thisVar resultVar) g.spec.pre) =
          AssertionSyntax.rename (substOneVar thisVar resultVar) g.spec.pre := by
        rw [AssertionLogic.rename_comp]
        apply AssertionLogic.rename_congr_vars
        intro u hu
        simp only [Function.comp_apply, substOneVar_def]
        by_cases hut : u = thisVar
        · rw [ite_eq_left hut, hσ_res]
        · rw [ite_eq_right hut, hg_fix g List.mem_cons_self u hu hut]
      have htail := rename_newConstructorKnowledge σ hσ_this hσ_res
        (Nat.succ.inj h₁) (Nat.succ.inj h₂)
        (fun g' hg' ↦ hg_fix g' (List.mem_cons_of_mem _ hg'))
        (fun Q hQ ↦ hP_fix Q (List.mem_cons_of_mem _ hQ))
      change AssertionSyntax.and
          (AssertionSyntax.and
            (AssertionSyntax.rename (substOneVar resultVar (σ x')) (AssertionSyntax.rename σ P))
            (AssertionSyntax.imp
              (AssertionSyntax.rename (substOneVar thisVar resultVar) g.spec.pre)
              (AssertionSyntax.getterEq resultVar g.name (σ x'))))
          (foldAnd (newConstructorKnowledge gs (Ps.map (AssertionSyntax.rename σ)) (xs'.map σ))) =
        AssertionSyntax.and
          (AssertionSyntax.and
            (AssertionSyntax.rename σ (AssertionSyntax.rename (substOneVar resultVar x') P))
            (AssertionSyntax.imp
              (AssertionSyntax.rename σ
                (AssertionSyntax.rename (substOneVar thisVar resultVar) g.spec.pre))
              (AssertionSyntax.getterEq (σ resultVar) g.name (σ x'))))
          (AssertionSyntax.rename σ (foldAnd (newConstructorKnowledge gs Ps xs')))
      rw [hP, hgpre, hσ_res, htail]

private theorem rename_newConstructorObligations (σ : VarName → VarName)
    (hσ_res : σ resultVar = resultVar) :
    ∀ {gs : List (MethodHeader Formula)},
      (∀ g ∈ gs, ∀ u ∈ AssertionSyntax.vars g.spec.pre, u ≠ thisVar → σ u = u) →
      AssertionSyntax.rename σ (foldAnd (newConstructorObligations gs)) =
        foldAnd (newConstructorObligations gs)
  | [], _ => AssertionLogic.rename_top σ
  | g :: gs, hg_fix => by
      have hgpre : AssertionSyntax.rename σ
          (AssertionSyntax.rename (substOneVar thisVar resultVar) g.spec.pre) =
          AssertionSyntax.rename (substOneVar thisVar resultVar) g.spec.pre := by
        rw [AssertionLogic.rename_comp]
        apply AssertionLogic.rename_congr_vars
        intro u hu
        simp only [Function.comp_apply, substOneVar_def]
        by_cases hut : u = thisVar
        · rw [ite_eq_left hut, hσ_res]
        · rw [ite_eq_right hut, hg_fix g List.mem_cons_self u hu hut]
      have htail := rename_newConstructorObligations σ hσ_res
        (fun g' hg' ↦ hg_fix g' (List.mem_cons_of_mem _ hg'))
      change AssertionSyntax.rename σ
          (foldAnd (AssertionSyntax.rename (substOneVar thisVar resultVar) g.spec.pre ::
            newConstructorObligations gs)) =
        foldAnd (AssertionSyntax.rename (substOneVar thisVar resultVar) g.spec.pre ::
          newConstructorObligations gs)
      rw [foldAnd_cons, AssertionLogic.rename_and, hgpre, htail]

/-- Variable membership in `foldAnd Ps`. -/
theorem mem_vars_foldAnd_iff {Ps : List Formula} {w : VarName} :
    w ∈ AssertionSyntax.vars (foldAnd Ps) ↔ ∃ P ∈ Ps, w ∈ AssertionSyntax.vars P := by
  induction Ps with
  | nil =>
      rw [foldAnd_nil]
      exact ⟨fun h ↦ False.elim (AssertionLogic.vars_top w h),
        fun ⟨_, hm, _⟩ ↦ False.elim (List.not_mem_nil hm)⟩
  | cons P Ps ih =>
      simp only [foldAnd_cons, AssertionLogic.vars_and, List.mem_cons, exists_eq_or_imp]
      exact or_congr Iff.rfl ih

private theorem mem_vars_foldAnd_renameArgKnowledge {Ps : List Formula} {xs' : List VarName}
    (hlen : Ps.length = xs'.length) {w : VarName} (hne_res : w ≠ resultVar)
    (hmem : ∃ P ∈ Ps, w ∈ AssertionSyntax.vars P) :
    w ∈ AssertionSyntax.vars (foldAnd (renameArgKnowledge Ps xs')) := by
  induction Ps generalizing xs' with
  | nil => rcases hmem with ⟨_, hm, _⟩; exact False.elim (List.not_mem_nil hm)
  | cons P Ps ih =>
      cases xs' with
      | nil => simp at hlen
      | cons x' xs' =>
          simp only [renameArgKnowledge_def, List.zipWith_cons_cons, foldAnd_cons,
            AssertionLogic.vars_and]
          rcases hmem with ⟨Q, hQ, hwQ⟩
          rcases List.mem_cons.1 hQ with rfl | hQ_tail
          · left
            rw [AssertionLogic.vars_rename]
            exact ⟨w, hwQ, ite_eq_right hne_res⟩
          · right
            exact ih (Nat.succ.inj hlen) ⟨Q, hQ_tail, hwQ⟩

private theorem mem_vars_foldAnd_newConstructorKnowledge
    {gs : List (MethodHeader Formula)} {Ps : List Formula} {xs' : List VarName}
    (h₁ : gs.length = Ps.length) (h₂ : Ps.length = xs'.length)
    {w : VarName} (hne_res : w ≠ resultVar)
    (hmem : ∃ P ∈ Ps, w ∈ AssertionSyntax.vars P) :
    w ∈ AssertionSyntax.vars (foldAnd (newConstructorKnowledge gs Ps xs')) := by
  induction gs generalizing Ps xs' with
  | nil =>
      cases Ps with
      | nil => rcases hmem with ⟨_, hm, _⟩; exact False.elim (List.not_mem_nil hm)
      | cons _ _ => simp at h₁
  | cons g gs ih =>
      cases Ps with
      | nil => simp at h₁
      | cons P Ps =>
          cases xs' with
          | nil => simp at h₂
          | cons x' xs' =>
              simp only [newConstructorKnowledge_cons, foldAnd_cons, AssertionLogic.vars_and]
              rcases hmem with ⟨Q, hQ, hwQ⟩
              rcases List.mem_cons.1 hQ with rfl | hQ_tail
              · left; left
                rw [AssertionLogic.vars_rename]
                exact ⟨w, hwQ, ite_eq_right hne_res⟩
              · right
                exact ih (Nat.succ.inj h₁) (Nat.succ.inj h₂) ⟨Q, hQ_tail, hwQ⟩

private theorem mem_vars_foldAnd_newConstructorObligations
    {gs : List (MethodHeader Formula)} {g : MethodHeader Formula} (hg : g ∈ gs)
    {w : VarName} (hw : w ∈ AssertionSyntax.vars g.spec.pre) (hne_this : w ≠ thisVar) :
    w ∈ AssertionSyntax.vars (foldAnd (newConstructorObligations gs)) := by
  induction gs with
  | nil => exact False.elim (List.not_mem_nil hg)
  | cons g₀ gs ih =>
      simp only [newConstructorObligations_def, List.map_cons, foldAnd_cons,
        AssertionLogic.vars_and]
      rcases List.mem_cons.1 hg with rfl | hgt
      · left
        rw [AssertionLogic.vars_rename]
        exact ⟨w, hw, ite_eq_right hne_this⟩
      · right; exact ih hgt

private theorem lookup?_mem_vars {Γ : TypeEnv} {x : VarName} {T : DeclName}
    (hlook : Γ.lookup? x = some T) : x ∈ Γ.vars := by
  rw [TypeEnv.lookup?_def, Option.map_eq_some_iff] at hlook
  rcases hlook with ⟨⟨x', T'⟩, hfind, _⟩
  have hmem := mem_of_find?_some (fun p : VarName × DeclName ↦ p.1 == x) hfind
  have hbeq : (x' == x) = true := find?_pred_true (fun p : VarName × DeclName ↦ p.1 == x) hfind
  exact (beq_iff_eq.1 hbeq) ▸ List.mem_map.2 ⟨⟨x', T'⟩, hmem, rfl⟩

private theorem mem_vars_renameArgKnowledge_subset :
    ∀ {Ps : List Formula} {xs' : List VarName} {w : VarName},
      w ∈ AssertionSyntax.vars (foldAnd (renameArgKnowledge Ps xs')) →
      w ∈ xs' ∨ ∃ P ∈ Ps, w ∈ AssertionSyntax.vars P
  | [], _, w, hw => by
      simp only [renameArgKnowledge, List.zipWith_nil_left, foldAnd_nil] at hw
      exact False.elim (AssertionLogic.vars_top w hw)
  | _ :: _, [], w, hw => by
      simp only [renameArgKnowledge, List.zipWith_nil_right, foldAnd_nil] at hw
      exact False.elim (AssertionLogic.vars_top w hw)
  | P :: Ps, x' :: xs', w, hw => by
      simp only [renameArgKnowledge, List.zipWith_cons_cons, foldAnd_cons,
        AssertionLogic.vars_and] at hw
      rcases hw with h₁ | h₂
      · rw [AssertionLogic.vars_rename] at h₁
        rcases h₁ with ⟨u, hu, rfl⟩
        by_cases hres : u = resultVar
        · subst hres; simp [substOneVar]
        · simp only [substOneVar, hres, ↓reduceIte]
          exact Or.inr ⟨P, List.mem_cons_self, hu⟩
      · rcases mem_vars_renameArgKnowledge_subset h₂ with hx | ⟨Q, hQ, huQ⟩
        · exact Or.inl (List.mem_cons_of_mem _ hx)
        · exact Or.inr ⟨Q, List.mem_cons_of_mem _ hQ, huQ⟩

private theorem mem_vars_newConstructorKnowledge_subset {Ds : DeclTable Formula} :
    ∀ {gs : List (MethodHeader Formula)} {Ps : List Formula} {xs' : List VarName} {w : VarName},
      (∀ g ∈ gs, ∀ u ∈ AssertionSyntax.vars g.spec.pre, u ∈ allSpecVars Ds) →
      w ∈ AssertionSyntax.vars (foldAnd (newConstructorKnowledge gs Ps xs')) →
      w = resultVar ∨ w ∈ xs' ∨ w ∈ allSpecVars Ds ∨ ∃ P ∈ Ps, w ∈ AssertionSyntax.vars P
  | [], _, _, w, _, hw => by
      simp only [newConstructorKnowledge, foldAnd_nil] at hw
      exact False.elim (AssertionLogic.vars_top w hw)
  | _ :: _, [], _, w, _, hw => by
      simp only [newConstructorKnowledge, foldAnd_nil] at hw
      exact False.elim (AssertionLogic.vars_top w hw)
  | _ :: _, _ :: _, [], w, _, hw => by
      simp only [newConstructorKnowledge, foldAnd_nil] at hw
      exact False.elim (AssertionLogic.vars_top w hw)
  | g :: gs, P :: Ps, x' :: xs', w, hgs, hw => by
      simp only [newConstructorKnowledge, foldAnd_cons, AssertionLogic.vars_and,
        AssertionLogic.vars_imp, AssertionLogic.vars_getterEq, renameSpec] at hw
      rcases hw with (h₁ | (hpre | hget)) | h₂
      · rw [AssertionLogic.vars_rename] at h₁
        rcases h₁ with ⟨u, hu, rfl⟩
        by_cases hres : u = resultVar
        · subst hres; simp [substOneVar]
        · simp only [substOneVar, hres, ↓reduceIte]
          exact Or.inr (Or.inr (Or.inr ⟨P, List.mem_cons_self, hu⟩))
      · rw [AssertionLogic.vars_rename] at hpre
        rcases hpre with ⟨u, hu, rfl⟩
        by_cases hut : u = thisVar
        · subst hut; left; simp [substOneVar]
        · simp only [substOneVar, hut, ↓reduceIte]
          exact Or.inr (Or.inr (Or.inl (hgs g List.mem_cons_self u hu)))
      · rcases hget with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl List.mem_cons_self)
      · rcases mem_vars_newConstructorKnowledge_subset
          (fun g' hg' ↦ hgs g' (List.mem_cons_of_mem _ hg')) h₂ with
          rfl | hx | hds | ⟨Q, hQ, huQ⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (List.mem_cons_of_mem _ hx))
        · exact Or.inr (Or.inr (Or.inl hds))
        · exact Or.inr (Or.inr (Or.inr ⟨Q, List.mem_cons_of_mem _ hQ, huQ⟩))

private theorem mem_vars_newConstructorObligations_subset {Ds : DeclTable Formula} :
    ∀ {gs : List (MethodHeader Formula)} {w : VarName},
      (∀ g ∈ gs, ∀ u ∈ AssertionSyntax.vars g.spec.pre, u ∈ allSpecVars Ds) →
      w ∈ AssertionSyntax.vars (foldAnd (newConstructorObligations gs)) →
      w = resultVar ∨ w ∈ allSpecVars Ds
  | [], w, _, hw => by
      simp only [newConstructorObligations, List.map_nil, foldAnd_nil] at hw
      exact False.elim (AssertionLogic.vars_top w hw)
  | g :: gs, w, hgs, hw => by
      simp only [newConstructorObligations, List.map_cons, foldAnd_cons,
        AssertionLogic.vars_and] at hw
      rcases hw with h₁ | h₂
      · rw [AssertionLogic.vars_rename] at h₁
        rcases h₁ with ⟨u, hu, rfl⟩
        by_cases hut : u = thisVar
        · subst hut; left; simp [substOneVar]
        · simp only [substOneVar, hut, ↓reduceIte]
          exact Or.inr (hgs g List.mem_cons_self u hu)
      · exact mem_vars_newConstructorObligations_subset
          (fun g' hg' ↦ hgs g' (List.mem_cons_of_mem _ hg')) h₂

private theorem mem_vars_callRenameMap_spec_subset {Ds : DeclTable Formula}
    {C₀ : DeclName} {m : MethodName} {decl : MethodDecl Formula}
    (hlook : Ds.lookupMethod? C₀ m = some decl)
    {x'₀ : VarName} {xs' : List VarName} {f : Formula}
    (hf : f = decl.header.spec.pre ∨ f = decl.header.spec.post) {w : VarName}
    (hw : w ∈ AssertionSyntax.vars
      (AssertionSyntax.rename (callRenameMap x'₀ decl.header.params xs') f)) :
    w ∈ (x'₀ :: xs') ∨ w ∈ allSpecVars Ds := by
  rw [AssertionLogic.vars_rename] at hw
  rcases hw with ⟨u, hu, rfl⟩
  have huDs : u ∈ allSpecVars Ds := by
    rcases hf with rfl | rfl
    · exact mem_allSpecVars_of_lookupMethod? hlook (Or.inl hu)
    · exact mem_allSpecVars_of_lookupMethod? hlook (Or.inr hu)
  simp only [callRenameMap_def]
  by_cases hut : u = thisVar
  · subst hut; simp
  · simp only [hut, ↓reduceIte]
    rcases applyRenamePairs_mem_right (decl.header.params.map ParamDecl.paramName) xs' u with
      hm | heq
    · exact Or.inl (List.mem_cons_of_mem _ hm)
    · rw [heq]; exact Or.inr huDs

mutual
  private theorem exprHasTypeWith_vars_subset (Ds : DeclTable Formula) {Γ : TypeEnv} :
      ∀ {e : TraitExprSyntax} {C : DeclName} {P P' : Formula} {fresh : List VarName},
        ExprHasTypeWith Ds Γ e C P P' fresh →
        ∀ w, w ∈ AssertionSyntax.vars P ∨ w ∈ AssertionSyntax.vars P' →
          w = thisVar ∨ w = resultVar ∨ w ∈ Γ.vars ∨ w ∈ fresh ∨ w ∈ allSpecVars Ds
    | _, _, _, _, _, .var _ x T hlook => fun w hw ↦ by
        rcases hw with hP | hP'
        · simp only [AssertionLogic.vars_and, AssertionLogic.vars_hasType,
            AssertionLogic.vars_varEq] at hP
          rcases hP with rfl | rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl (lookup?_mem_vars hlook)))
        · exact False.elim (AssertionLogic.vars_top w hP')
    | _, _, _, _, _, .method _ _ _ _ _ _ _ _ _ _ x'₀ xs' f₀ fargs
        hlook he₀ heargs _ _ _ _ _ =>
        have ih₀ := exprHasTypeWith_vars_subset Ds he₀
        have iha := exprHasTypeListWith_vars_subset Ds heargs
        fun w hw ↦ by
        have hx_sub : ∀ v ∈ x'₀ :: xs', v ∈ (x'₀ :: xs') ++ f₀ ++ fargs :=
          fun v hv ↦ List.mem_append_left _ (List.mem_append_left _ hv)
        have hf₀_sub : ∀ v ∈ f₀, v ∈ (x'₀ :: xs') ++ f₀ ++ fargs :=
          fun v hv ↦ List.mem_append_left _ (List.mem_append_right _ hv)
        have hfargs_sub : ∀ v ∈ fargs, v ∈ (x'₀ :: xs') ++ f₀ ++ fargs :=
          fun v hv ↦ List.mem_append_right _ hv
        have lift₀ : ∀ {u},
            (u = thisVar ∨ u = resultVar ∨ u ∈ Γ.vars ∨ u ∈ f₀ ∨ u ∈ allSpecVars Ds) →
            u = thisVar ∨ u = resultVar ∨ u ∈ Γ.vars ∨
              u ∈ (x'₀ :: xs') ++ f₀ ++ fargs ∨ u ∈ allSpecVars Ds :=
          fun hu ↦ hu.imp id (Or.imp id (Or.imp id (Or.imp (hf₀_sub _) id)))
        have lifta : ∀ {u},
            (u = thisVar ∨ u = resultVar ∨ u ∈ Γ.vars ∨ u ∈ fargs ∨ u ∈ allSpecVars Ds) →
            u = thisVar ∨ u = resultVar ∨ u ∈ Γ.vars ∨
              u ∈ (x'₀ :: xs') ++ f₀ ++ fargs ∨ u ∈ allSpecVars Ds :=
          fun hu ↦ hu.imp id (Or.imp id (Or.imp id (Or.imp (hfargs_sub _) id)))
        rcases hw with hknow | hobl
        · simp only [methodCallKnowledge, AssertionLogic.vars_and, AssertionLogic.vars_hasType,
            AssertionLogic.vars_imp, renameSpec] at hknow
          rcases hknow with rfl | hP₀ | hPs | (hpre | hpost)
          · exact Or.inr (Or.inl rfl)
          · rw [AssertionLogic.vars_rename] at hP₀
            rcases hP₀ with ⟨u, hu, rfl⟩
            by_cases hres : u = resultVar
            · subst hres
              have hsub : substOneVar resultVar x'₀ resultVar = x'₀ := ite_eq_left rfl
              rw [hsub]
              exact Or.inr (Or.inr (Or.inr (Or.inl (hx_sub x'₀ List.mem_cons_self))))
            · have hsub : substOneVar resultVar x'₀ u = u := ite_eq_right hres
              rw [hsub]
              exact lift₀ (ih₀ u (Or.inl hu))
          · rcases mem_vars_renameArgKnowledge_subset hPs with hx | ⟨Q, hQ, hwQ⟩
            · exact Or.inr (Or.inr (Or.inr (Or.inl (hx_sub _ (List.mem_cons_of_mem _ hx)))))
            · exact lifta (iha w (Or.inl ⟨Q, hQ, hwQ⟩))
          · rcases mem_vars_callRenameMap_spec_subset hlook (Or.inl rfl) hpre with hx | hds
            · exact Or.inr (Or.inr (Or.inr (Or.inl (hx_sub _ hx))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr hds)))
          · rcases mem_vars_callRenameMap_spec_subset hlook (Or.inr rfl) hpost with hx | hds
            · exact Or.inr (Or.inr (Or.inr (Or.inl (hx_sub _ hx))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr hds)))
        · simp only [methodCallObligation, AssertionLogic.vars_and, renameSpec] at hobl
          rcases hobl with hP'₀ | hP's | hpre
          · exact lift₀ (ih₀ w (Or.inr hP'₀))
          · rcases mem_vars_foldAnd_iff.1 hP's with ⟨Q', hQ', hwQ'⟩
            exact lifta (iha w (Or.inr ⟨Q', hQ', hwQ'⟩))
          · rcases mem_vars_callRenameMap_spec_subset hlook (Or.inl rfl) hpre with hx | hds
            · exact Or.inr (Or.inr (Or.inr (Or.inl (hx_sub _ hx))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr hds)))
    | _, _, _, _, _, .new _ _ body _ _ _ xs' fargs hlook heargs _ _ _ _ =>
        have iha := exprHasTypeListWith_vars_subset Ds heargs
        fun w hw ↦ by
        have hgs : ∀ g ∈ body.getters, ∀ u ∈ AssertionSyntax.vars g.spec.pre,
            u ∈ allSpecVars Ds :=
          fun g hg u hu ↦ mem_allSpecVars_of_getter hlook hg (Or.inl hu)
        have lifta : ∀ {u},
            (u = thisVar ∨ u = resultVar ∨ u ∈ Γ.vars ∨ u ∈ fargs ∨ u ∈ allSpecVars Ds) →
            u = thisVar ∨ u = resultVar ∨ u ∈ Γ.vars ∨ u ∈ xs' ++ fargs ∨ u ∈ allSpecVars Ds :=
          fun hu ↦ hu.imp id (Or.imp id (Or.imp id (Or.imp (List.mem_append_right _) id)))
        rcases hw with hknow | hobl
        · simp only [newObjKnowledge, AssertionLogic.vars_and,
            AssertionLogic.vars_hasType] at hknow
          rcases hknow with rfl | hk
          · exact Or.inr (Or.inl rfl)
          · rcases mem_vars_newConstructorKnowledge_subset hgs hk with
              rfl | hx | hds | ⟨Q, hQ, hwQ⟩
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inr (Or.inl (List.mem_append_left _ hx))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr hds)))
            · exact lifta (iha w (Or.inl ⟨Q, hQ, hwQ⟩))
        · simp only [newObjObligation, AssertionLogic.vars_and] at hobl
          rcases hobl with hP's | hobs
          · rcases mem_vars_foldAnd_iff.1 hP's with ⟨Q', hQ', hwQ'⟩
            exact lifta (iha w (Or.inr ⟨Q', hQ', hwQ'⟩))
          · rcases mem_vars_newConstructorObligations_subset hgs hobs with rfl | hds
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inr (Or.inr hds)))
    | _, _, _, _, _, .sub _ _ _ _ _ _ _ he _ =>
        exprHasTypeWith_vars_subset Ds he

  private theorem exprHasTypeListWith_vars_subset (Ds : DeclTable Formula) {Γ : TypeEnv} :
      ∀ {es : List TraitExprSyntax} {Ts : List DeclName}
        {Ps P's : List Formula} {fresh : List VarName},
        ExprHasTypeListWith Ds Γ es Ts Ps P's fresh →
        ∀ w, (∃ P ∈ Ps, w ∈ AssertionSyntax.vars P) ∨
              (∃ P' ∈ P's, w ∈ AssertionSyntax.vars P') →
          w = thisVar ∨ w = resultVar ∨ w ∈ Γ.vars ∨ w ∈ fresh ∨ w ∈ allSpecVars Ds
    | _, _, _, _, _, .nil _ => fun _ hw ↦ by
        rcases hw with ⟨_, hm, _⟩ | ⟨_, hm, _⟩ <;> exact False.elim (List.not_mem_nil hm)
    | _, _, _, _, _, .cons he hes _ _ =>
        have ih := exprHasTypeWith_vars_subset Ds he
        have ihs := exprHasTypeListWith_vars_subset Ds hes
        fun w hw ↦ by
        rcases hw with ⟨Q, hQ, hwQ⟩ | ⟨Q', hQ', hwQ'⟩
        · rcases List.mem_cons.1 hQ with rfl | htail
          · exact (ih w (Or.inl hwQ)).imp id
              (Or.imp id (Or.imp id (Or.imp (List.mem_append_left _) id)))
          · exact (ihs w (Or.inl ⟨Q, htail, hwQ⟩)).imp id
              (Or.imp id (Or.imp id (Or.imp (List.mem_append_right _) id)))
        · rcases List.mem_cons.1 hQ' with rfl | htail
          · exact (ih w (Or.inr hwQ')).imp id
              (Or.imp id (Or.imp id (Or.imp (List.mem_append_left _) id)))
          · exact (ihs w (Or.inr ⟨Q', htail, hwQ'⟩)).imp id
              (Or.imp id (Or.imp id (Or.imp (List.mem_append_right _) id)))
end

private theorem mem_vars_list_of_map {Ps : List Formula} {σ : VarName → VarName}
    {v : VarName} (hnotin : ∀ P ∈ Ps, v ∉ AssertionSyntax.vars P)
    (hinj : ∀ P ∈ Ps, ∀ u ∈ AssertionSyntax.vars P, σ u = σ v → u = v) :
    ∀ Q ∈ Ps.map (AssertionSyntax.rename σ), σ v ∉ AssertionSyntax.vars Q := by
  intro Q hQ hmem
  rcases List.mem_map.1 hQ with ⟨P, hP, rfl⟩
  rw [AssertionLogic.vars_rename] at hmem
  rcases hmem with ⟨u, hu, heq⟩
  exact hnotin P hP (hinj P hP u hu heq ▸ hu)

mutual
  /-- α-renaming fresh variables along `σ` preserves `ExprHasTypeWith`. -/
  theorem exprHasTypeWith_rename (Ds : DeclTable Formula) (σ : VarName → VarName)
      (hσ_this : σ thisVar = thisVar) (hσ_res : σ resultVar = resultVar)
      {Γ : TypeEnv} (hΓ : ∀ w ∈ Γ.vars, σ w = w) :
      ∀ {e : TraitExprSyntax} {C : DeclName} {P P' : Formula} {fresh : List VarName},
        ExprHasTypeWith Ds Γ e C P P' fresh →
        (∀ v ∈ fresh, σ v ≠ thisVar ∧ σ v ≠ resultVar ∧ ∀ g ∈ Γ.vars, σ v ≠ g) →
        (∀ v ∈ fresh, ∀ u,
          (u = thisVar ∨ u = resultVar ∨ u ∈ Γ.vars ∨ u ∈ fresh ∨ u ∈ allSpecVars Ds) →
          σ u = σ v → u = v) →
        (∀ v ∈ fresh, σ v ∉ allSpecVars Ds) →
        (∀ u, u ∈ AssertionSyntax.vars P ∨ u ∈ AssertionSyntax.vars P' → u ∉ fresh → σ u = u) →
        ExprHasTypeWith Ds Γ e C (AssertionSyntax.rename σ P) (AssertionSyntax.rename σ P')
          (fresh.map σ)
    | _, _, _, _, _, .var _ x T hlook => fun _ _ _ _ ↦ by
        have hx_in : x ∈ Γ.vars := lookup?_mem_vars hlook
        have hP : AssertionSyntax.rename σ
            (AssertionSyntax.and (AssertionSyntax.hasType resultVar T)
              (AssertionSyntax.varEq resultVar x : Formula)) =
            AssertionSyntax.and (AssertionSyntax.hasType resultVar T)
              (AssertionSyntax.varEq resultVar x) := by
          simp only [AssertionLogic.rename_and, AssertionLogic.rename_hasType,
            AssertionLogic.rename_varEq, hσ_res, hΓ x hx_in]
        rw [hP, AssertionLogic.rename_top, List.map_nil]
        exact ExprHasTypeWith.var Γ x T hlook
    | _, _, _, _, _, .method _ e₀ C₀ m args decl P₀ P'₀ Ps P's x'₀ xs' f₀ fargs
        hlook he₀ heargs hlen hnodup hfresh hf₀ hfargs => fun hfr_neq h_inj h_spec hfix ↦ by
        have hf₀_sub : ∀ v ∈ f₀, v ∈ (x'₀ :: xs') ++ f₀ ++ fargs :=
          fun v hv ↦ List.mem_append_left _ (List.mem_append_right _ hv)
        have hfargs_sub : ∀ v ∈ fargs, v ∈ (x'₀ :: xs') ++ f₀ ++ fargs :=
          fun v hv ↦ List.mem_append_right _ hv
        have hx_sub : ∀ v ∈ x'₀ :: xs', v ∈ (x'₀ :: xs') ++ f₀ ++ fargs :=
          fun v hv ↦ List.mem_append_left _ (List.mem_append_left _ hv)
        have hlen_list := exprHasTypeListWith_length heargs
        have he₀_ren := exprHasTypeWith_rename Ds σ hσ_this hσ_res hΓ he₀
          (fun v hv ↦ hfr_neq v (hf₀_sub v hv))
          (fun v hv u hu heq ↦ h_inj v (hf₀_sub v hv) u
            (hu.imp id (Or.imp id (Or.imp id (Or.imp (hf₀_sub u) id)))) heq)
          (fun v hv ↦ h_spec v (hf₀_sub v hv)) (fun u hu hnu ↦ by
            apply hfix u
            · rcases hu with hu₀ | hu'₀
              · by_cases hres : u = resultVar
                · left
                  simp only [methodCallKnowledge, AssertionLogic.vars_and,
                    AssertionLogic.vars_hasType]
                  exact Or.inl hres
                · left
                  simp only [methodCallKnowledge, AssertionLogic.vars_and]
                  right; left
                  rw [AssertionLogic.vars_rename]
                  exact ⟨u, hu₀, ite_eq_right hres⟩
              · right
                simp only [methodCallObligation, AssertionLogic.vars_and]
                exact Or.inl hu'₀
            · intro hmem
              simp only [List.mem_append] at hmem
              rcases hmem with (hx | hf₀m) | hfam
              · rcases hu with hu₀ | hu'₀
                · exact (hfresh u hx).2.2.2.2.2.1 hu₀
                · exact (hfresh u hx).2.2.2.2.2.2.1 hu'₀
              · exact hnu hf₀m
              · rcases hu with hu₀ | hu'₀
                · exact (hfargs u hfam).1 hu₀
                · exact (hfargs u hfam).2.1 hu'₀)
        have heargs_ren := exprHasTypeListWith_rename Ds σ hσ_this hσ_res hΓ heargs
          (fun v hv ↦ hfr_neq v (hfargs_sub v hv))
          (fun v hv u hu heq ↦ h_inj v (hfargs_sub v hv) u
            (hu.imp id (Or.imp id (Or.imp id (Or.imp (hfargs_sub u) id)))) heq)
          (fun v hv ↦ h_spec v (hfargs_sub v hv)) (fun u hu hnu ↦ by
            apply hfix u
            · rcases hu with ⟨Q, hQ, huQ⟩ | ⟨Q', hQ', huQ'⟩
              · by_cases hres : u = resultVar
                · left
                  simp only [methodCallKnowledge, AssertionLogic.vars_and,
                    AssertionLogic.vars_hasType]
                  exact Or.inl hres
                · left
                  simp only [methodCallKnowledge, AssertionLogic.vars_and]
                  right; right; left
                  exact mem_vars_foldAnd_renameArgKnowledge (hlen_list.2.1.trans hlen.symm)
                    hres ⟨Q, hQ, huQ⟩
              · right
                simp only [methodCallObligation, AssertionLogic.vars_and]
                right; left
                exact mem_vars_foldAnd_iff.2 ⟨Q', hQ', huQ'⟩
            · intro hmem
              simp only [List.mem_append] at hmem
              rcases hmem with (hx | hf₀m) | hfam
              · rcases hu with ⟨Q, hQ, huQ⟩ | ⟨Q', hQ', huQ'⟩
                · exact (hfresh u hx).2.2.2.2.2.2.2.1 Q hQ huQ
                · exact (hfresh u hx).2.2.2.2.2.2.2.2.1 Q' hQ' huQ'
              · rcases hu with ⟨Q, hQ, huQ⟩ | ⟨Q', hQ', huQ'⟩
                · exact (hf₀ u hf₀m).2.1 Q hQ huQ
                · exact (hf₀ u hf₀m).2.2.1 Q' hQ' huQ'
              · exact hnu hfam)
        have hnodup' : ((x'₀ :: xs').map σ).Nodup :=
          (List.nodup_map_iff_inj_on hnodup).2 fun v₁ hv₁ v₂ hv₂ heq ↦
            h_inj v₂ (hx_sub v₂ hv₂) v₁ (Or.inr (Or.inr (Or.inr (Or.inl (hx_sub v₁ hv₁))))) heq
        have hP₀_in : ∀ {v} (hv : v ∈ (x'₀ :: xs') ++ f₀ ++ fargs) {u},
            u ∈ AssertionSyntax.vars P₀ ∨ u ∈ AssertionSyntax.vars P'₀ → σ u = σ v → u = v :=
          fun hv u hu heq ↦ h_inj _ hv u ((exprHasTypeWith_vars_subset Ds he₀ u hu).imp id
            (Or.imp id (Or.imp id (Or.imp (hf₀_sub u) id)))) heq
        have hPs_in : ∀ {v} (hv : v ∈ (x'₀ :: xs') ++ f₀ ++ fargs) {u},
            (∃ P ∈ Ps, u ∈ AssertionSyntax.vars P) ∨
              (∃ P' ∈ P's, u ∈ AssertionSyntax.vars P') → σ u = σ v → u = v :=
          fun hv u hu heq ↦ h_inj _ hv u ((exprHasTypeListWith_vars_subset Ds heargs u hu).imp id
            (Or.imp id (Or.imp id (Or.imp (hfargs_sub u) id)))) heq
        have hfresh' : ∀ v ∈ (x'₀ :: xs').map σ,
            v ≠ thisVar ∧ v ≠ resultVar ∧ v ∉ Γ.vars ∧
            v ∉ f₀.map σ ∧ v ∉ fargs.map σ ∧
            v ∉ AssertionSyntax.vars (AssertionSyntax.rename σ P₀) ∧
            v ∉ AssertionSyntax.vars (AssertionSyntax.rename σ P'₀) ∧
            (∀ Q ∈ Ps.map (AssertionSyntax.rename σ), v ∉ AssertionSyntax.vars Q) ∧
            (∀ Q' ∈ P's.map (AssertionSyntax.rename σ), v ∉ AssertionSyntax.vars Q') ∧
            v ∉ AssertionSyntax.vars decl.header.spec.pre ∧
            v ∉ AssertionSyntax.vars decl.header.spec.post := by
          intro v' hv'
          rcases List.mem_map.1 hv' with ⟨v, hv, rfl⟩
          have hv_sub := hx_sub v hv
          have hvprop := hfresh v hv
          refine ⟨(hfr_neq v hv_sub).1, (hfr_neq v hv_sub).2.1,
            fun hm ↦ (hfr_neq v hv_sub).2.2 _ hm rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro hm
            rcases List.mem_map.1 hm with ⟨u, hu, heq⟩
            exact hvprop.2.2.2.1 ((h_inj v hv_sub u
              (Or.inr (Or.inr (Or.inr (Or.inl (hf₀_sub u hu))))) heq) ▸ hu)
          · intro hm
            rcases List.mem_map.1 hm with ⟨u, hu, heq⟩
            exact hvprop.2.2.2.2.1 ((h_inj v hv_sub u
              (Or.inr (Or.inr (Or.inr (Or.inl (hfargs_sub u hu))))) heq) ▸ hu)
          · intro hm
            rw [AssertionLogic.vars_rename] at hm
            rcases hm with ⟨u, hu, heq⟩
            exact hvprop.2.2.2.2.2.1 ((hP₀_in hv_sub (Or.inl hu) heq) ▸ hu)
          · intro hm
            rw [AssertionLogic.vars_rename] at hm
            rcases hm with ⟨u, hu, heq⟩
            exact hvprop.2.2.2.2.2.2.1 ((hP₀_in hv_sub (Or.inr hu) heq) ▸ hu)
          · exact mem_vars_list_of_map hvprop.2.2.2.2.2.2.2.1
              (fun P hP u hu ↦ hPs_in hv_sub (Or.inl ⟨P, hP, hu⟩))
          · exact mem_vars_list_of_map hvprop.2.2.2.2.2.2.2.2.1
              (fun P' hP' u hu ↦ hPs_in hv_sub (Or.inr ⟨P', hP', hu⟩))
          · intro hm
            exact h_spec v hv_sub (mem_allSpecVars_of_lookupMethod? hlook (Or.inl hm))
          · intro hm
            exact h_spec v hv_sub (mem_allSpecVars_of_lookupMethod? hlook (Or.inr hm))
        have hf₀' : ∀ v ∈ f₀.map σ, v ∉ fargs.map σ ∧
            (∀ Q ∈ Ps.map (AssertionSyntax.rename σ), v ∉ AssertionSyntax.vars Q) ∧
            (∀ Q' ∈ P's.map (AssertionSyntax.rename σ), v ∉ AssertionSyntax.vars Q') ∧
            v ∉ AssertionSyntax.vars decl.header.spec.pre ∧
            v ∉ AssertionSyntax.vars decl.header.spec.post := by
          intro v' hv'
          rcases List.mem_map.1 hv' with ⟨v, hv, rfl⟩
          have hv_sub := hf₀_sub v hv
          have hvprop := hf₀ v hv
          refine ⟨?_,
            mem_vars_list_of_map hvprop.2.1 (fun P hP u hu ↦ hPs_in hv_sub (Or.inl ⟨P, hP, hu⟩)),
            mem_vars_list_of_map hvprop.2.2.1
              (fun P' hP' u hu ↦ hPs_in hv_sub (Or.inr ⟨P', hP', hu⟩)),
            fun hm ↦ h_spec v hv_sub (mem_allSpecVars_of_lookupMethod? hlook (Or.inl hm)),
            fun hm ↦ h_spec v hv_sub (mem_allSpecVars_of_lookupMethod? hlook (Or.inr hm))⟩
          intro hm
          rcases List.mem_map.1 hm with ⟨u, hu, heq⟩
          exact hvprop.1 ((h_inj v hv_sub u
            (Or.inr (Or.inr (Or.inr (Or.inl (hfargs_sub u hu))))) heq) ▸ hu)
        have hfargs' : ∀ v ∈ fargs.map σ,
            v ∉ AssertionSyntax.vars (AssertionSyntax.rename σ P₀) ∧
            v ∉ AssertionSyntax.vars (AssertionSyntax.rename σ P'₀) ∧
            v ∉ AssertionSyntax.vars decl.header.spec.pre ∧
            v ∉ AssertionSyntax.vars decl.header.spec.post := by
          intro v' hv'
          rcases List.mem_map.1 hv' with ⟨v, hv, rfl⟩
          have hv_sub := hfargs_sub v hv
          have hvprop := hfargs v hv
          refine ⟨?_, ?_,
            fun hm ↦ h_spec v hv_sub (mem_allSpecVars_of_lookupMethod? hlook (Or.inl hm)),
            fun hm ↦ h_spec v hv_sub (mem_allSpecVars_of_lookupMethod? hlook (Or.inr hm))⟩
          · intro hm
            rw [AssertionLogic.vars_rename] at hm
            rcases hm with ⟨u, hu, heq⟩
            exact hvprop.1 ((hP₀_in hv_sub (Or.inl hu) heq) ▸ hu)
          · intro hm
            rw [AssertionLogic.vars_rename] at hm
            rcases hm with ⟨u, hu, heq⟩
            exact hvprop.2.1 ((hP₀_in hv_sub (Or.inr hu) heq) ▸ hu)
        have hlen_params : decl.header.params.length = xs'.length := by
          have hl1 := hlen_list.1
          simp only [MethodHeader.paramTypes, List.length_map] at hl1
          exact hl1.symm.trans hlen.symm
        have hspec_pre_eq :
            AssertionSyntax.rename σ
              (AssertionSyntax.rename (callRenameMap x'₀ decl.header.params xs')
                decl.header.spec.pre) =
            AssertionSyntax.rename (callRenameMap (σ x'₀) decl.header.params (xs'.map σ))
              decl.header.spec.pre := by
          rw [AssertionLogic.rename_comp]
          apply AssertionLogic.rename_congr_vars
          intro u hu
          simp only [Function.comp_apply, callRenameMap]
          by_cases hut : u = thisVar
          · simp [hut]
          · simp only [hut, ↓reduceIte]
            rw [applyRenamePairs_zip_map σ (decl.header.params.map ParamDecl.paramName) xs' u
              (by simp [hlen_params])]
            split_ifs with hum
            · rfl
            · rw [applyRenamePairs_not_mem_fst hum]
              apply hfix u
              · right
                simp only [methodCallObligation, AssertionLogic.vars_and, renameSpec]
                right; right
                rw [AssertionLogic.vars_rename]
                exact ⟨u, hu, by rw [callRenameMap, ite_eq_right hut,
                  applyRenamePairs_not_mem_fst hum]⟩
              · intro hmem
                simp only [List.mem_append] at hmem
                rcases hmem with (hx | hf₀m) | hfam
                · exact (hfresh u hx).2.2.2.2.2.2.2.2.2.1 hu
                · exact (hf₀ u hf₀m).2.2.2.1 hu
                · exact (hfargs u hfam).2.2.1 hu
        have hspec_post_eq :
            AssertionSyntax.rename σ
              (AssertionSyntax.rename (callRenameMap x'₀ decl.header.params xs')
                decl.header.spec.post) =
            AssertionSyntax.rename (callRenameMap (σ x'₀) decl.header.params (xs'.map σ))
              decl.header.spec.post := by
          rw [AssertionLogic.rename_comp]
          apply AssertionLogic.rename_congr_vars
          intro u hu
          simp only [Function.comp_apply, callRenameMap]
          by_cases hut : u = thisVar
          · simp [hut]
          · simp only [hut, ↓reduceIte]
            rw [applyRenamePairs_zip_map σ (decl.header.params.map ParamDecl.paramName) xs' u
              (by simp [hlen_params])]
            split_ifs with hum
            · rfl
            · rw [applyRenamePairs_not_mem_fst hum]
              apply hfix u
              · left
                simp only [methodCallKnowledge, AssertionLogic.vars_and,
                  AssertionLogic.vars_imp, renameSpec]
                right; right; right; right
                rw [AssertionLogic.vars_rename]
                exact ⟨u, hu, by rw [callRenameMap, ite_eq_right hut,
                  applyRenamePairs_not_mem_fst hum]⟩
              · intro hmem
                simp only [List.mem_append] at hmem
                rcases hmem with (hx | hf₀m) | hfam
                · exact (hfresh u hx).2.2.2.2.2.2.2.2.2.2 hu
                · exact (hf₀ u hf₀m).2.2.2.2 hu
                · exact (hfargs u hfam).2.2.2 hu
        have hP₀_eq :
            AssertionSyntax.rename σ (AssertionSyntax.rename (substOneVar resultVar x'₀) P₀) =
            AssertionSyntax.rename (substOneVar resultVar (σ x'₀))
              (AssertionSyntax.rename σ P₀) := by
          apply rename_substOneVar_comm σ resultVar x'₀ hσ_res P₀
          intro u hu hne
          by_cases huf : u ∈ f₀
          · exact (hfr_neq u (hf₀_sub u huf)).2.1
          · have hneq_fix : σ u = u := by
              apply hfix u
              · left
                simp only [methodCallKnowledge, AssertionLogic.vars_and]
                right; left
                rw [AssertionLogic.vars_rename]
                exact ⟨u, hu, ite_eq_right hne⟩
              · intro hmem
                simp only [List.mem_append] at hmem
                rcases hmem with (hx | hf₀m) | hfam
                · exact (hfresh u hx).2.2.2.2.2.1 hu
                · exact huf hf₀m
                · exact (hfargs u hfam).1 hu
            rw [hneq_fix]
            exact hne
        have hPs_eq := rename_renameArgKnowledge σ hσ_res
          (hlen_list.2.1.trans hlen.symm) (fun Q hQ u hu hne ↦ by
            by_cases huf : u ∈ fargs
            · exact (hfr_neq u (hfargs_sub u huf)).2.1
            · have hneq_fix : σ u = u := by
                apply hfix u
                · left
                  simp only [methodCallKnowledge, AssertionLogic.vars_and]
                  right; right; left
                  exact mem_vars_foldAnd_renameArgKnowledge (hlen_list.2.1.trans hlen.symm)
                    hne ⟨Q, hQ, hu⟩
                · intro hmem
                  simp only [List.mem_append] at hmem
                  rcases hmem with (hx | hf₀m) | hfam
                  · exact (hfresh u hx).2.2.2.2.2.2.2.1 Q hQ hu
                  · exact (hf₀ u hf₀m).2.1 Q hQ hu
                  · exact huf hfam
              rw [hneq_fix]
              exact hne)
        have hknow :
            AssertionSyntax.rename σ (methodCallKnowledge decl P₀ Ps x'₀ xs') =
            methodCallKnowledge decl (AssertionSyntax.rename σ P₀)
              (Ps.map (AssertionSyntax.rename σ)) (σ x'₀) (xs'.map σ) := by
          simp only [methodCallKnowledge, AssertionLogic.rename_and, AssertionLogic.rename_hasType,
            AssertionLogic.rename_imp, renameSpec, hσ_res, hP₀_eq, hPs_eq, hspec_pre_eq,
            hspec_post_eq]
        have hobl :
            AssertionSyntax.rename σ (methodCallObligation decl P'₀ P's x'₀ xs') =
            methodCallObligation decl (AssertionSyntax.rename σ P'₀)
              (P's.map (AssertionSyntax.rename σ)) (σ x'₀) (xs'.map σ) := by
          simp only [methodCallObligation, AssertionLogic.rename_and, renameSpec,
            rename_foldAnd, hspec_pre_eq]
        rw [hknow, hobl, List.map_append, List.map_append]
        exact ExprHasTypeWith.method Γ e₀ C₀ m args decl
          (AssertionSyntax.rename σ P₀) (AssertionSyntax.rename σ P'₀)
          (Ps.map (AssertionSyntax.rename σ)) (P's.map (AssertionSyntax.rename σ))
          (σ x'₀) (xs'.map σ) (f₀.map σ) (fargs.map σ)
          hlook he₀_ren heargs_ren (by simp [hlen]) hnodup' hfresh' hf₀' hfargs'
    | _, _, _, _, _, .new _ C body args Ps P's xs' fargs
        hlook heargs hlen hnodup hfresh hfargs => fun hfr_neq h_inj h_spec hfix ↦ by
        have hfargs_sub : ∀ v ∈ fargs, v ∈ xs' ++ fargs := fun v hv ↦ List.mem_append_right _ hv
        have hx_sub : ∀ v ∈ xs', v ∈ xs' ++ fargs := fun v hv ↦ List.mem_append_left _ hv
        have hlen_list := exprHasTypeListWith_length heargs
        have hlen_gP : body.getters.length = Ps.length := by
          have hl1 := hlen_list.1
          simp only [List.length_map] at hl1
          exact hl1.symm.trans hlen_list.2.1.symm
        have heargs_ren := exprHasTypeListWith_rename Ds σ hσ_this hσ_res hΓ heargs
          (fun v hv ↦ hfr_neq v (hfargs_sub v hv))
          (fun v hv u hu heq ↦ h_inj v (hfargs_sub v hv) u
            (hu.imp id (Or.imp id (Or.imp id (Or.imp (hfargs_sub u) id)))) heq)
          (fun v hv ↦ h_spec v (hfargs_sub v hv)) (fun u hu hnu ↦ by
            apply hfix u
            · rcases hu with ⟨Q, hQ, huQ⟩ | ⟨Q', hQ', huQ'⟩
              · by_cases hres : u = resultVar
                · left
                  simp only [newObjKnowledge, AssertionLogic.vars_and,
                    AssertionLogic.vars_hasType]
                  exact Or.inl hres
                · left
                  simp only [newObjKnowledge, AssertionLogic.vars_and]
                  right
                  exact mem_vars_foldAnd_newConstructorKnowledge hlen_gP
                    (hlen_list.2.1.trans hlen.symm) hres ⟨Q, hQ, huQ⟩
              · right
                simp only [newObjObligation, AssertionLogic.vars_and]
                left
                exact mem_vars_foldAnd_iff.2 ⟨Q', hQ', huQ'⟩
            · intro hmem
              rcases List.mem_append.1 hmem with hx | hfa
              · rcases hu with ⟨Q, hQ, huQ⟩ | ⟨Q', hQ', huQ'⟩
                · exact (hfresh u hx).2.2.2.2.1 Q hQ huQ
                · exact (hfresh u hx).2.2.2.2.2.1 Q' hQ' huQ'
              · exact hnu hfa)
        have hnodup' : (xs'.map σ).Nodup :=
          (List.nodup_map_iff_inj_on hnodup).2 fun v₁ hv₁ v₂ hv₂ heq ↦
            h_inj v₂ (hx_sub v₂ hv₂) v₁ (Or.inr (Or.inr (Or.inr (Or.inl (hx_sub v₁ hv₁))))) heq
        have hPs_in : ∀ {v} (hv : v ∈ xs' ++ fargs) {u},
            (∃ P ∈ Ps, u ∈ AssertionSyntax.vars P) ∨
              (∃ P' ∈ P's, u ∈ AssertionSyntax.vars P') → σ u = σ v → u = v :=
          fun hv u hu heq ↦ h_inj _ hv u ((exprHasTypeListWith_vars_subset Ds heargs u hu).imp id
            (Or.imp id (Or.imp id (Or.imp (hfargs_sub u) id)))) heq
        have hfresh' : ∀ v ∈ xs'.map σ,
            v ≠ thisVar ∧ v ≠ resultVar ∧ v ∉ Γ.vars ∧
            v ∉ fargs.map σ ∧
            (∀ Q ∈ Ps.map (AssertionSyntax.rename σ), v ∉ AssertionSyntax.vars Q) ∧
            (∀ Q' ∈ P's.map (AssertionSyntax.rename σ), v ∉ AssertionSyntax.vars Q') ∧
            (∀ g ∈ body.getters,
              v ∉ AssertionSyntax.vars g.spec.pre ∧
              v ∉ AssertionSyntax.vars g.spec.post) := by
          intro v' hv'
          rcases List.mem_map.1 hv' with ⟨v, hv, rfl⟩
          have hv_sub := hx_sub v hv
          have hvprop := hfresh v hv
          refine ⟨(hfr_neq v hv_sub).1, (hfr_neq v hv_sub).2.1,
            fun hm ↦ (hfr_neq v hv_sub).2.2 _ hm rfl, ?_,
            mem_vars_list_of_map hvprop.2.2.2.2.1
              (fun P hP u hu ↦ hPs_in hv_sub (Or.inl ⟨P, hP, hu⟩)),
            mem_vars_list_of_map hvprop.2.2.2.2.2.1
              (fun P' hP' u hu ↦ hPs_in hv_sub (Or.inr ⟨P', hP', hu⟩)),
            fun g hg ↦
              ⟨fun hm ↦ h_spec v hv_sub (mem_allSpecVars_of_getter hlook hg (Or.inl hm)),
               fun hm ↦ h_spec v hv_sub (mem_allSpecVars_of_getter hlook hg (Or.inr hm))⟩⟩
          intro hm
          rcases List.mem_map.1 hm with ⟨u, hu, heq⟩
          exact hvprop.2.2.2.1 ((h_inj v hv_sub u
            (Or.inr (Or.inr (Or.inr (Or.inl (hfargs_sub u hu))))) heq) ▸ hu)
        have hfargs' : ∀ v ∈ fargs.map σ, ∀ g ∈ body.getters,
            v ∉ AssertionSyntax.vars g.spec.pre ∧
            v ∉ AssertionSyntax.vars g.spec.post := by
          intro v' hv' g hg
          rcases List.mem_map.1 hv' with ⟨v, hv, rfl⟩
          have hv_sub := hfargs_sub v hv
          exact ⟨fun hm ↦ h_spec v hv_sub (mem_allSpecVars_of_getter hlook hg (Or.inl hm)),
            fun hm ↦ h_spec v hv_sub (mem_allSpecVars_of_getter hlook hg (Or.inr hm))⟩
        have hg_fix : ∀ g ∈ body.getters, ∀ u ∈ AssertionSyntax.vars g.spec.pre,
            u ≠ thisVar → σ u = u := by
          intro g hg u hu hnt
          apply hfix u
          · right
            simp only [newObjObligation, AssertionLogic.vars_and]
            right
            exact mem_vars_foldAnd_newConstructorObligations hg hu hnt
          · intro hmem
            rcases List.mem_append.1 hmem with hx | hfa
            · exact (hfresh u hx).2.2.2.2.2.2 g hg |>.1 hu
            · exact (hfargs u hfa g hg).1 hu
        have hknow :
            AssertionSyntax.rename σ (newObjKnowledge C body.getters Ps xs') =
            newObjKnowledge C body.getters (Ps.map (AssertionSyntax.rename σ)) (xs'.map σ) := by
          simp only [newObjKnowledge, AssertionLogic.rename_and, AssertionLogic.rename_hasType,
            hσ_res]
          congr 1
          exact (rename_newConstructorKnowledge σ hσ_this hσ_res hlen_gP
            (hlen_list.2.1.trans hlen.symm) hg_fix (fun Q hQ u hu hne ↦ by
              by_cases huf : u ∈ fargs
              · exact (hfr_neq u (hfargs_sub u huf)).2.1
              · have hneq_fix : σ u = u := by
                  apply hfix u
                  · left
                    simp only [newObjKnowledge, AssertionLogic.vars_and]
                    right
                    exact mem_vars_foldAnd_newConstructorKnowledge hlen_gP
                      (hlen_list.2.1.trans hlen.symm) hne ⟨Q, hQ, hu⟩
                  · intro hmem
                    rcases List.mem_append.1 hmem with hx | hfa
                    · exact (hfresh u hx).2.2.2.2.1 Q hQ hu
                    · exact huf hfa
                rw [hneq_fix]
                exact hne)).symm
        have hobl :
            AssertionSyntax.rename σ (newObjObligation body.getters P's) =
            newObjObligation body.getters (P's.map (AssertionSyntax.rename σ)) := by
          simp only [newObjObligation, AssertionLogic.rename_and, rename_foldAnd,
            rename_newConstructorObligations σ hσ_res hg_fix]
        rw [hknow, hobl, List.map_append]
        exact ExprHasTypeWith.new Γ C body args
          (Ps.map (AssertionSyntax.rename σ)) (P's.map (AssertionSyntax.rename σ))
          (xs'.map σ) (fargs.map σ) hlook heargs_ren (by simp [hlen]) hnodup' hfresh' hfargs'
    | _, C, _, _, _, .sub _ e C' _ _ _ _ he hsub => fun hfr_neq h_inj h_spec hfix ↦
        ExprHasTypeWith.sub Γ e C' C _ _ _
          (exprHasTypeWith_rename Ds σ hσ_this hσ_res hΓ he hfr_neq h_inj h_spec hfix) hsub

  /-- List-valued α-renaming preservation for `ExprHasTypeListWith`. -/
  theorem exprHasTypeListWith_rename (Ds : DeclTable Formula) (σ : VarName → VarName)
      (hσ_this : σ thisVar = thisVar) (hσ_res : σ resultVar = resultVar)
      {Γ : TypeEnv} (hΓ : ∀ w ∈ Γ.vars, σ w = w) :
      ∀ {es : List TraitExprSyntax} {Ts : List DeclName}
        {Ps P's : List Formula} {fresh : List VarName},
        ExprHasTypeListWith Ds Γ es Ts Ps P's fresh →
        (∀ v ∈ fresh, σ v ≠ thisVar ∧ σ v ≠ resultVar ∧ ∀ g ∈ Γ.vars, σ v ≠ g) →
        (∀ v ∈ fresh, ∀ u,
          (u = thisVar ∨ u = resultVar ∨ u ∈ Γ.vars ∨ u ∈ fresh ∨ u ∈ allSpecVars Ds) →
          σ u = σ v → u = v) →
        (∀ v ∈ fresh, σ v ∉ allSpecVars Ds) →
        (∀ u, (∃ P ∈ Ps, u ∈ AssertionSyntax.vars P) ∨
              (∃ P' ∈ P's, u ∈ AssertionSyntax.vars P') → u ∉ fresh → σ u = u) →
        ExprHasTypeListWith Ds Γ es Ts
          (Ps.map (AssertionSyntax.rename σ)) (P's.map (AssertionSyntax.rename σ))
          (fresh.map σ)
    | _, _, _, _, _, .nil _ => fun _ _ _ _ ↦ ExprHasTypeListWith.nil Γ
    | _, _, _, _, _, .cons (P := P) (P' := P') (Ps := Ps) (P's := P's) (f₀ := f₀) (frest := frest)
        he hes hf₀ hfrest => fun hfr_neq h_inj h_spec hfix ↦ by
        have he_ren := exprHasTypeWith_rename Ds σ hσ_this hσ_res hΓ he
          (fun v hv ↦ hfr_neq v (List.mem_append_left _ hv))
          (fun v hv u hu heq ↦ h_inj v (List.mem_append_left _ hv) u
            (hu.imp id (Or.imp id (Or.imp id (Or.imp (List.mem_append_left _) id)))) heq)
          (fun v hv ↦ h_spec v (List.mem_append_left _ hv)) (fun u hu hnu ↦ by
            apply hfix u
            · rcases hu with huP | huP'
              · exact Or.inl ⟨P, List.mem_cons_self, huP⟩
              · exact Or.inr ⟨P', List.mem_cons_self, huP'⟩
            · intro hmem
              rcases List.mem_append.1 hmem with h₀ | hr
              · exact hnu h₀
              · rcases hu with huP | huP'
                · exact (hfrest u hr).1 huP
                · exact (hfrest u hr).2 huP')
        have hes_ren := exprHasTypeListWith_rename Ds σ hσ_this hσ_res hΓ hes
          (fun v hv ↦ hfr_neq v (List.mem_append_right _ hv))
          (fun v hv u hu heq ↦ h_inj v (List.mem_append_right _ hv) u
            (hu.imp id (Or.imp id (Or.imp id (Or.imp (List.mem_append_right _) id)))) heq)
          (fun v hv ↦ h_spec v (List.mem_append_right _ hv)) (fun u hu hnu ↦ by
            apply hfix u
            · rcases hu with ⟨Q, hQ, huQ⟩ | ⟨Q', hQ', huQ'⟩
              · exact Or.inl ⟨Q, List.mem_cons_of_mem _ hQ, huQ⟩
              · exact Or.inr ⟨Q', List.mem_cons_of_mem _ hQ', huQ'⟩
            · intro hmem
              rcases List.mem_append.1 hmem with h₀ | hr
              · rcases hu with ⟨Q, hQ, huQ⟩ | ⟨Q', hQ', huQ'⟩
                · exact (hf₀ u h₀).2.1 Q hQ huQ
                · exact (hf₀ u h₀).2.2 Q' hQ' huQ'
              · exact hnu hr)
        have hP_in : ∀ {v} (hv : v ∈ f₀ ++ frest) {u},
            u ∈ AssertionSyntax.vars P ∨ u ∈ AssertionSyntax.vars P' → σ u = σ v → u = v :=
          fun hv u hu heq ↦ h_inj _ hv u ((exprHasTypeWith_vars_subset Ds he u hu).imp id
            (Or.imp id (Or.imp id (Or.imp (List.mem_append_left _) id)))) heq
        have hPs_in : ∀ {v} (hv : v ∈ f₀ ++ frest) {u},
            (∃ P ∈ Ps, u ∈ AssertionSyntax.vars P) ∨
              (∃ P' ∈ P's, u ∈ AssertionSyntax.vars P') → σ u = σ v → u = v :=
          fun hv u hu heq ↦ h_inj _ hv u ((exprHasTypeListWith_vars_subset Ds hes u hu).imp id
            (Or.imp id (Or.imp id (Or.imp (List.mem_append_right _) id)))) heq
        have hf₀' : ∀ v ∈ f₀.map σ, v ∉ frest.map σ ∧
            (∀ Q ∈ Ps.map (AssertionSyntax.rename σ), v ∉ AssertionSyntax.vars Q) ∧
            (∀ Q' ∈ P's.map (AssertionSyntax.rename σ), v ∉ AssertionSyntax.vars Q') := by
          intro v' hv'
          rcases List.mem_map.1 hv' with ⟨v, hv, rfl⟩
          have hv_sub := List.mem_append_left frest hv
          have hvp := hf₀ v hv
          refine ⟨?_,
            mem_vars_list_of_map hvp.2.1 (fun Q hQ u hu ↦ hPs_in hv_sub (Or.inl ⟨Q, hQ, hu⟩)),
            mem_vars_list_of_map hvp.2.2 (fun Q' hQ' u hu ↦ hPs_in hv_sub (Or.inr ⟨Q', hQ', hu⟩))⟩
          intro hm
          rcases List.mem_map.1 hm with ⟨u, hu, heq⟩
          exact hvp.1 ((h_inj v hv_sub u
            (Or.inr (Or.inr (Or.inr (Or.inl (List.mem_append_right _ hu))))) heq) ▸ hu)
        have hfrest' : ∀ v ∈ frest.map σ,
            v ∉ AssertionSyntax.vars (AssertionSyntax.rename σ P) ∧
            v ∉ AssertionSyntax.vars (AssertionSyntax.rename σ P') := by
          intro v' hv'
          rcases List.mem_map.1 hv' with ⟨v, hv, rfl⟩
          have hv_sub := List.mem_append_right f₀ hv
          have hvp := hfrest v hv
          refine ⟨?_, ?_⟩
          · intro hm
            rw [AssertionLogic.vars_rename] at hm
            rcases hm with ⟨u, hu, heq⟩
            exact hvp.1 ((hP_in hv_sub (Or.inl hu) heq) ▸ hu)
          · intro hm
            rw [AssertionLogic.vars_rename] at hm
            rcases hm with ⟨u, hu, heq⟩
            exact hvp.2 ((hP_in hv_sub (Or.inr hu) heq) ▸ hu)
        rw [List.map_cons, List.map_cons, List.map_append]
        exact ExprHasTypeListWith.cons he_ren hes_ren hf₀' hfrest'
end

end ExprRenamingInfrastructure

end Papers.arxiv_2211_15261
