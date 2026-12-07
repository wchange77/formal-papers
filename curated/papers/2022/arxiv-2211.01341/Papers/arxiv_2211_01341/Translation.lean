module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgios V. Pitsiladis, Petros S.
   Stefaneas, "A logical framework to model software development by multiple agents following a
   common specification", arXiv:2211.01341, https://arxiv.org/abs/2211.01341, DOI:
   https://doi.org/10.1093/logcom/exad030. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Category.Basic
public import Papers.arxiv_2211_01341.Maturity

/-!
# Translations Between Program Generators, Their Category, and Translatability Theorems

This module formalizes Subsection 3.5 (*Translations between the outputs of program generators*,
`main.tex:371-447`) of Georgios V. Pitsiladis and Petros S. Stefaneas, *A logical framework to
model software development by multiple agents following a common specification*
(`arXiv:2211.01341`).

## Main definitions

* `Papers.arxiv_2211_01341.TranslationFunction`: translation function
  `f : P^{w₁,γ}_m ∪ L^{w₁,γ}_m → P ∪ H` satisfying the eight conditions of
  Definition `def:representation-func` (`main.tex:376-389`).
* `Papers.arxiv_2211_01341.Translatable`: existence of a translation function (`main.tex:377`).
* `Papers.arxiv_2211_01341.AgentStage`: objects `(w, γ, m)` over a fixed specification `K`,
  carrying a `CategoryTheory.Category` instance whose morphisms are translation functions
  (Remark, `main.tex:399-402`).

## Main results

* `TranslationFunction.id` and `TranslationFunction.comp`: identity and composition of translation
  functions (`main.tex:399-402`).
* `roundTrip_prog_simulates` and `roundTrip_maps_theory`: Corollary (`main.tex:404-410`).
* `translatable_or_translatable_of_isMature_of_disjoint` and
  `translatable_or_translatable_of_isMature`: Main Theorem (`main.tex:412-436`) under the repaired
  disjointness hypothesis `P ∩ H ⊆ {[]}` (necessary as witnessed in
  `Papers.arxiv_2211_01341.Examples`), handling arbitrary (not necessarily antisymmetric)
  simulation preorders.
* `eventually_translatable_of_achievesMaturity`: Final Corollary (`main.tex:442-447`).
-/

public section

namespace Papers.arxiv_2211_01341

universe u v w r

section Translations

variable {α : Type u} {P H : Set (List α)} {hP : [] ∈ P} {hH : [] ∈ H}
  {A : Type w} {E : Type r}

/-- A *translation function* `f^{w₁ → w₂, γ → δ}_{m → n}` (`def:representation-func`,
`main.tex:376-389`) from `(w₁, γ, m)` to `(w₂, δ, n)` with common specification `K`:
a function `P^{w₁,γ}_m ∪ L^{w₁,γ}_m → P ∪ H` satisfying all eight preservation conditions. -/
@[ext]
public structure TranslationFunction
    (K : Specification.{u, v, w, r} P H hP hH A E)
    {w₁ w₂ : PossibleWorld.{u, v, w, r} P H hP hH A E}
    (hw₁ : w₁ ∈ K) (hw₂ : w₂ ∈ K)
    (γ δ : ProgramGenerator P H A E) (m n : ℕ) : Type u where
  /-- Underlying function `P^{w₁,γ}_m ∪ L^{w₁,γ}_m → P ∪ H`. -/
  toFun : ↑(localPrograms w₁ γ m ∪ lang w₁ γ m) → ↑(P ∪ H)
  /-- Condition (1) (`def:representation-func:preserves-bottom`): `f(e) = e`. -/
  map_empty :
    (toFun ⟨[], Or.inl (empty_mem_localPrograms w₁ γ m)⟩ : List α) = []
  /-- Condition (2) (`def:representation-func:maps-lang`): `f(L^{w₁,γ}_m) ⊆ L^{w₂,δ}_n`. -/
  maps_lang :
    ∀ (s : List α) (hs : s ∈ lang w₁ γ m),
      (toFun ⟨s, Or.inr hs⟩ : List α) ∈ lang w₂ δ n
  /-- Condition (3) (`def:representation-func:maps-programs`): `f(P^{w₁,γ}_m) ⊆ P^{w₂,δ}_n`. -/
  maps_localPrograms :
    ∀ (p : List α) (hp : p ∈ localPrograms w₁ γ m),
      (toFun ⟨p, Or.inl hp⟩ : List α) ∈ localPrograms w₂ δ n
  /-- Condition (4) (`def:representation-func:maps-program`):
  `f(p^{w₁,γ}_m) ≼^{w₂,δ,n}_sim p^{w₂,δ}_n`. -/
  maps_prog :
    (framework w₂ δ n).Simulates
      ⟨(toFun ⟨(prog w₁ γ m : List α), Or.inl (prog_mem_localPrograms w₁ γ m)⟩ : List α),
        localPrograms_subset w₂ δ n
          (maps_localPrograms _ (prog_mem_localPrograms w₁ γ m))⟩
      (prog w₂ δ n)
  /-- Condition (5) (`def:representation-func:preserves-truth`):
  local semantic entailment on `L^{w₁,γ}_m` is preserved. -/
  preserves_entails :
    ∀ (r s : List α) (hr : r ∈ lang w₁ γ m) (hs : s ∈ lang w₁ γ m),
      LocalEntails w₁ γ m ⟨r, lang_subset w₁ γ m hr⟩ ⟨s, lang_subset w₁ γ m hs⟩ →
      LocalEntails w₂ δ n
        ⟨(toFun ⟨r, Or.inr hr⟩ : List α), lang_subset w₂ δ n (maps_lang r hr)⟩
        ⟨(toFun ⟨s, Or.inr hs⟩ : List α), lang_subset w₂ δ n (maps_lang s hs)⟩
  /-- Condition (6) (`def:representation-func:preserves-semantics`):
  the program simulation preorder on `P^{w₁,γ}_m` is preserved. -/
  preserves_simulates :
    ∀ (p₁ p₂ : List α) (hp₁ : p₁ ∈ localPrograms w₁ γ m) (hp₂ : p₂ ∈ localPrograms w₁ γ m),
      (framework w₁ γ m).Simulates
        ⟨p₁, localPrograms_subset w₁ γ m hp₁⟩
        ⟨p₂, localPrograms_subset w₁ γ m hp₂⟩ →
      (framework w₂ δ n).Simulates
        ⟨(toFun ⟨p₁, Or.inl hp₁⟩ : List α), localPrograms_subset w₂ δ n (maps_localPrograms p₁ hp₁)⟩
        ⟨(toFun ⟨p₂, Or.inl hp₂⟩ : List α), localPrograms_subset w₂ δ n (maps_localPrograms p₂ hp₂)⟩
  /-- Condition (7) (`def:representation-func:maps-theory`):
  `f(T^{w₁,γ,K}_m) ⊆ T^{w₂,δ,K}_n` on elements in the domain `P^{w₁,γ}_m ∪ L^{w₁,γ}_m`. -/
  maps_theory :
    ∀ (s : List α) (hdom : s ∈ localPrograms w₁ γ m ∪ lang w₁ γ m),
      s ∈ theory w₁ γ K m → (toFun ⟨s, hdom⟩ : List α) ∈ theory w₂ δ K n
  /-- Condition (8) (`def:representation-func:maps-valid-programs`):
  `f(V^{K,γ}_m) ⊆ V^{K,δ}_n`. -/
  maps_validPrograms :
    ∀ (p : List α) (hp : p ∈ validPrograms K γ m),
      (toFun ⟨p, Or.inl (validPrograms_subset_localPrograms hw₁ γ m hp)⟩ : List α) ∈
        validPrograms K δ n

namespace TranslationFunction

variable {K : Specification.{u, v, w, r} P H hP hH A E}
  {w₁ w₂ w₃ w₄ : PossibleWorld.{u, v, w, r} P H hP hH A E}
  {hw₁ : w₁ ∈ K} {hw₂ : w₂ ∈ K} {hw₃ : w₃ ∈ K} {hw₄ : w₄ ∈ K}
  {β γ δ ε : ProgramGenerator P H A E} {l m n k : ℕ}

public instance instFunLike :
    FunLike (TranslationFunction K hw₁ hw₂ γ δ m n)
      ↑(localPrograms w₁ γ m ∪ lang w₁ γ m) ↑(P ∪ H) where
  coe f := f.toFun
  coe_injective f₁ f₂ h := by
    cases f₁
    cases f₂
    congr

/-- Every value of a translation function lands in the target domain `P^{w₂,δ}_n ∪ L^{w₂,δ}_n`. -/
public theorem maps_dom (f : TranslationFunction K hw₁ hw₂ γ δ m n)
    (x : ↑(localPrograms w₁ γ m ∪ lang w₁ γ m)) :
    (f x : List α) ∈ localPrograms w₂ δ n ∪ lang w₂ δ n := by
  rcases x with ⟨x, hx | hx⟩
  · exact Or.inl (f.maps_localPrograms x hx)
  · exact Or.inr (f.maps_lang x hx)

/-- When `γ` is correct, every element of `T^{w₁,γ,K}_m` lies in the domain of `f` and maps into
`T^{w₂,δ,K}_n`. -/
public theorem maps_theory_of_isCorrect (f : TranslationFunction K hw₁ hw₂ γ δ m n)
    (hcorr : IsCorrect γ w₁ m) {s : List α} (hs : s ∈ theory w₁ γ K m) :
    (f ⟨s, Or.inr (theory_subset_lang_of_isCorrect hw₁ hcorr hs)⟩ : List α) ∈ theory w₂ δ K n :=
  f.maps_theory s _ hs

/-- The identity translation function (`main.tex:401`). -/
public def id (K : Specification.{u, v, w, r} P H hP hH A E)
    {w : PossibleWorld.{u, v, w, r} P H hP hH A E} (hw : w ∈ K)
    (γ : ProgramGenerator P H A E) (m : ℕ) :
    TranslationFunction K hw hw γ γ m m where
  toFun x := ⟨x.1, localPrograms_union_lang_subset w γ m x.2⟩
  map_empty := rfl
  maps_lang _ hs := hs
  maps_localPrograms _ hp := hp
  maps_prog := (framework w γ m).simulates_refl (prog w γ m)
  preserves_entails _ _ _ _ h := h
  preserves_simulates _ _ _ _ h := h
  maps_theory _ _ hs := hs
  maps_validPrograms _ hp := hp

/-- Diagrammatic composition `f₁ ; f₂` of translation functions (`main.tex:399-401`). -/
public def comp (f₁ : TranslationFunction K hw₁ hw₂ β γ l m)
    (f₂ : TranslationFunction K hw₂ hw₃ γ δ m n) :
    TranslationFunction K hw₁ hw₃ β δ l n where
  toFun x := f₂ ⟨(f₁ x : List α), f₁.maps_dom x⟩
  map_empty := by
    have h₁ : (f₁ ⟨[], Or.inl (empty_mem_localPrograms w₁ β l)⟩ : List α) = [] := f₁.map_empty
    have hsub : (⟨(f₁ ⟨[], Or.inl (empty_mem_localPrograms w₁ β l)⟩ : List α),
        f₁.maps_dom ⟨[], Or.inl (empty_mem_localPrograms w₁ β l)⟩⟩ :
        ↑(localPrograms w₂ γ m ∪ lang w₂ γ m)) =
        ⟨[], Or.inl (empty_mem_localPrograms w₂ γ m)⟩ := Subtype.ext h₁
    rw [hsub]
    exact f₂.map_empty
  maps_lang s hs := f₂.maps_lang _ (f₁.maps_lang s hs)
  maps_localPrograms p hp := f₂.maps_localPrograms _ (f₁.maps_localPrograms p hp)
  maps_prog := by
    have hp₁ := f₁.maps_prog
    have hstep := f₂.preserves_simulates
      (f₁ ⟨(prog w₁ β l : List α), Or.inl (prog_mem_localPrograms w₁ β l)⟩ : List α)
      (prog w₂ γ m : List α)
      (f₁.maps_localPrograms _ (prog_mem_localPrograms w₁ β l))
      (prog_mem_localPrograms w₂ γ m)
      hp₁
    exact (framework w₃ δ n).simulates_trans hstep f₂.maps_prog
  preserves_entails r s hr hs hent :=
    f₂.preserves_entails _ _ (f₁.maps_lang r hr) (f₁.maps_lang s hs)
      (f₁.preserves_entails r s hr hs hent)
  preserves_simulates p₁ p₂ hp₁ hp₂ hsim :=
    f₂.preserves_simulates _ _ (f₁.maps_localPrograms p₁ hp₁) (f₁.maps_localPrograms p₂ hp₂)
      (f₁.preserves_simulates p₁ p₂ hp₁ hp₂ hsim)
  maps_theory s hdom hs :=
    f₂.maps_theory _ (f₁.maps_dom ⟨s, hdom⟩) (f₁.maps_theory s hdom hs)
  maps_validPrograms p hp :=
    f₂.maps_validPrograms _ (f₁.maps_validPrograms p hp)

@[simp]
public theorem id_apply (K : Specification.{u, v, w, r} P H hP hH A E)
    {w : PossibleWorld.{u, v, w, r} P H hP hH A E} (hw : w ∈ K)
    (γ : ProgramGenerator P H A E) (m : ℕ)
    (x : ↑(localPrograms w γ m ∪ lang w γ m)) :
    (TranslationFunction.id K hw γ m x : List α) = (x : List α) := by
  rfl

@[simp]
public theorem comp_apply (f₁ : TranslationFunction K hw₁ hw₂ β γ l m)
    (f₂ : TranslationFunction K hw₂ hw₃ γ δ m n)
    (x : ↑(localPrograms w₁ β l ∪ lang w₁ β l)) :
    (f₁.comp f₂ x : List α) = (f₂ ⟨(f₁ x : List α), f₁.maps_dom x⟩ : List α) := by
  rfl

@[simp]
public theorem id_comp (f : TranslationFunction K hw₁ hw₂ γ δ m n) :
    (TranslationFunction.id K hw₁ γ m).comp f = f := by
  refine TranslationFunction.ext (funext fun x ↦ Subtype.ext ?_)
  exact comp_apply (TranslationFunction.id K hw₁ γ m) f x

@[simp]
public theorem comp_id (f : TranslationFunction K hw₁ hw₂ γ δ m n) :
    f.comp (TranslationFunction.id K hw₂ δ n) = f := by
  refine TranslationFunction.ext (funext fun x ↦ Subtype.ext ?_)
  exact comp_apply f (TranslationFunction.id K hw₂ δ n) x

public theorem comp_assoc (f₁ : TranslationFunction K hw₁ hw₂ β γ l m)
    (f₂ : TranslationFunction K hw₂ hw₃ γ δ m n)
    (f₃ : TranslationFunction K hw₃ hw₄ δ ε n k) :
    (f₁.comp f₂).comp f₃ = f₁.comp (f₂.comp f₃) := by
  ext x
  rfl

end TranslationFunction

/-- Translatability `⟨γ⟩^{w₁}_m ⇒_repr ⟨δ⟩^{w₂}_n` (`main.tex:377`): existence of a translation
function from `(w₁, γ, m)` to `(w₂, δ, n)`. -/
public def Translatable (K : Specification.{u, v, w, r} P H hP hH A E)
    {w₁ w₂ : PossibleWorld.{u, v, w, r} P H hP hH A E}
    (hw₁ : w₁ ∈ K) (hw₂ : w₂ ∈ K)
    (γ δ : ProgramGenerator P H A E) (m n : ℕ) : Prop :=
  Nonempty (TranslationFunction K hw₁ hw₂ γ δ m n)

/-- Characterization of `Translatable`. -/
public theorem translatable_iff (K : Specification.{u, v, w, r} P H hP hH A E)
    {w₁ w₂ : PossibleWorld.{u, v, w, r} P H hP hH A E}
    (hw₁ : w₁ ∈ K) (hw₂ : w₂ ∈ K)
    (γ δ : ProgramGenerator P H A E) (m n : ℕ) :
    Translatable K hw₁ hw₂ γ δ m n ↔ Nonempty (TranslationFunction K hw₁ hw₂ γ δ m n) :=
  Iff.rfl

/-! ### Category of Translation Functions (`main.tex:399-402`) -/

/-- An object `(w, γ, m)` in the category of translation functions over a fixed specification `K`
(`main.tex:401-402`). -/
@[ext]
public structure AgentStage (K : Specification.{u, v, w, r} P H hP hH A E) :
    Type (max u w r (v + 1)) where
  /-- Possible world in the specification `K`. -/
  world : PossibleWorld.{u, v, w, r} P H hP hH A E
  /-- Membership proof `world ∈ K`. -/
  world_mem : world ∈ K
  /-- Program generator. -/
  generator : ProgramGenerator P H A E
  /-- Development stage. -/
  stage : ℕ

/-- Remark (`main.tex:399-402`): given a specification `K`, translation functions between agent
stages form a category (`CategoryTheory.Category`). -/
public instance instCategoryAgentStage (K : Specification.{u, v, w, r} P H hP hH A E) :
    CategoryTheory.Category.{u} (AgentStage K) where
  Hom X Y := TranslationFunction K X.world_mem Y.world_mem X.generator Y.generator X.stage Y.stage
  id X := TranslationFunction.id K X.world_mem X.generator X.stage
  comp f g := f.comp g
  id_comp f := TranslationFunction.id_comp f
  comp_id f := TranslationFunction.comp_id f
  assoc f g h := TranslationFunction.comp_assoc f g h

/-! ### Round-Trip Corollary (`main.tex:404-410`) -/

/-- Corollary (`main.tex:404-410`, part 1): if `f` translates `(w, γ, m)` to `(w', δ, n)` and `g`
translates `(w', δ, n)` back to `(w, γ, m)`, then `(f ; g)(p^{w,γ}_m) ≼^{w,γ,m}_sim p^{w,γ}_m`. -/
public theorem roundTrip_prog_simulates {K : Specification.{u, v, w, r} P H hP hH A E}
    {w w' : PossibleWorld.{u, v, w, r} P H hP hH A E}
    {hw : w ∈ K} {hw' : w' ∈ K}
    {γ δ : ProgramGenerator P H A E} {m n : ℕ}
    (f : TranslationFunction K hw hw' γ δ m n)
    (g : TranslationFunction K hw' hw δ γ n m) :
    (framework w γ m).Simulates
      ⟨((f.comp g) ⟨(prog w γ m : List α), Or.inl (prog_mem_localPrograms w γ m)⟩ : List α),
        localPrograms_subset w γ m
          ((f.comp g).maps_localPrograms _ (prog_mem_localPrograms w γ m))⟩
      (prog w γ m) :=
  (f.comp g).maps_prog

/-- Corollary (`main.tex:404-410`, part 2, pointwise form): `(f ; g)` maps `T^{w,γ,K}_m` (on
elements in the domain `P^{w,γ}_m ∪ L^{w,γ}_m`) into `T^{w,γ,K}_m`. -/
public theorem roundTrip_maps_theory {K : Specification.{u, v, w, r} P H hP hH A E}
    {w w' : PossibleWorld.{u, v, w, r} P H hP hH A E}
    {hw : w ∈ K} {hw' : w' ∈ K}
    {γ δ : ProgramGenerator P H A E} {m n : ℕ}
    (f : TranslationFunction K hw hw' γ δ m n)
    (g : TranslationFunction K hw' hw δ γ n m)
    {s : List α} (hdom : s ∈ localPrograms w γ m ∪ lang w γ m) (hs : s ∈ theory w γ K m) :
    ((f.comp g) ⟨s, hdom⟩ : List α) ∈ theory w γ K m :=
  (f.comp g).maps_theory s hdom hs

/-- Corollary (`main.tex:404-410`, part 2, set-image form):
`(f ; g)(T^{w,γ,K}_m ∩ (P^{w,γ}_m ∪ L^{w,γ}_m)) ⊆ T^{w,γ,K}_m`. -/
public theorem roundTrip_image_theory_subset {K : Specification.{u, v, w, r} P H hP hH A E}
    {w w' : PossibleWorld.{u, v, w, r} P H hP hH A E}
    {hw : w ∈ K} {hw' : w' ∈ K}
    {γ δ : ProgramGenerator P H A E} {m n : ℕ}
    (f : TranslationFunction K hw hw' γ δ m n)
    (g : TranslationFunction K hw' hw δ γ n m) :
    (fun x ↦ ((f.comp g) x : List α)) ''
      {x : ↑(localPrograms w γ m ∪ lang w γ m) | (x : List α) ∈ theory w γ K m} ⊆
      theory w γ K m := by
  rintro _ ⟨⟨s, hdom⟩, hs, rfl⟩
  exact roundTrip_maps_theory f g hdom hs

/-! ### Main Translatability Theorem and Limit Corollary (`main.tex:412-447`) -/

/-- Case 1 of the Main Theorem (`main.tex:412-436`): when `γ` and `δ` are mature,
`P^{w₁,γ}_m` is disjoint from `L^{w₁,γ}_m`, and no globally valid program of `γ` is simulated
by the empty program `[]`, there exists a translation function from `(w₁, γ, m)` to `(w₂, δ, n)`.

Note: mapping all of `L^{w₁,γ}_m` to `h^{w₂,δ}_n` directly satisfies conditions (2), (5), and (7)
without needing a false statement in `L^{w₂,δ}_n`, while the program map sends `p` to `p^{w₂,δ}_n`
if `∃ p' ∈ V^{K,γ}_m, p' ≼_sim p` and to `[]` otherwise. -/
public theorem translatable_of_isMature_of_no_valid_sim_empty
    {K : Specification.{u, v, w, r} P H hP hH A E}
    {w₁ w₂ : PossibleWorld.{u, v, w, r} P H hP hH A E}
    (hw₁ : w₁ ∈ K) (hw₂ : w₂ ∈ K)
    {γ δ : ProgramGenerator P H A E} {m n : ℕ}
    (hγ : IsMature γ w₁ K m) (hδ : IsMature δ w₂ K n)
    (hdisj₁ : Disjoint (localPrograms w₁ γ m) (lang w₁ γ m))
    (hno : ∀ (p' : List α) (hp' : p' ∈ validPrograms K γ m),
      ¬ (framework w₁ γ m).Simulates
          ⟨p', validPrograms_subset K γ m hp'⟩ ⟨[], hP⟩) :
    Translatable K hw₁ hw₂ γ δ m n := by
  classical
  let simValid : List α → Prop := fun p ↦
    ∃ (hp : p ∈ P) (p' : List α) (hp' : p' ∈ validPrograms K γ m),
      (framework w₁ γ m).Simulates ⟨p', validPrograms_subset K γ m hp'⟩ ⟨p, hp⟩
  let toFun : ↑(localPrograms w₁ γ m ∪ lang w₁ γ m) → ↑(P ∪ H) := fun x ↦
    if x.1 ∈ localPrograms w₁ γ m then
      if simValid x.1 then
        ⟨(prog w₂ δ n : List α), Or.inl (prog w₂ δ n).2⟩
      else
        ⟨[], Or.inl hP⟩
    else
      ⟨(hyp w₂ δ n : List α), Or.inr (hyp w₂ δ n).2⟩
  have hval_lang : ∀ (s : List α) (hs : s ∈ lang w₁ γ m),
      (toFun ⟨s, Or.inr hs⟩ : List α) = (hyp w₂ δ n : List α) := by
    intro s hs
    have hnotP : s ∉ localPrograms w₁ γ m := Set.disjoint_right.mp hdisj₁ hs
    simp [toFun, hnotP]
  have hval_prog : ∀ (p : List α) (hp : p ∈ localPrograms w₁ γ m),
      (toFun ⟨p, Or.inl hp⟩ : List α) =
        if simValid p then (prog w₂ δ n : List α) else [] := by
    intro p hp
    by_cases hsim : simValid p
    · simp [toFun, hp, hsim]
    · simp [toFun, hp, hsim]
  refine ⟨{
    toFun := toFun
    map_empty := ?_
    maps_lang := ?_
    maps_localPrograms := ?_
    maps_prog := ?_
    preserves_entails := ?_
    preserves_simulates := ?_
    maps_theory := ?_
    maps_validPrograms := ?_
  }⟩
  · -- Condition (1): f(e) = e
    rw [hval_prog [] (empty_mem_localPrograms w₁ γ m)]
    have hnot : ¬ simValid [] := by
      rintro ⟨_, p', hp', hsim⟩
      exact hno p' hp' hsim
    simp [hnot]
  · -- Condition (2): f(L^{w₁,γ}_m) ⊆ L^{w₂,δ}_n
    intro s hs
    rw [hval_lang s hs]
    exact hyp_mem_lang_of_isCorrect hδ.isCorrect
  · -- Condition (3): f(P^{w₁,γ}_m) ⊆ P^{w₂,δ}_n
    intro p hp
    rw [hval_prog p hp]
    split_ifs
    · exact prog_mem_localPrograms w₂ δ n
    · exact empty_mem_localPrograms w₂ δ n
  · -- Condition (4): f(p^{w₁,γ}_m) ≼ p^{w₂,δ}_n
    have hsim_self : simValid (prog w₁ γ m : List α) :=
      ⟨(prog w₁ γ m).2, (prog w₁ γ m : List α), isValid_iff.mp hγ.isValid,
        (framework w₁ γ m).simulates_refl (prog w₁ γ m)⟩
    have hval : (toFun ⟨(prog w₁ γ m : List α), Or.inl (prog_mem_localPrograms w₁ γ m)⟩ : List α) =
        (prog w₂ δ n : List α) := by
      rw [hval_prog _ (prog_mem_localPrograms w₁ γ m)]
      simp [hsim_self]
    have hsub :
        (⟨(toFun ⟨(prog w₁ γ m : List α), Or.inl (prog_mem_localPrograms w₁ γ m)⟩ : List α),
          localPrograms_subset w₂ δ n (by
            rw [hval]
            exact prog_mem_localPrograms w₂ δ n)⟩ : P) = prog w₂ δ n :=
      Subtype.ext hval
    rw [hsub]
    exact (framework w₂ δ n).simulates_refl (prog w₂ δ n)
  · -- Condition (5): preserves local entailment
    intro r s hr hs _
    refine (localEntails_iff w₂ δ n).mpr fun _ ↦ ?_
    have hval : (toFun ⟨s, Or.inr hs⟩ : List α) = (hyp w₂ δ n : List α) := hval_lang s hs
    have hsub :
        (⟨(toFun ⟨s, Or.inr hs⟩ : List α), lang_subset w₂ δ n (by
          rw [hval]
          exact hyp_mem_lang_of_isCorrect hδ.isCorrect)⟩ : H) = hyp w₂ δ n :=
      Subtype.ext hval
    rw [hsub]
    exact isCorrect_iff.mp hδ.isCorrect
  · -- Condition (6): preserves simulation on P^{w₁,γ}_m
    intro p₁ p₂ hp₁ hp₂ hsim₁₂
    by_cases h₁ : simValid p₁
    · rcases h₁ with ⟨_, p', hp', hsim'⟩
      have h₁' : simValid p₁ := ⟨localPrograms_subset w₁ γ m hp₁, p', hp', hsim'⟩
      have h₂ : simValid p₂ :=
        ⟨localPrograms_subset w₁ γ m hp₂, p', hp',
          (framework w₁ γ m).simulates_trans hsim' hsim₁₂⟩
      have hval₁ : (toFun ⟨p₁, Or.inl hp₁⟩ : List α) = (prog w₂ δ n : List α) := by
        rw [hval_prog p₁ hp₁]
        simp [h₁']
      have hval₂ : (toFun ⟨p₂, Or.inl hp₂⟩ : List α) = (prog w₂ δ n : List α) := by
        rw [hval_prog p₂ hp₂]
        simp [h₂]
      have hsub₁ :
          (⟨(toFun ⟨p₁, Or.inl hp₁⟩ : List α),
            localPrograms_subset w₂ δ n (by rw [hval₁]; exact prog_mem_localPrograms w₂ δ n)⟩ : P) =
            prog w₂ δ n := Subtype.ext hval₁
      have hsub₂ :
          (⟨(toFun ⟨p₂, Or.inl hp₂⟩ : List α),
            localPrograms_subset w₂ δ n (by rw [hval₂]; exact prog_mem_localPrograms w₂ δ n)⟩ : P) =
            prog w₂ δ n := Subtype.ext hval₂
      rw [hsub₁, hsub₂]
      exact (framework w₂ δ n).simulates_refl (prog w₂ δ n)
    · have hval₁ : (toFun ⟨p₁, Or.inl hp₁⟩ : List α) = [] := by
        rw [hval_prog p₁ hp₁]
        simp [h₁]
      have hsub₁ :
          (⟨(toFun ⟨p₁, Or.inl hp₁⟩ : List α),
            localPrograms_subset w₂ δ n (by
              rw [hval₁]
              exact empty_mem_localPrograms w₂ δ n)⟩ : P) = ⟨[], hP⟩ := Subtype.ext hval₁
      rw [hsub₁]
      exact (framework w₂ δ n).empty_simulates _
  · -- Condition (7): maps theory into theory
    intro s hdom hsT
    have hsL : s ∈ lang w₁ γ m := theory_subset_lang_of_isCorrect hw₁ hγ.isCorrect hsT
    have hnotP : s ∉ localPrograms w₁ γ m := Set.disjoint_right.mp hdisj₁ hsL
    have hval : (toFun ⟨s, hdom⟩ : List α) = (hyp w₂ δ n : List α) := by
      simp [toFun, hnotP]
    rw [hval]
    exact hyp_mem_theory w₂ δ K n
  · -- Condition (8): maps valid programs into valid programs
    intro p hpV
    have hpP : p ∈ localPrograms w₁ γ m := validPrograms_subset_localPrograms hw₁ γ m hpV
    have hsim_self : simValid p :=
      ⟨validPrograms_subset K γ m hpV, p, hpV,
        (framework w₁ γ m).simulates_refl ⟨p, validPrograms_subset K γ m hpV⟩⟩
    have hval : (toFun ⟨p, Or.inl hpP⟩ : List α) = (prog w₂ δ n : List α) := by
      rw [hval_prog p hpP]
      simp [hsim_self]
    rw [hval]
    exact isValid_iff.mp hδ.isValid

/-- Case 2 of the Main Theorem (`main.tex:412-436`, handling non-antisymmetric preorders):
if `γ` has a globally valid program `q` simulated by the empty program `[]` (bisimilar to `⊥`),
then under `IsMature γ w₁ K m`, `IsMature δ w₂ K n`, and
`Disjoint (localPrograms w₂ δ n) (lang w₂ δ n)`, there exists a reverse translation function from
`(w₂, δ, n)` to `(w₁, γ, m)`. -/
public theorem translatable_of_isMature_of_exists_valid_sim_empty
    {K : Specification.{u, v, w, r} P H hP hH A E}
    {w₁ w₂ : PossibleWorld.{u, v, w, r} P H hP hH A E}
    (hw₁ : w₁ ∈ K) (hw₂ : w₂ ∈ K)
    {γ δ : ProgramGenerator P H A E} {m n : ℕ}
    (hγ : IsMature γ w₁ K m) (hδ : IsMature δ w₂ K n)
    (hdisj₂ : Disjoint (localPrograms w₂ δ n) (lang w₂ δ n))
    (hex : ∃ (q : List α) (hq : q ∈ validPrograms K γ m),
      (framework w₁ γ m).Simulates
        ⟨q, validPrograms_subset K γ m hq⟩ ⟨[], hP⟩) :
    Translatable K hw₂ hw₁ δ γ n m := by
  classical
  rcases hex with ⟨q, hqV, hq_le_empty⟩
  have hqP : q ∈ P := validPrograms_subset K γ m hqV
  have hqLoc : q ∈ localPrograms w₁ γ m := validPrograms_subset_localPrograms hw₁ γ m hqV
  let toFun : ↑(localPrograms w₂ δ n ∪ lang w₂ δ n) → ↑(P ∪ H) := fun x ↦
    if x.1 ∈ localPrograms w₂ δ n then
      if x.1 = [] then ⟨[], Or.inl hP⟩ else ⟨q, Or.inl hqP⟩
    else
      ⟨(hyp w₁ γ m : List α), Or.inr (hyp w₁ γ m).2⟩
  have hval_lang : ∀ (s : List α) (hs : s ∈ lang w₂ δ n),
      (toFun ⟨s, Or.inr hs⟩ : List α) = (hyp w₁ γ m : List α) := by
    intro s hs
    have hnotP : s ∉ localPrograms w₂ δ n := Set.disjoint_right.mp hdisj₂ hs
    simp [toFun, hnotP]
  have hval_prog : ∀ (p : List α) (hp : p ∈ localPrograms w₂ δ n),
      (toFun ⟨p, Or.inl hp⟩ : List α) = if p = [] then [] else q := by
    intro p hp
    by_cases hpeq : p = []
    · subst hpeq
      simp [toFun, hp]
    · simp [toFun, hp, hpeq]
  have hprog_ne_empty : (prog w₂ δ n : List α) ≠ [] := by
    intro heq
    have hemptyV : [] ∈ validPrograms K δ n := heq ▸ isValid_iff.mp hδ.isValid
    exact empty_notMem_validPrograms ⟨w₂, hw₂⟩ δ n hemptyV
  refine ⟨{
    toFun := toFun
    map_empty := ?_
    maps_lang := ?_
    maps_localPrograms := ?_
    maps_prog := ?_
    preserves_entails := ?_
    preserves_simulates := ?_
    maps_theory := ?_
    maps_validPrograms := ?_
  }⟩
  · -- Condition (1): g(e) = e
    rw [hval_prog [] (empty_mem_localPrograms w₂ δ n)]
    simp
  · -- Condition (2): g(L^{w₂,δ}_n) ⊆ L^{w₁,γ}_m
    intro s hs
    rw [hval_lang s hs]
    exact hyp_mem_lang_of_isCorrect hγ.isCorrect
  · -- Condition (3): g(P^{w₂,δ}_n) ⊆ P^{w₁,γ}_m
    intro p hp
    rw [hval_prog p hp]
    split_ifs
    · exact empty_mem_localPrograms w₁ γ m
    · exact hqLoc
  · -- Condition (4): g(p^{w₂,δ}_n) ≼ p^{w₁,γ}_m
    have hval : (toFun ⟨(prog w₂ δ n : List α), Or.inl (prog_mem_localPrograms w₂ δ n)⟩ : List α) =
        q := by
      rw [hval_prog _ (prog_mem_localPrograms w₂ δ n)]
      simp [hprog_ne_empty]
    have hsub :
        (⟨(toFun ⟨(prog w₂ δ n : List α), Or.inl (prog_mem_localPrograms w₂ δ n)⟩ : List α),
          localPrograms_subset w₁ γ m (by rw [hval]; exact hqLoc)⟩ : P) = ⟨q, hqP⟩ :=
      Subtype.ext hval
    rw [hsub]
    exact (framework w₁ γ m).simulates_trans hq_le_empty
      ((framework w₁ γ m).empty_simulates (prog w₁ γ m))
  · -- Condition (5): preserves local entailment
    intro r s hr hs _
    refine (localEntails_iff w₁ γ m).mpr fun _ ↦ ?_
    have hval : (toFun ⟨s, Or.inr hs⟩ : List α) = (hyp w₁ γ m : List α) := hval_lang s hs
    have hsub :
        (⟨(toFun ⟨s, Or.inr hs⟩ : List α), lang_subset w₁ γ m (by
          rw [hval]
          exact hyp_mem_lang_of_isCorrect hγ.isCorrect)⟩ : H) = hyp w₁ γ m :=
      Subtype.ext hval
    rw [hsub]
    exact isCorrect_iff.mp hγ.isCorrect
  · -- Condition (6): preserves simulation on P^{w₂,δ}_n (since q ≈_sim [])
    intro p₁ p₂ hp₁ hp₂ _
    by_cases h₁ : p₁ = []
    · have hval₁ : (toFun ⟨p₁, Or.inl hp₁⟩ : List α) = [] := by
        rw [hval_prog p₁ hp₁]
        simp [h₁]
      have hsub₁ :
          (⟨(toFun ⟨p₁, Or.inl hp₁⟩ : List α),
            localPrograms_subset w₁ γ m (by
              rw [hval₁]
              exact empty_mem_localPrograms w₁ γ m)⟩ : P) = ⟨[], hP⟩ := Subtype.ext hval₁
      rw [hsub₁]
      exact (framework w₁ γ m).empty_simulates _
    · have hval₁ : (toFun ⟨p₁, Or.inl hp₁⟩ : List α) = q := by
        rw [hval_prog p₁ hp₁]
        simp [h₁]
      have hsub₁ :
          (⟨(toFun ⟨p₁, Or.inl hp₁⟩ : List α),
            localPrograms_subset w₁ γ m (by rw [hval₁]; exact hqLoc)⟩ : P) = ⟨q, hqP⟩ :=
        Subtype.ext hval₁
      rw [hsub₁]
      exact (framework w₁ γ m).simulates_trans hq_le_empty
        ((framework w₁ γ m).empty_simulates _)
  · -- Condition (7): maps theory into theory
    intro s hdom hsT
    have hsL : s ∈ lang w₂ δ n := theory_subset_lang_of_isCorrect hw₂ hδ.isCorrect hsT
    have hnotP : s ∉ localPrograms w₂ δ n := Set.disjoint_right.mp hdisj₂ hsL
    have hval : (toFun ⟨s, hdom⟩ : List α) = (hyp w₁ γ m : List α) := by
      simp [toFun, hnotP]
    rw [hval]
    exact hyp_mem_theory w₁ γ K m
  · -- Condition (8): maps valid programs into valid programs
    intro p hpV
    have hp_ne : p ≠ [] := by
      intro heq
      exact empty_notMem_validPrograms ⟨w₂, hw₂⟩ δ n (heq ▸ hpV)
    have hpP : p ∈ localPrograms w₂ δ n := validPrograms_subset_localPrograms hw₂ δ n hpV
    have hval : (toFun ⟨p, Or.inl hpP⟩ : List α) = q := by
      rw [hval_prog p hpP]
      simp [hp_ne]
    rw [hval]
    exact hqV

/-- Main Theorem (`main.tex:412-436`, sharp per-stage disjointness form):
if `w₁, w₂ ∈ K`, `γ` is mature at `(m, w₁, K)`, `δ` is mature at `(n, w₂, K)`, and each agent's
locally meaningful programs are disjoint from its logical language, then either `(w₁, γ, m)` is
translatable to `(w₂, δ, n)` or `(w₂, δ, n)` is translatable to `(w₁, γ, m)`. -/
public theorem translatable_or_translatable_of_isMature_of_disjoint
    {K : Specification.{u, v, w, r} P H hP hH A E}
    {w₁ w₂ : PossibleWorld.{u, v, w, r} P H hP hH A E}
    (hw₁ : w₁ ∈ K) (hw₂ : w₂ ∈ K)
    {γ δ : ProgramGenerator P H A E} {m n : ℕ}
    (hγ : IsMature γ w₁ K m) (hδ : IsMature δ w₂ K n)
    (hdisj₁ : Disjoint (localPrograms w₁ γ m) (lang w₁ γ m))
    (hdisj₂ : Disjoint (localPrograms w₂ δ n) (lang w₂ δ n)) :
    Translatable K hw₁ hw₂ γ δ m n ∨ Translatable K hw₂ hw₁ δ γ n m := by
  by_cases hex : ∃ (q : List α) (hq : q ∈ validPrograms K γ m),
      (framework w₁ γ m).Simulates ⟨q, validPrograms_subset K γ m hq⟩ ⟨[], hP⟩
  · exact Or.inr (translatable_of_isMature_of_exists_valid_sim_empty hw₁ hw₂ hγ hδ hdisj₂ hex)
  · push Not at hex
    exact Or.inl (translatable_of_isMature_of_no_valid_sim_empty hw₁ hw₂ hγ hδ hdisj₁ hex)

/-- Main Theorem (`main.tex:412-436`, repaired with global disjointness `P ∩ H ⊆ {[]}`):
for any two program generators `γ, δ` with common specification `K` and worlds `w₁, w₂ ∈ K`,
if `IsMature γ w₁ K m` and `IsMature δ w₂ K n`, then `⟨γ⟩^{w₁}_m ⇒_repr ⟨δ⟩^{w₂}_n` or
`⟨δ⟩^{w₂}_n ⇒_repr ⟨γ⟩^{w₁}_m`. -/
public theorem translatable_or_translatable_of_isMature
    (hPH : ∀ x, x ∈ P → x ∈ H → x = [])
    {K : Specification.{u, v, w, r} P H hP hH A E}
    {w₁ w₂ : PossibleWorld.{u, v, w, r} P H hP hH A E}
    (hw₁ : w₁ ∈ K) (hw₂ : w₂ ∈ K)
    {γ δ : ProgramGenerator P H A E} {m n : ℕ}
    (hγ : IsMature γ w₁ K m) (hδ : IsMature δ w₂ K n) :
    Translatable K hw₁ hw₂ γ δ m n ∨ Translatable K hw₂ hw₁ δ γ n m :=
  translatable_or_translatable_of_isMature_of_disjoint hw₁ hw₂ hγ hδ
    (disjoint_localPrograms_lang_of_inter_subset_empty hPH w₁ γ m)
    (disjoint_localPrograms_lang_of_inter_subset_empty hPH w₂ δ n)

/-- Final Corollary (`main.tex:442-447`, repaired with `P ∩ H ⊆ {[]}`):
if two program generators `γ` and `δ` with common specification `K` both achieve maturity in every
world `w ∈ K`, then for every `w ∈ K`, translatability in at least one direction holds in the
limit. -/
public theorem eventually_translatable_of_achievesMaturity
    (hPH : ∀ x, x ∈ P → x ∈ H → x = [])
    {K : Specification.{u, v, w, r} P H hP hH A E}
    {γ δ : ProgramGenerator P H A E}
    (hγ : ∀ w ∈ K, AchievesMaturity γ w K)
    (hδ : ∀ w ∈ K, AchievesMaturity δ w K)
    {w : PossibleWorld.{u, v, w, r} P H hP hH A E} (hw : w ∈ K) :
    TrueInLimit (fun n ↦ Translatable K hw hw γ δ n n ∨ Translatable K hw hw δ γ n n) := by
  have hboth : TrueInLimit (fun n ↦ IsMature γ w K n ∧ IsMature δ w K n) :=
    trueInLimit_and_iff.mpr
      ⟨achievesMaturity_iff.mp (hγ w hw), achievesMaturity_iff.mp (hδ w hw)⟩
  exact hboth.mono fun n ⟨hγn, hδn⟩ ↦
    translatable_or_translatable_of_isMature hPH hw hw hγn hδn

end Translations

end Papers.arxiv_2211_01341
