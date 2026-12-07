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

public import Papers.arxiv_2211_01341.Framework

/-!
# Properties of Program Generators: Validity, Correctness, Completeness, and Maturity

This module formalizes Subsection 3.4 (*Properties of program generators*, `main.tex:328-369`) of
Georgios V. Pitsiladis and Petros S. Stefaneas, *A logical framework to model software
development by multiple agents following a common specification* (`arXiv:2211.01341`).

## Main definitions

* `Papers.arxiv_2211_01341.IsValid`: `p^{w,δ}_n ∈ V^{K,δ}_n` (`main.tex:339`).
* `Papers.arxiv_2211_01341.IsCorrect`: `u^{w,δ}_n(h^{w,δ}_n) = t` (`main.tex:340`).
* `Papers.arxiv_2211_01341.IsComplete`: `{s ∈ H | u^{w,δ}_n(s) = t} ⊆ T^{w,δ,K}_n`
  (`main.tex:341-344`).
* `Papers.arxiv_2211_01341.IsMature`: conjunction of correctness, validity, and completeness
  (`main.tex:345`).
* `Papers.arxiv_2211_01341.AchievesMaturity`: maturity in the limit (`main.tex:72, 443`).

## Main results

* `theory_subset_trueHyps_of_isCorrect` and `theory_subset_lang_of_isCorrect`: Proposition
  `prop:properties-of-theories` (`main.tex:349-354`).
* `theory_eq_trueHyps_of_isMature`: Proposition characterizing mature theories (`main.tex:356-369`).
-/

public section

namespace Papers.arxiv_2211_01341

universe u v w r

section Properties

variable {α : Type u} {P H : Set (List α)} {hP : [] ∈ P} {hH : [] ∈ H}
  {A : Type w} {E : Type r}

/-- A program generator `δ` is *valid* at stage `n` and world `w` given specification `K`
(`Valid^{δ,w,K}_n`) iff its current program is globally valid (`main.tex:339`). -/
public def IsValid (δ : ProgramGenerator P H A E) (w : PossibleWorld.{u, v, w, r} P H hP hH A E)
    (K : Specification.{u, v, w, r} P H hP hH A E) (n : ℕ) : Prop :=
  (prog w δ n : List α) ∈ validPrograms K δ n

/-- A program generator `δ` is *correct* at stage `n` and world `w` (`Correct^{δ,w}_n`) iff its
current hypothesis is evaluated to true (`main.tex:340`). -/
public def IsCorrect (δ : ProgramGenerator P H A E) (w : PossibleWorld.{u, v, w, r} P H hP hH A E)
    (n : ℕ) : Prop :=
  truth w δ n (hyp w δ n) = .true

/-- A program generator `δ` is *complete* at stage `n` and world `w` given specification `K`
(`Complete^{δ,w,K}_n`) iff every hypothesis true in `w` belongs to `T^{w,δ,K}_n`
(`main.tex:341-344`). -/
public def IsComplete (δ : ProgramGenerator P H A E)
    (w : PossibleWorld.{u, v, w, r} P H hP hH A E)
    (K : Specification.{u, v, w, r} P H hP hH A E) (n : ℕ) : Prop :=
  trueHyps w δ n ⊆ theory w δ K n

/-- A program generator `δ` is *mature* at stage `n` and world `w` given specification `K`
(`Mature^{δ,w,K}_n`) iff it is correct, valid, and complete (`main.tex:345`). -/
public def IsMature (δ : ProgramGenerator P H A E)
    (w : PossibleWorld.{u, v, w, r} P H hP hH A E)
    (K : Specification.{u, v, w, r} P H hP hH A E) (n : ℕ) : Prop :=
  IsCorrect δ w n ∧ IsValid δ w K n ∧ IsComplete δ w K n

/-- A program generator `δ` *achieves maturity* at world `w` given specification `K` iff
`IsMature δ w K n` holds in the limit (`main.tex:72, 443`). -/
public def AchievesMaturity (δ : ProgramGenerator P H A E)
    (w : PossibleWorld.{u, v, w, r} P H hP hH A E)
    (K : Specification.{u, v, w, r} P H hP hH A E) : Prop :=
  TrueInLimit (fun n ↦ IsMature δ w K n)

/-- Characterization of `IsValid`. -/
public theorem isValid_iff {δ : ProgramGenerator P H A E}
    {w : PossibleWorld.{u, v, w, r} P H hP hH A E}
    {K : Specification.{u, v, w, r} P H hP hH A E} {n : ℕ} :
    IsValid δ w K n ↔ (prog w δ n : List α) ∈ validPrograms K δ n :=
  Iff.rfl

/-- Characterization of `IsCorrect`. -/
public theorem isCorrect_iff {δ : ProgramGenerator P H A E}
    {w : PossibleWorld.{u, v, w, r} P H hP hH A E} {n : ℕ} :
    IsCorrect δ w n ↔ truth w δ n (hyp w δ n) = .true :=
  Iff.rfl

/-- Characterization of `IsComplete`. -/
public theorem isComplete_iff {δ : ProgramGenerator P H A E}
    {w : PossibleWorld.{u, v, w, r} P H hP hH A E}
    {K : Specification.{u, v, w, r} P H hP hH A E} {n : ℕ} :
    IsComplete δ w K n ↔ trueHyps w δ n ⊆ theory w δ K n :=
  Iff.rfl

/-- Characterization of `IsMature`. -/
public theorem isMature_iff {δ : ProgramGenerator P H A E}
    {w : PossibleWorld.{u, v, w, r} P H hP hH A E}
    {K : Specification.{u, v, w, r} P H hP hH A E} {n : ℕ} :
    IsMature δ w K n ↔ IsCorrect δ w n ∧ IsValid δ w K n ∧ IsComplete δ w K n :=
  Iff.rfl

/-- A mature generator is correct. -/
public theorem IsMature.isCorrect {δ : ProgramGenerator P H A E}
    {w : PossibleWorld.{u, v, w, r} P H hP hH A E}
    {K : Specification.{u, v, w, r} P H hP hH A E} {n : ℕ}
    (h : IsMature δ w K n) : IsCorrect δ w n :=
  h.1

/-- A mature generator is valid. -/
public theorem IsMature.isValid {δ : ProgramGenerator P H A E}
    {w : PossibleWorld.{u, v, w, r} P H hP hH A E}
    {K : Specification.{u, v, w, r} P H hP hH A E} {n : ℕ}
    (h : IsMature δ w K n) : IsValid δ w K n :=
  h.2.1

/-- A mature generator is complete. -/
public theorem IsMature.isComplete {δ : ProgramGenerator P H A E}
    {w : PossibleWorld.{u, v, w, r} P H hP hH A E}
    {K : Specification.{u, v, w, r} P H hP hH A E} {n : ℕ}
    (h : IsMature δ w K n) : IsComplete δ w K n :=
  h.2.2

/-- Characterization of `AchievesMaturity`. -/
public theorem achievesMaturity_iff {δ : ProgramGenerator P H A E}
    {w : PossibleWorld.{u, v, w, r} P H hP hH A E}
    {K : Specification.{u, v, w, r} P H hP hH A E} :
    AchievesMaturity δ w K ↔ TrueInLimit (fun n ↦ IsMature δ w K n) :=
  Iff.rfl

/-- Correctness implies that the current hypothesis lies in `lang w δ n`. -/
public theorem hyp_mem_lang_of_isCorrect {δ : ProgramGenerator P H A E}
    {w : PossibleWorld.{u, v, w, r} P H hP hH A E} {n : ℕ}
    (hcorr : IsCorrect δ w n) :
    (hyp w δ n : List α) ∈ lang w δ n :=
  trueHyps_subset_lang w δ n ((mem_trueHyps_iff w δ n).mpr ⟨(hyp w δ n).2, hcorr⟩)

/-- Proposition (`prop:properties-of-theories`, `main.tex:349-354`, main inclusion):
if `w ∈ K` and `δ` is correct at `(n, w)`, then `T^{w,δ,K}_n ⊆ {s ∈ H | u^{w,δ}_n(s) = t}`. -/
public theorem theory_subset_trueHyps_of_isCorrect {δ : ProgramGenerator P H A E}
    {w : PossibleWorld.{u, v, w, r} P H hP hH A E}
    {K : Specification.{u, v, w, r} P H hP hH A E} {n : ℕ}
    (hw : w ∈ K) (hcorr : IsCorrect δ w n) :
    theory w δ K n ⊆ trueHyps w δ n := by
  intro s hsT
  rcases (mem_theory_iff w δ K n).mp hsT with ⟨hs, hent⟩
  exact (mem_trueHyps_iff w δ n).mpr
    ⟨hs, (localEntails_iff w δ n).mp ((globalEntails_iff K δ n).mp hent w hw) hcorr⟩

/-- Proposition (`prop:properties-of-theories`, `main.tex:350`, parenthetical consequence):
if `w ∈ K` and `δ` is correct at `(n, w)`, then `T^{w,δ,K}_n ⊆ L^{w,δ}_n`. -/
public theorem theory_subset_lang_of_isCorrect {δ : ProgramGenerator P H A E}
    {w : PossibleWorld.{u, v, w, r} P H hP hH A E}
    {K : Specification.{u, v, w, r} P H hP hH A E} {n : ℕ}
    (hw : w ∈ K) (hcorr : IsCorrect δ w n) :
    theory w δ K n ⊆ lang w δ n :=
  (theory_subset_trueHyps_of_isCorrect hw hcorr).trans (trueHyps_subset_lang w δ n)

/-- Proposition (`main.tex:356-369`): if `w ∈ K` and `δ` is mature at `(n, w, K)`, then
`T^{w,δ,K}_n = {s ∈ H | u^{w,δ}_n(s) = t}`. -/
public theorem theory_eq_trueHyps_of_isMature {δ : ProgramGenerator P H A E}
    {w : PossibleWorld.{u, v, w, r} P H hP hH A E}
    {K : Specification.{u, v, w, r} P H hP hH A E} {n : ℕ}
    (hw : w ∈ K) (hmat : IsMature δ w K n) :
    theory w δ K n = trueHyps w δ n :=
  Set.Subset.antisymm
    (theory_subset_trueHyps_of_isCorrect hw hmat.1)
    hmat.2.2

end Properties

end Papers.arxiv_2211_01341
