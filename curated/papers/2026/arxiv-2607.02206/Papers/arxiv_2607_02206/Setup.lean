module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurui Zheng, Ying Jin, "Prediction Sets for
   Counterfactual Decisions: Coverage, Optimality, and Conformal Prediction", arXiv:2607.02206
   (v1), https://arxiv.org/abs/2607.02206. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Notation

/-!
# Counterfactual Decision Problem Setup, Utility Certificates, and Policy-Coupled Coverage

This module formalizes the foundational objects of Section 2 and Appendix A of Zheng and Jin
(2026), *"Prediction Sets for Counterfactual Decisions: Coverage, Optimality, and Conformal
Prediction"* (`arXiv:2607.02206v1`):

* Bounded utility $u : \mathcal{A} \times \mathcal{Y} \to \mathbb{R}$ with global bounds
  $u_{\min} \le u(a, y) \le u_{\max}$ on a nonempty finite action space $\mathcal{A}$.
* Action-indexed prediction sets $C : \mathcal{X} \to \mathcal{A} \to \mathrm{Set}\,\mathcal{Y}$
  and the empty-set infimum convention $\inf_{y \in \varnothing} u(a, y) := u_{\max}$.
* Canonical deterministic index tie-breaking `finiteArgmax`, the set-induced max--min utility
  $\nu_{\mathrm{RA}}(x; C)$ and risk-averse decision policy $\pi_{\mathrm{RA}}(x; C)$, together
  with their exogenous-seed randomized counterparts $\nu_{\mathrm{RA}}(x, \xi; C)$ and
  $\pi_{\mathrm{RA}}(x, \xi; C)$.
* Feature-dependent utility certificates $\eta : \mathcal{X} \to (-\infty, u_{\max}]$ and the
  risk-averse expected-certificate objective $\nu(\pi, P)$.
* Per-action marginal coverage, policy-induced coverage, universal policy coverage, and the
  policy-coupled coverage (PCC) distributional ambiguity class $\mathcal{F}(C)$.

## Main declarations

* `Papers.arxiv_2607_02206.infUtility`: worst-case utility on $S \subseteq \mathcal{Y}$
  with empty-set convention $u_{\max}$.
* `Papers.arxiv_2607_02206.finiteArgmax`: canonical measurable finite-action argmax breaking
  ties by smallest index under `Fintype.equivFin`.
* `Papers.arxiv_2607_02206.nuRA`, `Papers.arxiv_2607_02206.piRA`,
  `Papers.arxiv_2607_02206.nuRARand`, `Papers.arxiv_2607_02206.piRARand`: deterministic and
  randomized set-induced risk-averse utilities and max--min policies.
* `Papers.arxiv_2607_02206.IsUtilityCertificate`,
  `Papers.arxiv_2607_02206.riskObjective`: utility certificate predicate and expected-certificate
  risk objective $\nu(\pi, P)$.
* `Papers.arxiv_2607_02206.HasPerActionCoverage`,
  `Papers.arxiv_2607_02206.HasPolicyCoverage`,
  `Papers.arxiv_2607_02206.HasUniversalPolicyCoverage`,
  `Papers.arxiv_2607_02206.pccAmbiguitySet`: counterfactual coverage predicates and the PCC
  ambiguity set $\mathcal{F}(C)$.

## Source correspondence

* `02_prelim.tex` & `06_appendix.tex`:
  - Eq. (2.1) (`02_prelim.tex:25`): `IsUtilityCertificate`.
  - Eq. (2.2) (`02_prelim.tex:33`): `riskObjective`.
  - Eq. (2.3) (`02_prelim.tex:56`): `infUtility`, `nuRA`, `piRA`,
    `infUtility_piRA_eq_nuRA`.
  - Eq. (2.4) (`02_prelim.tex:81`): `HasPerActionCoverage`.
  - Eq. (2.5) (`02_prelim.tex:87`): `HasPolicyCoverage`,
    `HasUniversalPolicyCoverage`.
  - Eq. (2.6) (`02_prelim.tex:95`): `pccAmbiguitySet`.
  - Eq. (A.1) (`06_appendix.tex:68`): `nuRARand`, `piRARand`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set Finset
open scoped ENNReal BigOperators unitInterval

namespace Papers.arxiv_2607_02206

section BoundedUtilityAndSets

variable {𝒳 𝒜 𝒴 : Type*}

/-- Worst-case utility $\inf_{y \in S} u(a, y)$ over a prediction set $S \subseteq \mathcal{Y}$,
with the empty-set convention $\inf_{y \in \varnothing} u(a, y) := u_{\max}$. -/
@[nolint defsWithUnderscore]
noncomputable def infUtility (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (S : Set 𝒴) (a : 𝒜) : ℝ := by
  classical
  exact if _ : S.Nonempty then sInf ((fun y ↦ u a y) '' S) else u_max

/-- Definitional equality for `Papers.arxiv_2607_02206.infUtility`. -/
theorem infUtility_def (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (S : Set 𝒴) (a : 𝒜) :
    infUtility u u_max S a =
      (by classical exact if _ : S.Nonempty then sInf ((fun y ↦ u a y) '' S) else u_max) := by
  rfl

/-- On an empty prediction set, `infUtility` returns `u_max`. -/
@[simp, grind =]
theorem infUtility_empty (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (a : 𝒜) :
    infUtility u u_max ∅ a = u_max := by
  classical
  simp [infUtility_def]

/-- On a nonempty prediction set `S`, `infUtility` equals `sInf ((u a) '' S)`. -/
theorem infUtility_of_nonempty (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) {S : Set 𝒴}
    (hS : S.Nonempty) (a : 𝒜) :
    infUtility u u_max S a = sInf ((fun y ↦ u a y) '' S) := by
  classical
  simp [infUtility_def, hS]

/-- On the full outcome space `Set.univ` (when `𝒴` is nonempty), `infUtility` equals
`sInf (range (u a))`. -/
theorem infUtility_univ [Nonempty 𝒴] (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (a : 𝒜) :
    infUtility u u_max Set.univ a = sInf (Set.range (u a)) := by
  rw [infUtility_of_nonempty u u_max Set.univ_nonempty a, Set.image_univ]

/-- Whenever `u a y ≤ u_max` for all `y` and `u a` is bounded below,
`infUtility u u_max S a ≤ u_max`. -/
theorem infUtility_le_u_max {u : 𝒜 → 𝒴 → ℝ} {u_max : ℝ} (a : 𝒜)
    (hbdd : BddBelow (Set.range (u a))) (hmax : ∀ a y, u a y ≤ u_max) (S : Set 𝒴) :
    infUtility u u_max S a ≤ u_max := by
  classical
  by_cases hS : S.Nonempty
  · rw [infUtility_of_nonempty u u_max hS a]
    obtain ⟨y₀, hy₀⟩ := hS
    exact (csInf_le (hbdd.mono (Set.image_subset_range _ _))
      ⟨y₀, hy₀, rfl⟩).trans (hmax a y₀)
  · rw [Set.not_nonempty_iff_eq_empty.mp hS, infUtility_empty]

/-- Whenever `u_min ≤ u a y` for all `y` and `u_min ≤ u_max`, `u_min ≤ infUtility u u_max S a`. -/
theorem u_min_le_infUtility {u : 𝒜 → 𝒴 → ℝ} {u_min u_max : ℝ}
    (hmin : ∀ a y, u_min ≤ u a y) (hminmax : u_min ≤ u_max) (S : Set 𝒴) (a : 𝒜) :
    u_min ≤ infUtility u u_max S a := by
  classical
  by_cases hS : S.Nonempty
  · rw [infUtility_of_nonempty u u_max hS a]
    refine le_csInf (hS.image (u a)) ?_
    rintro _ ⟨y, _, rfl⟩
    exact hmin a y
  · rw [Set.not_nonempty_iff_eq_empty.mp hS, infUtility_empty]
    exact hminmax

/-- For any `y ∈ S`, if `u a` is bounded below by `u_min`, then `infUtility u u_max S a ≤ u a y`. -/
theorem infUtility_le_of_mem {u : 𝒜 → 𝒴 → ℝ} {u_min : ℝ}
    (hmin : ∀ a y, u_min ≤ u a y) (u_max : ℝ) {S : Set 𝒴} {y : 𝒴} (hy : y ∈ S) (a : 𝒜) :
    infUtility u u_max S a ≤ u a y := by
  rw [infUtility_of_nonempty u u_max ⟨y, hy⟩ a]
  exact csInf_le ⟨u_min, fun _ ⟨y', _, hy'⟩ ↦ hy' ▸ hmin a y'⟩ ⟨y, hy, rfl⟩

/-- Enlarging a prediction set (`S₁ ⊆ S₂`) cannot increase `infUtility`. -/
theorem infUtility_antitone_set {u : 𝒜 → 𝒴 → ℝ} {u_min u_max : ℝ}
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max)
    {S₁ S₂ : Set 𝒴} (hsub : S₁ ⊆ S₂) (a : 𝒜) :
    infUtility u u_max S₂ a ≤ infUtility u u_max S₁ a := by
  by_cases hS₁ : S₁.Nonempty
  · have hS₂ : S₂.Nonempty := hS₁.mono hsub
    rw [infUtility_of_nonempty u u_max hS₂ a, infUtility_of_nonempty u u_max hS₁ a]
    exact csInf_le_csInf ⟨u_min, fun _ ⟨y, _, hy⟩ ↦ hy ▸ hmin a y⟩
      (hS₁.image (u a)) (Set.image_mono hsub)
  · rw [Set.not_nonempty_iff_eq_empty.mp hS₁, infUtility_empty]
    exact infUtility_le_u_max a ⟨u_min, fun _ ⟨y, hy⟩ ↦ hy ▸ hmin a y⟩ hmax S₂

/-- Pointwise worst-case utility lower bound for threshold sets `{y | u a y ≥ t}`. -/
theorem le_infUtility_setOf_ge {u : 𝒜 → 𝒴 → ℝ} {u_max t : ℝ} (ht : t ≤ u_max) (a : 𝒜) :
    t ≤ infUtility u u_max {y | t ≤ u a y} a := by
  by_cases hne : {y | t ≤ u a y}.Nonempty
  · rw [infUtility_of_nonempty u u_max hne a]
    refine le_csInf (hne.image (u a)) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hy
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, infUtility_empty]
    exact ht

section CanonicalArgmaxAndMaxMinPolicy

variable [Fintype 𝒜] [Nonempty 𝒜]

private noncomputable def argmaxIndexSet (v : 𝒜 → ℝ) : Finset (Fin (Fintype.card 𝒜)) := by
  classical
  exact Finset.univ.filter fun k : Fin (Fintype.card 𝒜) ↦
    v ((Fintype.equivFin 𝒜).symm k) = Finset.univ.sup' Finset.univ_nonempty v

private lemma argmaxIndexSet_nonempty (v : 𝒜 → ℝ) : (argmaxIndexSet v).Nonempty := by
  classical
  obtain ⟨a₀, _, ha₀⟩ := Finset.exists_max_image Finset.univ v Finset.univ_nonempty
  refine ⟨Fintype.equivFin 𝒜 a₀, ?_⟩
  simp only [argmaxIndexSet, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
  exact le_antisymm (Finset.le_sup' v (Finset.mem_univ a₀))
    (Finset.sup'_le _ _ fun b _ ↦ ha₀ b (Finset.mem_univ b))

/-- Canonical deterministic maximizer of `v : 𝒜 → ℝ` on a nonempty finite action space `𝒜`,
breaking ties by the smallest index under `Fintype.equivFin 𝒜`. -/
@[nolint defsWithUnderscore]
noncomputable def finiteArgmax (v : 𝒜 → ℝ) : 𝒜 :=
  (Fintype.equivFin 𝒜).symm ((argmaxIndexSet v).min' (argmaxIndexSet_nonempty v))

/-- `finiteArgmax v` attains `Finset.univ.sup' Finset.univ_nonempty v`. -/
theorem apply_finiteArgmax_eq_sup' (v : 𝒜 → ℝ) :
    v (finiteArgmax v) = Finset.univ.sup' Finset.univ_nonempty v := by
  classical
  have hmem : (argmaxIndexSet v).min' (argmaxIndexSet_nonempty v) ∈ argmaxIndexSet v :=
    Finset.min'_mem _ _
  simp only [argmaxIndexSet, Finset.mem_filter] at hmem
  exact hmem.2

/-- `finiteArgmax v` dominates `v a` for every `a : 𝒜`. -/
theorem le_apply_finiteArgmax (v : 𝒜 → ℝ) (a : 𝒜) : v a ≤ v (finiteArgmax v) := by
  rw [apply_finiteArgmax_eq_sup' v]
  exact Finset.le_sup' v (Finset.mem_univ a)

/-- If `a₀` strictly dominates every other action, `finiteArgmax v = a₀`. -/
theorem finiteArgmax_eq_of_strict_max {v : 𝒜 → ℝ} {a₀ : 𝒜}
    (hstrict : ∀ a, a ≠ a₀ → v a < v a₀) :
    finiteArgmax v = a₀ := by
  by_contra hne
  exact not_le_of_gt (hstrict (finiteArgmax v) hne) (le_apply_finiteArgmax v a₀)

/-- On any constant objective, `finiteArgmax` is independent of the constant value. -/
theorem finiteArgmax_const (c₁ c₂ : ℝ) :
    finiteArgmax (fun _ : 𝒜 ↦ c₁) = finiteArgmax (fun _ : 𝒜 ↦ c₂) := by
  classical
  simp [finiteArgmax, argmaxIndexSet, Finset.sup'_const]

/-- `b ↦ finiteArgmax (f b)` is measurable on any measurable space `β` and any measurable space
structure on `𝒜` whenever every coordinate `b ↦ f b a` is measurable. -/
theorem measurable_finiteArgmax {β : Type*} [MeasurableSpace β] [MeasurableSpace 𝒜]
    {f : β → 𝒜 → ℝ} (hf : ∀ a, Measurable fun b ↦ f b a) :
    Measurable fun b ↦ finiteArgmax (f b) := by
  classical
  let e := Fintype.equivFin 𝒜
  have hsingle : ∀ a : 𝒜, MeasurableSet {b : β | finiteArgmax (f b) = a} := by
    intro a
    have hiff : ∀ b : β, finiteArgmax (f b) = a ↔
        (∀ a' : 𝒜, f b a' ≤ f b a) ∧
          (∀ j : Fin (Fintype.card 𝒜), j < e a → f b (e.symm j) < f b a) := by
      intro b
      let M := Finset.univ.sup' Finset.univ_nonempty (f b)
      let S := argmaxIndexSet (f b)
      have hmin_mem : S.min' (argmaxIndexSet_nonempty (f b)) ∈ S := Finset.min'_mem S _
      constructor
      · intro heq
        have hfb_eq : f b a = M := by
          rw [← heq]
          exact apply_finiteArgmax_eq_sup' (f b)
        refine ⟨fun a' ↦ hfb_eq ▸ Finset.le_sup' (f b) (Finset.mem_univ a'), fun j hj ↦ ?_⟩
        have hj_not : j ∉ S := fun hjS ↦ not_le_of_gt hj (by
          have hk : S.min' (argmaxIndexSet_nonempty (f b)) = e a := by
            have := congrArg e heq
            simpa [finiteArgmax, e, S] using this
          rw [← hk]
          exact Finset.min'_le S j hjS)
        have hj_ne : f b (e.symm j) ≠ M := fun h ↦
          hj_not (by simp [S, argmaxIndexSet, M, e, h])
        rw [hfb_eq]
        exact lt_of_le_of_ne (Finset.le_sup' (f b) (Finset.mem_univ _)) hj_ne
      · rintro ⟨hmax_a, hlt_prev⟩
        have hfb_eq : f b a = M :=
          le_antisymm (Finset.le_sup' (f b) (Finset.mem_univ a))
            (Finset.sup'_le _ _ fun a' _ ↦ hmax_a a')
        have hea_mem : e a ∈ S := by
          simp [S, argmaxIndexSet, M, e, hfb_eq]
        have hle1 : S.min' (argmaxIndexSet_nonempty (f b)) ≤ e a :=
          Finset.min'_le S (e a) hea_mem
        have hle2 : e a ≤ S.min' (argmaxIndexSet_nonempty (f b)) := by
          by_contra hnot
          have hlt := lt_of_not_ge hnot
          have h1 := hlt_prev _ hlt
          have h2 : f b (e.symm (S.min' (argmaxIndexSet_nonempty (f b)))) = M := by
            simpa [S, argmaxIndexSet, M, e] using hmin_mem
          rw [h2, hfb_eq] at h1
          exact lt_irrefl _ h1
        have heq_idx : S.min' (argmaxIndexSet_nonempty (f b)) = e a := le_antisymm hle1 hle2
        change e.symm (S.min' (argmaxIndexSet_nonempty (f b))) = a
        rw [heq_idx, e.symm_apply_apply]
    have hset : {b : β | finiteArgmax (f b) = a} =
        (⋂ a' : 𝒜, {b : β | f b a' ≤ f b a}) ∩
          ⋂ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card 𝒜) ↦ j < e a),
            {b : β | f b (e.symm j) < f b a} := by
      ext b
      simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, Finset.mem_filter, Finset.mem_univ,
        true_and, hiff b]
    rw [hset]
    refine (MeasurableSet.iInter fun a' ↦ measurableSet_le (hf a') (hf a)).inter ?_
    exact MeasurableSet.biInter (Set.toFinite _).countable fun j _ ↦
      measurableSet_lt (hf (e.symm j)) (hf a)
  intro E _
  have hpre : (fun b : β ↦ finiteArgmax (f b)) ⁻¹' E =
      ⋃ a ∈ Finset.univ.filter (fun a : 𝒜 ↦ a ∈ E), {b : β | finiteArgmax (f b) = a} := by
    ext b
    simp
  rw [hpre]
  exact MeasurableSet.biUnion (Set.toFinite _).countable fun a _ ↦ hsingle a

/-- Set-induced risk-averse utility $\nu_{\mathrm{RA}}(x; C) := \max_{a \in \mathcal{A}}
\inf_{y \in C(x, a)} u(a, y)$. -/
@[nolint defsWithUnderscore]
noncomputable def nuRA (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (C : 𝒳 → 𝒜 → Set 𝒴) (x : 𝒳) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun a ↦ infUtility u u_max (C x a) a

/-- Definitional equality for `Papers.arxiv_2607_02206.nuRA`. -/
theorem nuRA_def (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (C : 𝒳 → 𝒜 → Set 𝒴) (x : 𝒳) :
    nuRA u u_max C x =
      Finset.univ.sup' Finset.univ_nonempty fun a ↦ infUtility u u_max (C x a) a := by
  rfl

/-- Set-induced max--min policy $\pi_{\mathrm{RA}}(x; C) := \arg\max_{a \in \mathcal{A}}
\inf_{y \in C(x, a)} u(a, y)$ using `finiteArgmax`. -/
@[nolint defsWithUnderscore]
noncomputable def piRA (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (C : 𝒳 → 𝒜 → Set 𝒴) (x : 𝒳) : 𝒜 :=
  finiteArgmax fun a ↦ infUtility u u_max (C x a) a

/-- Definitional equality for `Papers.arxiv_2607_02206.piRA`. -/
theorem piRA_def (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (C : 𝒳 → 𝒜 → Set 𝒴) (x : 𝒳) :
    piRA u u_max C x = finiteArgmax fun a ↦ infUtility u u_max (C x a) a := by
  rfl

/-- For every action `a`, `infUtility u u_max (C x a) a ≤ nuRA u u_max C x`. -/
theorem infUtility_le_nuRA (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (C : 𝒳 → 𝒜 → Set 𝒴) (x : 𝒳) (a : 𝒜) :
    infUtility u u_max (C x a) a ≤ nuRA u u_max C x := by
  rw [nuRA_def]
  exact Finset.le_sup' (fun a' ↦ infUtility u u_max (C x a') a') (Finset.mem_univ a)

/-- `piRA u u_max C x` attains `nuRA u u_max C x`. -/
@[simp, grind =]
theorem infUtility_piRA_eq_nuRA (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (C : 𝒳 → 𝒜 → Set 𝒴) (x : 𝒳) :
    infUtility u u_max (C x (piRA u u_max C x)) (piRA u u_max C x) = nuRA u u_max C x := by
  rw [piRA_def, nuRA_def]
  exact apply_finiteArgmax_eq_sup' fun a ↦ infUtility u u_max (C x a) a

/-- If `a₀` strictly dominates every other action's worst-case utility at `x`, then
`piRA u u_max C x = a₀`. -/
theorem piRA_eq_of_strict_max {u : 𝒜 → 𝒴 → ℝ} {u_max : ℝ} {C : 𝒳 → 𝒜 → Set 𝒴} {x : 𝒳}
    {a₀ : 𝒜} (hstrict : ∀ a, a ≠ a₀ →
      infUtility u u_max (C x a) a < infUtility u u_max (C x a₀) a₀) :
    piRA u u_max C x = a₀ :=
  finiteArgmax_eq_of_strict_max hstrict

/-- Any action `a₀` whose worst-case utility dominates all other actions achieves `nuRA`. -/
theorem nuRA_eq_of_forall_le {u : 𝒜 → 𝒴 → ℝ} {u_max : ℝ} {C : 𝒳 → 𝒜 → Set 𝒴} {x : 𝒳}
    {a₀ : 𝒜} (h : ∀ a, infUtility u u_max (C x a) a ≤ infUtility u u_max (C x a₀) a₀) :
    nuRA u u_max C x = infUtility u u_max (C x a₀) a₀ :=
  le_antisymm (Finset.sup'_le _ _ fun a _ ↦ h a) (infUtility_le_nuRA u u_max C x a₀)

/-- `nuRA` is bounded below by `u_min` whenever `u` is bounded between `u_min` and `u_max`. -/
theorem u_min_le_nuRA {u : 𝒜 → 𝒴 → ℝ} {u_min u_max : ℝ}
    (hmin : ∀ a y, u_min ≤ u a y) (hminmax : u_min ≤ u_max)
    (C : 𝒳 → 𝒜 → Set 𝒴) (x : 𝒳) :
    u_min ≤ nuRA u u_max C x := by
  obtain ⟨a₀⟩ := ‹Nonempty 𝒜›
  exact (u_min_le_infUtility hmin hminmax (C x a₀) a₀).trans
    (infUtility_le_nuRA u u_max C x a₀)

/-- `nuRA` is bounded above by `u_max` whenever `u a y ≤ u_max` and each `u a` is bounded below. -/
theorem nuRA_le_u_max {u : 𝒜 → 𝒴 → ℝ} {u_max : ℝ}
    (hbdd : ∀ a, BddBelow (Set.range (u a)))
    (hmax : ∀ a y, u a y ≤ u_max) (C : 𝒳 → 𝒜 → Set 𝒴) (x : 𝒳) :
    nuRA u u_max C x ≤ u_max := by
  rw [nuRA_def, Finset.sup'_le_iff]
  intro a _
  exact infUtility_le_u_max a (hbdd a) hmax (C x a)

/-- If `C₁ x a ⊆ C₂ x a` for all `a`, then `nuRA u u_max C₂ x ≤ nuRA u u_max C₁ x`. -/
theorem nuRA_antitone_set {u : 𝒜 → 𝒴 → ℝ} {u_min u_max : ℝ}
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max)
    {C₁ C₂ : 𝒳 → 𝒜 → Set 𝒴} {x : 𝒳} (hsub : ∀ a, C₁ x a ⊆ C₂ x a) :
    nuRA u u_max C₂ x ≤ nuRA u u_max C₁ x := by
  rw [nuRA_def, Finset.sup'_le_iff]
  intro a _
  exact (infUtility_antitone_set hmin hmax (hsub a) a).trans
    (infUtility_le_nuRA u u_max C₁ x a)

private lemma measurable_finset_sup' {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (hs : s.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable fun x ↦ s.sup' hs (fun i ↦ f i x) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | @cons a s _ hs ih =>
    simp only [Finset.sup'_cons hs]
    exact (hf a (Finset.mem_cons_self a s)).max
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

/-- If `x ↦ infUtility u u_max (C x a) a` is measurable for every action `a`, then `nuRA u u_max C`
is measurable. -/
theorem measurable_nuRA [MeasurableSpace 𝒳] {u : 𝒜 → 𝒴 → ℝ} {u_max : ℝ} {C : 𝒳 → 𝒜 → Set 𝒴}
    (hC_meas : ∀ a, Measurable fun x ↦ infUtility u u_max (C x a) a) :
    Measurable (nuRA u u_max C) :=
  measurable_finset_sup' Finset.univ Finset.univ_nonempty
    (fun a x ↦ infUtility u u_max (C x a) a) (fun a _ ↦ hC_meas a)

/-- If `x ↦ infUtility u u_max (C x a) a` is measurable for every action `a`, then `piRA u u_max C`
is measurable for any measurable space structure on `𝒜`. -/
theorem measurable_piRA [MeasurableSpace 𝒳] [MeasurableSpace 𝒜]
    {u : 𝒜 → 𝒴 → ℝ} {u_max : ℝ} {C : 𝒳 → 𝒜 → Set 𝒴}
    (hC_meas : ∀ a, Measurable fun x ↦ infUtility u u_max (C x a) a) :
    Measurable (piRA u u_max C) :=
  measurable_finiteArgmax hC_meas

/-- Randomized set-induced risk-averse utility $\nu_{\mathrm{RA}}(x, \xi; C)$ (Eq.
(A.1), `06_appendix.tex:70`). -/
@[nolint defsWithUnderscore]
noncomputable def nuRARand (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ)
    (C : 𝒳 → 𝒜 → unitInterval → Set 𝒴) (x : 𝒳) (ξ : unitInterval) : ℝ :=
  nuRA u u_max (fun x' a ↦ C x' a ξ) x

/-- Definitional equality for `Papers.arxiv_2607_02206.nuRARand`. -/
theorem nuRARand_def (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ)
    (C : 𝒳 → 𝒜 → unitInterval → Set 𝒴) (x : 𝒳) (ξ : unitInterval) :
    nuRARand u u_max C x ξ = nuRA u u_max (fun x' a ↦ C x' a ξ) x := by
  rfl

/-- Randomized set-induced max--min policy $\pi_{\mathrm{RA}}(x, \xi; C)$ (Eq.
(A.1), `06_appendix.tex:69`). -/
@[nolint defsWithUnderscore]
noncomputable def piRARand (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ)
    (C : 𝒳 → 𝒜 → unitInterval → Set 𝒴) (x : 𝒳) (ξ : unitInterval) : 𝒜 :=
  piRA u u_max (fun x' a ↦ C x' a ξ) x

/-- Definitional equality for `Papers.arxiv_2607_02206.piRARand`. -/
theorem piRARand_def (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ)
    (C : 𝒳 → 𝒜 → unitInterval → Set 𝒴) (x : 𝒳) (ξ : unitInterval) :
    piRARand u u_max C x ξ = piRA u u_max (fun x' a ↦ C x' a ξ) x := by
  rfl

/-- `piRARand` attains `nuRARand` pointwise. -/
@[simp, grind =]
theorem infUtility_piRARand_eq_nuRARand (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ)
    (C : 𝒳 → 𝒜 → unitInterval → Set 𝒴) (x : 𝒳) (ξ : unitInterval) :
    infUtility u u_max (C x (piRARand u u_max C x ξ) ξ) (piRARand u u_max C x ξ) =
      nuRARand u u_max C x ξ :=
  infUtility_piRA_eq_nuRA u u_max (fun x' a ↦ C x' a ξ) x

end CanonicalArgmaxAndMaxMinPolicy

end BoundedUtilityAndSets

section RiskObjectiveAndCoverage

variable {Ω 𝒳 𝒜 𝒴 : Type*} [MeasurableSpace Ω]

/-- Measurability of realized utility `ω ↦ u (g ω) (Y ω (g ω))` on a finite action space `𝒜`. -/
theorem measurable_realizedUtility [Finite 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    [MeasurableSpace 𝒴] {u : 𝒜 → 𝒴 → ℝ} (hu : ∀ a, Measurable (u a))
    {Y : Ω → 𝒜 → 𝒴} (hY : ∀ a, Measurable fun ω ↦ Y ω a) {g : Ω → 𝒜} (hg : Measurable g) :
    Measurable fun ω ↦ u (g ω) (Y ω (g ω)) := by
  classical
  cases nonempty_fintype 𝒜
  have hsum : (fun ω ↦ u (g ω) (Y ω (g ω))) =
      fun ω ↦ ∑ a : 𝒜, if g ω = a then u a (Y ω a) else 0 := by
    ext ω
    simp
  rw [hsum]
  refine Finset.measurable_sum Finset.univ fun a _ ↦ ?_
  exact Measurable.ite (hg (measurableSet_singleton a)) ((hu a).comp (hY a)) measurable_const

/-- A measurable map `η : 𝒳 → ℝ` bounded above by `u_max` is a **utility certificate** for
policy `π : 𝒳 → 𝒜` under distribution `P` at miscoverage level `α` if
`P {ω | η (X ω) ≤ u (π (X ω)) (Y ω (π (X ω)))} ≥ 1 - α` and `Integrable (η ∘ X) P`. -/
@[nolint defsWithUnderscore]
def IsUtilityCertificate [MeasurableSpace 𝒳] (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (X : Ω → 𝒳)
    (Y : Ω → 𝒜 → 𝒴) (π : 𝒳 → 𝒜) (P : Measure Ω) (α : ℝ) (η : 𝒳 → ℝ) : Prop :=
  Measurable η ∧ (∀ x, η x ≤ u_max) ∧ Integrable (fun ω ↦ η (X ω)) P ∧
    ENNReal.ofReal (1 - α) ≤ P {ω | η (X ω) ≤ u (π (X ω)) (Y ω (π (X ω)))}

/-- Definitional characterization of `Papers.arxiv_2607_02206.IsUtilityCertificate`. -/
theorem isUtilityCertificate_def [MeasurableSpace 𝒳] (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (X : Ω → 𝒳)
    (Y : Ω → 𝒜 → 𝒴) (π : 𝒳 → 𝒜) (P : Measure Ω) (α : ℝ) (η : 𝒳 → ℝ) :
    IsUtilityCertificate u u_max X Y π P α η ↔
      Measurable η ∧ (∀ x, η x ≤ u_max) ∧ Integrable (fun ω ↦ η (X ω)) P ∧
        ENNReal.ofReal (1 - α) ≤ P {ω | η (X ω) ≤ u (π (X ω)) (Y ω (π (X ω)))} := by
  rfl

/-- Risk-averse expected-certificate objective
$\nu(\pi, P) := \sup \{ \mathbb{E}_P[\eta(X)] \mid \eta \text{ is a utility certificate for }
(\pi, P) \}$ in `EReal` (avoiding `sSup ∅ = 0` when no certificate exists). -/
@[nolint defsWithUnderscore]
noncomputable def riskObjective [MeasurableSpace 𝒳] (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (X : Ω → 𝒳)
    (Y : Ω → 𝒜 → 𝒴) (π : 𝒳 → 𝒜) (P : Measure Ω) (α : ℝ) : EReal :=
  sSup ((fun η : 𝒳 → ℝ ↦ ((∫ ω, η (X ω) ∂P : ℝ) : EReal)) ''
    {η | IsUtilityCertificate u u_max X Y π P α η})

/-- Definitional equality for `Papers.arxiv_2607_02206.riskObjective`. -/
theorem riskObjective_def [MeasurableSpace 𝒳] (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (X : Ω → 𝒳)
    (Y : Ω → 𝒜 → 𝒴) (π : 𝒳 → 𝒜) (P : Measure Ω) (α : ℝ) :
    riskObjective u u_max X Y π P α =
      sSup ((fun η : 𝒳 → ℝ ↦ ((∫ ω, η (X ω) ∂P : ℝ) : EReal)) ''
        {η | IsUtilityCertificate u u_max X Y π P α η}) := by
  rfl

/-- Any valid utility certificate `η` lower-bounds `riskObjective u u_max X Y π P α`. -/
theorem integral_le_riskObjective [MeasurableSpace 𝒳] {u : 𝒜 → 𝒴 → ℝ} {u_max : ℝ} {X : Ω → 𝒳}
    {Y : Ω → 𝒜 → 𝒴} {π : 𝒳 → 𝒜} {P : Measure Ω} {α : ℝ} {η : 𝒳 → ℝ}
    (hη : IsUtilityCertificate u u_max X Y π P α η) :
    ((∫ ω, η (X ω) ∂P : ℝ) : EReal) ≤ riskObjective u u_max X Y π P α :=
  le_sSup ⟨η, hη, rfl⟩

/-- Per-action marginal coverage: `P {ω | Y ω a ∈ C (X ω) a} ≥ 1 - α` for every `a ∈ 𝒜`. -/
@[nolint defsWithUnderscore]
def HasPerActionCoverage (X : Ω → 𝒳) (Y : Ω → 𝒜 → 𝒴) (C : 𝒳 → 𝒜 → Set 𝒴)
    (P : Measure Ω) (α : ℝ) : Prop :=
  ∀ a : 𝒜, ENNReal.ofReal (1 - α) ≤ P {ω | Y ω a ∈ C (X ω) a}

/-- Definitional characterization of `Papers.arxiv_2607_02206.HasPerActionCoverage`. -/
theorem hasPerActionCoverage_def (X : Ω → 𝒳) (Y : Ω → 𝒜 → 𝒴) (C : 𝒳 → 𝒜 → Set 𝒴)
    (P : Measure Ω) (α : ℝ) :
    HasPerActionCoverage X Y C P α ↔
      ∀ a : 𝒜, ENNReal.ofReal (1 - α) ≤ P {ω | Y ω a ∈ C (X ω) a} := by
  rfl

/-- Policy-induced coverage: `P {ω | Y ω (π (X ω)) ∈ C (X ω) (π (X ω))} ≥ 1 - α`. -/
@[nolint defsWithUnderscore]
def HasPolicyCoverage (X : Ω → 𝒳) (Y : Ω → 𝒜 → 𝒴) (π : 𝒳 → 𝒜) (C : 𝒳 → 𝒜 → Set 𝒴)
    (P : Measure Ω) (α : ℝ) : Prop :=
  ENNReal.ofReal (1 - α) ≤ P {ω | Y ω (π (X ω)) ∈ C (X ω) (π (X ω))}

/-- Definitional characterization of `Papers.arxiv_2607_02206.HasPolicyCoverage`. -/
@[simp, grind =]
theorem hasPolicyCoverage_def (X : Ω → 𝒳) (Y : Ω → 𝒜 → 𝒴) (π : 𝒳 → 𝒜) (C : 𝒳 → 𝒜 → Set 𝒴)
    (P : Measure Ω) (α : ℝ) :
    HasPolicyCoverage X Y π C P α ↔
      ENNReal.ofReal (1 - α) ≤ P {ω | Y ω (π (X ω)) ∈ C (X ω) (π (X ω))} := by
  rfl

/-- Universal policy-induced coverage (Eq. (RA-CPO-2), `03_optimality.tex:51`):
`HasPolicyCoverage X Y π C P α` holds for every measurable policy `π : 𝒳 → 𝒜`. -/
@[nolint defsWithUnderscore]
def HasUniversalPolicyCoverage [MeasurableSpace 𝒳] [MeasurableSpace 𝒜]
    (X : Ω → 𝒳) (Y : Ω → 𝒜 → 𝒴) (C : 𝒳 → 𝒜 → Set 𝒴) (P : Measure Ω) (α : ℝ) : Prop :=
  ∀ π : 𝒳 → 𝒜, Measurable π → HasPolicyCoverage X Y π C P α

/-- Definitional characterization of `Papers.arxiv_2607_02206.HasUniversalPolicyCoverage`. -/
theorem hasUniversalPolicyCoverage_def [MeasurableSpace 𝒳] [MeasurableSpace 𝒜]
    (X : Ω → 𝒳) (Y : Ω → 𝒜 → 𝒴) (C : 𝒳 → 𝒜 → Set 𝒴) (P : Measure Ω) (α : ℝ) :
    HasUniversalPolicyCoverage X Y C P α ↔
      ∀ π : 𝒳 → 𝒜, Measurable π → HasPolicyCoverage X Y π C P α := by
  rfl

/-- Policy-coupled coverage (PCC) distributional ambiguity set $\mathcal{F}(C)$: all probability
measures `P` on `Ω` under which the set-induced policy `piRA u u_max C` achieves policy-induced
coverage at level `1 - α`. -/
@[nolint defsWithUnderscore]
def pccAmbiguitySet [Fintype 𝒜] [Nonempty 𝒜] (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ)
    (X : Ω → 𝒳) (Y : Ω → 𝒜 → 𝒴) (C : 𝒳 → 𝒜 → Set 𝒴) (α : ℝ) : Set (Measure Ω) :=
  {P : Measure Ω | IsProbabilityMeasure P ∧ HasPolicyCoverage X Y (piRA u u_max C) C P α}

/-- Definitional characterization of `Papers.arxiv_2607_02206.pccAmbiguitySet`. -/
@[simp, grind =]
theorem mem_pccAmbiguitySet_iff [Fintype 𝒜] [Nonempty 𝒜] (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ)
    (X : Ω → 𝒳) (Y : Ω → 𝒜 → 𝒴) (C : 𝒳 → 𝒜 → Set 𝒴) (α : ℝ) (P : Measure Ω) :
    P ∈ pccAmbiguitySet u u_max X Y C α ↔
      IsProbabilityMeasure P ∧ HasPolicyCoverage X Y (piRA u u_max C) C P α := by
  rfl

end RiskObjectiveAndCoverage

end Papers.arxiv_2607_02206
