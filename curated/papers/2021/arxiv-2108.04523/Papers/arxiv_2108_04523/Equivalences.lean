module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stavros Tripakis, Karen Rudie,
   "Decentralized Observation of Discrete-Event Systems: At Least One Can Tell",
   arXiv:2108.04523, https://arxiv.org/abs/2108.04523. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Computability.DFA
public import Papers.arxiv_2108_04523.Defs

import Cslib.Computability.Languages.RegularLanguage
import Mathlib.Data.Fintype.Basic

/-!
# Equivalences of OCT and Comparison with Joint Observability

Formalizes Sections 2.2 and 3 of Stavros Tripakis and Karen Rudie,
*Decentralized Observation of Discrete-Event Systems: At Least One Can Tell* (`arXiv:2108.04523`),
using `main.tex`:

## Main results

- `jointlyObservable_iff_joCondition`: Theorem 1 (`thm_JO`, `main.tex:106-114`), necessary and
  sufficient condition for joint observability.
- `not_oct_iff`: Lemma 1 (`lem_negationOCT`, `main.tex:159-167`), characterization of `¬ OCT`.
- `oct_implies_jo`: Theorem 2 (`main.tex:187-189`), `OCT` implies `JointlyObservable`.
- `sepK_jointlyObservable`, `sepK_not_oct`, `jo_not_implies_oct`: Theorem 3
  (`thm_JO_notimply_OCT`, `main.tex:200-226`), separating `JO` from `OCT` using `K = (ab)*` and
  `L = (ab)* b*` over `Σ = {a, b}` with `Σ₁ = {a}` and `Σ₂ = {b}`.
- `canonicalObserver_satisfiesALTOCT`, `altoct_iff_oct`: Theorem 4 (`thm_aloct`,
  `main.tex:271-274`), equivalence of `ALTOCT` and `OCT`.
- `desoct_iff_oct`: Lemma 2 (`lem_DESOCT_OCT`, `main.tex:419-422`), equivalence of `DESOCT`
  and `OCT`.
- `desoct_iff_langoct`, `oct_iff_langoct`: Theorem 5 (`lem_decent_lang_form`,
  `main.tex:503-506`), equivalence of `DESOCT`, `LANGOCT`, and `OCT`.
-/

public section

namespace Papers.arxiv_2108_04523

open scoped Computability

universe u

variable {α : Type u}

/-! ### Theorem 1: Necessary and Sufficient Condition for Joint Observability (`thm_JO`) -/

/-- Theorem 1 (`thm_JO`, `main.tex:106-114`): `K` is jointly observable with respect to `L` and
subalphabets `obs` if and only if no `ρ ∈ K ∩ L` and `ρ' ∈ L \ K` have identical projections
under all `n` observers. -/
theorem jointlyObservable_iff_joCondition {n : ℕ} (obs : Fin n → Set α) (K L : Language α) :
    JointlyObservable obs K L ↔ JOCondition obs K L := by
  rw [jointlyObservable_iff, joCondition_iff]
  constructor
  · rintro ⟨f, hf⟩ ⟨ρ, hρL, ρ', hρ'L, hρK, hρ'LK, hP⟩
    have h1 : f (fun i ↦ proj (obs i) ρ) = 1 := (hf ρ hρL).mp hρK
    have h2 : f (fun i ↦ proj (obs i) ρ') ≠ 1 := fun h ↦ hρ'LK.2 ((hf ρ' hρ'L).mpr h)
    have hfun : (fun i ↦ proj (obs i) ρ) = (fun i ↦ proj (obs i) ρ') := funext hP
    exact h2 (hfun ▸ h1)
  · intro hJO
    classical
    refine ⟨fun v ↦ if ∃ ρ ∈ L, ρ ∈ K ∧ (fun i ↦ proj (obs i) ρ) = v then 1 else 0, ?_⟩
    intro ρ hρL
    dsimp only
    constructor
    · intro hρK
      split_ifs with hEx
      · rfl
      · exact absurd ⟨ρ, hρL, hρK, rfl⟩ hEx
    · intro hEq
      split_ifs at hEq with hEx
      · obtain ⟨ρ₀, hρ₀L, hρ₀K, hP⟩ := hEx
        by_contra hρNotK
        exact hJO ⟨ρ₀, hρ₀L, ρ, hρL, hρ₀K, ⟨hρL, hρNotK⟩, fun i ↦ congrFun hP i⟩
      · exact absurd hEq (by decide)

/-! ### Lemma 1: The Negation of OCT (`lem_negationOCT`) -/

/-- Lemma 1 (`lem_negationOCT`, `main.tex:159-167`): assuming `K ≤ L`, the negation of `OCT` is
equivalent to the disjunction of Equations (2) and (3) (`eqnnegOCTgood` and `eqnnegOCTbad`). -/
theorem not_oct_iff {n : ℕ} (obs : Fin n → Set α) {K L : Language α} (hKL : K ≤ L) :
    ¬ OCT obs K L ↔
      (∃ ρ ∈ K, ∀ i : Fin n, ∃ ρᵢ ∈ L \ K, proj (obs i) ρ = proj (obs i) ρᵢ) ∨
      (∃ ρ ∈ L \ K, ∀ i : Fin n, ∃ ρᵢ ∈ K, proj (obs i) ρ = proj (obs i) ρᵢ) := by
  classical
  rw [oct_iff]
  simp only [canTell_iff]
  push Not
  constructor
  · rintro ⟨ρ, hρL, hAll⟩
    by_cases hρK : ρ ∈ K
    · left
      refine ⟨ρ, hρK, fun i ↦ ?_⟩
      by_contra hNo
      push Not at hNo
      have hContra := hAll i (fun _ ↦ hNo)
      exact hContra.1.2 hρK
    · right
      refine ⟨ρ, ⟨hρL, hρK⟩, fun i ↦ (hAll i (fun hK ↦ absurd hK hρK)).2⟩
  · rintro (⟨ρ, hρK, hAll⟩ | ⟨ρ, hρLK, hAll⟩)
    · refine ⟨ρ, hKL hρK, fun i hGood ↦ ?_⟩
      obtain ⟨ρᵢ, hρᵢ, hP⟩ := hAll i
      exact absurd hP (hGood hρK ρᵢ hρᵢ)
    · exact ⟨ρ, hρLK.1, fun i _ ↦ ⟨hρLK, hAll i⟩⟩

/-! ### Theorem 2: OCT Implies JO (`main.tex:187-189`) -/

/-- Theorem 2 (`main.tex:187-189`): `OCT` implies `JointlyObservable` (proved by contrapositive
via Theorem 1). -/
theorem oct_implies_jo {n : ℕ} (obs : Fin n → Set α) (K L : Language α)
    (hOCT : OCT obs K L) : JointlyObservable obs K L := by
  rw [jointlyObservable_iff_joCondition, joCondition_iff]
  rintro ⟨ρ, hρL, ρ', _, hρK, hρ'LK, hP⟩
  obtain ⟨i, hi⟩ := (oct_iff obs K L).mp hOCT ρ hρL
  exact ((canTell_iff obs K L i ρ).mp hi).1 hρK ⟨ρ', hρ'LK, hP i⟩

/-! ### Theorem 3: JO Does Not Generally Imply OCT (`thm_JO_notimply_OCT`) -/

/-- Two-letter alphabet `Σ = {a, b}` for the JO-vs-OCT separation example (`main.tex:206`). -/
inductive TwoSym : Type
  | a
  | b
  deriving DecidableEq, Repr

/-- Explicit `Fintype` instance on `TwoSym`. -/
instance : Fintype TwoSym where
  elems := {.a, .b}
  complete x := by cases x <;> simp

/-- Subalphabets `Σ₁ = {a}` and `Σ₂ = {b}` for the separation example (`main.tex:206`). -/
def obsSep : Fin 2 → Set TwoSym
  | ⟨0, _⟩ => {TwoSym.a}
  | ⟨1, _⟩ => {TwoSym.b}

/-- Good language `K = (ab)*` of the separation example (`main.tex:207`). -/
def sepK : Language TwoSym :=
  ({[TwoSym.a, TwoSym.b]} : Language TwoSym)∗

/-- Plant language `L = (ab)* b*` of the separation example (`main.tex:207`). -/
def sepL : Language TwoSym :=
  sepK * ({[TwoSym.b]} : Language TwoSym)∗

private theorem proj_a_b_length_of_mem_sepK {u : List TwoSym} (hu : u ∈ sepK) :
    (proj (obsSep 0) u).length = (proj (obsSep 1) u).length := by
  rw [sepK, Language.mem_kstar] at hu
  obtain ⟨S, rfl, hS⟩ := hu
  induction S with
  | nil => simp
  | cons x xs ih =>
    have hx : x = [TwoSym.a, TwoSym.b] := hS x (by simp)
    have hxs : ∀ y ∈ xs, y ∈ ({[TwoSym.a, TwoSym.b]} : Language TwoSym) :=
      fun y hy ↦ hS y (by simp [hy])
    rw [List.flatten_cons, hx, proj_append, proj_append, List.length_append, List.length_append,
      ih hxs]
    have ha0 : TwoSym.a ∈ obsSep 0 := rfl
    have hb0 : TwoSym.b ∉ obsSep 0 := by simp [obsSep]
    have ha1 : TwoSym.a ∉ obsSep 1 := by simp [obsSep]
    have hb1 : TwoSym.b ∈ obsSep 1 := rfl
    rw [proj_cons_of_mem ha0, proj_singleton_of_notMem hb0,
      proj_cons_of_notMem ha1, proj_singleton_of_mem hb1]
    simp

private theorem proj_of_mem_bStar {v : List TwoSym} (hv : v ∈ ({[TwoSym.b]} : Language TwoSym)∗) :
    proj (obsSep 0) v = [] ∧ (proj (obsSep 1) v).length = v.length := by
  rw [Language.mem_kstar] at hv
  obtain ⟨S, rfl, hS⟩ := hv
  induction S with
  | nil => simp
  | cons x xs ih =>
    have hx : x = [TwoSym.b] := hS x (by simp)
    have hxs : ∀ y ∈ xs, y ∈ ({[TwoSym.b]} : Language TwoSym) :=
      fun y hy ↦ hS y (by simp [hy])
    obtain ⟨ih0, ih1⟩ := ih hxs
    have hb0 : TwoSym.b ∉ obsSep 0 := by simp [obsSep]
    have hb1 : TwoSym.b ∈ obsSep 1 := rfl
    rw [List.flatten_cons, hx, proj_append, proj_append, proj_singleton_of_notMem hb0,
      proj_singleton_of_mem hb1, ih0]
    simp [ih1]

/-- `K = (ab)*` is regular. -/
theorem sepK_isRegular : sepK.IsRegular := by
  have hab : ({[TwoSym.a, TwoSym.b]} : Language TwoSym) =
      ({[TwoSym.a]} : Language TwoSym) * ({[TwoSym.b]} : Language TwoSym) := by
    ext w
    simp [Language.mem_mul, eq_comm]
  rw [sepK, hab]
  exact Cslib.Language.IsRegular.kstar
    (Cslib.Language.IsRegular.mul
      (Cslib.Language.IsRegular.char TwoSym.a)
      (Cslib.Language.IsRegular.char TwoSym.b))

/-- `L = (ab)* b*` is regular. -/
theorem sepL_isRegular : sepL.IsRegular :=
  Cslib.Language.IsRegular.mul sepK_isRegular
    (Cslib.Language.IsRegular.kstar (Cslib.Language.IsRegular.char TwoSym.b))

/-- `K = (ab)* ⊆ (ab)* b* = L`. -/
theorem sepK_subset_sepL : sepK ≤ sepL := by
  intro w hw
  have hmem : w ++ [] ∈ sepK * ({[TwoSym.b]} : Language TwoSym)∗ :=
    Language.append_mem_mul hw (Language.nil_mem_kstar _)
  rw [List.append_nil] at hmem
  exact hmem

/-- In the separation example (`main.tex:208-211`), `K = (ab)*` is jointly observable with
respect to `L = (ab)* b*` and projections onto `{a}` and `{b}`. -/
theorem sepK_jointlyObservable : JointlyObservable obsSep sepK sepL := by
  rw [jointlyObservable_iff]
  refine ⟨fun v ↦ if (v 0).length = (v 1).length then 1 else 0, ?_⟩
  intro ρ hρL
  dsimp only
  constructor
  · intro hρK
    split_ifs with hLen
    · rfl
    · exact absurd (proj_a_b_length_of_mem_sepK hρK) hLen
  · intro hEq
    have hLen : (proj (obsSep 0) ρ).length = (proj (obsSep 1) ρ).length := by
      split_ifs at hEq with h
      · exact h
      · exact absurd hEq (by decide)
    rw [sepL, Language.mem_mul] at hρL
    obtain ⟨u, huK, v, hvB, rfl⟩ := hρL
    have huLen := proj_a_b_length_of_mem_sepK huK
    obtain ⟨hv0, hv1⟩ := proj_of_mem_bStar hvB
    rw [proj_append, proj_append, hv0, List.append_nil, List.length_append, huLen, hv1] at hLen
    have hvNil : v = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hvNil, List.append_nil]
    exact huK

/-- In the separation example (`main.tex:221-225`), `OCT` fails as witnessed by `ρ = abb ∈ L \ K`,
`ρ₁ = ab ∈ K`, and `ρ₂ = abab ∈ K`. -/
theorem sepK_not_oct : ¬ OCT obsSep sepK sepL := by
  rw [not_oct_iff obsSep sepK_subset_sepL]
  right
  have hab_mem : [TwoSym.a, TwoSym.b] ∈ sepK := by
    rw [sepK, Language.mem_kstar]
    exact ⟨[[TwoSym.a, TwoSym.b]], rfl, fun y hy ↦ by simpa using hy⟩
  have habab_mem : [TwoSym.a, TwoSym.b, TwoSym.a, TwoSym.b] ∈ sepK := by
    rw [sepK, Language.mem_kstar]
    exact ⟨[[TwoSym.a, TwoSym.b], [TwoSym.a, TwoSym.b]], rfl, fun y hy ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl <;> rfl⟩
  have hb_mem : [TwoSym.b] ∈ ({[TwoSym.b]} : Language TwoSym)∗ := by
    rw [Language.mem_kstar]
    exact ⟨[[TwoSym.b]], rfl, fun y hy ↦ by simpa using hy⟩
  have habb_mem_L : [TwoSym.a, TwoSym.b, TwoSym.b] ∈ sepL := by
    rw [sepL, Language.mem_mul]
    exact ⟨[TwoSym.a, TwoSym.b], hab_mem, [TwoSym.b], hb_mem, rfl⟩
  have ha0 : TwoSym.a ∈ obsSep 0 := rfl
  have hb0 : TwoSym.b ∉ obsSep 0 := by simp [obsSep]
  have ha1 : TwoSym.a ∉ obsSep 1 := by simp [obsSep]
  have hb1 : TwoSym.b ∈ obsSep 1 := rfl
  have hP0_abb : proj (obsSep 0) [TwoSym.a, TwoSym.b, TwoSym.b] = [⟨TwoSym.a, ha0⟩] := by
    rw [proj_cons_of_mem ha0, proj_cons_of_notMem hb0, proj_singleton_of_notMem hb0]
  have hP1_abb : proj (obsSep 1) [TwoSym.a, TwoSym.b, TwoSym.b] =
      [⟨TwoSym.b, hb1⟩, ⟨TwoSym.b, hb1⟩] := by
    rw [proj_cons_of_notMem ha1, proj_cons_of_mem hb1, proj_singleton_of_mem hb1]
  have habb_not_K : [TwoSym.a, TwoSym.b, TwoSym.b] ∉ sepK := by
    intro hK
    have hLen := proj_a_b_length_of_mem_sepK hK
    rw [hP0_abb, hP1_abb] at hLen
    simp only [List.length_cons, List.length_nil] at hLen
    omega
  refine ⟨[TwoSym.a, TwoSym.b, TwoSym.b], ⟨habb_mem_L, habb_not_K⟩, fun i ↦ ?_⟩
  fin_cases i
  · refine ⟨[TwoSym.a, TwoSym.b], hab_mem, ?_⟩
    change proj (obsSep 0) [TwoSym.a, TwoSym.b, TwoSym.b] = proj (obsSep 0) [TwoSym.a, TwoSym.b]
    rw [hP0_abb, proj_cons_of_mem ha0, proj_singleton_of_notMem hb0]
  · refine ⟨[TwoSym.a, TwoSym.b, TwoSym.a, TwoSym.b], habab_mem, ?_⟩
    change proj (obsSep 1) [TwoSym.a, TwoSym.b, TwoSym.b] =
      proj (obsSep 1) [TwoSym.a, TwoSym.b, TwoSym.a, TwoSym.b]
    rw [hP1_abb, proj_cons_of_notMem ha1, proj_cons_of_mem hb1,
      proj_cons_of_notMem ha1, proj_singleton_of_mem hb1]

/-- Theorem 3 (`thm_JO_notimply_OCT`, `main.tex:200-203`): joint observability does not
generally imply `OCT`, even for regular languages `K ⊆ L` over a finite alphabet. -/
theorem jo_not_implies_oct :
    ∃ (α : Type) (_ : Fintype α) (n : ℕ) (obs : Fin n → Set α) (K L : Language α),
      K.IsRegular ∧ L.IsRegular ∧ K ≤ L ∧ JointlyObservable obs K L ∧ ¬ OCT obs K L :=
  ⟨TwoSym, inferInstance, 2, obsSep, sepK, sepL,
    sepK_isRegular, sepL_isRegular, sepK_subset_sepL, sepK_jointlyObservable, sepK_not_oct⟩

/-! ### Theorem 4: Functional Characterization ALTOCT (`thm_aloct`) -/

/-- If `OCT` holds, then the canonical local observer functions from Equation (7)
(`eq_functions_aloct`) satisfy `SatisfiesALTOCT`. -/
theorem canonicalObserver_satisfiesALTOCT {n : ℕ} (obs : Fin n → Set α)
    {K L : Language α} (hOCT : OCT obs K L) :
    SatisfiesALTOCT obs K L (canonicalObserver obs K L) := by
  rw [satisfiesALTOCT_iff]
  constructor
  · intro ρ hρL
    obtain ⟨i, hi⟩ := (oct_iff obs K L).mp hOCT ρ hρL
    obtain ⟨hGood, hBad⟩ := (canTell_iff obs K L i ρ).mp hi
    refine ⟨i, fun hρK ↦ ?_, fun hρLK ↦ ?_⟩
    · rw [canonicalObserver_eq_Y_iff]
      refine ⟨(mem_projLang_iff).mpr ⟨ρ, hρK, rfl⟩, fun hEx ↦ ?_⟩
      obtain ⟨ρ', hρ'LK, hP⟩ := (mem_projLang_iff).mp hEx
      exact hGood hρK ⟨ρ', hρ'LK, hP.symm⟩
    · rw [canonicalObserver_eq_N_iff]
      refine ⟨(mem_projLang_iff).mpr ⟨ρ, hρLK, rfl⟩, fun hEx ↦ ?_⟩
      obtain ⟨ρ', hρ'K, hP⟩ := (mem_projLang_iff).mp hEx
      exact hBad hρLK ⟨ρ', hρ'K, hP.symm⟩
  · intro ρ hρL i
    constructor
    · intro hY
      obtain ⟨_, hNoLK⟩ := (canonicalObserver_eq_Y_iff obs K L i (proj (obs i) ρ)).mp hY
      by_contra hNotK
      exact hNoLK ((mem_projLang_iff).mpr ⟨ρ, ⟨hρL, hNotK⟩, rfl⟩)
    · intro hN
      obtain ⟨_, hNoK⟩ := (canonicalObserver_eq_N_iff obs K L i (proj (obs i) ρ)).mp hN
      refine ⟨hρL, fun hK ↦ hNoK ((mem_projLang_iff).mpr ⟨ρ, hK, rfl⟩)⟩

/-- Theorem 4 (`thm_aloct`, `main.tex:271-274`): assuming `K ≤ L`, the `ALTOCT` condition is
equivalent to the `OCT` condition. -/
theorem altoct_iff_oct {n : ℕ} (obs : Fin n → Set α) {K L : Language α} (hKL : K ≤ L) :
    ALTOCT obs K L ↔ OCT obs K L := by
  constructor
  · intro hALT
    obtain ⟨f, hf⟩ := (altoct_iff obs K L).mp hALT
    obtain ⟨hf1, hf2⟩ := (satisfiesALTOCT_iff obs K L f).mp hf
    rw [oct_iff]
    intro ρ hρL
    obtain ⟨i, hiK, hiLK⟩ := hf1 ρ hρL
    refine ⟨i, (canTell_iff obs K L i ρ).mpr ⟨fun hρK ↦ ?_, fun hρLK ↦ ?_⟩⟩
    · rintro ⟨ρ', hρ'LK, hP⟩
      have hY : f i (proj (obs i) ρ') = .Y := hP ▸ hiK hρK
      exact hρ'LK.2 ((hf2 ρ' hρ'LK.1 i).1 hY)
    · rintro ⟨ρ', hρ'K, hP⟩
      have hN : f i (proj (obs i) ρ') = .N := hP ▸ hiLK hρLK
      exact ((hf2 ρ' (hKL hρ'K) i).2 hN).2 hρ'K
  · intro hOCT
    exact (altoct_iff obs K L).mpr
      ⟨canonicalObserver obs K L, canonicalObserver_satisfiesALTOCT obs hOCT⟩

/-! ### Lemma 2 & Theorem 5: DESOCT and LANGOCT Equivalences -/

/-- Lemma 2 (`lem_DESOCT_OCT`, `main.tex:419-422`): assuming `K ≤ L`, the `DESOCT` condition is
equivalent to the `OCT` condition. -/
theorem desoct_iff_oct {n : ℕ} (obs : Fin n → Set α) {K L : Language α} (hKL : K ≤ L) :
    DESOCT obs K L ↔ OCT obs K L := by
  classical
  rw [← not_iff_not, not_oct_iff obs hKL, desoct_iff]
  push Not
  constructor
  · rintro ⟨s, t, hP, hFail⟩
    by_cases h1 : (∀ i : Fin n, t i ∈ K) ∧ s ∈ L → s ∈ K
    · obtain ⟨⟨htLK, _⟩, hsK⟩ := hFail h1
      exact Or.inl ⟨s, hsK, fun i ↦ ⟨t i, htLK i, hP i⟩⟩
    · push Not at h1
      obtain ⟨⟨htK, hsL⟩, hsNotK⟩ := h1
      exact Or.inr ⟨s, ⟨hsL, hsNotK⟩, fun i ↦ ⟨t i, htK i, hP i⟩⟩
  · rintro (⟨s, hsK, hAll⟩ | ⟨s, hsLK, hAll⟩)
    · choose t htLK hP using hAll
      exact ⟨s, t, hP, fun _ ↦ ⟨⟨htLK, hKL hsK⟩, hsK⟩⟩
    · choose t htK hP using hAll
      exact ⟨s, t, hP, fun h1 ↦ absurd (h1 ⟨htK, hsLK.1⟩) hsLK.2⟩

/-- Theorem 5 (`lem_decent_lang_form`, `main.tex:503-506`): the `DESOCT` condition is
equivalent to the `LANGOCT` condition. -/
theorem desoct_iff_langoct {n : ℕ} (obs : Fin n → Set α) (K L : Language α) :
    DESOCT obs K L ↔ LANGOCT obs K L := by
  rw [desoct_iff, langoct_iff]
  constructor
  · intro hDES
    constructor
    · rintro s ⟨hsInter, hsL⟩
      have hAll : ∀ i : Fin n, ∃ sᵢ ∈ K, proj (obs i) sᵢ = proj (obs i) s := by
        intro i
        have hi : s ∈ invProjLang (obs i) (projLang (obs i) K) := Set.mem_iInter.mp hsInter i
        exact (mem_invProjLang_projLang_iff).mp hi
      choose t htK hP using hAll
      exact (hDES s t (fun i ↦ (hP i).symm)).1 ⟨htK, hsL⟩
    · rintro s ⟨hsInter, hsL⟩
      have hAll : ∀ i : Fin n, ∃ sᵢ ∈ L \ K, proj (obs i) sᵢ = proj (obs i) s := by
        intro i
        have hi : s ∈ invProjLang (obs i) (projLang (obs i) (L \ K)) :=
          Set.mem_iInter.mp hsInter i
        exact (mem_invProjLang_projLang_iff).mp hi
      choose t htLK hP using hAll
      exact ⟨hsL, (hDES s t (fun i ↦ (hP i).symm)).2 ⟨htLK, hsL⟩⟩
  · rintro ⟨hSubK, hSubLK⟩ s t hP
    constructor
    · rintro ⟨htK, hsL⟩
      refine hSubK ⟨Set.mem_iInter.mpr fun i ↦ ?_, hsL⟩
      exact (mem_invProjLang_projLang_iff).mpr ⟨t i, htK i, (hP i).symm⟩
    · rintro ⟨htLK, hsL⟩
      have hsLK : s ∈ L \ K := hSubLK ⟨Set.mem_iInter.mpr fun i ↦
        (mem_invProjLang_projLang_iff).mpr ⟨t i, htLK i, (hP i).symm⟩, hsL⟩
      exact hsLK.2

/-- Combined equivalence of `OCT` and `LANGOCT` (Lemma 2 + Theorem 5) assuming `K ≤ L`. -/
theorem oct_iff_langoct {n : ℕ} (obs : Fin n → Set α) {K L : Language α} (hKL : K ≤ L) :
    OCT obs K L ↔ LANGOCT obs K L :=
  (desoct_iff_oct obs hKL).symm.trans (desoct_iff_langoct obs K L)

end Papers.arxiv_2108_04523
