module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingyi Zheng, Ying Jin, "Online Selective
   Conformal Prediction with Asymmetric Rules: A Permutation Test Approach", arXiv:2602.10018
   (v1), https://arxiv.org/abs/2602.10018v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_10018.FullOrbit
public import Papers.arxiv_2602_10018.MonteCarlo

/-!
# General Finite-Index PEMI Operators and True-Label Reductions

Defines the core PEMI label-imputation and permutation operators (`replaceAt`, `pemiPermute`),
full-group and Monte Carlo reference sets (`pemiRefFull`, `pemiRefOpt`), deterministic and
randomized PEMI $p$-values (`pemiPValueFull`, `pemiRandPValueFull`, `pemiPValueMC`,
`pemiRandPValueMC`), and the true-label identity bridges to `selOrbit*` and `selMC*`.

## Main declarations

- `Papers.arxiv_2602_10018.replaceAt`, `Papers.arxiv_2602_10018.pemiPermute`
- `Papers.arxiv_2602_10018.pemiRefFull`, `Papers.arxiv_2602_10018.pemiRefOpt`
- `Papers.arxiv_2602_10018.pemiPValueFull`, `Papers.arxiv_2602_10018.pemiRandPValueFull`
- `Papers.arxiv_2602_10018.pemiPValueMC`, `Papers.arxiv_2602_10018.pemiRandPValueMC`
- `Papers.arxiv_2602_10018.pemiDetSetFull`, `Papers.arxiv_2602_10018.pemiRandSetFull`
- `Papers.arxiv_2602_10018.pemiDetSetMC`, `Papers.arxiv_2602_10018.pemiRandSetMC`
- `Papers.arxiv_2602_10018.pemiPValueFull_true_label`
- `Papers.arxiv_2602_10018.pemiRandPValueFull_true_label`
- `Papers.arxiv_2602_10018.pemiPValueMC_true_label`
- `Papers.arxiv_2602_10018.pemiRandPValueMC_true_label`
- `Papers.arxiv_2602_10018.obsPrefix`, `Papers.arxiv_2602_10018.map_obsPrefix_eq_prefixLaw`

## Source correspondence

Formalizes the finite-index PEMI operators from Section 2.2 (`method.tex`) of `arXiv:2602.10018v1`
(`eq:permuted_data_t`, `eq:full_ref_set`, `eq: deter interval`, `eq: rand randomized pvalue`).

## Formalization Notes

None in this module; statement discrepancies in downstream sections are documented in
`README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_10018

open ProbabilityTheory

section PEMICore

variable {𝒳 𝒴 ι : Type*} [DecidableEq ι]

/-- Replace the label at test index `i₀` with candidate value `y : 𝒴`. -/
def replaceAt (i₀ : ι) (z : ι → 𝒳 × 𝒴) (y : 𝒴) : ι → 𝒳 × 𝒴 :=
  Function.update z i₀ ((z i₀).1, y)

/-- Definitional equation for `replaceAt`. -/
theorem replaceAt_def (i₀ : ι) (z : ι → 𝒳 × 𝒴) (y : 𝒴) :
    replaceAt i₀ z y = Function.update z i₀ ((z i₀).1, y) := by
  rfl

@[simp]
theorem replaceAt_self (i₀ : ι) (z : ι → 𝒳 × 𝒴) (y : 𝒴) :
    replaceAt i₀ z y i₀ = ((z i₀).1, y) := by
  simp [replaceAt_def]

@[simp]
theorem replaceAt_of_ne (i₀ : ι) (z : ι → 𝒳 × 𝒴) (y : 𝒴) {j : ι} (hj : j ≠ i₀) :
    replaceAt i₀ z y j = z j := by
  simp [replaceAt_def, hj]

@[simp]
theorem replaceAt_fst (i₀ : ι) (z : ι → 𝒳 × 𝒴) (y : 𝒴) (j : ι) :
    (replaceAt i₀ z y j).1 = (z j).1 := by
  by_cases hj : j = i₀
  · subst hj; simp
  · simp [hj]

@[simp]
theorem replaceAt_snd_at (i₀ : ι) (z : ι → 𝒳 × 𝒴) :
    replaceAt i₀ z (z i₀).2 = z := by
  funext j
  by_cases hj : j = i₀
  · subst hj; simp
  · simp [hj]

/-- Impute `y` at slot `i₀` and permute the sequence by `π : Equiv.Perm ι` (`D_{π,t}^y`). -/
def pemiPermute (i₀ : ι) (z : ι → 𝒳 × 𝒴) (y : 𝒴) (π : Equiv.Perm ι) : ι → 𝒳 × 𝒴 :=
  fun j ↦ replaceAt i₀ z y (π j)

/-- Definitional equation for `pemiPermute`. -/
theorem pemiPermute_def (i₀ : ι) (z : ι → 𝒳 × 𝒴) (y : 𝒴) (π : Equiv.Perm ι) :
    pemiPermute i₀ z y π = fun j ↦ replaceAt i₀ z y (π j) := by
  rfl

@[simp]
theorem pemiPermute_apply (i₀ : ι) (z : ι → 𝒳 × 𝒴) (y : 𝒴) (π : Equiv.Perm ι) (j : ι) :
    pemiPermute i₀ z y π j = replaceAt i₀ z y (π j) := by
  rfl

@[simp]
theorem pemiPermute_true_label (i₀ : ι) (z : ι → 𝒳 × 𝒴) (π : Equiv.Perm ι) :
    pemiPermute i₀ z (z i₀).2 π = DomMulAct.mk π • z := by
  rw [pemiPermute_def, replaceAt_snd_at]
  ext j <;> simp [DomMulAct.smul_apply]

@[simp]
theorem pemiPermute_one (i₀ : ι) (z : ι → 𝒳 × 𝒴) (y : 𝒴) :
    pemiPermute i₀ z y 1 = replaceAt i₀ z y := by
  ext j <;> simp

/-- Full-group PEMI reference set
`{π : Equiv.Perm ι | π = 1 ∨ sel (pemiPermute i₀ z y π) = true}`. -/
noncomputable def pemiRefFull [Fintype ι] (sel : (ι → 𝒳 × 𝒴) → Bool) (i₀ : ι)
    (z : ι → 𝒳 × 𝒴) (y : 𝒴) : Finset (Equiv.Perm ι) := by
  classical exact Finset.univ.filter fun π : Equiv.Perm ι ↦
    π = 1 ∨ sel (pemiPermute i₀ z y π) = true

/-- Monte Carlo PEMI reference multiset indexed over `Option (Fin M)`, where `none` represents
the identity permutation `π₀ = 1`. -/
noncomputable def pemiRefOpt {M : ℕ} (sel : (ι → 𝒳 × 𝒴) → Bool) (i₀ : ι) (z : ι → 𝒳 × 𝒴)
    (y : 𝒴) (πs : Fin M → Equiv.Perm ι) : Finset (Option (Fin M)) := by
  classical exact Finset.univ.filter fun o : Option (Fin M) ↦
    o = none ∨ sel (pemiPermute i₀ z y (optPermAct πs o)) = true

/-- Membership characterization for `pemiRefFull`. -/
theorem mem_pemiRefFull_iff [Fintype ι] (sel : (ι → 𝒳 × 𝒴) → Bool) (i₀ : ι)
    (z : ι → 𝒳 × 𝒴) (y : 𝒴) (π : Equiv.Perm ι) :
    π ∈ pemiRefFull sel i₀ z y ↔ π = 1 ∨ sel (pemiPermute i₀ z y π) = true := by
  classical simp [pemiRefFull]

/-- Membership characterization for `pemiRefOpt`. -/
theorem mem_pemiRefOpt_iff {M : ℕ} (sel : (ι → 𝒳 × 𝒴) → Bool) (i₀ : ι) (z : ι → 𝒳 × 𝒴)
    (y : 𝒴) (πs : Fin M → Equiv.Perm ι) (o : Option (Fin M)) :
    o ∈ pemiRefOpt sel i₀ z y πs ↔
      o = none ∨ sel (pemiPermute i₀ z y (optPermAct πs o)) = true := by
  classical simp [pemiRefOpt]

@[simp]
theorem one_mem_pemiRefFull [Fintype ι] (sel : (ι → 𝒳 × 𝒴) → Bool) (i₀ : ι)
    (z : ι → 𝒳 × 𝒴) (y : 𝒴) :
    (1 : Equiv.Perm ι) ∈ pemiRefFull sel i₀ z y := by
  rw [mem_pemiRefFull_iff]; exact Or.inl rfl

@[simp]
theorem none_mem_pemiRefOpt {M : ℕ} (sel : (ι → 𝒳 × 𝒴) → Bool) (i₀ : ι) (z : ι → 𝒳 × 𝒴)
    (y : 𝒴) (πs : Fin M → Equiv.Perm ι) :
    (none : Option (Fin M)) ∈ pemiRefOpt sel i₀ z y πs := by
  rw [mem_pemiRefOpt_iff]; exact Or.inl rfl

/-- Deterministic full-permutation PEMI $p$-value. -/
noncomputable def pemiPValueFull [Fintype ι] (sel : (ι → 𝒳 × 𝒴) → Bool)
    (V : (ι → 𝒳 × 𝒴) → ℝ) (i₀ : ι) (z : ι → 𝒳 × 𝒴) (y : 𝒴) : ℝ := by
  classical
  let R := pemiRefFull sel i₀ z y
  exact ((R.filter fun π ↦ V (pemiPermute i₀ z y 1) ≤ V (pemiPermute i₀ z y π)).card : ℝ) /
    (R.card : ℝ)

/-- Randomized full-permutation PEMI $p$-value. -/
noncomputable def pemiRandPValueFull [Fintype ι] (sel : (ι → 𝒳 × 𝒴) → Bool)
    (V : (ι → 𝒳 × 𝒴) → ℝ) (i₀ : ι) (z : ι → 𝒳 × 𝒴) (y : 𝒴) (u : ℝ) : ℝ := by
  classical
  let R := pemiRefFull sel i₀ z y
  exact (((R.filter fun π ↦ V (pemiPermute i₀ z y 1) < V (pemiPermute i₀ z y π)).card : ℝ) +
    u * ((R.filter fun π ↦
      V (pemiPermute i₀ z y π) = V (pemiPermute i₀ z y 1)).card : ℝ)) /
    (R.card : ℝ)

/-- Deterministic Monte Carlo PEMI $p$-value over `Option (Fin M)`. -/
noncomputable def pemiPValueMC {M : ℕ} (sel : (ι → 𝒳 × 𝒴) → Bool) (V : (ι → 𝒳 × 𝒴) → ℝ)
    (i₀ : ι) (z : ι → 𝒳 × 𝒴) (y : 𝒴) (πs : Fin M → Equiv.Perm ι) : ℝ := by
  classical
  let R := pemiRefOpt sel i₀ z y πs
  exact ((R.filter fun o ↦
      V (pemiPermute i₀ z y 1) ≤ V (pemiPermute i₀ z y (optPermAct πs o))).card : ℝ) /
    (R.card : ℝ)

/-- Randomized Monte Carlo PEMI $p$-value over `Option (Fin M)`. -/
noncomputable def pemiRandPValueMC {M : ℕ} (sel : (ι → 𝒳 × 𝒴) → Bool) (V : (ι → 𝒳 × 𝒴) → ℝ)
    (i₀ : ι) (z : ι → 𝒳 × 𝒴) (y : 𝒴) (πs : Fin M → Equiv.Perm ι) (u : ℝ) : ℝ := by
  classical
  let R := pemiRefOpt sel i₀ z y πs
  exact (((R.filter fun o ↦
      V (pemiPermute i₀ z y 1) < V (pemiPermute i₀ z y (optPermAct πs o))).card : ℝ) +
    u * ((R.filter fun o ↦
      V (pemiPermute i₀ z y (optPermAct πs o)) = V (pemiPermute i₀ z y 1)).card : ℝ)) /
    (R.card : ℝ)

/-- Definitional equation for `pemiPValueFull`. -/
theorem pemiPValueFull_def [Fintype ι] (sel : (ι → 𝒳 × 𝒴) → Bool) (V : (ι → 𝒳 × 𝒴) → ℝ)
    (i₀ : ι) (z : ι → 𝒳 × 𝒴) (y : 𝒴) :
    pemiPValueFull sel V i₀ z y = (by classical
      let R := pemiRefFull sel i₀ z y
      exact ((R.filter fun π ↦
        V (pemiPermute i₀ z y 1) ≤ V (pemiPermute i₀ z y π)).card : ℝ) / (R.card : ℝ)) := by
  rfl

/-- Definitional equation for `pemiRandPValueFull`. -/
theorem pemiRandPValueFull_def [Fintype ι] (sel : (ι → 𝒳 × 𝒴) → Bool) (V : (ι → 𝒳 × 𝒴) → ℝ)
    (i₀ : ι) (z : ι → 𝒳 × 𝒴) (y : 𝒴) (u : ℝ) :
    pemiRandPValueFull sel V i₀ z y u = (by classical
      let R := pemiRefFull sel i₀ z y
      exact (((R.filter fun π ↦ V (pemiPermute i₀ z y 1) < V (pemiPermute i₀ z y π)).card : ℝ) +
        u * ((R.filter fun π ↦
          V (pemiPermute i₀ z y π) = V (pemiPermute i₀ z y 1)).card : ℝ)) /
        (R.card : ℝ)) := by
  rfl

/-- Definitional equation for `pemiPValueMC`. -/
theorem pemiPValueMC_def {M : ℕ} (sel : (ι → 𝒳 × 𝒴) → Bool) (V : (ι → 𝒳 × 𝒴) → ℝ)
    (i₀ : ι) (z : ι → 𝒳 × 𝒴) (y : 𝒴) (πs : Fin M → Equiv.Perm ι) :
    pemiPValueMC sel V i₀ z y πs = (by classical
      let R := pemiRefOpt sel i₀ z y πs
      exact ((R.filter fun o ↦
          V (pemiPermute i₀ z y 1) ≤ V (pemiPermute i₀ z y (optPermAct πs o))).card : ℝ) /
        (R.card : ℝ)) := by
  rfl

/-- Definitional equation for `pemiRandPValueMC`. -/
theorem pemiRandPValueMC_def {M : ℕ} (sel : (ι → 𝒳 × 𝒴) → Bool) (V : (ι → 𝒳 × 𝒴) → ℝ)
    (i₀ : ι) (z : ι → 𝒳 × 𝒴) (y : 𝒴) (πs : Fin M → Equiv.Perm ι) (u : ℝ) :
    pemiRandPValueMC sel V i₀ z y πs u = (by classical
      let R := pemiRefOpt sel i₀ z y πs
      exact (((R.filter fun o ↦
          V (pemiPermute i₀ z y 1) < V (pemiPermute i₀ z y (optPermAct πs o))).card : ℝ) +
        u * ((R.filter fun o ↦
          V (pemiPermute i₀ z y (optPermAct πs o)) = V (pemiPermute i₀ z y 1)).card : ℝ)) /
        (R.card : ℝ)) := by
  rfl

omit [DecidableEq ι] in
private lemma domMulAct_mk_eq_one (π : Equiv.Perm ι) : DomMulAct.mk π = 1 ↔ π = 1 :=
  ⟨fun h ↦ by simpa using congrArg DomMulAct.mk.symm h, fun h ↦ by simp [h]⟩

@[simp]
theorem pemiPValueFull_true_label [Fintype ι] (sel : (ι → 𝒳 × 𝒴) → Bool)
    (V : (ι → 𝒳 × 𝒴) → ℝ) (i₀ : ι) (z : ι → 𝒳 × 𝒴) :
    pemiPValueFull sel V i₀ z (z i₀).2 =
      selOrbitPValue (DomMulAct (Equiv.Perm ι)) sel V z := by
  classical
  rw [pemiPValueFull_def, selOrbitPValue_def, selOrbitGeCount_def, selOrbitRefCard_def]
  dsimp only
  have hR : (pemiRefFull sel i₀ z (z i₀).2).card =
      (Finset.univ.filter fun g : DomMulAct (Equiv.Perm ι) ↦
        g = 1 ∨ sel (g • z) = true).card := by
    refine Finset.card_equiv DomMulAct.mk fun π ↦ ?_
    simp [mem_pemiRefFull_iff, domMulAct_mk_eq_one]
  have hG : ((pemiRefFull sel i₀ z (z i₀).2).filter fun π ↦
        V (pemiPermute i₀ z (z i₀).2 1) ≤ V (pemiPermute i₀ z (z i₀).2 π)).card =
      (Finset.univ.filter fun g : DomMulAct (Equiv.Perm ι) ↦
        (g = 1 ∨ sel (g • z) = true) ∧ V z ≤ V (g • z)).card := by
    refine Finset.card_equiv DomMulAct.mk fun π ↦ ?_
    simp [mem_pemiRefFull_iff, domMulAct_mk_eq_one]
  rw [hR, hG]

@[simp]
theorem pemiRandPValueFull_true_label [Fintype ι] (sel : (ι → 𝒳 × 𝒴) → Bool)
    (V : (ι → 𝒳 × 𝒴) → ℝ) (i₀ : ι) (z : ι → 𝒳 × 𝒴) (u : ℝ) :
    pemiRandPValueFull sel V i₀ z (z i₀).2 u =
      selOrbitRandPValue (DomMulAct (Equiv.Perm ι)) sel V z u := by
  classical
  rw [pemiRandPValueFull_def, selOrbitRandPValue_def, selOrbitGtCount_def, selOrbitEqCount_def,
    selOrbitRefCard_def]
  dsimp only
  have hR : (pemiRefFull sel i₀ z (z i₀).2).card =
      (Finset.univ.filter fun g : DomMulAct (Equiv.Perm ι) ↦
        g = 1 ∨ sel (g • z) = true).card := by
    refine Finset.card_equiv DomMulAct.mk fun π ↦ ?_
    simp [mem_pemiRefFull_iff, domMulAct_mk_eq_one]
  have hGt : ((pemiRefFull sel i₀ z (z i₀).2).filter fun π ↦
        V (pemiPermute i₀ z (z i₀).2 1) < V (pemiPermute i₀ z (z i₀).2 π)).card =
      (Finset.univ.filter fun g : DomMulAct (Equiv.Perm ι) ↦
        (g = 1 ∨ sel (g • z) = true) ∧ V z < V (g • z)).card := by
    refine Finset.card_equiv DomMulAct.mk fun π ↦ ?_
    simp [mem_pemiRefFull_iff, domMulAct_mk_eq_one]
  have hEq : ((pemiRefFull sel i₀ z (z i₀).2).filter fun π ↦
        V (pemiPermute i₀ z (z i₀).2 π) = V (pemiPermute i₀ z (z i₀).2 1)).card =
      (Finset.univ.filter fun g : DomMulAct (Equiv.Perm ι) ↦
        (g = 1 ∨ sel (g • z) = true) ∧ V (g • z) = V z).card := by
    refine Finset.card_equiv DomMulAct.mk fun π ↦ ?_
    simp [mem_pemiRefFull_iff, domMulAct_mk_eq_one]
  rw [hR, hGt, hEq]

@[simp]
theorem pemiPValueMC_true_label {M : ℕ} (sel : (ι → 𝒳 × 𝒴) → Bool) (V : (ι → 𝒳 × 𝒴) → ℝ)
    (i₀ : ι) (z : ι → 𝒳 × 𝒴) (πs : Fin M → Equiv.Perm ι) :
    pemiPValueMC sel V i₀ z (z i₀).2 πs =
      selMCPValue sel V z (fun m ↦ DomMulAct.mk (πs m)) := by
  classical
  rw [pemiPValueMC_def, selMCPValue_def, selMCRefCard_def, selMCGeCount_def]
  dsimp only
  have hR : (pemiRefOpt sel i₀ z (z i₀).2 πs).card =
      1 + (Finset.univ.filter fun m : Fin M ↦ sel (DomMulAct.mk (πs m) • z) = true).card := by
    have hsplit : pemiRefOpt sel i₀ z (z i₀).2 πs =
        insert none ((Finset.univ.filter fun m : Fin M ↦
          sel (DomMulAct.mk (πs m) • z) = true).map ⟨some, Option.some_injective _⟩) := by
      ext (_ | m) <;> simp [mem_pemiRefOpt_iff]
    rw [hsplit, Finset.card_insert_of_notMem (by simp), Finset.card_map, add_comm]
  have hGe : ((pemiRefOpt sel i₀ z (z i₀).2 πs).filter fun o ↦
        V (pemiPermute i₀ z (z i₀).2 1) ≤ V (pemiPermute i₀ z (z i₀).2 (optPermAct πs o))).card =
      (if V z ≤ V ((1 : DomMulAct (Equiv.Perm ι)) • z) then 1 else 0) +
        (Finset.univ.filter fun m : Fin M ↦
          sel (DomMulAct.mk (πs m) • z) = true ∧ V z ≤ V (DomMulAct.mk (πs m) • z)).card := by
    have hsplit : (pemiRefOpt sel i₀ z (z i₀).2 πs).filter (fun o ↦
          V (pemiPermute i₀ z (z i₀).2 1) ≤ V (pemiPermute i₀ z (z i₀).2 (optPermAct πs o))) =
        insert none ((Finset.univ.filter fun m : Fin M ↦
          sel (DomMulAct.mk (πs m) • z) = true ∧
          V z ≤ V (DomMulAct.mk (πs m) • z)).map ⟨some, Option.some_injective _⟩) := by
      ext (_ | m) <;> simp [mem_pemiRefOpt_iff]
    have hle1 : V z ≤ V ((1 : DomMulAct (Equiv.Perm ι)) • z) := by simp
    simp only [hle1, ↓reduceIte]
    rw [hsplit, Finset.card_insert_of_notMem (by simp), Finset.card_map, add_comm]
  rw [hR, hGe]

@[simp]
theorem pemiRandPValueMC_true_label {M : ℕ} (sel : (ι → 𝒳 × 𝒴) → Bool) (V : (ι → 𝒳 × 𝒴) → ℝ)
    (i₀ : ι) (z : ι → 𝒳 × 𝒴) (πs : Fin M → Equiv.Perm ι) (u : ℝ) :
    pemiRandPValueMC sel V i₀ z (z i₀).2 πs u =
      selMCRandPValue sel V z (fun m ↦ DomMulAct.mk (πs m)) u := by
  classical
  rw [pemiRandPValueMC_def, selMCRandPValue_def, selMCRefCard_def, selMCGtCount_def,
    selMCEqCount_def]
  dsimp only
  have hR : (pemiRefOpt sel i₀ z (z i₀).2 πs).card =
      1 + (Finset.univ.filter fun m : Fin M ↦ sel (DomMulAct.mk (πs m) • z) = true).card := by
    have hsplit : pemiRefOpt sel i₀ z (z i₀).2 πs =
        insert none ((Finset.univ.filter fun m : Fin M ↦
          sel (DomMulAct.mk (πs m) • z) = true).map ⟨some, Option.some_injective _⟩) := by
      ext (_ | m) <;> simp [mem_pemiRefOpt_iff]
    rw [hsplit, Finset.card_insert_of_notMem (by simp), Finset.card_map, add_comm]
  have hGt : ((pemiRefOpt sel i₀ z (z i₀).2 πs).filter fun o ↦
        V (pemiPermute i₀ z (z i₀).2 1) < V (pemiPermute i₀ z (z i₀).2 (optPermAct πs o))).card =
      (Finset.univ.filter fun m : Fin M ↦
          sel (DomMulAct.mk (πs m) • z) = true ∧ V z < V (DomMulAct.mk (πs m) • z)).card := by
    have hsplit : (pemiRefOpt sel i₀ z (z i₀).2 πs).filter (fun o ↦
          V (pemiPermute i₀ z (z i₀).2 1) < V (pemiPermute i₀ z (z i₀).2 (optPermAct πs o))) =
        (Finset.univ.filter fun m : Fin M ↦
          sel (DomMulAct.mk (πs m) • z) = true ∧
          V z < V (DomMulAct.mk (πs m) • z)).map ⟨some, Option.some_injective _⟩ := by
      ext (_ | m) <;> simp [mem_pemiRefOpt_iff]
    rw [hsplit, Finset.card_map]
  have hEq : ((pemiRefOpt sel i₀ z (z i₀).2 πs).filter fun o ↦
        V (pemiPermute i₀ z (z i₀).2 (optPermAct πs o)) = V (pemiPermute i₀ z (z i₀).2 1)).card =
      1 + (Finset.univ.filter fun m : Fin M ↦
          sel (DomMulAct.mk (πs m) • z) = true ∧ V (DomMulAct.mk (πs m) • z) = V z).card := by
    have hsplit : (pemiRefOpt sel i₀ z (z i₀).2 πs).filter (fun o ↦
          V (pemiPermute i₀ z (z i₀).2 (optPermAct πs o)) = V (pemiPermute i₀ z (z i₀).2 1)) =
        insert none ((Finset.univ.filter fun m : Fin M ↦
          sel (DomMulAct.mk (πs m) • z) = true ∧
          V (DomMulAct.mk (πs m) • z) = V z).map ⟨some, Option.some_injective _⟩) := by
      ext (_ | m) <;> simp [mem_pemiRefOpt_iff]
    rw [hsplit, Finset.card_insert_of_notMem (by simp), Finset.card_map, add_comm]
  rw [hR, hGt, hEq]

/-- Deterministic full-permutation PEMI prediction set `{y : 𝒴 | α < pemiPValueFull ... y}`. -/
noncomputable def pemiDetSetFull [Fintype ι] (sel : (ι → 𝒳 × 𝒴) → Bool)
    (V : (ι → 𝒳 × 𝒴) → ℝ) (i₀ : ι) (z : ι → 𝒳 × 𝒴) (α : ℝ) : Set 𝒴 :=
  {y : 𝒴 | α < pemiPValueFull sel V i₀ z y}

/-- Randomized full-permutation PEMI prediction set. -/
noncomputable def pemiRandSetFull [Fintype ι] (sel : (ι → 𝒳 × 𝒴) → Bool)
    (V : (ι → 𝒳 × 𝒴) → ℝ) (i₀ : ι) (z : ι → 𝒳 × 𝒴) (u α : ℝ) : Set 𝒴 :=
  {y : 𝒴 | α < pemiRandPValueFull sel V i₀ z y u}

/-- Deterministic Monte Carlo PEMI prediction set `{y : 𝒴 | α < pemiPValueMC ... y πs}`. -/
noncomputable def pemiDetSetMC {M : ℕ} (sel : (ι → 𝒳 × 𝒴) → Bool)
    (V : (ι → 𝒳 × 𝒴) → ℝ) (i₀ : ι) (z : ι → 𝒳 × 𝒴)
    (πs : Fin M → Equiv.Perm ι) (α : ℝ) : Set 𝒴 :=
  {y : 𝒴 | α < pemiPValueMC sel V i₀ z y πs}

/-- Randomized Monte Carlo PEMI prediction set. -/
noncomputable def pemiRandSetMC {M : ℕ} (sel : (ι → 𝒳 × 𝒴) → Bool)
    (V : (ι → 𝒳 × 𝒴) → ℝ) (i₀ : ι) (z : ι → 𝒳 × 𝒴)
    (πs : Fin M → Equiv.Perm ι) (u α : ℝ) : Set 𝒴 :=
  {y : 𝒴 | α < pemiRandPValueMC sel V i₀ z y πs u}

/-- Definitional equation for `pemiDetSetFull`. -/
theorem pemiDetSetFull_def [Fintype ι] (sel : (ι → 𝒳 × 𝒴) → Bool)
    (V : (ι → 𝒳 × 𝒴) → ℝ) (i₀ : ι) (z : ι → 𝒳 × 𝒴) (α : ℝ) :
    pemiDetSetFull sel V i₀ z α = {y : 𝒴 | α < pemiPValueFull sel V i₀ z y} := by
  rfl

/-- Definitional equation for `pemiRandSetFull`. -/
theorem pemiRandSetFull_def [Fintype ι] (sel : (ι → 𝒳 × 𝒴) → Bool)
    (V : (ι → 𝒳 × 𝒴) → ℝ) (i₀ : ι) (z : ι → 𝒳 × 𝒴) (u α : ℝ) :
    pemiRandSetFull sel V i₀ z u α = {y : 𝒴 | α < pemiRandPValueFull sel V i₀ z y u} := by
  rfl

/-- Definitional equation for `pemiDetSetMC`. -/
theorem pemiDetSetMC_def {M : ℕ} (sel : (ι → 𝒳 × 𝒴) → Bool)
    (V : (ι → 𝒳 × 𝒴) → ℝ) (i₀ : ι) (z : ι → 𝒳 × 𝒴)
    (πs : Fin M → Equiv.Perm ι) (α : ℝ) :
    pemiDetSetMC sel V i₀ z πs α = {y : 𝒴 | α < pemiPValueMC sel V i₀ z y πs} := by
  rfl

/-- Definitional equation for `pemiRandSetMC`. -/
theorem pemiRandSetMC_def {M : ℕ} (sel : (ι → 𝒳 × 𝒴) → Bool)
    (V : (ι → 𝒳 × 𝒴) → ℝ) (i₀ : ι) (z : ι → 𝒳 × 𝒴)
    (πs : Fin M → Equiv.Perm ι) (u α : ℝ) :
    pemiRandSetMC sel V i₀ z πs u α = {y : 𝒴 | α < pemiRandPValueMC sel V i₀ z y πs u} := by
  rfl

@[simp]
theorem mem_pemiDetSetFull_iff [Fintype ι] (sel : (ι → 𝒳 × 𝒴) → Bool)
    (V : (ι → 𝒳 × 𝒴) → ℝ) (i₀ : ι) (z : ι → 𝒳 × 𝒴) (α : ℝ) (y : 𝒴) :
    y ∈ pemiDetSetFull sel V i₀ z α ↔ α < pemiPValueFull sel V i₀ z y := by
  rfl

@[simp]
theorem mem_pemiRandSetFull_iff [Fintype ι] (sel : (ι → 𝒳 × 𝒴) → Bool)
    (V : (ι → 𝒳 × 𝒴) → ℝ) (i₀ : ι) (z : ι → 𝒳 × 𝒴) (u α : ℝ) (y : 𝒴) :
    y ∈ pemiRandSetFull sel V i₀ z u α ↔ α < pemiRandPValueFull sel V i₀ z y u := by
  rfl

@[simp]
theorem mem_pemiDetSetMC_iff {M : ℕ} (sel : (ι → 𝒳 × 𝒴) → Bool)
    (V : (ι → 𝒳 × 𝒴) → ℝ) (i₀ : ι) (z : ι → 𝒳 × 𝒴)
    (πs : Fin M → Equiv.Perm ι) (α : ℝ) (y : 𝒴) :
    y ∈ pemiDetSetMC sel V i₀ z πs α ↔ α < pemiPValueMC sel V i₀ z y πs := by
  rfl

@[simp]
theorem mem_pemiRandSetMC_iff {M : ℕ} (sel : (ι → 𝒳 × 𝒴) → Bool)
    (V : (ι → 𝒳 × 𝒴) → ℝ) (i₀ : ι) (z : ι → 𝒳 × 𝒴)
    (πs : Fin M → Equiv.Perm ι) (u α : ℝ) (y : 𝒴) :
    y ∈ pemiRandSetMC sel V i₀ z πs u α ↔ α < pemiRandPValueMC sel V i₀ z y πs u := by
  rfl

theorem mem_pemiDetSetFull_true_label [Fintype ι] (sel : (ι → 𝒳 × 𝒴) → Bool)
    (V : (ι → 𝒳 × 𝒴) → ℝ) (i₀ : ι) (z : ι → 𝒳 × 𝒴) (α : ℝ) :
    (z i₀).2 ∈ pemiDetSetFull sel V i₀ z α ↔
      α < selOrbitPValue (DomMulAct (Equiv.Perm ι)) sel V z := by
  simp

theorem mem_pemiRandSetFull_true_label [Fintype ι] (sel : (ι → 𝒳 × 𝒴) → Bool)
    (V : (ι → 𝒳 × 𝒴) → ℝ) (i₀ : ι) (z : ι → 𝒳 × 𝒴) (u α : ℝ) :
    (z i₀).2 ∈ pemiRandSetFull sel V i₀ z u α ↔
      α < selOrbitRandPValue (DomMulAct (Equiv.Perm ι)) sel V z u := by
  simp

theorem mem_pemiDetSetMC_true_label {M : ℕ} (sel : (ι → 𝒳 × 𝒴) → Bool)
    (V : (ι → 𝒳 × 𝒴) → ℝ) (i₀ : ι) (z : ι → 𝒳 × 𝒴)
    (πs : Fin M → Equiv.Perm ι) (α : ℝ) :
    (z i₀).2 ∈ pemiDetSetMC sel V i₀ z πs α ↔
      α < selMCPValue sel V z (fun m ↦ DomMulAct.mk (πs m)) := by
  simp

theorem mem_pemiRandSetMC_true_label {M : ℕ} (sel : (ι → 𝒳 × 𝒴) → Bool)
    (V : (ι → 𝒳 × 𝒴) → ℝ) (i₀ : ι) (z : ι → 𝒳 × 𝒴)
    (πs : Fin M → Equiv.Perm ι) (u α : ℝ) :
    (z i₀).2 ∈ pemiRandSetMC sel V i₀ z πs u α ↔
      α < selMCRandPValue sel V z (fun m ↦ DomMulAct.mk (πs m)) u := by
  simp

end PEMICore

section ObsPrefix

/-- Prefix map extracting `(Z 0 ω, ..., Z n ω)` as a sequence `Fin (n + 1) → α`. -/
def obsPrefix {Ω α : Type*} (Z : ℕ → Ω → α) (n : ℕ) (ω : Ω) : Fin (n + 1) → α :=
  fun j ↦ Z j.val ω

/-- Definitional equation for `obsPrefix`. -/
theorem obsPrefix_def {Ω α : Type*} (Z : ℕ → Ω → α) (n : ℕ) (ω : Ω) :
    obsPrefix Z n ω = fun j : Fin (n + 1) ↦ Z j.val ω := by
  rfl

@[simp]
theorem obsPrefix_apply {Ω α : Type*} (Z : ℕ → Ω → α) (n : ℕ) (ω : Ω) (j : Fin (n + 1)) :
    obsPrefix Z n ω j = Z j.val ω := by
  rfl

/-- Measurability of `obsPrefix Z n` when all prefix coordinates `i : Fin (n + 1)` are
measurable. -/
theorem measurable_obsPrefix {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {Z : ℕ → Ω → α} {n : ℕ} (hZ : ∀ i : Fin (n + 1), Measurable (Z i.val)) :
    Measurable (obsPrefix Z n) :=
  measurable_pi_iff.2 fun j ↦ hZ j

/-- Pushforward of `μ` along `obsPrefix Z n` coincides with `TauCeti.Probability.prefixLaw`. -/
theorem map_obsPrefix_eq_prefixLaw {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (μ : MeasureTheory.Measure Ω) (Z : ℕ → Ω → α) (n : ℕ) :
    μ.map (obsPrefix Z n) = TauCeti.Probability.prefixLaw μ Z (n + 1) := by
  rw [TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def]
  rfl

end ObsPrefix

end Papers.arxiv_2602_10018
