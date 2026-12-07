module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nedialko S. Nedialkov, John D. Pryce,
   "Sub-ODEs Simplify Taylor Series Algorithms for Ordinary Differential Equations",
   arXiv:2503.21078, https://arxiv.org/abs/2503.21078, DOI: https://doi.org/10.1137/24m1716161.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Papers.arxiv_2503_21078.CodeListDAE

/-!
# Example 4.2 and Implicit-ODE Characterization for Sub-ODE Code-Lists

Formalization of Example 4.2 and Corollary 4.3 (`TaylorSeries.tex`
lines 1508–1518) of Nedialkov and Pryce (`arXiv:2503.21078v1`): complete verification of the
3-line `x' = exp(-x)` code-list, disproof of the printed `0` at entry `(0, 0)` of Example 4.2's
displayed signature matrix, validity of the `"if"` direction of Corollary 4.3, the 4-line
chained-exponential counterexample `chainedExpCodeList` refuting the `"only if"` direction, and the
exact `iff` characterization `exists_isTightOffsets_zero_codeListSig_iff`.

## Main declarations

* Example 4.2 (`x' = exp(-x)`): `Papers.arxiv_2503_21078.example42CodeList`,
  `Papers.arxiv_2503_21078.example42CodeList_properties`,
  `Papers.arxiv_2503_21078.example42PrintedSig`,
  `Papers.arxiv_2503_21078.not_hasSignatureBound_and_not_isTightOffsets_example42PrintedSig`.
* Implicit-ODE (`c = 0`) characterization & counterexample:
  `Papers.arxiv_2503_21078.codeListImplicitOffsetsD`,
  `Papers.arxiv_2503_21078.eq_and_isCanonicalOffsets_of_isTightOffsets_zero`,
  `Papers.arxiv_2503_21078.exists_isTightOffsets_zero_codeListSig_iff`,
  `Papers.arxiv_2503_21078.exists_isTightOffsets_zero_codeListSig_iff_of_notMem`,
  `Papers.arxiv_2503_21078.isCanonicalOffsets_zero_codeListImplicitOffsetsD`,
  `Papers.arxiv_2503_21078.chainedExpCodeList`,
  `Papers.arxiv_2503_21078.chainedExpCodeList_counterexample`.

## Source correspondence

From `TaylorSeries.tex` (`arXiv:2503.21078v1`) and `cl_example2.tex`:

* `\label{ex:huvconcr2}` and `cl_example2.tex`: `example42CodeList`,
  `example42CodeList_properties`, `example42PrintedSig`,
  `not_hasSignatureBound_and_not_isTightOffsets_example42PrintedSig`.
* Lines 1508–1518 (Corollary 4.3): `codeListImplicitOffsetsD`,
  `isCanonicalOffsets_zero_codeListImplicitOffsetsD`, `chainedExpCodeList`,
  `chainedExpCodeList_counterexample`, `exists_isTightOffsets_zero_codeListSig_iff`,
  `exists_isTightOffsets_zero_codeListSig_iff_of_notMem`.

## Formalization Notes

1. `TaylorSeries.tex` line 1484 (`arXiv:2503.21078v1`, Example 4.2): displayed `3 × 3` signature
   matrix prints `0` at entry `(1, 1)` (`0`-indexed `(0, 0)`) of the ODE row `x' = x̂` rather than
   `1`; refuted in `not_hasSignatureBound_and_not_isTightOffsets_example42PrintedSig`.
2. `TaylorSeries.tex` lines 1510–1518 (`arXiv:2503.21078v1`, Corollary 4.3): the `"only if"`
   direction fails for chained sub-ODEs (`chainedExpCodeList`: `x_0' = exp(exp(x_0))`, where
   `uIdx 3 = 2` is an earlier sub-ODE output rather than a state variable, yet `c = 0,
   d = ![1, 0, 1, 1]` is canonical with `det J = 1`). Repaired to the exact `iff`
   `∀ j ∈ subRows, (uIdx j).1 < n ∨ uIdx j ∈ subRows` in
   `exists_isTightOffsets_zero_codeListSig_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2503_21078

open NumericalAnalysis

/-! ### Concrete 3-line code-list for `x' = exp(-x)` -/

private lemma isSoundODECodeList_of_singleton_block {𝕜 : Type*} {n N : ℕ}
    {C : ODECodeList 𝕜 n N} (hblk : C.blockOf = fun j ↦ {j})
    (hge : ∀ j ∈ C.subRows, n ≤ j.1) (hu : ∀ j ∈ C.subRows, C.uIdx j < j)
    (hphi : ∀ i : Fin N, n ≤ i.1 → i ∉ C.subRows →
      ∀ k : Fin N, i ≤ k → ∀ t y w, C.phi i t (Function.update y k w) = C.phi i t y)
    (hchi : ∀ j ∈ C.subRows, ∀ k ≠ j, ∀ u y w, C.chi j u (Function.update y k w) = C.chi j u y) :
    IsSoundODECodeList C := by
  rw [isSoundODECodeList_iff]
  refine ⟨hge, ?_, ?_, ?_, ?_, hu, hphi, ?_⟩
  · intro j _; simp [hblk]
  · intro j hj; rw [hblk]; exact Finset.singleton_subset_iff.mpr hj
  · intro j _ k hk; rw [hblk] at hk ⊢; rw [Finset.mem_singleton.mp hk]
  · intro j _ k hk; rw [hblk] at hk; rw [Finset.mem_singleton.mp hk]
  · intro j hj k hk u y w; rw [hblk, Finset.mem_singleton] at hk; exact hchi j hj k hk u y w

/-- Three-line code-list for the scalar ODE `x_0' = exp(-x_0)`:
row `0` (ODE): `x_0' = x_2`; row `1` (ordinary): `x_1 = 0 - x_0`; row `2` (sub-ODE):
`x_2' = x_2 * x_1'` with base `g_2(u) = exp(u)`. -/
noncomputable def example42CodeList : ODECodeList ℝ 1 3 where
  outIdx := fun _ ↦ 2
  subRows := {2}
  blockOf := fun j ↦ {j}
  uIdx := ![0, 0, 1]
  phi := fun _ _ y ↦ 0 - y 0
  baseG := fun _ u ↦ Real.exp u
  chi := fun _ _ y ↦ y 2
theorem example42CodeList_def : example42CodeList =
    { outIdx := fun _ ↦ 2, subRows := {2}, blockOf := fun j ↦ {j}, uIdx := ![0, 0, 1],
      phi := fun _ _ y ↦ 0 - y 0, baseG := fun _ u ↦ Real.exp u, chi := fun _ _ y ↦ y 2 } := rfl

/-- Complete verification of `example42CodeList`: soundness, forward evaluation, signature matrix
`![![1, ⊥, 0], ![0, 0, ⊥], ![⊥, 1, 1]]`, tight normalized offsets `c = ![0, 1, 0]` and
`d = ![1, 1, 1]`, diagonal HVT with `sigVal = 2`, and exact system Jacobian
`![![1, 0, 0], ![1, 1, 0], ![0, -X 2 0, 1]]`. -/
theorem example42CodeList_properties :
    IsSoundODECodeList example42CodeList ∧
    ¬ HasTimeAliasRow example42CodeList (by decide : 1 < 3) ∧
    (∀ t x₀, evalCodeList example42CodeList t x₀ = ![x₀ 0, -x₀ 0, Real.exp (-x₀ 0)]) ∧
    codeListSig example42CodeList = Matrix.of ![![1, ⊥, 0], ![0, 0, ⊥], ![⊥, 1, 1]] ∧
    codeListOffsetsC example42CodeList = ![0, 1, 0] ∧
    IsTightOffsets (codeListSig example42CodeList)
      (codeListOffsetsC example42CodeList) codeListOffsetsD ∧
    IsNormalizedOffsets (codeListOffsetsC example42CodeList) ∧
    IsHighestValTransversal (codeListSig example42CodeList) (Equiv.refl (Fin 3)) ∧
    sigVal (codeListSig example42CodeList) = 2 ∧
    (∀ t X, systemJacobian (codeListSubDAE example42CodeList)
      (codeListOffsetsC example42CodeList) codeListOffsetsD t X =
        Matrix.of ![![1, 0, 0], ![1, 1, 0], ![0, -X 2 0, 1]]) := by
  have hsound : IsSoundODECodeList example42CodeList :=
    isSoundODECodeList_of_singleton_block rfl
      (fun j hj ↦ by fin_cases j <;> simp [example42CodeList] at hj ⊢)
      (fun j hj ↦ by fin_cases j <;> simp [example42CodeList] at hj ⊢)
      (fun i hi _ k hik _ y w ↦ by
        simp [example42CodeList, Function.update_of_ne (show (0 : Fin 3) ≠ k by omega)])
      (fun j hj k hk _ y w ↦ by
        have hj2 : j = 2 := Finset.mem_singleton.mp hj; subst hj2
        simp [example42CodeList, Function.update_of_ne hk.symm])
  have hnot_time : ¬ HasTimeAliasRow example42CodeList (by decide : 1 < 3) := by
    rw [hasTimeAliasRow_iff]; rintro ⟨_, hphi⟩; have h1 := hphi 1 0; simp [example42CodeList] at h1
  have heval : ∀ t x₀,
      evalCodeList example42CodeList t x₀ = ![x₀ 0, -x₀ 0, Real.exp (-x₀ 0)] := fun t x₀ ↦ by
    ext i
    have h0 : evalCodeList example42CodeList t x₀ 0 = x₀ 0 :=
      evalCodeList_of_lt example42CodeList t x₀ (by decide : (0 : Fin 3).1 < 1)
    have h1 : evalCodeList example42CodeList t x₀ 1 = -x₀ 0 := by
      rw [evalCodeList_of_ordinary hsound t x₀ (by decide) (by simp [example42CodeList])]
      change 0 - evalCodeList example42CodeList t x₀ 0 = -x₀ 0; rw [h0, zero_sub]
    have h2 : evalCodeList example42CodeList t x₀ 2 = Real.exp (-x₀ 0) := by
      rw [evalCodeList_of_subRow hsound t x₀ (by simp [example42CodeList])]
      change Real.exp (evalCodeList example42CodeList t x₀ 1) = Real.exp (-x₀ 0); rw [h1]
    fin_cases i <;> [exact h0; exact h1; exact h2]
  have hsig : codeListSig example42CodeList = Matrix.of ![![1, ⊥, 0], ![0, 0, ⊥], ![⊥, 1, 1]] := by
    ext i k; fin_cases i <;> fin_cases k <;> simp [codeListSig_apply, example42CodeList]
  have hc : codeListOffsetsC example42CodeList = ![0, 1, 0] := by
    ext i; fin_cases i <;> simp [codeListOffsetsC_apply, example42CodeList]
  have hjac : ∀ t X, systemJacobian (codeListSubDAE example42CodeList)
      (codeListOffsetsC example42CodeList) codeListOffsetsD t X =
        Matrix.of ![![1, 0, 0], ![1, 1, 0], ![0, -X 2 0, 1]] := fun t X ↦ by
    have hdiag := systemJacobian_codeListSubDAE_diag hsound t X
    have hlt_z := fun {i k : Fin 3} (h : i < k) ↦
      systemJacobian_codeListSubDAE_eq_zero_of_lt hsound t X h
    have h20 : systemJacobian (codeListSubDAE example42CodeList)
        (codeListOffsetsC example42CodeList) codeListOffsetsD t X 2 0 = 0 :=
      systemJacobian_eq_zero_of_lt (hasSignatureBound_codeListSubDAE hsound)
        (by rw [hsig, hc]; simp) t X
    have h10 : systemJacobian (codeListSubDAE example42CodeList)
        (codeListOffsetsC example42CodeList) codeListOffsetsD t X 1 0 = 1 := by
      have hfun : (fun w ↦ codeListSubDAE example42CodeList 1 t (updateJet X 0 0 w)) =
          fun w ↦ X 1 0 + w := by ext w; simp [codeListBaseDAE_def, example42CodeList]
      rw [systemJacobian_apply, hc, codeListOffsetsD_apply]
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, sub_self, le_refl, ↓reduceIte,
        Int.toNat_zero, partialJet_def, hfun]; simp
    have h21 : systemJacobian (codeListSubDAE example42CodeList)
        (codeListOffsetsC example42CodeList) codeListOffsetsD t X 2 1 = -X 2 0 := by
      have hfun : (fun w ↦ codeListSubDAE example42CodeList 2 t (updateJet X 1 1 w)) =
          fun w ↦ X 2 1 - X 2 0 * w := by ext w; simp [example42CodeList]
      rw [systemJacobian_apply, hc, codeListOffsetsD_apply]
      have hc2 : (![(0 : ℤ), 1, 0] : Fin 3 → ℤ) 2 = 0 := rfl
      rw [hc2]; simp only [sub_zero, zero_le_one, ↓reduceIte, Int.toNat_one, partialJet_def, hfun]
      have hd := ((hasDerivAt_id' (X 1 1)).const_mul (X 2 0)).const_sub (X 2 1)
      simpa only [mul_one] using hd.deriv
    ext i k; fin_cases i <;> fin_cases k
    · simpa using hdiag 0
    · exact hlt_z (by decide)
    · exact hlt_z (by decide)
    · exact h10
    · simpa using hdiag 1
    · exact hlt_z (by decide)
    · exact h20
    · exact h21
    · simpa using hdiag 2
  refine ⟨hsound, hnot_time, heval, hsig, hc, isTightOffsets_codeListSig _,
    isNormalizedOffsets_codeListOffsetsC _ (by decide) (by decide),
    isHighestValTransversal_codeListSig_refl _, ?_, hjac⟩
  simpa [example42CodeList] using sigVal_codeListSig hsound (by decide : 1 ≤ 3)

/-! ### Implicit-ODE characterization (`c ≡ 0`) and chained-exponential counterexample -/

section ImplicitODE

variable {𝕜 : Type*} {n N : ℕ}

/-- Canonical variable-offset candidate `d` for `c = 0` (implicit-ODE reduction without equation
differentiation): `1` on ODE and sub-ODE columns, `0` on ordinary algebraic columns. -/
def codeListImplicitOffsetsD (C : ODECodeList 𝕜 n N) : Fin N → ℤ :=
  fun k ↦ if k.1 < n ∨ k ∈ C.subRows then 1 else 0
theorem codeListImplicitOffsetsD_def (C : ODECodeList 𝕜 n N) :
    codeListImplicitOffsetsD C = fun k ↦ if k.1 < n ∨ k ∈ C.subRows then 1 else 0 := rfl
@[simp, grind =] theorem codeListImplicitOffsetsD_apply (C : ODECodeList 𝕜 n N) (k : Fin N) :
    codeListImplicitOffsetsD C k = if k.1 < n ∨ k ∈ C.subRows then 1 else 0 := rfl

private lemma codeListSig_diag_eq_implicitOffsetsD (C : ODECodeList 𝕜 n N) (k : Fin N) :
    codeListSig C k k = ((codeListImplicitOffsetsD C k : ℤ) : WithBot ℤ) := by
  rw [codeListSig_diag C k, codeListOffsetsD_apply, codeListOffsetsC_apply,
    codeListImplicitOffsetsD_apply]; split_ifs <;> rfl

/-- Any tight offset pair `(0, d)` for `codeListSig C` has `d = codeListImplicitOffsetsD C` and is
canonical (`IsCanonicalOffsets`). -/
theorem eq_and_isCanonicalOffsets_of_isTightOffsets_zero {C : ODECodeList 𝕜 n N}
    {d : Fin N → ℤ} (ht : IsTightOffsets (codeListSig C) 0 d) :
    d = codeListImplicitOffsetsD C ∧ IsCanonicalOffsets (codeListSig C) 0 d := by
  have hhvt := isHighestValTransversal_codeListSig_refl C
  have hdiag := (isTightOffsets_and_isHighestValTransversal_iff ht.1 hhvt).mp ht
  have hd_eq : d = codeListImplicitOffsetsD C := funext fun k ↦ by
    have hk := hdiag k
    simp only [Equiv.refl_apply, Pi.zero_apply, sub_zero,
      codeListSig_diag_eq_implicitOffsetsD C k] at hk
    exact (WithBot.coe_inj.mp hk).symm
  refine ⟨hd_eq, isCanonicalOffsets_iff.mpr ⟨ht, fun c' d' ht' ↦ ⟨fun i ↦ ht'.1.nonneg_c i, ?_⟩⟩⟩
  intro k
  have hk' := (isTightOffsets_and_isHighestValTransversal_iff ht'.1 hhvt).mp ht' k
  have hk0 := hdiag k; simp only [Equiv.refl_apply, Pi.zero_apply, sub_zero] at hk' hk0
  have heq : d k = d' k - c' k := WithBot.coe_inj.mp (hk0.symm.trans hk')
  have hck : 0 ≤ c' k := ht'.1.nonneg_c k; omega

/-- **Sharp Repaired Implicit-ODE Characterization**: `codeListSig C` admits tight offsets with
`c = 0` (`H = 0` is an implicit ODE) if and only if the scalar input `C.uIdx j` of every sub-ODE
row `j ∈ C.subRows` is either an ODE state variable (`< n`) or another sub-ODE variable
(`∈ C.subRows`). -/
theorem exists_isTightOffsets_zero_codeListSig_iff (C : ODECodeList 𝕜 n N) :
    (∃ d, IsTightOffsets (codeListSig C) 0 d) ↔
      ∀ j ∈ C.subRows, (C.uIdx j).1 < n ∨ C.uIdx j ∈ C.subRows := by
  refine ⟨fun ⟨d, ht⟩ j hj ↦ ?_, fun hu ↦ ⟨codeListImplicitOffsetsD C, ?_⟩⟩
  · obtain ⟨rfl, _⟩ := eq_and_isCanonicalOffsets_of_isTightOffsets_zero ht
    have hle := ht.1.entry_le j (C.uIdx j)
    simp only [codeListSig_apply, hj, or_true, ↓reduceIte, Pi.zero_apply, sub_zero,
      codeListImplicitOffsetsD_apply] at hle
    by_contra hnot; simp only [hnot, ↓reduceIte] at hle
    exact absurd (WithBot.coe_le_coe.mp hle) (by omega)
  · refine isTightOffsets_of_diag_eq (isFeasibleOffsets_iff.mpr ⟨fun _ ↦ le_rfl, fun i k ↦ ?_⟩)
      fun k ↦ by rw [codeListSig_diag_eq_implicitOffsetsD]; simp
    have hnn : (0 : WithBot ℤ) ≤ ((codeListImplicitOffsetsD C k - 0 : ℤ) : WithBot ℤ) := by
      simp only [sub_zero, codeListImplicitOffsetsD_apply]; split_ifs <;> simp
    rw [Pi.zero_apply, codeListSig_apply]
    by_cases hisub : i ∈ C.subRows
    · simp only [hisub, ↓reduceIte]
      by_cases hku : k = i ∨ k = C.uIdx i
      · simp only [hku, ↓reduceIte, sub_zero, codeListImplicitOffsetsD_apply]
        rcases hku with rfl | rfl <;> [simp [hisub]; simp [hu i hisub]]
      · simp only [hku, ↓reduceIte]
        split_ifs <;> [simpa using hnn; exact (WithBot.bot_lt_coe _).le]
    · simp only [hisub, ↓reduceIte]
      by_cases hi : i.1 < n
      · simp only [hi, ↓reduceDIte]
        by_cases hki : k = i
        · subst hki; simp [codeListImplicitOffsetsD_apply, hi]
        · simp only [hki, ↓reduceIte]
          split_ifs <;> [simpa using hnn; exact (WithBot.bot_lt_coe _).le]
      · simp only [hi, ↓reduceDIte]
        split_ifs <;> [simpa using hnn; exact (WithBot.bot_lt_coe _).le]

/-- Under non-chained sub-ODEs (`∀ j ∈ C.subRows, C.uIdx j ∉ C.subRows`), `H = 0` is an implicit
ODE (`∃ d, IsTightOffsets (codeListSig C) 0 d`) iff every sub-ODE input is an ODE state variable
(`(C.uIdx j).1 < n`). -/
theorem exists_isTightOffsets_zero_codeListSig_iff_of_notMem {C : ODECodeList 𝕜 n N}
    (hnochain : ∀ j ∈ C.subRows, C.uIdx j ∉ C.subRows) :
    (∃ d, IsTightOffsets (codeListSig C) 0 d) ↔ ∀ j ∈ C.subRows, (C.uIdx j).1 < n := by
  rw [exists_isTightOffsets_zero_codeListSig_iff]
  exact forall₂_congr fun j hj ↦ ⟨fun h ↦ h.resolve_right (hnochain j hj), Or.inl⟩

end ImplicitODE

section ImplicitODEAnalytic

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {n N : ℕ}

/-- **Valid Sufficiency Direction**: whenever every sub-ODE input is an ODE state variable
(`(C.uIdx j).1 < n`) — even when ordinary algebraic rows such as `x_{n+1} = t` are present —
`(0, codeListImplicitOffsetsD C)` is tight and canonical, `structuralIndex 0 = 0`, and
`(systemJacobian (codeListSubDAE C) 0 (codeListImplicitOffsetsD C) t X).det = 1`. -/
theorem isCanonicalOffsets_zero_codeListImplicitOffsetsD {C : ODECodeList 𝕜 n N}
    (hC : IsSoundODECodeList C) (hu : ∀ j ∈ C.subRows, (C.uIdx j).1 < n) :
    IsTightOffsets (codeListSig C) 0 (codeListImplicitOffsetsD C) ∧
    IsCanonicalOffsets (codeListSig C) 0 (codeListImplicitOffsetsD C) ∧
    structuralIndex (0 : Fin N → ℤ) = 0 ∧
    ∀ t X,
      (systemJacobian (codeListSubDAE C) 0 (codeListImplicitOffsetsD C) t X).det = 1 ∧
      IsSAmenableWith (codeListSubDAE C) (codeListSig C) 0 (codeListImplicitOffsetsD C) t X := by
  obtain ⟨d, htd⟩ := (exists_isTightOffsets_zero_codeListSig_iff C).mpr
    fun j hj ↦ Or.inl (hu j hj)
  obtain ⟨rfl, hcan⟩ := eq_and_isCanonicalOffsets_of_isTightOffsets_zero htd
  refine ⟨htd, hcan, structuralIndex_zero, fun t X ↦ ?_⟩
  have hdet : (systemJacobian (codeListSubDAE C) 0 (codeListImplicitOffsetsD C) t X).det = 1 := by
    rw [det_systemJacobian_eq_of_isTightOffsets (hasSignatureBound_codeListSubDAE hC) htd
      (isTightOffsets_codeListSig C), det_systemJacobian_codeListSubDAE hC]
  exact ⟨hdet, isSAmenableWith_iff.mpr
    ⟨hasSignatureBound_codeListSubDAE hC, htd, hdet ▸ one_ne_zero⟩⟩

end ImplicitODEAnalytic

/-- Four-line chained-exponential code-list for `x_0' = exp(exp(x_0))` (`n = 1, N = 4`):
row `0` (ODE): `x_0' = x_3`; row `1` (ordinary time-alias): `x_1 = t`;
row `2` (sub-ODE `exp`): `x_2' = x_2 * x_0'` (`uIdx 2 = 0`);
row `3` (sub-ODE `exp`): `x_3' = x_3 * x_2'` (`uIdx 3 = 2`). -/
noncomputable def chainedExpCodeList : ODECodeList ℝ 1 4 where
  outIdx := fun _ ↦ 3
  subRows := {2, 3}
  blockOf := fun j ↦ {j}
  uIdx := ![0, 0, 0, 2]
  phi := fun _ t _ ↦ t
  baseG := fun _ u ↦ Real.exp u
  chi := fun j _ y ↦ y j
theorem chainedExpCodeList_def : chainedExpCodeList =
    { outIdx := fun _ ↦ 3, subRows := {2, 3}, blockOf := fun j ↦ {j}, uIdx := ![0, 0, 0, 2],
      phi := fun _ t _ ↦ t, baseG := fun _ u ↦ Real.exp u, chi := fun j _ y ↦ y j } := rfl

/-- **Counterexample to the `"only if"` direction of the implicit-ODE characterization** (together
with non-tautology witnesses): `chainedExpCodeList` is sound with time-alias `x_1 = t` and its
`H = 0` is an implicit ODE (`c = 0`, `d = ![1, 0, 1, 1]`), yet `uIdx 3 = 2` is not a state
variable (`¬ (uIdx 3).1 < 1`); meanwhile `example42CodeList` fails to be an implicit ODE and a
self-referential `ODECodeList ℝ 1 3` fails `IsSoundODECodeList`. -/
theorem chainedExpCodeList_counterexample :
    IsSoundODECodeList chainedExpCodeList ∧
    HasTimeAliasRow chainedExpCodeList (by decide : 1 < 4) ∧
    IsCanonicalOffsets (codeListSig chainedExpCodeList) 0 ![1, 0, 1, 1] ∧
    (∀ t X,
      (systemJacobian (codeListSubDAE chainedExpCodeList) 0 ![1, 0, 1, 1] t X).det = 1 ∧
      IsSAmenableWith (codeListSubDAE chainedExpCodeList)
        (codeListSig chainedExpCodeList) 0 ![1, 0, 1, 1] t X) ∧
    ((3 : Fin 4) ∈ chainedExpCodeList.subRows ∧ ¬ (chainedExpCodeList.uIdx 3).1 < 1) ∧
    (¬ ∃ d, IsTightOffsets (codeListSig example42CodeList) 0 d) ∧
    ∃ C : ODECodeList ℝ 1 3, ¬ IsSoundODECodeList C := by
  have hsound : IsSoundODECodeList chainedExpCodeList :=
    isSoundODECodeList_of_singleton_block rfl
      (fun j hj ↦ by fin_cases j <;> simp [chainedExpCodeList] at hj ⊢)
      (fun j hj ↦ by fin_cases j <;> simp [chainedExpCodeList] at hj ⊢)
      (fun _ _ _ _ _ _ _ _ ↦ rfl)
      (fun j _ k hk _ y w ↦ by simp [chainedExpCodeList, Function.update_of_ne hk.symm])
  have htime : HasTimeAliasRow chainedExpCodeList (by decide : 1 < 4) :=
    hasTimeAliasRow_iff.mpr ⟨by decide, fun _ _ ↦ rfl⟩
  have hd_eq : codeListImplicitOffsetsD chainedExpCodeList = ![1, 0, 1, 1] := by
    ext k; fin_cases k <;> simp [codeListImplicitOffsetsD_apply, chainedExpCodeList]
  obtain ⟨d, htd⟩ := (exists_isTightOffsets_zero_codeListSig_iff chainedExpCodeList).mpr
    fun j hj ↦ by fin_cases j <;> simp [chainedExpCodeList] at hj ⊢
  obtain ⟨rfl, hcan⟩ := eq_and_isCanonicalOffsets_of_isTightOffsets_zero htd
  rw [hd_eq] at htd hcan
  have ham : ∀ t X,
      (systemJacobian (codeListSubDAE chainedExpCodeList) 0 ![1, 0, 1, 1] t X).det = 1 ∧
      IsSAmenableWith (codeListSubDAE chainedExpCodeList)
        (codeListSig chainedExpCodeList) 0 ![1, 0, 1, 1] t X := fun t X ↦ by
    have hdet : (systemJacobian (codeListSubDAE chainedExpCodeList) 0 ![1, 0, 1, 1] t X).det = 1 :=
      (det_systemJacobian_eq_of_isTightOffsets (hasSignatureBound_codeListSubDAE hsound) htd
        (isTightOffsets_codeListSig chainedExpCodeList) t X).trans
        (det_systemJacobian_codeListSubDAE hsound t X)
    exact ⟨hdet, isSAmenableWith_iff.mpr
      ⟨hasSignatureBound_codeListSubDAE hsound, htd, hdet ▸ one_ne_zero⟩⟩
  have hnot_ex42 : ¬ ∃ d, IsTightOffsets (codeListSig example42CodeList) 0 d := by
    rw [exists_isTightOffsets_zero_codeListSig_iff]
    exact fun hall ↦ by simpa [example42CodeList] using hall 2 (by simp [example42CodeList])
  have hunsound : ∃ C : ODECodeList ℝ 1 3, ¬ IsSoundODECodeList C :=
    ⟨{ example42CodeList with uIdx := fun _ ↦ 2 },
      fun h ↦ (h.uIdx_lt (j := 2) (by simp [example42CodeList])).false⟩
  exact ⟨hsound, htime, hcan, ham, ⟨by simp [chainedExpCodeList], by simp [chainedExpCodeList]⟩,
    hnot_ex42, hunsound⟩

/-- Printed `3 × 3` signature matrix in Example 4.2 (`TaylorSeries.tex`, line 1484), which prints
`0` instead of `1` at the top-left ODE entry `(0, 0)` of `x_0' = x_2`. -/
def example42PrintedSig : Matrix (Fin 3) (Fin 3) (WithBot ℤ) :=
  Matrix.of ![![0, ⊥, 0], ![0, 0, ⊥], ![⊥, 1, 1]]
theorem example42PrintedSig_def :
    example42PrintedSig = Matrix.of ![![0, ⊥, 0], ![0, 0, ⊥], ![⊥, 1, 1]] := rfl

/-- Disproof of the printed `(0, 0)` entry in Example 4.2 (`arXiv:2503.21078v1`, line 1484):
`codeListSubDAE example42CodeList` violates `HasSignatureBound` for `example42PrintedSig`, and the
code-list offsets `(![0, 1, 0], ![1, 1, 1])` are not tight for `example42PrintedSig`. -/
theorem not_hasSignatureBound_and_not_isTightOffsets_example42PrintedSig :
    ¬ HasSignatureBound (codeListSubDAE example42CodeList) example42PrintedSig ∧
    ¬ IsTightOffsets example42PrintedSig
        (codeListOffsetsC example42CodeList) codeListOffsetsD := by
  refine ⟨fun hsb ↦ ?_, fun ht ↦ ?_⟩
  · have h := (hasSignatureBound_iff.mp hsb).2 0 0 1
      (by simp [example42PrintedSig_def]) 0 (fun _ _ ↦ 0) 1
    simp [example42CodeList] at h
  · have ht' : IsTightOffsets example42PrintedSig ![1, 1, 0] ![1, 1, 1] := by
      refine isTightOffsets_of_diag_eq (isFeasibleOffsets_iff.mpr ⟨fun i ↦ ?_, fun i j ↦ ?_⟩)
        fun i ↦ ?_
      · fin_cases i <;> simp
      · fin_cases i <;> fin_cases j <;> simp [example42PrintedSig_def]
      · fin_cases i <;> simp [example42PrintedSig_def]
    have hval1 := (isTightOffsets_iff.mp ht').2
    have hval2 := (isTightOffsets_iff.mp ht).2
    rw [hval1] at hval2
    simp [Fin.sum_univ_three, example42CodeList] at hval2

end Papers.arxiv_2503_21078
