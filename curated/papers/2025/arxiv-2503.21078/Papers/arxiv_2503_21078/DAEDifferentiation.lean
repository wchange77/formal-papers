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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2503_21078.SubexpressionExtraction

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Explicit-ODE Base Stage, DAE Differentiation, and Structural vs. Differentiation Index

Formalization of Stage (0) in Sections 1.1.2 & 3.1 (lines 461–463, 855), Section 3.3
(`\label{ss:diffdae}`, Lemma 3.4 `\label{lm:diffdae}` and Theorem 3.5 `\label{th:diffdae}`), and
Appendix A Remark A.3 (lines 1944–1950) of Nedialkov and Pryce, *Sub-ODEs Simplify Taylor Series
Algorithms for Ordinary Differential Equations* (`arXiv:2503.21078v1`), under standard Lean axioms.

## Main declarations

* Stage (0) explicit ODE → jet DAE `S`-amenability:
  `Papers.arxiv_2503_21078.odeToJetDAE`, `Papers.arxiv_2503_21078.odeToJetSig`,
  `Papers.arxiv_2503_21078.isJetDAESolutionOn_odeToJetDAE_iff`,
  `Papers.arxiv_2503_21078.isSAmenableAt_odeToJetDAE`.
* Normalized offset operators & DAE differentiation: `Papers.arxiv_2503_21078.diffRowOffsets`,
  `Papers.arxiv_2503_21078.diffMultiOffsets`, `Papers.arxiv_2503_21078.diffMultiDAE_add`,
  `Papers.arxiv_2503_21078.diffMultiOffsets_add`,
  `Papers.arxiv_2503_21078.isTightOffsets_diffRowOffsets`,
  `Papers.arxiv_2503_21078.systemJacobian_diffRowOffsets`,
  `Papers.arxiv_2503_21078.diffRowDAE_preserves_amenability`,
  `Papers.arxiv_2503_21078.isJetDAESolutionOn_diffRowDAE_iff`,
  `Papers.arxiv_2503_21078.isTightOffsets_diffMultiOffsets`,
  `Papers.arxiv_2503_21078.systemJacobian_diffMultiOffsets`,
  `Papers.arxiv_2503_21078.diffMultiDAE_preserves_amenability`,
  `Papers.arxiv_2503_21078.isJetDAESolutionOn_diffMultiDAE_iff`.
* Structural index `ν_s = 1` vs. differentiation index `ν_d = 2` & joint witness:
  `Papers.arxiv_2503_21078.sinCosZeroSizeDAE`, `Papers.arxiv_2503_21078.sinCosZeroSizeSig`,
  `Papers.arxiv_2503_21078.sinCosZeroSizeDAE_structural_vs_diff_index`,
  `Papers.arxiv_2503_21078.exists_subexpr_and_diffDAE_witness`.

## Source correspondence

From `TaylorSeries.tex` (`arXiv:2503.21078v1`):

* Lines 461–463 and line 855 (Stage (0) recasting `x' = f(t, x)` as `F := x' - f(t, x) = 0`):
  `odeToJetDAE`, `odeToJetSig`, `isJetDAESolutionOn_odeToJetDAE_iff`, `isSAmenableAt_odeToJetDAE`.
* `\label{ss:diffdae}`,
  `\label{th:diffdae}` (lines 1042–1175, Lemma 3.4 and Theorem 3.5): `diffRowOffsets`,
  `diffMultiOffsets`, `diffMultiDAE_add`, `diffMultiOffsets_add`, `isTightOffsets_diffRowOffsets`,
  `systemJacobian_diffRowOffsets`, `diffRowDAE_preserves_amenability`,
  `isJetDAESolutionOn_diffRowDAE_iff`, `isTightOffsets_diffMultiOffsets`,
  `systemJacobian_diffMultiOffsets`, `diffMultiDAE_preserves_amenability`,
  `isJetDAESolutionOn_diffMultiDAE_iff`.
* Appendix A, Remark A.3 (lines 1944–1950, `F_1 = x_1 - \sin t`, `F_2 = x_1' - x_2` having
  `sigVal = 0`, `ν_s = 1`, and `ν_d = 2`): `sinCosZeroSizeDAE`, `sinCosZeroSizeSig`,
  `sinCosZeroSizeDAE_structural_vs_diff_index`.

## Formalization Notes

None.
-/

public section

open scoped Topology

namespace Papers.arxiv_2503_21078

open NumericalAnalysis

/-! ### Stage (0): Recasting an explicit ODE `x' = f(t, x)` as an `S`-amenable jet DAE -/

section StageZeroODE

variable {𝕜 ι : Type*}

/-- Stage (0) jet DAE `F_i(t, X) := X_i^{(1)} - f_i(t, X^{(0)})` associated to an explicit
first-order ODE `x' = f(t, x)`. -/
def odeToJetDAE [Sub 𝕜] (f : ι → 𝕜 → (ι → 𝕜) → 𝕜) (i : ι) (t : 𝕜) (X : ι → ℕ → 𝕜) : 𝕜 :=
  X i 1 - f i t (fun j ↦ X j 0)

theorem odeToJetDAE_def [Sub 𝕜] (f : ι → 𝕜 → (ι → 𝕜) → 𝕜) (i : ι) (t : 𝕜) (X : ι → ℕ → 𝕜) :
    odeToJetDAE f i t X = X i 1 - f i t (fun j ↦ X j 0) := by rfl

@[simp, grind =] theorem odeToJetDAE_apply [Sub 𝕜] (f : ι → 𝕜 → (ι → 𝕜) → 𝕜) (i : ι) (t : 𝕜)
    (X : ι → ℕ → 𝕜) : odeToJetDAE f i t X = X i 1 - f i t (fun j ↦ X j 0) := by rfl

/-- Generic signature matrix of `odeToJetDAE f`: `1` on the diagonal and `0` off the diagonal. -/
def odeToJetSig [DecidableEq ι] : Matrix ι ι (WithBot ℤ) :=
  Matrix.of fun i j ↦ if i = j then 1 else 0

theorem odeToJetSig_def [DecidableEq ι] :
    (odeToJetSig : Matrix ι ι (WithBot ℤ)) = Matrix.of fun i j ↦ if i = j then 1 else 0 := by rfl

@[simp, grind =] theorem odeToJetSig_apply [DecidableEq ι] (i j : ι) :
    (odeToJetSig : Matrix ι ι (WithBot ℤ)) i j = if i = j then 1 else 0 := by rfl

/-- `x` solves `odeToJetDAE f = 0` on `U` iff `deriv (x · i) t = f i t (x t)` for all `t ∈ U`. -/
theorem isJetDAESolutionOn_odeToJetDAE_iff [NontriviallyNormedField 𝕜]
    (f : ι → 𝕜 → (ι → 𝕜) → 𝕜) (x : 𝕜 → ι → 𝕜) (U : Set 𝕜) :
    IsJetDAESolutionOn (odeToJetDAE f) x U ↔
      ∀ t ∈ U, ∀ i, deriv (fun s ↦ x s i) t = f i t (x t) := by
  simp [isJetDAESolutionOn_iff, jetProlong_succ, sub_eq_zero]

/-- **Stage (0) universal `S`-amenability**: for any explicit first-order ODE `x' = f(t, x)` on a
finite index type `ι`, `odeToJetDAE f` has canonical offsets `c = 0`, `d = 1`, identity system
Jacobian (`systemJacobian = 1`, `det = 1`), `sigVal = Fintype.card ι`, and is universally
`S`-amenable at every jet point `(t, X)`. -/
theorem isSAmenableAt_odeToJetDAE [NontriviallyNormedField 𝕜] [Fintype ι] [DecidableEq ι]
    (f : ι → 𝕜 → (ι → 𝕜) → 𝕜) (t : 𝕜) (X : ι → ℕ → 𝕜) :
    HasSignatureBound (odeToJetDAE f) odeToJetSig ∧
      IsCanonicalOffsets (odeToJetSig : Matrix ι ι (WithBot ℤ)) 0 (fun _ ↦ 1) ∧
      sigVal (odeToJetSig : Matrix ι ι (WithBot ℤ)) = ((Fintype.card ι : ℤ) : WithBot ℤ) ∧
      systemJacobian (odeToJetDAE f) 0 (fun _ ↦ 1) t X = 1 ∧
      IsSAmenableWith (odeToJetDAE f) odeToJetSig 0 (fun _ ↦ 1) t X ∧
      IsSAmenableAt (odeToJetDAE f) odeToJetSig t X := by
  have hsig : HasSignatureBound (odeToJetDAE f) odeToJetSig := by
    refine ⟨fun i j ↦ by by_cases hij : i = j <;> simp [hij], fun i j d hlt s Y w ↦ ?_⟩
    by_cases hij : i = j
    · subst hij
      have hd1 : (1 : ℕ) ≠ d := by have := WithBot.coe_lt_coe.mp (by simpa using hlt); omega
      have hd0 : (0 : ℕ) ≠ d := by have := WithBot.coe_lt_coe.mp (by simpa using hlt); omega
      have harg : (fun r ↦ updateJet Y i d w r 0) = fun r ↦ Y r 0 := by
        ext r; by_cases hri : r = i
        · subst hri; exact updateJet_ne_ord hd0 Y r w
        · exact updateJet_ne_var hri Y d 0 w
      simp [updateJet_ne_ord hd1, harg]
    · have hd0 : (0 : ℕ) ≠ d := by have := WithBot.coe_lt_coe.mp (by simpa [hij] using hlt); omega
      have harg : (fun r ↦ updateJet Y j d w r 0) = fun r ↦ Y r 0 := by
        ext r; by_cases hrj : r = j
        · subst hrj; exact updateJet_ne_ord hd0 Y r w
        · exact updateJet_ne_var hrj Y d 0 w
      simp [updateJet_ne_var hij, harg]
  have hfeas : IsFeasibleOffsets (odeToJetSig : Matrix ι ι (WithBot ℤ)) 0 (fun _ ↦ 1) :=
    ⟨fun _ ↦ le_rfl, fun i j ↦ by by_cases hij : i = j <;> simp [hij]⟩
  obtain ⟨hhvt, htight⟩ := isHighestValTransversal_and_isTightOffsets_of_forall_eq hfeas
    (σ := Equiv.refl ι) fun i ↦ by simp
  have hcan : IsCanonicalOffsets (odeToJetSig : Matrix ι ι (WithBot ℤ)) 0 (fun _ ↦ 1) := by
    refine ⟨htight, fun c' d' ht' ↦ ⟨ht'.1.nonneg_c, fun j ↦ ?_⟩⟩
    have hj := (isTightOffsets_and_isHighestValTransversal_iff ht'.1 hhvt).mp ht' j
    have hdj : d' j - c' j = 1 := WithBot.coe_inj.mp (by simpa using hj.symm)
    have hcj : 0 ≤ c' j := ht'.1.nonneg_c j
    dsimp only; omega
  have hval : sigVal (odeToJetSig : Matrix ι ι (WithBot ℤ)) = ((Fintype.card ι : ℤ) : WithBot ℤ) :=
    by rw [htight.2]; simp
  have hjac : systemJacobian (odeToJetDAE f) 0 (fun _ ↦ 1) t X = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      have hfun : (fun w ↦ odeToJetDAE f i t (updateJet X i 1 w)) =
          fun w ↦ w - f i t (fun r ↦ X r 0) := by
        ext w; simp only [odeToJetDAE_apply, updateJet_apply_self]
        congr 2; ext r
        by_cases hri : r = i
        · subst hri; exact updateJet_ne_ord zero_ne_one X r w
        · exact updateJet_ne_var hri X 1 0 w
      rw [systemJacobian_apply]
      simp only [Pi.zero_apply, sub_zero, zero_le_one, ↓reduceIte, Int.toNat_one, partialJet_def,
        hfun, deriv_sub_const, deriv_id'', Matrix.one_apply_eq]
    · rw [systemJacobian_eq_zero_of_lt hsig (by simp [hij]), Matrix.one_apply_ne hij]
  have ham : IsSAmenableWith (odeToJetDAE f) odeToJetSig 0 (fun _ ↦ 1) t X :=
    ⟨hsig, htight, by rw [hjac, Matrix.det_one]; exact one_ne_zero⟩
  exact ⟨hsig, hcan, hval, hjac, ham, ⟨0, fun _ ↦ 1, ham⟩⟩

end StageZeroODE

/-! ### Section 3.3: Differentiating a DAE preserves `S`-amenability -/

section DiffRowOffsets

variable {ι : Type*} [DecidableEq ι]

/-- Normalized offset update for differentiating row `r`: subtract `1` from `c r`, and if the
result at `r` is `-1`, add `1` to every coordinate of `c` and `d`. -/
def diffRowOffsets (r : ι) (c d : ι → ℤ) : (ι → ℤ) × (ι → ℤ) :=
  let c' := Function.update c r (c r - 1)
  if c' r = -1 then (fun i ↦ c' i + 1, fun j ↦ d j + 1) else (c', d)
theorem diffRowOffsets_def (r : ι) (c d : ι → ℤ) : diffRowOffsets r c d =
    let c' := Function.update c r (c r - 1)
    if c' r = -1 then (fun i ↦ c' i + 1, fun j ↦ d j + 1) else (c', d) := by rfl

theorem diffRowOffsets_of_eq_zero {r : ι} {c d : ι → ℤ} (hcr : c r = 0) :
    diffRowOffsets r c d = (Function.update (fun i ↦ c i + 1) r 0, fun j ↦ d j + 1) := by
  rw [diffRowOffsets_def]; simp only [Function.update_self, hcr, zero_sub, ↓reduceIte,
    Prod.mk.injEq, and_true]; ext i; by_cases hir : i = r <;> simp [hir]

theorem diffRowOffsets_of_ne_zero {r : ι} {c d : ι → ℤ} (hcr : c r ≠ 0) :
    diffRowOffsets r c d = (Function.update c r (c r - 1), d) := by
  have hne : c r - 1 ≠ -1 := fun h ↦ hcr (by omega)
  rw [diffRowOffsets_def]; simp [hne]

end DiffRowOffsets

section DiffMultiOffsets

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Normalized multi-row differentiated offset operator `normalizeOffsets (c - k) d`. -/
def diffMultiOffsets (k : ι → ℕ) (c d : ι → ℤ) : (ι → ℤ) × (ι → ℤ) :=
  normalizeOffsets (fun i ↦ c i - k i) d
theorem diffMultiOffsets_def (k : ι → ℕ) (c d : ι → ℤ) :
    diffMultiOffsets k c d = normalizeOffsets (fun i ↦ c i - k i) d := by rfl
@[simp, grind =] theorem diffMultiOffsets_fst_apply (k : ι → ℕ) (c d : ι → ℤ) (i : ι) :
    (diffMultiOffsets k c d).1 i =
      c i - k i - Finset.univ.inf' Finset.univ_nonempty (fun r ↦ c r - k r) := by rfl
@[simp, grind =] theorem diffMultiOffsets_snd_apply (k : ι → ℕ) (c d : ι → ℤ) (j : ι) :
    (diffMultiOffsets k c d).2 j =
      d j - Finset.univ.inf' Finset.univ_nonempty (fun r ↦ c r - k r) := by rfl

private lemma finset_inf'_add_const (f : ι → ℤ) (m : ℤ) :
    Finset.univ.inf' Finset.univ_nonempty (fun i ↦ f i + m) =
      Finset.univ.inf' Finset.univ_nonempty f + m := by
  refine le_antisymm ?_ (Finset.le_inf' Finset.univ_nonempty _ fun i hi ↦ by
    have := Finset.inf'_le f hi; omega)
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f
  exact (Finset.inf'_le (fun i ↦ f i + m) (Finset.mem_univ i₀)).trans (by simp [hi₀])

/-- Additive semigroup law for `diffMultiOffsets`. -/
theorem diffMultiOffsets_add (k l : ι → ℕ) (c d : ι → ℤ) :
    diffMultiOffsets k (diffMultiOffsets l c d).1 (diffMultiOffsets l c d).2 =
      diffMultiOffsets (k + l) c d := by
  let γ := Finset.univ.inf' Finset.univ_nonempty fun r ↦ c r - l r
  have hfun : (fun r ↦ c r - l r - γ - k r) = fun r ↦ c r - ((k + l) r : ℤ) + (-γ) := by
    ext r; simp only [Pi.add_apply, Nat.cast_add]; ring
  ext i <;> dsimp only [diffMultiOffsets, normalizeOffsets] <;>
    rw [hfun, finset_inf'_add_const] <;> simp only [Pi.add_apply, Nat.cast_add] <;> ring

end DiffMultiOffsets

section DiffDAEPreservation

variable {𝕜 ι : Type*} [NontriviallyNormedField 𝕜] [Fintype ι] [DecidableEq ι]

/-- Additive semigroup law for `diffMultiDAE`. -/
theorem diffMultiDAE_add (k l : ι → ℕ) (F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜) :
    diffMultiDAE (k + l) F = diffMultiDAE k (diffMultiDAE l F) := by
  ext i t X; simp [Pi.add_apply, Function.iterate_add_apply]

/-- `diffRowOffsets r c d` preserves normalization and tightness under `diffRowSig r S`. -/
theorem isTightOffsets_diffRowOffsets {S : Matrix ι ι (WithBot ℤ)} {c d : ι → ℤ}
    (hc : IsNormalizedOffsets c) (ht : IsTightOffsets S c d) (r : ι) :
    IsNormalizedOffsets (diffRowOffsets r c d).1 ∧
      IsTightOffsets (diffRowSig r S) (diffRowOffsets r c d).1 (diffRowOffsets r c d).2 := by
  by_cases hcr : c r = 0
  · rw [diffRowOffsets_of_eq_zero hcr]
    refine ⟨⟨fun i ↦ ?_, fun _ ↦ ⟨r, by simp⟩⟩, by simpa [hcr] using ht.diffRowSig_shift r⟩
    by_cases hir : i = r
    · simp [hir]
    · simp only [Function.update_of_ne hir]; have := hc.1 i; omega
  · rw [diffRowOffsets_of_ne_zero hcr]
    have h1 : 1 ≤ c r := by have := hc.1 r; omega
    refine ⟨⟨fun i ↦ ?_, fun _ ↦ ?_⟩, ht.diffRowSig_of_one_le h1⟩
    · by_cases hir : i = r
      · subst hir; dsimp only; rw [Function.update_self]; omega
      · dsimp only; rw [Function.update_of_ne hir]; exact hc.1 i
    · obtain ⟨i₀, hi₀⟩ := hc.2 ⟨r⟩
      have hne : i₀ ≠ r := by rintro rfl; exact hcr hi₀
      exact ⟨i₀, by dsimp only; rw [Function.update_of_ne hne, hi₀]⟩

/-- `diffRowOffsets r c d` preserves `systemJacobian` on `diffRowDAE r F`. -/
theorem systemJacobian_diffRowOffsets {F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜} {S : Matrix ι ι (WithBot ℤ)}
    (hF : HasSignatureBound F S) {c d : ι → ℤ} (hv : IsFeasibleOffsets S c d)
    (r : ι) (t : 𝕜) (X : ι → ℕ → 𝕜) :
    systemJacobian (diffRowDAE r F) (diffRowOffsets r c d).1 (diffRowOffsets r c d).2 t X =
      systemJacobian F c d t X := by
  by_cases hcr : c r = 0
  · rw [diffRowOffsets_of_eq_zero hcr]; exact systemJacobian_diffRowDAE_of_eq_zero hF hv hcr t X
  · rw [diffRowOffsets_of_ne_zero hcr]; exact systemJacobian_diffRowDAE_sub_one hF hv r t X

/-- Single-row differentiation preserves HVT sets, normalized tight offsets, system Jacobians, and
`S`-amenability while incrementing `sigVal` by `1`. -/
theorem diffRowDAE_preserves_amenability {F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜} {S : Matrix ι ι (WithBot ℤ)}
    {c d : ι → ℤ} {t₀ : 𝕜} {X₀ : ι → ℕ → 𝕜}
    (hc : IsNormalizedOffsets c) (ham : IsSAmenableWith F S c d t₀ X₀) (r : ι) :
    (∀ σ, IsHighestValTransversal (diffRowSig r S) σ ↔ IsHighestValTransversal S σ) ∧
      IsNormalizedOffsets (diffRowOffsets r c d).1 ∧
      IsTightOffsets (diffRowSig r S) (diffRowOffsets r c d).1 (diffRowOffsets r c d).2 ∧
      (∀ t X, systemJacobian (diffRowDAE r F) (diffRowOffsets r c d).1
        (diffRowOffsets r c d).2 t X = systemJacobian F c d t X) ∧
      IsSAmenableWith (diffRowDAE r F) (diffRowSig r S)
        (diffRowOffsets r c d).1 (diffRowOffsets r c d).2 t₀ X₀ ∧
      sigVal (diffRowSig r S) = sigVal S + 1 := by
  rcases ham with ⟨hF, ht, hdet⟩
  obtain ⟨hnorm, htight⟩ := isTightOffsets_diffRowOffsets hc ht r
  have hjac := systemJacobian_diffRowOffsets hF ht.1 r
  exact ⟨isHighestValTransversal_diffRowSig_iff r S, hnorm, htight, hjac,
    ⟨hF.diffRowDAE r, htight, (hjac t₀ X₀).symm ▸ hdet⟩, sigVal_diffRowSig r S⟩

/-- `diffMultiOffsets k c d` is normalized and tight for `diffMultiSig k S`. -/
theorem isTightOffsets_diffMultiOffsets [Nonempty ι] {S : Matrix ι ι (WithBot ℤ)} {c d : ι → ℤ}
    (ht : IsTightOffsets S c d) (k : ι → ℕ) :
    IsNormalizedOffsets (diffMultiOffsets k c d).1 ∧
      IsTightOffsets (diffMultiSig k S) (diffMultiOffsets k c d).1 (diffMultiOffsets k c d).2 := by
  refine ⟨isNormalizedOffsets_normalizeOffsets_fst _ _, ?_⟩
  let M : ℤ := (Finset.univ.sup k : ℕ)
  have hkM : ∀ i, (k i : ℤ) ≤ c i + M := fun i ↦ by
    have h1 := ht.1.1 i
    have h2 : (k i : ℤ) ≤ M := Nat.cast_le.mpr (Finset.le_sup (f := k) (Finset.mem_univ i))
    omega
  have htM := ((ht.add_const (Nat.cast_nonneg _)).diffMultiSig hkM).normalizeOffsets
  have heq : normalizeOffsets (fun i ↦ c i + M - k i) (fun j ↦ d j + M) =
      diffMultiOffsets k c d := by
    have hfun : (fun i ↦ c i + M - k i) = fun i ↦ (c i - k i) + M := by ext; ring
    ext i <;> dsimp only [diffMultiOffsets, normalizeOffsets] <;>
      rw [hfun, finset_inf'_add_const] <;> ring
  rwa [heq] at htM

/-- `diffMultiOffsets k c d` preserves `systemJacobian` on `diffMultiDAE k F`. -/
theorem systemJacobian_diffMultiOffsets [Nonempty ι] {F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜}
    {S : Matrix ι ι (WithBot ℤ)} (hF : HasSignatureBound F S) {c d : ι → ℤ}
    (hv : IsFeasibleOffsets S c d) (k : ι → ℕ) (t : 𝕜) (X : ι → ℕ → 𝕜) :
    systemJacobian (diffMultiDAE k F) (diffMultiOffsets k c d).1
        (diffMultiOffsets k c d).2 t X = systemJacobian F c d t X := by
  let M : ℤ := (Finset.univ.sup k : ℕ)
  let γ := Finset.univ.inf' Finset.univ_nonempty fun i ↦ c i - k i
  have hkM : ∀ i, (k i : ℤ) ≤ c i + M := fun i ↦ by
    have h1 := hv.1 i
    have h2 : (k i : ℤ) ≤ M := Nat.cast_le.mpr (Finset.le_sup (f := k) (Finset.mem_univ i))
    omega
  rw [← systemJacobian_add_const (diffMultiDAE k F) _ _ (M + γ)]
  have hc_eq : (fun i ↦ (diffMultiOffsets k c d).1 i + (M + γ)) = fun i ↦ (c i + M) - k i := by
    ext i; simp only [diffMultiOffsets_fst_apply]; ring
  have hd_eq : (fun j ↦ (diffMultiOffsets k c d).2 j + (M + γ)) = fun j ↦ d j + M := by
    ext j; simp only [diffMultiOffsets_snd_apply]; ring
  rw [hc_eq, hd_eq, systemJacobian_diffMultiDAE hF (hv.add_const (Nat.cast_nonneg _)) hkM,
    systemJacobian_add_const]

/-- Multi-row differentiation preserves HVT sets, normalized tight offsets, system Jacobians, and
`S`-amenability while shifting `sigVal` upward by `∑ i, (k i : ℤ)`. -/
theorem diffMultiDAE_preserves_amenability [Nonempty ι] {F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜}
    {S : Matrix ι ι (WithBot ℤ)} {c d : ι → ℤ} {t₀ : 𝕜} {X₀ : ι → ℕ → 𝕜}
    (ham : IsSAmenableWith F S c d t₀ X₀) (k : ι → ℕ) :
    (∀ σ, IsHighestValTransversal (diffMultiSig k S) σ ↔ IsHighestValTransversal S σ) ∧
      IsNormalizedOffsets (diffMultiOffsets k c d).1 ∧
      IsTightOffsets (diffMultiSig k S) (diffMultiOffsets k c d).1 (diffMultiOffsets k c d).2 ∧
      (∀ t X, systemJacobian (diffMultiDAE k F) (diffMultiOffsets k c d).1
        (diffMultiOffsets k c d).2 t X = systemJacobian F c d t X) ∧
      IsSAmenableWith (diffMultiDAE k F) (diffMultiSig k S)
        (diffMultiOffsets k c d).1 (diffMultiOffsets k c d).2 t₀ X₀ ∧
      sigVal (diffMultiSig k S) = sigVal S + ((∑ i, (k i : ℤ) : ℤ) : WithBot ℤ) := by
  rcases ham with ⟨hF, ht, hdet⟩
  obtain ⟨hnorm, htight⟩ := isTightOffsets_diffMultiOffsets ht k
  have hjac := systemJacobian_diffMultiOffsets hF ht.1 k
  exact ⟨isHighestValTransversal_diffMultiSig_iff k S, hnorm, htight, hjac,
    ⟨hF.diffMultiDAE k, htight, (hjac t₀ X₀).symm ▸ hdet⟩, sigVal_diffMultiSig k S⟩

/-- Built-in initial-value solution equivalence on `Set.Ioo a b` for `diffMultiDAE k F`. -/
theorem isJetDAESolutionOn_diffMultiDAE_iff {F : ι → ℝ → (ι → ℕ → ℝ) → ℝ} {k : ι → ℕ}
    {x : ℝ → ι → ℝ} {a b t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo a b)
    (hdiff : ∀ i, ∀ m < k i,
      DifferentiableOn ℝ (fun s ↦ (totalJetDeriv^[m] (F i)) s (jetProlong x s)) (Set.Ioo a b))
    (hderiv : ∀ i, ∀ m < k i, ∀ t ∈ Set.Ioo a b,
      deriv (fun s ↦ (totalJetDeriv^[m] (F i)) s (jetProlong x s)) t =
        (totalJetDeriv^[m + 1] (F i)) t (jetProlong x t)) :
    IsJetDAESolutionOn F x (Set.Ioo a b) ↔
      IsJetDAESolutionOn (diffMultiDAE k F) x (Set.Ioo a b) ∧
        ∀ i, ∀ m < k i, (totalJetDeriv^[m] (F i)) t₀ (jetProlong x t₀) = 0 := by
  constructor
  · intro hsol
    have hall : ∀ i, ∀ m ≤ k i, ∀ t ∈ Set.Ioo a b,
        (totalJetDeriv^[m] (F i)) t (jetProlong x t) = 0 := by
      intro i m; induction m with
      | zero => exact fun _ t ht ↦ hsol t ht i
      | succ m ih =>
        intro hm t ht; rw [← hderiv i m (Nat.lt_of_succ_le hm) t ht]
        have hev : (fun s ↦ (totalJetDeriv^[m] (F i)) s (jetProlong x s)) =ᶠ[𝓝 t] 0 :=
          Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht)
            fun s hs ↦ ih (Nat.le_of_succ_le hm) s hs
        simpa using hev.deriv.self_of_nhds
    exact ⟨fun t ht i ↦ hall i (k i) le_rfl t ht, fun i m hm ↦ hall i m (le_of_lt hm) t₀ ht₀⟩
  · rintro ⟨hsol, hiv⟩
    have hall : ∀ i, ∀ n ≤ k i, ∀ t ∈ Set.Ioo a b,
        (totalJetDeriv^[k i - n] (F i)) t (jetProlong x t) = 0 := by
      intro i n; induction n with
      | zero => simpa using fun t ht ↦ hsol t ht i
      | succ n ih =>
        intro hn t ht
        let m := k i - (n + 1)
        have hm_lt : m < k i := by omega
        have hm_succ : m + 1 = k i - n := by omega
        have hzero : Set.EqOn
            (deriv fun s ↦ (totalJetDeriv^[m] (F i)) s (jetProlong x s)) 0 (Set.Ioo a b) :=
          fun s hs ↦ by rw [hderiv i m hm_lt s hs, hm_succ]; exact ih (Nat.le_of_succ_le hn) s hs
        exact (IsOpen.is_const_of_deriv_eq_zero isOpen_Ioo isPreconnected_Ioo
          (hdiff i m hm_lt) hzero ht ht₀).trans (hiv i m hm_lt)
    intro t ht i; simpa using hall i (k i) le_rfl t ht

/-- Built-in initial-value solution equivalence on `Set.Ioo a b` for `diffRowDAE r F`. -/
theorem isJetDAESolutionOn_diffRowDAE_iff {F : ι → ℝ → (ι → ℕ → ℝ) → ℝ} {r : ι}
    {x : ℝ → ι → ℝ} {a b t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo a b)
    (hdiff : DifferentiableOn ℝ (fun s ↦ F r s (jetProlong x s)) (Set.Ioo a b))
    (hderiv : ∀ t ∈ Set.Ioo a b,
      deriv (fun s ↦ F r s (jetProlong x s)) t = totalJetDeriv (F r) t (jetProlong x t)) :
    IsJetDAESolutionOn F x (Set.Ioo a b) ↔
      IsJetDAESolutionOn (diffRowDAE r F) x (Set.Ioo a b) ∧ F r t₀ (jetProlong x t₀) = 0 := by
  have heq : diffRowDAE r F = diffMultiDAE (Function.update 0 r 1) F :=
    (diffMultiDAE_update_succ 0 r F).symm
  rw [heq, isJetDAESolutionOn_diffMultiDAE_iff ht₀]
  · refine and_congr_right fun _ ↦ ⟨fun h ↦ h r 0 (by simp), fun h i m hm ↦ ?_⟩
    by_cases hir : i = r
    · subst hir; simp only [Function.update_self, Nat.lt_one_iff] at hm; subst hm; exact h
    · simp [hir] at hm
  · intro i m hm; by_cases hir : i = r
    · subst hir; simp only [Function.update_self, Nat.lt_one_iff] at hm; subst hm; exact hdiff
    · simp [hir] at hm
  · intro i m hm t ht; by_cases hir : i = r
    · subst hir; simp only [Function.update_self, Nat.lt_one_iff] at hm; subst hm
      exact hderiv t ht
    · simp [hir] at hm

end DiffDAEPreservation

/-! ### Appendix A Remark A.3: Structural index `ν_s = 1` vs. differentiation index `ν_d = 2` -/

section StructuralVsDiffIndex

/-- Two-variable zero-DOF DAE `F_0 = x_0 - sin t`, `F_1 = x_0' - x_1` (`TaylorSeries.tex`
lines 1947–1949) illustrating `sigVal = 0` ("ODE of size zero"), `ν_s = 1`, and `ν_d = 2`. -/
noncomputable def sinCosZeroSizeDAE (i : Fin 2) (t : ℝ) (X : Fin 2 → ℕ → ℝ) : ℝ :=
  if i = 0 then X 0 0 - Real.sin t else X 0 1 - X 1 0

theorem sinCosZeroSizeDAE_def (i : Fin 2) (t : ℝ) (X : Fin 2 → ℕ → ℝ) :
    sinCosZeroSizeDAE i t X = if i = 0 then X 0 0 - Real.sin t else X 0 1 - X 1 0 := by rfl

/-- Signature matrix `![![0, ⊥], ![1, 0]]` of `sinCosZeroSizeDAE`. -/
def sinCosZeroSizeSig : Matrix (Fin 2) (Fin 2) (WithBot ℤ) :=
  Matrix.of ![![0, ⊥], ![1, 0]]

theorem sinCosZeroSizeSig_def : sinCosZeroSizeSig = Matrix.of ![![0, ⊥], ![1, 0]] := by rfl

@[simp, grind =] theorem sinCosZeroSizeSig_apply (i j : Fin 2) :
    sinCosZeroSizeSig i j = ![![0, ⊥], ![1, 0]] i j := by rfl

/-- **Structural index `ν_s = 1` vs. differentiation index `ν_d = 2` (`TaylorSeries.tex`
Remark A.3)**: `sinCosZeroSizeDAE` has `sigVal = 0` (ODE of size zero), canonical offsets
`c = ![1, 0], d = ![1, 0]`, `structuralIndex c = 1` (`ν_s = 1`), global `S`-amenability with
`(systemJacobian ...).det = -1`, and unique global solution `x(t) = ![sin t, cos t]`; whereas any
feasible offset pair with `1 ≤ d 1` (needed so `x_1'` enters the differentiated system, `ν_d = 2`)
forces `2 ≤ c 0` and `1 ≤ c 1`. -/
theorem sinCosZeroSizeDAE_structural_vs_diff_index :
    HasSignatureBound sinCosZeroSizeDAE sinCosZeroSizeSig ∧
      sigVal sinCosZeroSizeSig = 0 ∧
      IsCanonicalOffsets sinCosZeroSizeSig ![1, 0] ![1, 0] ∧
      structuralIndex (![1, 0] : Fin 2 → ℤ) = 1 ∧
      (∀ t X, (systemJacobian sinCosZeroSizeDAE ![1, 0] ![1, 0] t X).det = -1 ∧
        IsSAmenableAt sinCosZeroSizeDAE sinCosZeroSizeSig t X) ∧
      (∀ x : ℝ → Fin 2 → ℝ,
        IsJetDAESolutionOn sinCosZeroSizeDAE x Set.univ ↔
          x = fun t ↦ ![Real.sin t, Real.cos t]) ∧
      ∀ c d : Fin 2 → ℤ, IsTightOffsets sinCosZeroSizeSig c d → 1 ≤ d 1 →
        2 ≤ c 0 ∧ 1 ≤ c 1 := by
  have hsig : HasSignatureBound sinCosZeroSizeDAE sinCosZeroSizeSig := by
    refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp, fun i j d hlt t X w ↦ ?_⟩
    rcases d with _ | _ | d <;> fin_cases i <;> fin_cases j <;>
      first | exact absurd hlt (by decide) | simp [sinCosZeroSizeDAE_def]
  have hfeas : IsFeasibleOffsets sinCosZeroSizeSig ![1, 0] ![1, 0] :=
    ⟨fun i ↦ by fin_cases i <;> simp, fun i j ↦ by fin_cases i <;> fin_cases j <;> simp⟩
  obtain ⟨hhvt, htight⟩ := isHighestValTransversal_and_isTightOffsets_of_forall_eq hfeas
    (σ := Equiv.refl (Fin 2)) fun i ↦ by fin_cases i <;> simp
  have hval : sigVal sinCosZeroSizeSig = 0 := by rw [htight.2]; simp [Fin.sum_univ_two]
  have hcan : IsCanonicalOffsets sinCosZeroSizeSig ![1, 0] ![1, 0] := by
    refine ⟨htight, fun c' d' ht' ↦ ?_⟩
    have hsl := (isTightOffsets_and_isHighestValTransversal_iff ht'.1 hhvt).mp ht'
    have h00 : d' 0 - c' 0 = 0 := WithBot.coe_inj.mp (by simpa using (hsl 0).symm)
    have h11 : d' 1 - c' 1 = 0 := WithBot.coe_inj.mp (by simpa using (hsl 1).symm)
    have h10 : 1 ≤ d' 0 - c' 1 := WithBot.coe_le_coe.mp (by simpa using ht'.1.entry_le 1 0)
    have hc1 : 0 ≤ c' 1 := ht'.1.nonneg_c 1
    exact ⟨fun i ↦ by fin_cases i <;> simp <;> omega,
      fun j ↦ by fin_cases j <;> simp <;> omega⟩
  have hdet : ∀ t X, (systemJacobian sinCosZeroSizeDAE ![1, 0] ![1, 0] t X).det = -1 :=
    fun t X ↦ by
      rw [Matrix.det_fin_two]
      simp [systemJacobian_apply, partialJet_def, sinCosZeroSizeDAE_def]
  have hsol_iff : ∀ x : ℝ → Fin 2 → ℝ,
      IsJetDAESolutionOn sinCosZeroSizeDAE x Set.univ ↔
        x = fun t ↦ ![Real.sin t, Real.cos t] := fun x ↦ by
    constructor
    · intro hsol
      have hx0 : ∀ t, x t 0 = Real.sin t := fun t ↦
        sub_eq_zero.mp (by simpa [sinCosZeroSizeDAE_def] using hsol t trivial 0)
      have hx1 : ∀ t, x t 1 = Real.cos t := fun t ↦ by
        have h1 : deriv (fun s ↦ x s 0) t = x t 1 :=
          sub_eq_zero.mp (by simpa [sinCosZeroSizeDAE_def, jetProlong_succ] using hsol t trivial 1)
        rw [← h1, show (fun s ↦ x s 0) = Real.sin from funext hx0, Real.deriv_sin]
      ext t j; fin_cases j <;> [exact hx0 t; exact hx1 t]
    · rintro rfl t _ i
      fin_cases i <;> simp [sinCosZeroSizeDAE_def, jetProlong_succ, Real.deriv_sin]
  refine ⟨hsig, hval, hcan, by rw [structuralIndex_def]; decide,
    fun t X ↦ ⟨hdet t X, ⟨![1, 0], ![1, 0], hsig, htight, by rw [hdet]; norm_num⟩⟩, hsol_iff,
    fun c d ht hd1 ↦ ?_⟩
  have hsl := (isTightOffsets_and_isHighestValTransversal_iff ht.1 hhvt).mp ht
  have h00 : d 0 - c 0 = 0 := WithBot.coe_inj.mp (by simpa using (hsl 0).symm)
  have h11 : d 1 - c 1 = 0 := WithBot.coe_inj.mp (by simpa using (hsl 1).symm)
  have h10 : 1 ≤ d 0 - c 1 := WithBot.coe_le_coe.mp (by simpa using ht.1.entry_le 1 0)
  omega

end StructuralVsDiffIndex

/-! ### Intended-domain non-vacuity witness -/

/-- Joint intended-domain non-vacuity witness on `daeIndexOneJet` over `ℝ` verifying simultaneous
satisfiability of nonempty subexpression extraction (`R = {0}`), trajectory lifting, and multi-row
DAE differentiation. -/
theorem exists_subexpr_and_diffDAE_witness :
    ∃ (Fbar : Fin 2 → ℝ → (Fin 2 → ℕ → ℝ) → ℝ → ℝ) (ψ : ℝ → (Fin 2 → ℕ → ℝ) → ℝ)
      (Sbar : Matrix (Option (Fin 2)) (Option (Fin 2)) (WithBot ℤ)),
      IsSubexprSigCompat {0} daeIndexOneSig Sbar ∧
      IsSAmenableAt (extractSubexprDAE daeIndexOneJet {0} Fbar ψ) Sbar 0
        (jetProlong (extendTraj ψ (fun s j ↦ if j = 0 then s else -1)) 0) ∧
      IsJetDAESolutionOn (extractSubexprDAE daeIndexOneJet {0} Fbar ψ)
        (extendTraj ψ (fun s j ↦ if j = 0 then s else -1)) (Set.Ioo (-1) 1) ∧
      IsSAmenableAt (diffMultiDAE (fun i ↦ if i = 1 then 1 else 0) daeIndexOneJet)
        (diffMultiSig (fun i ↦ if i = 1 then 1 else 0) daeIndexOneSig) 0 0 ∧
      sigVal (diffMultiSig (fun i ↦ if i = 1 then 1 else 0) daeIndexOneSig) = 1 := by
  obtain ⟨ham1, hsol1, _⟩ := exists_jetDAE_witnesses
  obtain ⟨_, _, hval1, _, _⟩ := isCanonicalOffsets_daeIndexOneSig
  obtain ⟨_, _, hsig1, _, _⟩ := ham1 0 0
  let Fbar : Fin 2 → ℝ → (Fin 2 → ℕ → ℝ) → ℝ → ℝ := fun _ _ X u ↦ X 0 1 + u
  let ψ : ℝ → (Fin 2 → ℕ → ℝ) → ℝ := fun _ X ↦ X 1 0
  let Sbar : Matrix (Option (Fin 2)) (Option (Fin 2)) (WithBot ℤ) :=
    Matrix.of fun o₁ o₂ ↦ match o₁, o₂ with
      | some i, some j => if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 0 then 0 else ⊥
      | some i, none => if i = 0 then 0 else ⊥
      | none, some j => if j = 1 then 0 else ⊥ | none, none => 0
  have hFbar : ∀ r ∈ ({0} : Finset (Fin 2)), ∀ t X,
      daeIndexOneJet r t X = Fbar r t X (ψ t X) := fun r hr t X ↦ by
    rw [Finset.mem_singleton.mp hr]
    change (if (0 : Fin 2) = 0 then X 0 1 + X 1 0 else X 0 0 - t) = X 0 1 + X 1 0; simp
  have hcompat : IsSubexprSigCompat {0} daeIndexOneSig Sbar :=
    isSubexprSigCompat_iff.mpr ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [Sbar],
      fun i _ ↦ by fin_cases i <;> simp [Sbar],
      fun i hi ↦ by fin_cases i <;> [exact absurd (Finset.mem_singleton_self 0) hi; rfl], rfl⟩
  have hSbar : HasSignatureBound (extractSubexprDAE daeIndexOneJet {0} Fbar ψ) Sbar := by
    refine ⟨fun o₁ o₂ ↦ match o₁, o₂ with
        | none, none => Or.inr le_rfl
        | none, some j => by fin_cases j <;> simp [Sbar]
        | some i, none => by fin_cases i <;> simp [Sbar]
        | some i, some j => by fin_cases i <;> fin_cases j <;> simp [Sbar],
      fun o₁ o₂ k hlt t Y w ↦ ?_⟩
    rcases o₁ with _ | i <;> rcases o₂ with _ | j
    · have hk : (0 : ℕ) ≠ k := by have := WithBot.coe_lt_coe.mp (by simpa [Sbar] using hlt); omega
      simp [updateJet_ne_ord hk]
    · fin_cases j
      · simp [ψ]
      · have hk : (0 : ℕ) ≠ k := by
          have := WithBot.coe_lt_coe.mp (by simpa [Sbar] using hlt); omega
        simp [ψ, updateJet_ne_ord hk]
    · fin_cases i
      · have hk : (0 : ℕ) ≠ k := by
          have := WithBot.coe_lt_coe.mp (by simpa [Sbar] using hlt); omega
        simp [Fbar, updateJet_ne_ord hk]
      · simp
    · fin_cases i <;> fin_cases j
      · have hk : (1 : ℕ) ≠ k := by have := WithBot.coe_lt_coe.mp (by simpa [Sbar] using hlt); omega
        simp [Fbar, updateJet_ne_ord hk]
      · simp [Fbar]
      · simpa using hsig1.2 1 0 k (by simpa [Sbar] using hlt) t (restrictJet Y) w
      · simpa using hsig1.2 1 1 k (by simp) t (restrictJet Y) w
  let x : ℝ → Fin 2 → ℝ := fun s j ↦ if j = 0 then s else -1
  have ham_bar : IsSAmenableAt (extractSubexprDAE daeIndexOneJet {0} Fbar ψ) Sbar 0
      (jetProlong (extendTraj ψ x) 0) :=
    isSAmenableAt_extractSubexprDAE (ham1 0 _) {0} hFbar hSbar hcompat (by simp)
      (fun _ _ j k ↦ by
        dsimp only [Fbar]; refine DifferentiableAt.add ?_ differentiableAt_snd
        by_cases h : (0 : Fin 2) = j ∧ (1 : ℕ) = k
        · rcases h with ⟨rfl, rfl⟩; simp
        · rw [show (fun p : ℝ × ℝ ↦ updateJet (restrictJet (jetProlong (extendTraj ψ x) 0))
              j k p.1 0 1) = fun _ ↦ restrictJet (jetProlong (extendTraj ψ x) 0) 0 1 by
            ext p; by_cases hj : (0 : Fin 2) = j
            · subst hj; exact updateJet_ne_ord (fun hk ↦ h ⟨rfl, hk⟩) _ _ _
            · exact updateJet_ne_var hj _ _ _ _]; exact differentiableAt_const _)
      fun j k ↦ by
        dsimp only [ψ]; by_cases h : (1 : Fin 2) = j ∧ (0 : ℕ) = k
        · rcases h with ⟨rfl, rfl⟩; simp
        · rw [show (fun w ↦ updateJet (restrictJet (jetProlong (extendTraj ψ x) 0)) j k w 1 0) =
              fun _ ↦ restrictJet (jetProlong (extendTraj ψ x) 0) 1 0 by
            ext w; by_cases hj : (1 : Fin 2) = j
            · subst hj; exact updateJet_ne_ord (fun hk ↦ h ⟨rfl, hk⟩) _ _ _
            · exact updateJet_ne_var hj _ _ _ _]; exact differentiableAt_const _
  have hsol_ioo : IsJetDAESolutionOn daeIndexOneJet x (Set.Ioo (-1) 1) :=
    fun t _ i ↦ hsol1 t trivial i
  exact ⟨Fbar, ψ, Sbar, hcompat, ham_bar, (extendTraj_isJetDAESolutionOn hFbar hsol_ioo).2,
    (ham1 0 0).diffMultiDAE _, by rw [sigVal_diffMultiSig, hval1]; decide⟩

end Papers.arxiv_2503_21078
