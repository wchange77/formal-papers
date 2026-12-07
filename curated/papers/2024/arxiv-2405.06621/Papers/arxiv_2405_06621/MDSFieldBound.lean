module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shobhit Bhatnagar, Biswadip Chakraborty, and P. Vijay Kumar, "On Streaming Codes for
Simultaneously Correcting Burst and Random Erasures", arXiv:2405.06621 (v1),
https://arxiv.org/abs/2405.06621v1. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.InformationTheory.Coding.MDSConjecture
public import Papers.arxiv_2405_06621.BurstPlusRandomChannel
public import Papers.arxiv_2405_06621.SublinearConstruction

import Mathlib.FieldTheory.Finite.GaloisField
import TauCeti.InformationTheory.Coding.Duality
import TauCeti.InformationTheory.Coding.Elementary.MinimumDistance
import TauCeti.LinearAlgebra.Basis.Semilinear

/-!
# Field-Size Lower Bound for $e > 1$ and Construction I Streaming Corollaries (`arXiv:2405.06621v1`)

Formalization of Section III Theorem 2 (MDS subcode reduction on the last $n - b$ coordinates and
field-size lower bound $q \ge n - b - 2$ for $e > 1$, plus unconditional bounds for $e = 2, 3$)
and the Section IV streaming-code corollary for Construction I of Shobhit Bhatnagar, Biswadip
Chakraborty, and P. Vijay Kumar, *On Streaming Codes for Simultaneously Correcting Burst and Random
Erasures*, `extended_v1.tex` (`arXiv:2405.06621v1`, lines
338–347 and 405–406).

## Main declarations

* `Papers.arxiv_2405_06621.tailRestrictLinearMap`,
  `Papers.arxiv_2405_06621.tailPuncturedCode`,
  `Papers.arxiv_2405_06621.isMDS_tailPuncturedCode_of_isBurstPlusRandomRecoverable`,
  `Papers.arxiv_2405_06621.isMDS_euclideanDual_tailPuncturedCode_of_isBurstPlusRandomRecoverable`,
  `Papers.arxiv_2405_06621.sub_sub_two_le_card_of_isBurstPlusRandomRecoverable`,
  `Papers.arxiv_2405_06621.sub_sub_one_le_card_of_isBurstPlusRandomRecoverable_two`,
  `Papers.arxiv_2405_06621.sub_sub_two_le_card_of_isBurstPlusRandomRecoverable_three`:
  Theorem 2 MDS subcode reduction and field-size lower bound $q \ge n - b - 2$ for $e > 1$.
* `Papers.arxiv_2405_06621.constructionOneStreamingEncoder`,
  `Papers.arxiv_2405_06621.exists_constructionOne_streamingCode_of_a_le_two`,
  `Papers.arxiv_2405_06621.exists_constructionOne_streamingCode_smallestPrimePow_of_a_le_two`,
  `Papers.arxiv_2405_06621.exists_constructionOne_streamingCode_of_a_le_three`, and
`Papers.arxiv_2405_06621.isBurstPlusRandomStreamingCode_constructionOneStreamingEncoder_of_le_two`
  / `..._of_le_three`:
  Section IV corollary constructing rate-optimal $(a, (b, 1), w, w - 1)$ streaming codes over
  sub-linear field sizes from Construction I.

## Source correspondence

* `extended_v1.tex` (`arXiv:2405.06621v1`):
  Section III Theorem 2 (lines 342–347) and Section IV Construction I streaming-code corollary
  (lines 405–406).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_06621

open InformationTheory PaperLib.InformationTheory
open scoped Matrix

/-! ### 5. Section III: Theorem 2 — MDS subcode reduction and field-size lower bound for `e > 1` -/

section TheoremTwo

/-- Linear projection `(Fin n → F) →ₗ[F] (Fin (n - b) → F)` onto the last `n - b` coordinates. -/
def tailRestrictLinearMap (F : Type*) [Semiring F] {n b : ℕ} (hbn : b ≤ n) :
    (Fin n → F) →ₗ[F] (Fin (n - b) → F) where
  toFun x j := x ⟨b + j.1, by omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Explicit unfolding equation for `tailRestrictLinearMap`. -/
theorem tailRestrictLinearMap_def (F : Type*) [Semiring F] {n b : ℕ} (hbn : b ≤ n) :
    tailRestrictLinearMap F hbn =
      { toFun := fun x j ↦ x ⟨b + j.1, by omega⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl } := rfl

@[simp, grind =]
theorem tailRestrictLinearMap_apply (F : Type*) [Semiring F] {n b : ℕ} (hbn : b ≤ n)
    (x : Fin n → F) (j : Fin (n - b)) :
    tailRestrictLinearMap F hbn x j = x ⟨b + j.1, by omega⟩ := rfl

/-- The punctured linear code `C.map (tailRestrictLinearMap F hbn) ≤ Fin (n - b) → F` on the last
`n - b` coordinates `[b : n - 1]` (Theorem 2 proof, lines 346–347). -/
def tailPuncturedCode {F : Type*} [Field F] {n b : ℕ} (hbn : b ≤ n)
    (C : TauCeti.LinearCode F (Fin n)) : TauCeti.LinearCode F (Fin (n - b)) :=
  C.map (tailRestrictLinearMap F hbn)

/-- Explicit unfolding equation for `tailPuncturedCode`. -/
theorem tailPuncturedCode_def {F : Type*} [Field F] {n b : ℕ} (hbn : b ≤ n)
    (C : TauCeti.LinearCode F (Fin n)) :
    tailPuncturedCode hbn C = C.map (tailRestrictLinearMap F hbn) := rfl

@[simp, grind =]
theorem mem_tailPuncturedCode_iff {F : Type*} [Field F] {n b : ℕ} (hbn : b ≤ n)
    {C : TauCeti.LinearCode F (Fin n)} {y : Fin (n - b) → F} :
    y ∈ tailPuncturedCode hbn C ↔
      ∃ x ∈ C, ∀ j : Fin (n - b), x ⟨b + j.1, by omega⟩ = y j := by
  rw [tailPuncturedCode_def, Submodule.mem_map]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, fun j ↦ congr_fun hxy j⟩,
    fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, funext hxy⟩⟩

/-- When `C` is `(b, e)` burst-plus-random recoverable (`b ≤ n`), restricting `C` to the last
`n - b` coordinates preserves dimension. -/
theorem finrank_tailPuncturedCode_of_isBurstPlusRandomRecoverable {F : Type*} [Field F]
    {n b e : ℕ} (hbn : b ≤ n) {C : TauCeti.LinearCode F (Fin n)}
    (hrec : IsBurstPlusRandomRecoverable b e C) :
    Module.finrank F (tailPuncturedCode hbn C) = Module.finrank F C := by
  let f : C →ₗ[F] (Fin (n - b) → F) := (tailRestrictLinearMap F hbn).domRestrict C
  have hrange : LinearMap.range f = tailPuncturedCode hbn C := by
    ext y; simp [f, tailPuncturedCode_def]
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc; rw [LinearMap.mem_ker] at hc; apply Subtype.ext
    refine (hrec (burstSet n 0 b) ⟨0, by simp⟩).eq_zero c.2 fun i hi ↦ ?_
    simp only [mem_burstSet_iff, zero_le, zero_add, true_and, not_lt] at hi
    have hidx : (⟨b + (i.1 - b), by have := i.2; omega⟩ : Fin n) = i :=
      Fin.ext (by dsimp only; omega)
    simpa [f, tailRestrictLinearMap_apply, hidx] using
      congr_fun hc ⟨i.1 - b, by have := i.2; omega⟩
  rw [← hrange, LinearMap.finrank_range_of_inj hinj]

/-- Every nonzero codeword of `tailPuncturedCode hbn C` has Hamming weight at least `e + 1` when
`C` is `(b, e)` burst-plus-random recoverable. -/
theorem add_one_le_hammingNorm_of_mem_tailPuncturedCode {F : Type*} [Field F] [DecidableEq F]
    {n b e : ℕ} (hbn : b ≤ n) {C : TauCeti.LinearCode F (Fin n)}
    (hrec : IsBurstPlusRandomRecoverable b e C) {y : Fin (n - b) → F}
    (hy : y ∈ tailPuncturedCode hbn C) (hy0 : y ≠ 0) :
    e + 1 ≤ hammingNorm y := by
  by_contra hlt
  obtain ⟨x, hxC, hxy⟩ := (mem_tailPuncturedCode_iff hbn).mp hy
  let φ : Fin (n - b) → Fin n := fun j ↦ ⟨b + j.1, by omega⟩
  let E : Set (Fin n) := burstSet n 0 b ∪ φ '' Function.support y
  have hpat : IsBurstPlusRandomPattern n b e E := by
    refine ⟨0, ?_⟩
    have hsub : E \ burstSet n 0 b ⊆ φ '' Function.support y := fun i ⟨hi1, hi2⟩ ↦
      hi1.resolve_left hi2
    calc (E \ burstSet n 0 b).ncard
        ≤ (φ '' Function.support y).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ (Function.support y).ncard := Set.ncard_image_le (Set.toFinite _)
      _ = hammingNorm y := (TauCeti.hammingNorm_eq_ncard_support y).symm
      _ ≤ e := by omega
  have hx0 : x = 0 := by
    refine (hrec E hpat).eq_zero hxC fun i hiE ↦ ?_
    simp only [E, Set.mem_union, mem_burstSet_iff, zero_le, zero_add, true_and,
      Set.mem_image, Function.mem_support, not_or, not_lt, not_exists, not_and] at hiE
    have hidx : φ ⟨i.1 - b, by have := i.2; omega⟩ = i := Fin.ext (by dsimp only [φ]; omega)
    have hy_zero : y ⟨i.1 - b, by have := i.2; omega⟩ = 0 := by
      by_contra hne; exact hiE.2 ⟨i.1 - b, by have := i.2; omega⟩ hne hidx
    rw [← hidx]; exact (hxy ⟨i.1 - b, by have := i.2; omega⟩).trans hy_zero
  apply hy0; ext j; rw [← hxy j, hx0, Pi.zero_apply, Pi.zero_apply]

/-- **Theorem 2 MDS Puncture Theorem (lines 345–347)**: if `C : TauCeti.LinearCode F (Fin n)` is
`(b, e)` burst-plus-random recoverable with `b + e < n` and `n - (b + e) ≤ Module.finrank F C`,
then `tailPuncturedCode` on the last `n - b` coordinates is an `[n - b, n - (b + e), e + 1]` MDS
code. -/
theorem isMDS_tailPuncturedCode_of_isBurstPlusRandomRecoverable
    {F : Type*} [Field F] [DecidableEq F] {n b e : ℕ} (hbew : b + e < n)
    {C : TauCeti.LinearCode F (Fin n)} (hdim : n - (b + e) ≤ Module.finrank F C)
    (hrec : IsBurstPlusRandomRecoverable b e C) :
    TauCeti.IsMDS (tailPuncturedCode (by omega : b ≤ n) C) ∧
      Module.finrank F (tailPuncturedCode (by omega : b ≤ n) C) = n - (b + e) ∧
      (tailPuncturedCode (by omega : b ≤ n) C : Set (Fin (n - b) → F)).hammingMinDist = e + 1 := by
  have hbn : b ≤ n := by omega
  have hfin_eq := finrank_tailPuncturedCode_of_isBurstPlusRandomRecoverable hbn hrec
  have hfin_le := finrank_le_sub_of_isBurstPlusRandomRecoverable hrec hbew.le
  have hCp_dim : Module.finrank F (tailPuncturedCode hbn C) = n - (b + e) := by omega
  have hCp_ne_bot : tailPuncturedCode hbn C ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hCp_dim; omega
  have hCp_add_ne_bot : (tailPuncturedCode hbn C).toAddSubgroup ≠ ⊥ :=
    fun h ↦ hCp_ne_bot (Submodule.toAddSubgroup_injective h)
  have hd_ge : e + 1 ≤ (tailPuncturedCode hbn C : Set (Fin (n - b) → F)).hammingMinDist := by
    have hlb : e + 1 ≤
        ((tailPuncturedCode hbn C).toAddSubgroup : Set (Fin (n - b) → F)).hammingMinDist := by
      rw [Set.le_hammingMinDist_iff_hammingNorm hCp_add_ne_bot]
      intro y hy hy0; exact add_one_le_hammingNorm_of_mem_tailPuncturedCode hbn hrec hy hy0
    simpa only [Submodule.coe_toAddSubgroup] using hlb
  have hsing := TauCeti.finrank_add_hammingMinDist_le_card_add_one hCp_ne_bot
  rw [Fintype.card_fin, hCp_dim] at hsing
  have hd_eq : (tailPuncturedCode hbn C : Set (Fin (n - b) → F)).hammingMinDist = e + 1 := by omega
  have hmds : TauCeti.IsMDS (tailPuncturedCode hbn C) := by
    rw [TauCeti.isMDS_iff_of_ne_bot hCp_ne_bot, Fintype.card_fin, hCp_dim, hd_eq]; omega
  exact ⟨hmds, hCp_dim, hd_eq⟩

/-- **Theorem 2 Dual `[n - b, e]` MDS Code (lines 346–347)**: when `1 ≤ e`, `b + e < n`,
`n - (b + e) ≤ Module.finrank F C`, and `C` is `(b, e)` burst-plus-random recoverable,
`(tailPuncturedCode (by omega) C).euclideanDual` is an `[n - b, e]` MDS code. -/
theorem isMDS_euclideanDual_tailPuncturedCode_of_isBurstPlusRandomRecoverable
    {F : Type*} [Field F] [DecidableEq F] {n b e : ℕ} (he : 1 ≤ e) (hbew : b + e < n)
    {C : TauCeti.LinearCode F (Fin n)} (hdim : n - (b + e) ≤ Module.finrank F C)
    (hrec : IsBurstPlusRandomRecoverable b e C) :
    TauCeti.IsMDS (tailPuncturedCode (by omega : b ≤ n) C).euclideanDual ∧
      Module.finrank F (tailPuncturedCode (by omega : b ≤ n) C).euclideanDual = e := by
  have hbn : b ≤ n := by omega
  obtain ⟨hmds, hCp_dim, -⟩ :=
    isMDS_tailPuncturedCode_of_isBurstPlusRandomRecoverable hbew hdim hrec
  have htop : tailPuncturedCode hbn C ≠ ⊤ := fun h ↦ by
    have htop_dim : Module.finrank F (tailPuncturedCode hbn C) = n - b := by
      rw [h, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    omega
  have hsum := Submodule.finrank_add_finrank_euclideanDual (tailPuncturedCode hbn C)
  rw [Fintype.card_fin, hCp_dim] at hsum
  exact ⟨hmds.euclideanDual htop, by omega⟩

/-- **Theorem 2 (Conditional on `InformationTheory.MDSConjectureFor`, lines 342–347)**: if `C` has
dimension at least `n - (b + e)` and is `(b, e)` burst-plus-random recoverable (`1 < e`,
`b + e + 1 < n`), then assuming `InformationTheory.MDSConjectureFor` on
`(tailPuncturedCode (by omega) C).euclideanDual`, one has `n - b - 2 ≤ Fintype.card F`. -/
theorem sub_sub_two_le_card_of_isBurstPlusRandomRecoverable_of_mdsConjectureFor
    {F : Type*} [Field F] [DecidableEq F] [Fintype F] {n b e : ℕ}
    (he : 1 < e) (hn : b + e + 1 < n)
    {C : TauCeti.LinearCode F (Fin n)} (hdim : n - (b + e) ≤ Module.finrank F C)
    (hrec : IsBurstPlusRandomRecoverable b e C)
    (hconj : InformationTheory.MDSConjectureFor F (Fin (n - b))
      (tailPuncturedCode (by omega : b ≤ n) C).euclideanDual) :
    n - b - 2 ≤ Fintype.card F := by
  obtain ⟨hmds, hdual_dim⟩ :=
    isMDS_euclideanDual_tailPuncturedCode_of_isBurstPlusRandomRecoverable
      (by omega : 1 ≤ e) (by omega : b + e < n) hdim hrec
  have hle := hconj.sub_two_le_card_of_add_two_le_card hmds
    (by rw [hdual_dim]; omega) (by rw [hdual_dim, Fintype.card_fin]; omega)
  simpa [Fintype.card_fin] using hle

/-- **Theorem 2 (Global `InformationTheory.MDSConjecture` form, lines 342–347)**: assuming
`InformationTheory.MDSConjecture`, every `[n, n - (b + e)]` linear code `C` over a finite field `F`
that recovers from any burst of length `b` along with `e > 1` random erasures (`b + e + 1 < n`)
satisfies `n - b - 2 ≤ Fintype.card F`. -/
theorem sub_sub_two_le_card_of_isBurstPlusRandomRecoverable
    {F : Type*} [Field F] [Fintype F] {n b e : ℕ}
    (hMDS : InformationTheory.MDSConjecture) (he : 1 < e) (hn : b + e + 1 < n)
    {C : TauCeti.LinearCode F (Fin n)} (hdim : n - (b + e) ≤ Module.finrank F C)
    (hrec : IsBurstPlusRandomRecoverable b e C) :
    n - b - 2 ≤ Fintype.card F := by
  classical
  have hbn : b ≤ n := by omega
  obtain ⟨hD_mds, hD_dim⟩ :=
    isMDS_euclideanDual_tailPuncturedCode_of_isBurstPlusRandomRecoverable
      (by omega : 1 ≤ e) (by omega : b + e < n) hdim hrec
  let D : TauCeti.LinearCode F (Fin (n - b)) := (tailPuncturedCode hbn C).euclideanDual
  change TauCeti.IsMDS D at hD_mds
  change Module.finrank F D = e at hD_dim
  obtain ⟨p, hchar, m, hp, hcard⟩ := FiniteField.card' F
  have : CharP F p := hchar
  have : Fact (Nat.Prime p) := ⟨hp⟩
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  let _ : Fintype (GaloisField p (m : ℕ)) := Fintype.ofFinite (GaloisField p (m : ℕ))
  let eF : F ≃ₐ[ZMod p] GaloisField p (m : ℕ) :=
    GaloisField.algEquivGaloisFieldOfFintype p (m : ℕ) hcard
  let σ : F →+* GaloisField p (m : ℕ) := eF.toRingEquiv.toRingHom
  let σ' : GaloisField p (m : ℕ) →+* F := eF.symm.toRingEquiv.toRingHom
  have : RingHomInvPair σ σ' :=
    ⟨RingHom.ext fun x ↦ eF.symm_apply_apply x, RingHom.ext fun y ↦ eF.apply_symm_apply y⟩
  have : RingHomInvPair σ' σ :=
    ⟨RingHom.ext fun y ↦ eF.apply_symm_apply y, RingHom.ext fun x ↦ eF.symm_apply_apply x⟩
  have : RingHomSurjective σ := ⟨fun y ↦ ⟨σ' y, eF.apply_symm_apply y⟩⟩
  let Φ : (Fin (n - b) → F) ≃ₛₗ[σ] (Fin (n - b) → GaloisField p (m : ℕ)) :=
    { toFun := fun x i ↦ σ (x i)
      invFun := fun y i ↦ σ' (y i)
      left_inv := fun x ↦ funext fun i ↦ eF.symm_apply_apply (x i)
      right_inv := fun y ↦ funext fun i ↦ eF.apply_symm_apply (y i)
      map_add' := fun x₁ x₂ ↦ funext fun i ↦ map_add σ (x₁ i) (x₂ i)
      map_smul' := fun r x ↦ funext fun i ↦ map_mul σ r (x i) }
  let D' : TauCeti.LinearCode (GaloisField p (m : ℕ)) (Fin (n - b)) := D.map Φ.toLinearMap
  let eD : D ≃ₛₗ[σ] D' :=
    { toFun := fun x ↦ ⟨Φ x.1, Submodule.mem_map_of_mem x.2⟩
      invFun := fun y ↦ ⟨Φ.symm y.1, by
        obtain ⟨x, hx, hxy⟩ := Submodule.mem_map.mp y.2
        rw [← hxy]
        change Φ.symm (Φ x) ∈ D
        rwa [Φ.symm_apply_apply]⟩
      left_inv := fun x ↦ Subtype.ext (Φ.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (Φ.apply_symm_apply y.1)
      map_add' := fun x₁ x₂ ↦ Subtype.ext (Φ.map_add x₁.1 x₂.1)
      map_smul' := fun r x ↦ Subtype.ext (Φ.map_smulₛₗ r x.1) }
  have hD'_dim : Module.finrank (GaloisField p (m : ℕ)) D' = e :=
    eD.finrank_eqₛₗ.symm.trans hD_dim
  have hD'_ne_bot : D' ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hD'_dim; omega
  have hD_ne_bot : D ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hD_dim; omega
  have hD_dist : (D : Set (Fin (n - b) → F)).hammingMinDist = n - b - e + 1 := by
    rw [hD_mds.hammingMinDist_eq, Fintype.card_fin, hD_dim]
  have hD'_add_ne_bot : D'.toAddSubgroup ≠ ⊥ :=
    fun h ↦ hD'_ne_bot (Submodule.toAddSubgroup_injective h)
  have hnorm_eq : ∀ x : Fin (n - b) → F, hammingNorm (Φ.toLinearMap x) = hammingNorm x :=
    fun x ↦ by
      rw [TauCeti.hammingNorm_eq_ncard_support, TauCeti.hammingNorm_eq_ncard_support]
      congr 1; ext i; change eF (x i) ≠ 0 ↔ x i ≠ 0; simp
  have hd'_ge : n - b - e + 1 ≤
      (D' : Set (Fin (n - b) → GaloisField p (m : ℕ))).hammingMinDist := by
    have hlb : n - b - e + 1 ≤
        (D'.toAddSubgroup : Set (Fin (n - b) → GaloisField p (m : ℕ))).hammingMinDist := by
      rw [Set.le_hammingMinDist_iff_hammingNorm hD'_add_ne_bot]
      intro y hy hy0
      obtain ⟨x, hxD, rfl⟩ := Submodule.mem_map.mp hy
      have hx0 : x ≠ 0 := fun h0 ↦ hy0 (by simp [h0])
      rw [hnorm_eq x, ← hD_dist]
      exact Set.hammingMinDist_le_hammingNorm D.zero_mem hxD hx0
    simpa only [Submodule.coe_toAddSubgroup] using hlb
  have hsing := TauCeti.finrank_add_hammingMinDist_le_card_add_one hD'_ne_bot
  rw [Fintype.card_fin, hD'_dim] at hsing
  have hD'_mds : TauCeti.IsMDS D' := by
    rw [TauCeti.isMDS_iff_of_ne_bot hD'_ne_bot, Fintype.card_fin, hD'_dim]; omega
  have hconj := hMDS.mdsConjectureFor D'
  have hle := hconj.sub_two_le_card_of_add_two_le_card hD'_mds
    (by rw [hD'_dim]; omega) (by rw [hD'_dim, Fintype.card_fin]; omega)
  rw [Fintype.card_fin] at hle
  exact hle.trans_eq (Fintype.card_congr eF.symm.toEquiv)

/-- **Unconditional Theorem 2 for `e = 2`**: every `[n, n - (b + 2)]` `(b, 2)` burst-plus-random
recoverable linear code `C` (`b + 2 < n`) unconditionally satisfies `n - b - 1 ≤ Fintype.card F`. -/
theorem sub_sub_one_le_card_of_isBurstPlusRandomRecoverable_two
    {F : Type*} [Field F] [Fintype F] {n b : ℕ} (hn : b + 2 < n)
    {C : TauCeti.LinearCode F (Fin n)} (hdim : n - (b + 2) ≤ Module.finrank F C)
    (hrec : IsBurstPlusRandomRecoverable b 2 C) :
    n - b - 1 ≤ Fintype.card F := by
  classical
  obtain ⟨hmds, hdual_dim⟩ :=
    isMDS_euclideanDual_tailPuncturedCode_of_isBurstPlusRandomRecoverable
      (by decide : 1 ≤ 2) hn hdim hrec
  have hle := card_le_add_one_of_isMDS_of_finrank_eq_two hmds hdual_dim
  rw [Fintype.card_fin] at hle; omega

/-- **Unconditional Theorem 2 for `e = 3`**: every `[n, n - (b + 3)]` `(b, 3)` burst-plus-random
recoverable linear code `C` (`b + 3 < n`) unconditionally satisfies `n - b - 2 ≤ Fintype.card F`. -/
theorem sub_sub_two_le_card_of_isBurstPlusRandomRecoverable_three
    {F : Type*} [Field F] [Fintype F] {n b : ℕ} (hn : b + 3 < n)
    {C : TauCeti.LinearCode F (Fin n)} (hdim : n - (b + 3) ≤ Module.finrank F C)
    (hrec : IsBurstPlusRandomRecoverable b 3 C) :
    n - b - 2 ≤ Fintype.card F := by
  classical
  obtain ⟨hmds, hdual_dim⟩ :=
    isMDS_euclideanDual_tailPuncturedCode_of_isBurstPlusRandomRecoverable
      (by decide : 1 ≤ 3) hn hdim hrec
  have hle := card_le_add_two_of_isMDS_of_finrank_eq_three hmds hdual_dim
  rw [Fintype.card_fin] at hle; omega

end TheoremTwo

/-! ### 6. Section IV: Sub-linear field-size `(a, (b, 1), w, w - 1)` DE streaming codes -/

section ConstructionOneStreaming

/-- Recoverability of the last `b + 1` coordinates of `constructionOneCode b 1 w α` (line 405). -/
theorem isSubsetRecoverableFromCompl_constructionOneCode_last {F : Type*} [Field F]
    {b w : ℕ} {α : F} (hb : 1 ≤ b) (hα0 : α ≠ 0)
    (hαinj : Set.InjOn (fun j : ℕ ↦ α ^ j) (Set.Iio (ceilDiv w b - 1))) :
    IsSubsetRecoverableFromCompl (constructionOneCode b 1 w α)
      {i : Fin w | w - (b + 1) ≤ i.1} := by
  rw [constructionOneCode_def, isSubsetRecoverableFromCompl_checkedBy_iff_linearIndepOn_col]
  exact linearIndepOn_col_constructionOneParityCheck_last le_rfl hb (one_dvd b) hα0 hαinj

/-- Diagonal-embedding packet-stream encoder `(ℕ → Fin (w - (b + 1)) → F) →ₗ[F] (ℕ → Fin w → F)`
from the unique systematic scalar encoder of `constructionOneCode b 1 w α` (lines 405–406). -/
noncomputable def constructionOneStreamingEncoder {F : Type*} [Field F]
    {b w : ℕ} {α : F} (hb : 1 ≤ b) (hbw : b + 1 ≤ w) (hα0 : α ≠ 0)
    (hαinj : Set.InjOn (fun j : ℕ ↦ α ^ j) (Set.Iio (ceilDiv w b - 1))) :
    (ℕ → Fin (w - (b + 1)) → F) →ₗ[F] (ℕ → Fin w → F) :=
  diagonalEmbed (systematicScalarEncoder (Nat.sub_le w (b + 1))
    (finrank_constructionOneCode le_rfl hb (one_dvd b) hbw hα0 hαinj).ge
    (isSubsetRecoverableFromCompl_constructionOneCode_last hb hα0 hαinj))

/-- Explicit unfolding equation for `constructionOneStreamingEncoder`. -/
theorem constructionOneStreamingEncoder_def {F : Type*} [Field F]
    {b w : ℕ} {α : F} (hb : 1 ≤ b) (hbw : b + 1 ≤ w) (hα0 : α ≠ 0)
    (hαinj : Set.InjOn (fun j : ℕ ↦ α ^ j) (Set.Iio (ceilDiv w b - 1))) :
    constructionOneStreamingEncoder hb hbw hα0 hαinj =
      diagonalEmbed (systematicScalarEncoder (Nat.sub_le w (b + 1))
        (finrank_constructionOneCode le_rfl hb (one_dvd b) hbw hα0 hαinj).ge
        (isSubsetRecoverableFromCompl_constructionOneCode_last hb hα0 hαinj)) := rfl

/-- Causality of `constructionOneStreamingEncoder`. -/
theorem isCausalPacketEncoder_constructionOneStreamingEncoder {F : Type*} [Field F]
    {b w : ℕ} {α : F} (hb : 1 ≤ b) (hbw : b + 1 ≤ w) (hα0 : α ≠ 0)
    (hαinj : Set.InjOn (fun j : ℕ ↦ α ^ j) (Set.Iio (ceilDiv w b - 1))) :
    IsCausalPacketEncoder (constructionOneStreamingEncoder hb hbw hα0 hαinj) :=
  isCausalPacketEncoder_diagonalEmbed (systematicScalarEncoder_apply_castLE _ _ _)

/-- Systematicity of `constructionOneStreamingEncoder`. -/
theorem isSystematicPacketEncoder_constructionOneStreamingEncoder {F : Type*} [Field F]
    {b w : ℕ} {α : F} (hb : 1 ≤ b) (hbw : b + 1 ≤ w) (hα0 : α ≠ 0)
    (hαinj : Set.InjOn (fun j : ℕ ↦ α ^ j) (Set.Iio (ceilDiv w b - 1))) :
    IsSystematicPacketEncoder (Nat.sub_le w (b + 1))
      (constructionOneStreamingEncoder hb hbw hα0 hαinj) :=
  isSystematicPacketEncoder_diagonalEmbed (systematicScalarEncoder_apply_castLE _ _ _)

/-- **Construction I streaming code for `a ≤ 2` and all `w > b + 1`**
(Section IV, lines 405–406). -/
theorem isBurstPlusRandomStreamingCode_constructionOneStreamingEncoder_of_le_two
    {F : Type*} [Field F] {a b w : ℕ} {α : F}
    (ha : a ≤ 2) (hb : 1 ≤ b) (hbw : b + 1 < w) (hα0 : α ≠ 0)
    (hαinj : Set.InjOn (fun j : ℕ ↦ α ^ j) (Set.Iio (ceilDiv w b - 1))) :
    IsBurstPlusRandomStreamingCode a b 1 w (w - 1)
      (constructionOneStreamingEncoder hb hbw.le hα0 hαinj) := by
  classical
  have hbe : IsBurstPlusRandomRecoverable b 1 (constructionOneCode b 1 w α) :=
    (isTwoBurstRecoverable_iff_isBurstPlusRandomRecoverable _).mp
      (isTwoBurstRecoverable_constructionOneCode le_rfl hb (one_dvd b) hα0 hαinj)
  have hd : a + 1 ≤ (constructionOneCode b 1 w α : Set (Fin w → F)).hammingMinDist :=
    (Nat.add_le_add_right ha 1).trans
      (three_le_hammingMinDist_constructionOneCode le_rfl hb (one_dvd b) hbw hα0 hαinj)
  exact isBurstPlusRandomStreamingCode_diagonalEmbed_of_le_hammingMinDist le_rfl hbe hd
    (systematicScalarEncoder_mem _ _ _) (systematicScalarEncoder_apply_castLE _ _ _)

/-- **Construction I streaming code for `a ≤ 3` and `b + 1 < w ≤ 2 * b` (lines 405–406)**. -/
theorem isBurstPlusRandomStreamingCode_constructionOneStreamingEncoder_of_le_three
    {F : Type*} [Field F] {a b w : ℕ} {α : F}
    (ha : a ≤ 3) (hb : 1 ≤ b) (hbw : b + 1 < w) (hw2b : w ≤ 2 * b) (hα0 : α ≠ 0)
    (hαinj : Set.InjOn (fun j : ℕ ↦ α ^ j) (Set.Iio (ceilDiv w b - 1))) :
    IsBurstPlusRandomStreamingCode a b 1 w (w - 1)
      (constructionOneStreamingEncoder hb hbw.le hα0 hαinj) := by
  classical
  have hbe : IsBurstPlusRandomRecoverable b 1 (constructionOneCode b 1 w α) :=
    (isTwoBurstRecoverable_iff_isBurstPlusRandomRecoverable _).mp
      (isTwoBurstRecoverable_constructionOneCode le_rfl hb (one_dvd b) hα0 hαinj)
  have hd4 := hammingMinDist_constructionOneCode_of_le_two_mul le_rfl hb (one_dvd b) hbw hw2b
    hα0 hαinj
  have hd : a + 1 ≤ (constructionOneCode b 1 w α : Set (Fin w → F)).hammingMinDist := by
    rw [hd4]; omega
  exact isBurstPlusRandomStreamingCode_diagonalEmbed_of_le_hammingMinDist le_rfl hbe hd
    (systematicScalarEncoder_mem _ _ _) (systematicScalarEncoder_apply_castLE _ _ _)

/-- **Sub-linear field-size existence of rate-optimal `(a, (b, 1), w, w - 1)` DE streaming codes for
`a ≤ 2` (Section IV, lines 405–406)**. -/
theorem exists_constructionOne_streamingCode_of_a_le_two
    {F : Type*} [Field F] [Finite F] {a b w : ℕ}
    (ha : a ≤ 2) (hb : 1 ≤ b) (hbw : b + 1 < w) (hcard : ceilDiv w b ≤ Nat.card F) :
    ∃ enc : (ℕ → Fin (w - (b + 1)) → F) →ₗ[F] (ℕ → Fin w → F),
      IsCausalPacketEncoder enc ∧
      IsSystematicPacketEncoder (Nat.sub_le w (b + 1)) enc ∧
      IsBurstPlusRandomStreamingCode a b 1 w (w - 1) enc ∧
      ((w - (b + 1) : ℕ) : ℚ) / (w : ℚ) = burstPlusRandomOptRate w b 1 := by
  obtain ⟨α, hα0, hord⟩ := exists_lt_orderOf_of_le_natCard hcard
  have hαinj := injOn_pow_Iio_of_lt_orderOf hord
  exact ⟨constructionOneStreamingEncoder hb hbw.le hα0 hαinj,
    isCausalPacketEncoder_constructionOneStreamingEncoder hb hbw.le hα0 hαinj,
    isSystematicPacketEncoder_constructionOneStreamingEncoder hb hbw.le hα0 hαinj,
    isBurstPlusRandomStreamingCode_constructionOneStreamingEncoder_of_le_two ha hb hbw hα0 hαinj,
    rfl⟩

/-- **Binary/sub-linear field-size existence of rate-optimal `(a, (b, 1), w, w - 1)` DE streaming
codes for `a ≤ 3` and `b + 1 < w ≤ 2 * b` (Section IV, lines 405–406)**. -/
theorem exists_constructionOne_streamingCode_of_a_le_three
    {F : Type*} [Field F] [Finite F] {a b w : ℕ}
    (ha : a ≤ 3) (hb : 1 ≤ b) (hbw : b + 1 < w) (hw2b : w ≤ 2 * b) :
    ∃ enc : (ℕ → Fin (w - (b + 1)) → F) →ₗ[F] (ℕ → Fin w → F),
      IsCausalPacketEncoder enc ∧
      IsSystematicPacketEncoder (Nat.sub_le w (b + 1)) enc ∧
      IsBurstPlusRandomStreamingCode a b 1 w (w - 1) enc ∧
      ((w - (b + 1) : ℕ) : ℚ) / (w : ℚ) = burstPlusRandomOptRate w b 1 := by
  have hcard : ceilDiv w b ≤ Nat.card F := by
    rw [ceilDiv_eq_two (by omega) hw2b]; exact Finite.one_lt_card.nat_succ_le
  obtain ⟨α, hα0, hord⟩ := exists_lt_orderOf_of_le_natCard hcard
  have hαinj := injOn_pow_Iio_of_lt_orderOf hord
  exact ⟨constructionOneStreamingEncoder hb hbw.le hα0 hαinj,
    isCausalPacketEncoder_constructionOneStreamingEncoder hb hbw.le hα0 hαinj,
    isSystematicPacketEncoder_constructionOneStreamingEncoder hb hbw.le hα0 hαinj,
    isBurstPlusRandomStreamingCode_constructionOneStreamingEncoder_of_le_three ha hb hbw hw2b
      hα0 hαinj,
    rfl⟩

/-- **Smallest-prime-power realization of Construction I DE streaming codes for `a ≤ 2`
(Section IV, lines 362, 405–406)**: for `a ≤ 2`, `1 ≤ b`, and `b + 1 < w`, letting
`q' = smallestPrimePowGe (ceilDiv w b) ≤ 2 * (ceilDiv w b - 1)`, there exists a finite field `F` of
cardinality `q'` and a causal, systematic `(a, (b, 1), w, w - 1)` DE streaming code over `F`
achieving the optimal rate `burstPlusRandomOptRate w b 1`. -/
theorem exists_constructionOne_streamingCode_smallestPrimePow_of_a_le_two
    {a b w : ℕ} (ha : a ≤ 2) (hb : 1 ≤ b) (hbw : b + 1 < w) :
    let q' := smallestPrimePowGe (ceilDiv w b)
    IsPrimePow q' ∧
    ceilDiv w b ≤ q' ∧
    q' ≤ 2 * (ceilDiv w b - 1) ∧
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F),
      Fintype.card F = q' ∧
      ∃ enc : (ℕ → Fin (w - (b + 1)) → F) →ₗ[F] (ℕ → Fin w → F),
        IsCausalPacketEncoder enc ∧
        IsSystematicPacketEncoder (Nat.sub_le w (b + 1)) enc ∧
        IsBurstPlusRandomStreamingCode a b 1 w (w - 1) enc ∧
        ((w - (b + 1) : ℕ) : ℚ) / (w : ℚ) = burstPlusRandomOptRate w b 1 := by
  dsimp only
  obtain ⟨hpp, hle, h2mul, F, _, _, _, α, hcard, hα0, hord, -⟩ :=
    exists_constructionOneCode_smallestPrimePow (b₁ := b) (b₂ := 1) (n := w) le_rfl hb
      (one_dvd b) hbw
  have hαinj := injOn_pow_Iio_of_lt_orderOf hord
  exact ⟨hpp, hle, h2mul, F, inferInstance, inferInstance, inferInstance, hcard,
    constructionOneStreamingEncoder hb hbw.le hα0 hαinj,
    isCausalPacketEncoder_constructionOneStreamingEncoder hb hbw.le hα0 hαinj,
    isSystematicPacketEncoder_constructionOneStreamingEncoder hb hbw.le hα0 hαinj,
    isBurstPlusRandomStreamingCode_constructionOneStreamingEncoder_of_le_two ha hb hbw hα0 hαinj,
    rfl⟩

end ConstructionOneStreaming

end Papers.arxiv_2405_06621
