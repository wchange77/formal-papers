module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinayak Ramkumar, Netanel Raviv, Itzhak
   Tamo, "Access-Redundancy Tradeoffs in Quantized Linear Computations", arXiv:2305.06101v2,
   https://arxiv.org/abs/2305.06101, DOI: https://doi.org/10.1109/tit.2024.3425808. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_06101.Protocol
public import PaperLib.InformationTheory.Coding.CoveringRate

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Linear-Decoding Lower Bounds and Asymptotic Binary-Entropy Tradeoffs

Formalizes quantized cube intersections with real linear subspaces, combinatorial and systematic
finite lower bounds for linearly-decodable protocols, logarithmic binomial-entropy bounds, and
asymptotic binary-entropy lower bounds for `pmOneSet` and general finite alphabets `A` under
standard Lean axioms (`arXiv:2305.06101v2`, Sections III.D and VIII).

## Main declarations

* `Papers.«arxiv-2305.06101».natCard_coeffVectors_inter_submodule_le_finrank`,
  `Papers.«arxiv-2305.06101».natCard_pmOneSet_inter_submodule_le`: subspace intersection bounds.
* `Papers.«arxiv-2305.06101».card_pow_le_choose_mul_pow`,
  `Papers.«arxiv-2305.06101».two_pow_le_choose_mul_two_pow`,
  `Papers.«arxiv-2305.06101».card_pow_le_choose_sub_choose_mul_pow`,
  `Papers.«arxiv-2305.06101».two_pow_sub_le_choose_sub_choose`: finite and systematic bounds.
* `Papers.«arxiv-2305.06101».one_le_div_add_logb_choose_div`,
  `Papers.«arxiv-2305.06101».logb_choose_entropy_sandwich`,
  `Papers.«arxiv-2305.06101».logb_card_mul_one_sub_div_le_qaryEntropyBase`,
  `Papers.«arxiv-2305.06101».one_sub_div_le_qaryEntropyBase_pmOne`,
  `Papers.«arxiv-2305.06101».one_sub_div_le_qaryEntropyBase_twoValued`,
  `Papers.«arxiv-2305.06101».mul_one_sub_div_le_qaryEntropyBase_two_pow`: logarithmic,
  binomial-entropy, and asymptotic binary-entropy lower bounds.

## Source correspondence

Sections III.D and VIII of `Acess_full.tex` (`arXiv:2305.06101v2`):
* Subspace bound (line 641), `\label{theorem:bound}` (line 644), `\label{theorem:boundgeneral}`
  (line 1273), and systematic improvement (line 669): Sections 1–3.
* `\label{equation:bound1}`, `\label{equation:boundFinal}`, and `\label{equation:boundgeneral}`
  (lines 654–668, 1276–1279): Section 4.
-/

public section

namespace Papers.arxiv_2305_06101

/-! ### 1. Quantized cube intersections with linear subspaces -/

private def tailLinearMap (k : ℕ) : (Fin (k + 1) → ℝ) →ₗ[ℝ] (Fin k → ℝ) where
  toFun := Fin.tail
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma eq_of_zero_and_tail_eq {k : ℕ} {u v : Fin (k + 1) → ℝ}
    (h0 : u 0 = v 0) (ht : Fin.tail u = Fin.tail v) : u = v := by
  ext j; refine Fin.cases h0 (fun i ↦ congrFun ht i) j

private lemma card_piFinset_filter_mem_le :
    ∀ {k M : ℕ} (S : Fin k → Finset ℝ), (∀ j, (S j).card ≤ M) →
      ∀ (V : Submodule ℝ (Fin k → ℝ)) [DecidablePred (· ∈ V)],
        ((Fintype.piFinset S).filter (· ∈ V)).card ≤ M ^ Module.finrank ℝ V
  | 0, M, S, _, V, _ => by
    have hfin : Module.finrank ℝ V = 0 := Module.finrank_zero_of_subsingleton
    rw [hfin, pow_zero]
    exact (Finset.card_le_univ _).trans (by simp)
  | k + 1, M, S, hS, V, _ => by
    classical
    let π : V →ₗ[ℝ] ℝ := (LinearMap.proj (0 : Fin (k + 1))).comp V.subtype
    by_cases hzero : ∀ v ∈ V, v 0 = 0
    · let f : V →ₗ[ℝ] (Fin k → ℝ) := (tailLinearMap k).comp V.subtype
      have hfinj : Function.Injective f := fun u v huv ↦ Subtype.ext <|
        eq_of_zero_and_tail_eq ((hzero u.1 u.2).trans (hzero v.1 v.2).symm) huv
      let W : Submodule ℝ (Fin k → ℝ) := LinearMap.range f
      have hrank : Module.finrank ℝ W = Module.finrank ℝ V :=
        (LinearEquiv.ofInjective f hfinj).finrank_eq.symm
      have hsub : ((Fintype.piFinset S).filter (· ∈ V)).card ≤
          ((Fintype.piFinset (Fin.tail S)).filter (· ∈ W)).card := by
        refine Finset.card_le_card_of_injOn Fin.tail (fun w hw ↦ ?_) (fun w₁ hw₁ w₂ hw₂ ht ↦ ?_)
        · obtain ⟨hwS, hwV⟩ := Finset.mem_filter.mp hw
          refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j ↦
            Fintype.mem_piFinset.mp hwS j.succ, ⟨⟨w, hwV⟩, rfl⟩⟩
        · exact eq_of_zero_and_tail_eq
            ((hzero w₁ (Finset.mem_filter.mp hw₁).2).trans
              (hzero w₂ (Finset.mem_filter.mp hw₂).2).symm) ht
      exact hsub.trans ((card_piFinset_filter_mem_le (Fin.tail S) (fun j ↦ hS j.succ) W).trans_eq
        (by rw [hrank]))
    · push Not at hzero
      obtain ⟨v₀, hv₀, hv₀0⟩ := hzero
      let u₀ : Fin (k + 1) → ℝ := (v₀ 0)⁻¹ • v₀
      have hu₀ : u₀ ∈ V := Submodule.smul_mem V _ hv₀
      have hu₀0 : u₀ 0 = 1 := by simp [u₀, inv_mul_cancel₀ hv₀0]
      let K : Submodule ℝ V := LinearMap.ker π
      let f : K →ₗ[ℝ] (Fin k → ℝ) := (tailLinearMap k).comp (V.subtype.comp K.subtype)
      have hfinj : Function.Injective f := fun u v huv ↦ Subtype.ext <| Subtype.ext <|
        eq_of_zero_and_tail_eq ((LinearMap.mem_ker.mp u.2).trans (LinearMap.mem_ker.mp v.2).symm)
          huv
      let W : Submodule ℝ (Fin k → ℝ) := LinearMap.range f
      have hW_rank : Module.finrank ℝ W = Module.finrank ℝ K :=
        (LinearEquiv.ofInjective f hfinj).finrank_eq.symm
      have hπ_surj : Function.Surjective π := fun r ↦
        ⟨r • ⟨u₀, hu₀⟩, by simp [π, hu₀0]⟩
      have hπ_rank : Module.finrank ℝ (LinearMap.range π) = 1 := by
        rw [LinearMap.range_eq_top.mpr hπ_surj, finrank_top, Module.finrank_self]
      have hV_rank : Module.finrank ℝ V = Module.finrank ℝ W + 1 := by
        have hrn : Module.finrank ℝ (LinearMap.range π) + Module.finrank ℝ K =
            Module.finrank ℝ V := LinearMap.finrank_range_add_finrank_ker π
        rw [hπ_rank, ← hW_rank] at hrn
        omega
      let F : Finset (Fin (k + 1) → ℝ) := (Fintype.piFinset S).filter (· ∈ V)
      have hcov : F ⊆ (S 0).biUnion (fun a ↦ F.filter (fun w ↦ w 0 = a)) := fun w hw ↦
        Finset.mem_biUnion.mpr ⟨w 0, Fintype.mem_piFinset.mp (Finset.mem_filter.mp hw).1 0,
          Finset.mem_filter.mpr ⟨hw, rfl⟩⟩
      have hfiber : ∀ a ∈ S 0, (F.filter (fun w ↦ w 0 = a)).card ≤ M ^ Module.finrank ℝ W := by
        intro a _
        let Sa : Fin k → Finset ℝ := fun j ↦ (S j.succ).image (fun x ↦ x - a * u₀ j.succ)
        have hSa : ∀ j, (Sa j).card ≤ M := fun j ↦ Finset.card_image_le.trans (hS j.succ)
        have hinj : (F.filter (fun w ↦ w 0 = a)).card ≤
            ((Fintype.piFinset Sa).filter (· ∈ W)).card := by
          refine Finset.card_le_card_of_injOn (fun w ↦ Fin.tail (w - a • u₀))
            (fun w hw ↦ ?_) (fun w₁ hw₁ w₂ hw₂ ht ↦ ?_)
          · obtain ⟨hwF, hwa⟩ := Finset.mem_filter.mp hw
            obtain ⟨hwS, hwV⟩ := Finset.mem_filter.mp hwF
            have hdiffV : w - a • u₀ ∈ V := Submodule.sub_mem V hwV (Submodule.smul_mem V a hu₀)
            have hdiffK : (⟨w - a • u₀, hdiffV⟩ : V) ∈ K := by
              rw [LinearMap.mem_ker]; simp [π, hwa, hu₀0]
            refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j ↦ ?_,
              ⟨⟨⟨w - a • u₀, hdiffV⟩, hdiffK⟩, rfl⟩⟩
            exact Finset.mem_image.mpr ⟨w j.succ, Fintype.mem_piFinset.mp hwS j.succ, rfl⟩
          · have hw₁0 : (w₁ - a • u₀) 0 = 0 := by
              simp [(Finset.mem_filter.mp hw₁).2, hu₀0]
            have hw₂0 : (w₂ - a • u₀) 0 = 0 := by
              simp [(Finset.mem_filter.mp hw₂).2, hu₀0]
            have hsub_eq := eq_of_zero_and_tail_eq (hw₁0.trans hw₂0.symm) ht
            exact sub_left_injective hsub_eq
        exact hinj.trans (card_piFinset_filter_mem_le Sa hSa W)
      calc F.card
          ≤ ((S 0).biUnion (fun a ↦ F.filter (fun w ↦ w 0 = a))).card := Finset.card_le_card hcov
        _ ≤ ∑ a ∈ S 0, (F.filter (fun w ↦ w 0 = a)).card := Finset.card_biUnion_le
        _ ≤ ∑ _a ∈ S 0, M ^ Module.finrank ℝ W := Finset.sum_le_sum hfiber
        _ = (S 0).card * M ^ Module.finrank ℝ W := by simp
        _ ≤ M * M ^ Module.finrank ℝ W := Nat.mul_le_mul_right _ (hS 0)
        _ = M ^ Module.finrank ℝ V := by rw [hV_rank, pow_succ']

private lemma coe_piFinset_filter_mem_eq (A : Finset ℝ) {k : ℕ} (V : Submodule ℝ (Fin k → ℝ))
    [DecidablePred (· ∈ V)] :
    (((Fintype.piFinset fun _ : Fin k ↦ A).filter (· ∈ V) : Finset (Fin k → ℝ)) :
      Set (Fin k → ℝ)) = coeffVectors (A : Set ℝ) k ∩ (V : Set (Fin k → ℝ)) := by
  ext w; simp [Fintype.mem_piFinset, mem_coeffVectors]

/-- For every finite alphabet `A : Finset ℝ` and every `ℝ`-subspace `V` of `Fin k → ℝ`, the
number of vectors in `coeffVectors A k ∩ V` is at most `A.card ^ Module.finrank ℝ V`. -/
theorem natCard_coeffVectors_inter_submodule_le_finrank (A : Finset ℝ) {k : ℕ}
    (V : Submodule ℝ (Fin k → ℝ)) :
    Nat.card ↑(coeffVectors (A : Set ℝ) k ∩ (V : Set (Fin k → ℝ))) ≤
      A.card ^ Module.finrank ℝ V := by
  classical
  rw [← coe_piFinset_filter_mem_eq A V, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  exact card_piFinset_filter_mem_le (fun _ ↦ A) (fun _ ↦ le_rfl) V

/-- For any nonempty finite alphabet `A : Finset ℝ` and any `ℝ`-subspace `V` of `Fin k → ℝ` of
dimension at most `l`, at most `A.card ^ l` vectors of `coeffVectors A k` belong to `V`. -/
theorem natCard_coeffVectors_inter_submodule_le {A : Finset ℝ} (hA : A.Nonempty) {k l : ℕ}
    {V : Submodule ℝ (Fin k → ℝ)} (hV : Module.finrank ℝ V ≤ l) :
    Nat.card ↑(coeffVectors (A : Set ℝ) k ∩ (V : Set (Fin k → ℝ))) ≤ A.card ^ l :=
  (natCard_coeffVectors_inter_submodule_le_finrank A V).trans
    (Nat.pow_le_pow_right hA.card_pos hV)

/-- At most `2 ^ l` vectors in `coeffVectors pmOneSet k` belong to any `ℝ`-subspace `V` of
`Fin k → ℝ` with `Module.finrank ℝ V ≤ l`. -/
theorem natCard_pmOneSet_inter_submodule_le {k l : ℕ} {V : Submodule ℝ (Fin k → ℝ)}
    (hV : Module.finrank ℝ V ≤ l) :
    Nat.card ↑(coeffVectors pmOneSet k ∩ (V : Set (Fin k → ℝ))) ≤ 2 ^ l := by
  have hne : pmOneFinset.Nonempty := Finset.card_pos.mp (by simp)
  simpa [coe_pmOneFinset, card_pmOneFinset] using
    natCard_coeffVectors_inter_submodule_le hne hV

/-! ### 2. Query-bound clamping and queried row-span subspaces -/

/-- Clamp the access-bound parameter of any `LinearCompProtocol k W n l` to `min l n`, since every
queried server subset in `Fin n` has cardinality at most `n`. -/
def LinearCompProtocol.clampBound {k n l : ℕ} {W : Set (Fin k → ℝ)}
    (P : LinearCompProtocol k W n l) : LinearCompProtocol k W n (min l n) where
  encode := P.encode
  query := P.query
  card_query_le w := le_min (P.card_query_le w) ((Finset.card_le_univ _).trans_eq (by simp))
  decode := P.decode
  correct := P.correct

@[simp]
theorem LinearCompProtocol.clampBound_encode {k n l : ℕ} {W : Set (Fin k → ℝ)}
    (P : LinearCompProtocol k W n l) : P.clampBound.encode = P.encode := by rfl

/-- `clampBound` preserves systematicity. -/
theorem LinearCompProtocol.isSystematic_clampBound_iff {k n l : ℕ} {W : Set (Fin k → ℝ)}
    (P : LinearCompProtocol k W n l) : P.clampBound.IsSystematic ↔ P.IsSystematic := by
  simp [LinearCompProtocol.isSystematic_iff]

/-- `clampBound` preserves linear decoding. -/
theorem LinearCompProtocol.HasLinearDecoding.clampBound {k n l : ℕ} {W : Set (Fin k → ℝ)}
    {P : LinearCompProtocol k W n l} (hP : P.HasLinearDecoding) :
    P.clampBound.HasLinearDecoding := by
  rw [LinearCompProtocol.hasLinearDecoding_iff] at hP ⊢
  exact hP

/-- The `ℝ`-subspace of `Fin k → ℝ` spanned by the rows of `P.encodeMatrix` indexed by `T`. -/
def LinearCompProtocol.rowSpanSubmodule {k n l : ℕ} {W : Set (Fin k → ℝ)}
    (P : LinearCompProtocol k W n l) (T : Finset (Fin n)) : Submodule ℝ (Fin k → ℝ) :=
  Submodule.span ℝ (P.encodeRow '' (T : Set (Fin n)))

/-- Definitional expansion of `LinearCompProtocol.rowSpanSubmodule`. -/
theorem LinearCompProtocol.rowSpanSubmodule_def {k n l : ℕ} {W : Set (Fin k → ℝ)}
    (P : LinearCompProtocol k W n l) (T : Finset (Fin n)) :
    P.rowSpanSubmodule T = Submodule.span ℝ (P.encodeRow '' (T : Set (Fin n))) := by rfl

/-- The row-span subspace of `T` has dimension at most `T.card`. -/
theorem LinearCompProtocol.finrank_rowSpanSubmodule_le {k n l : ℕ} {W : Set (Fin k → ℝ)}
    (P : LinearCompProtocol k W n l) (T : Finset (Fin n)) :
    Module.finrank ℝ (P.rowSpanSubmodule T) ≤ T.card := by
  classical
  rw [LinearCompProtocol.rowSpanSubmodule_def]
  refine (finrank_span_le_card (P.encodeRow '' (T : Set (Fin n)))).trans ?_
  have hto : (P.encodeRow '' (T : Set (Fin n))).toFinset = T.image P.encodeRow := by ext; simp
  rw [hto]
  exact Finset.card_image_le

/-! ### 3. Finite combinatorial and systematic lower bounds -/

private lemma exists_powersetCard_superset {n l : ℕ} (hl : l ≤ n) (S : Finset (Fin n))
    (hS : S.card ≤ l) :
    ∃ T ∈ (Finset.univ : Finset (Fin n)).powersetCard l, S ⊆ T := by
  have hdiff : l - S.card ≤ (Finset.univ \ S).card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ S), Finset.card_univ,
      Fintype.card_fin]
    omega
  obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq hdiff
  have hdisj : Disjoint S U :=
    Finset.disjoint_left.mpr fun x hxS hxU ↦ (Finset.mem_sdiff.mp (hUsub hxU)).2 hxS
  refine ⟨S ∪ U, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, Finset.subset_union_left⟩
  rw [Finset.card_union_of_disjoint hdisj, hUcard]
  omega

/-- Every linearly-decodable `A`-protocol (`A.Nonempty`, `l ≤ n`) satisfies
`A.card ^ k ≤ n.choose l * A.card ^ l`. -/
theorem card_pow_le_choose_mul_pow {A : Finset ℝ} (hA : A.Nonempty) {k n l : ℕ} (hl : l ≤ n)
    {P : AccessProtocol (A : Set ℝ) k n l} (hP : P.HasLinearDecoding) :
    A.card ^ k ≤ n.choose l * A.card ^ l := by
  classical
  let cube : Finset (Fin k → ℝ) := Fintype.piFinset fun _ ↦ A
  let subs : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard l
  have hcov : cube ⊆ subs.biUnion (fun T ↦ cube.filter (· ∈ P.rowSpanSubmodule T)) := by
    intro w hw
    have hwA : w ∈ coeffVectors (A : Set ℝ) k :=
      mem_coeffVectors.mpr fun j ↦ Fintype.mem_piFinset.mp hw j
    obtain ⟨T, hT, hsub⟩ :=
      exists_powersetCard_superset hl (P.query ⟨w, hwA⟩) (P.card_query_le ⟨w, hwA⟩)
    refine Finset.mem_biUnion.mpr ⟨T, hT, Finset.mem_filter.mpr ⟨hw, ?_⟩⟩
    exact Submodule.span_mono (Set.image_mono hsub) (hP.mem_span_encodeRow ⟨w, hwA⟩)
  have hpiece : ∀ T ∈ subs, (cube.filter (· ∈ P.rowSpanSubmodule T)).card ≤ A.card ^ l := by
    intro T hT
    have hTcard : T.card = l := (Finset.mem_powersetCard.mp hT).2
    exact (card_piFinset_filter_mem_le (fun _ ↦ A) (fun _ ↦ le_rfl) (P.rowSpanSubmodule T)).trans
      (Nat.pow_le_pow_right hA.card_pos ((P.finrank_rowSpanSubmodule_le T).trans_eq hTcard))
  calc A.card ^ k
      = cube.card := by simp [cube]
    _ ≤ (subs.biUnion (fun T ↦ cube.filter (· ∈ P.rowSpanSubmodule T))).card :=
        Finset.card_le_card hcov
    _ ≤ ∑ T ∈ subs, (cube.filter (· ∈ P.rowSpanSubmodule T)).card := Finset.card_biUnion_le
    _ ≤ ∑ _T ∈ subs, A.card ^ l := Finset.sum_le_sum hpiece
    _ = n.choose l * A.card ^ l := by simp [subs, Finset.card_powersetCard]

/-- Unconditional form of the linear-decoding lower bound without assuming `l ≤ n`, replacing `l`
by `min l n`. -/
theorem card_pow_le_choose_min_mul_pow {A : Finset ℝ} (hA : A.Nonempty) {k n l : ℕ}
    {P : AccessProtocol (A : Set ℝ) k n l} (hP : P.HasLinearDecoding) :
    A.card ^ k ≤ n.choose (min l n) * A.card ^ min l n :=
  card_pow_le_choose_mul_pow hA (min_le_right l n) hP.clampBound

/-- Every linearly-decodable `pmOneSet`-protocol with `l ≤ n` satisfies
`2 ^ k ≤ n.choose l * 2 ^ l`. -/
theorem two_pow_le_choose_mul_two_pow_pmOne {k n l : ℕ} (hl : l ≤ n)
    {P : AccessProtocol pmOneSet k n l} (hP : P.HasLinearDecoding) :
    2 ^ k ≤ n.choose l * 2 ^ l := by
  have hne : pmOneFinset.Nonempty := Finset.card_pos.mp (by simp)
  have hdec' : (P.monoAccess coe_pmOneFinset.le).HasLinearDecoding := hP.monoAccess
  simpa [card_pmOneFinset] using card_pow_le_choose_mul_pow hne hl hdec'

/-- Every linearly-decodable two-valued protocol (`TwoValuedProtocol k n l`) with `l ≤ n`
satisfies `2 ^ k ≤ n.choose l * 2 ^ l`. -/
theorem two_pow_le_choose_mul_two_pow {k n l : ℕ} (hl : l ≤ n) {P : TwoValuedProtocol k n l}
    (hP : P.HasLinearDecoding) : 2 ^ k ≤ n.choose l * 2 ^ l :=
  two_pow_le_choose_mul_two_pow_pmOne hl hP.toPmOne

/-- Systematic improvement for general alphabets `A` with `0 ∉ A` and `l < k`: no purely
systematic `l`-subset of servers can span any vector of `coeffVectors A k`, so
`A.card ^ k ≤ (n.choose l - k.choose l) * A.card ^ l`. -/
theorem card_pow_le_choose_sub_choose_mul_pow {A : Finset ℝ} (h0 : (0 : ℝ) ∉ A) {k n l : ℕ}
    (hlk : l < k) {P : AccessProtocol (A : Set ℝ) k n l} (hsys : P.IsSystematic)
    (hdec : P.HasLinearDecoding) :
    A.card ^ k ≤ (n.choose l - k.choose l) * A.card ^ l := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · have hkpos : k ≠ 0 := by omega
    simp [zero_pow hkpos]
  · classical
    have hkn : k ≤ n := hsys.le_nodes
    have hln : l ≤ n := hlk.le.trans hkn
    obtain ⟨emb, hemb⟩ := LinearCompProtocol.isSystematic_iff.mp hsys
    let cube : Finset (Fin k → ℝ) := Fintype.piFinset fun _ ↦ A
    let sysNodes : Finset (Fin n) := Finset.univ.map emb
    let allSubs : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard l
    let sysSubs : Finset (Finset (Fin n)) := sysNodes.powersetCard l
    let goodSubs : Finset (Finset (Fin n)) := allSubs \ sysSubs
    have hsys_sub : sysSubs ⊆ allSubs :=
      Finset.powersetCard_mono (Finset.subset_univ sysNodes)
    have hgood_card : goodSubs.card = n.choose l - k.choose l := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsys_sub, Finset.card_powersetCard,
        Finset.card_powersetCard]
      simp [sysNodes]
    have hnot_sys : ∀ T ∈ sysSubs, ∀ w ∈ cube, w ∉ P.rowSpanSubmodule T := by
      intro T hT w hw hmem
      obtain ⟨hTmap, hTcard⟩ := Finset.mem_powersetCard.mp hT
      let J : Finset (Fin k) := Finset.univ.filter fun j ↦ emb j ∈ T
      have hJmap : J.map emb = T := by
        ext i; simp only [J, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun ⟨j, hj, heq⟩ ↦ heq ▸ hj, fun hi ↦ ?_⟩
        obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp (hTmap hi)
        exact ⟨j, hi, rfl⟩
      have hJcard : J.card < (Finset.univ : Finset (Fin k)).card := by
        have hc : J.card = l := by rw [← Finset.card_map emb, hJmap, hTcard]
        simpa [hc] using hlk
      obtain ⟨j₁, _, hj₁⟩ := Finset.exists_mem_notMem_of_card_lt_card hJcard
      have hemb_notMem : emb j₁ ∉ T := fun hm ↦ hj₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
      have hker : P.rowSpanSubmodule T ≤ LinearMap.ker (LinearMap.proj j₁) := by
        rw [LinearCompProtocol.rowSpanSubmodule_def, Submodule.span_le]
        rintro _ ⟨i, hiT, rfl⟩
        obtain ⟨j₀, _, rfl⟩ := Finset.mem_map.mp (hTmap hiT)
        have hne : j₀ ≠ j₁ := fun heq ↦ hemb_notMem (heq ▸ hiT)
        rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.proj_apply,
          LinearCompProtocol.encodeRow_apply, hemb, Pi.single_eq_of_ne hne]
      have hw0 : w j₁ = 0 := LinearMap.mem_ker.mp (hker hmem)
      exact h0 (hw0 ▸ Fintype.mem_piFinset.mp hw j₁)
    have hcov : cube ⊆ goodSubs.biUnion (fun T ↦ cube.filter (· ∈ P.rowSpanSubmodule T)) := by
      intro w hw
      have hwA : w ∈ coeffVectors (A : Set ℝ) k :=
        mem_coeffVectors.mpr fun j ↦ Fintype.mem_piFinset.mp hw j
      obtain ⟨T, hT, hsub⟩ :=
        exists_powersetCard_superset hln (P.query ⟨w, hwA⟩) (P.card_query_le ⟨w, hwA⟩)
      have hwT : w ∈ P.rowSpanSubmodule T :=
        Submodule.span_mono (Set.image_mono hsub) (hdec.mem_span_encodeRow ⟨w, hwA⟩)
      exact Finset.mem_biUnion.mpr ⟨T, Finset.mem_sdiff.mpr ⟨hT, fun hTs ↦ hnot_sys T hTs w hw hwT⟩,
        Finset.mem_filter.mpr ⟨hw, hwT⟩⟩
    have hpiece : ∀ T ∈ goodSubs, (cube.filter (· ∈ P.rowSpanSubmodule T)).card ≤ A.card ^ l := by
      intro T hT
      have hTcard : T.card = l := (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hT).1).2
      exact (card_piFinset_filter_mem_le (fun _ ↦ A) (fun _ ↦ le_rfl) (P.rowSpanSubmodule T)).trans
        (Nat.pow_le_pow_right hA.card_pos ((P.finrank_rowSpanSubmodule_le T).trans_eq hTcard))
    calc A.card ^ k
        = cube.card := by simp [cube]
      _ ≤ (goodSubs.biUnion (fun T ↦ cube.filter (· ∈ P.rowSpanSubmodule T))).card :=
          Finset.card_le_card hcov
      _ ≤ ∑ T ∈ goodSubs, (cube.filter (· ∈ P.rowSpanSubmodule T)).card := Finset.card_biUnion_le
      _ ≤ ∑ _T ∈ goodSubs, A.card ^ l := Finset.sum_le_sum hpiece
      _ = (n.choose l - k.choose l) * A.card ^ l := by simp [hgood_card]

/-- Systematic linear-decoding lower bound for `pmOneSet`-protocols (`l < k`):
`2 ^ (k - l) ≤ n.choose l - k.choose l`. -/
theorem two_pow_sub_le_choose_sub_choose_pmOne {k n l : ℕ} (hlk : l < k)
    {P : AccessProtocol pmOneSet k n l} (hsys : P.IsSystematic) (hdec : P.HasLinearDecoding) :
    2 ^ (k - l) ≤ n.choose l - k.choose l := by
  have h0 : (0 : ℝ) ∉ pmOneFinset := by
    intro hm; exact zero_notMem_pmOneSet (coe_pmOneFinset ▸ hm)
  have hsys' : (P.monoAccess coe_pmOneFinset.le).IsSystematic :=
    (LinearCompProtocol.isSystematic_monoAccess_iff _ P).mpr hsys
  have hdec' : (P.monoAccess coe_pmOneFinset.le).HasLinearDecoding := hdec.monoAccess
  have hmul : 2 ^ k ≤ (n.choose l - k.choose l) * 2 ^ l := by
    simpa [card_pmOneFinset] using card_pow_le_choose_sub_choose_mul_pow h0 hlk hsys' hdec'
  have hpow : 2 ^ (k - l) * 2 ^ l = 2 ^ k := by rw [← pow_add, Nat.sub_add_cancel hlk.le]
  exact Nat.le_of_mul_le_mul_right (hpow.trans_le hmul) (by positivity)

/-- Systematic linear-decoding lower bound for two-valued protocols (`l < k`):
`2 ^ (k - l) ≤ n.choose l - k.choose l`. -/
theorem two_pow_sub_le_choose_sub_choose {k n l : ℕ} (hlk : l < k)
    {P : TwoValuedProtocol k n l} (hsys : P.IsSystematic) (hdec : P.HasLinearDecoding) :
    2 ^ (k - l) ≤ n.choose l - k.choose l :=
  two_pow_sub_le_choose_sub_choose_pmOne hlk
    ((LinearCompProtocol.isSystematic_toPmOne_iff P).mpr hsys) hdec.toPmOne

/-! ### 4. Logarithmic, binary-entropy sandwich, and asymptotic lower bounds -/

/-- Finite logarithmic lower bound for linearly-decodable `A`-protocols (`A.Nonempty`, `1 ≤ k`,
`l ≤ n`). -/
theorem logb_card_le_div_add_logb_choose_div {A : Finset ℝ} (hA : A.Nonempty) {k n l : ℕ}
    (hk : 1 ≤ k) (hl : l ≤ n) {P : AccessProtocol (A : Set ℝ) k n l}
    (hP : P.HasLinearDecoding) :
    Real.logb 2 A.card ≤ (l : ℝ) / k * Real.logb 2 A.card + Real.logb 2 (n.choose l) / k := by
  have hpow : ((A.card : ℝ) ^ k) ≤ (n.choose l : ℝ) * (A.card : ℝ) ^ l := by
    exact_mod_cast card_pow_le_choose_mul_pow hA hl hP
  have hApos : (0 : ℝ) < A.card := Nat.cast_pos.mpr hA.card_pos
  have hchoose_pos : (0 : ℝ) < n.choose l := Nat.cast_pos.mpr (Nat.choose_pos hl)
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (pow_pos hApos k) hpow
  rw [Real.logb_pow, Real.logb_mul hchoose_pos.ne' (pow_pos hApos l).ne', Real.logb_pow] at hlog
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [← div_le_div_iff_of_pos_right hkpos] at hlog
  have hleft : (k : ℝ) * Real.logb 2 A.card / k = Real.logb 2 A.card :=
    mul_div_cancel_left₀ _ hkpos.ne'
  rw [hleft, add_div, mul_div_right_comm] at hlog
  linarith

/-- Finite logarithmic lower bound for linearly-decodable `pmOneSet`-protocols (`1 ≤ k`,
`l ≤ n`). -/
theorem one_le_div_add_logb_choose_div_pmOne {k n l : ℕ} (hk : 1 ≤ k) (hl : l ≤ n)
    {P : AccessProtocol pmOneSet k n l} (hP : P.HasLinearDecoding) :
    1 ≤ (l : ℝ) / k + Real.logb 2 (n.choose l) / k := by
  have hne : pmOneFinset.Nonempty := Finset.card_pos.mp (by simp)
  have hdec' : (P.monoAccess coe_pmOneFinset.le).HasLinearDecoding := hP.monoAccess
  have h := logb_card_le_div_add_logb_choose_div hne hk hl hdec'
  have hlog2 : Real.logb 2 (2 : ℝ) = 1 := Real.logb_self_eq_one (by norm_num)
  simpa [card_pmOneFinset, hlog2] using h

/-- Finite logarithmic lower bound for linearly-decodable two-valued protocols (`1 ≤ k`,
`l ≤ n`): `1 ≤ (l : ℝ) / k + Real.logb 2 (n.choose l) / k`. -/
theorem one_le_div_add_logb_choose_div {k n l : ℕ} (hk : 1 ≤ k) (hl : l ≤ n)
    {P : TwoValuedProtocol k n l} (hP : P.HasLinearDecoding) :
    1 ≤ (l : ℝ) / k + Real.logb 2 (n.choose l) / k :=
  one_le_div_add_logb_choose_div_pmOne hk hl hP.toPmOne

private lemma hammingSphereVolume_two_eq_choose (n l : ℕ) :
    TauCeti.hammingSphereVolume 2 n l = n.choose l := by
  simp [TauCeti.hammingSphereVolume_def]

/-- Binary-entropy upper bound on `Real.logb 2 (n.choose l)` for `1 ≤ n` and `l ≤ n`. -/
theorem logb_choose_le_qaryEntropyBase {n l : ℕ} (hn : 1 ≤ n) (hl : l ≤ n) :
    Real.logb 2 (n.choose l) ≤ (n : ℝ) * Real.qaryEntropyBase 2 ((l : ℝ) / n) := by
  have hvol := TauCeti.hammingSphereVolume_le_rpow_qaryEntropyBase (q := 2) (by decide) hn hl
  rw [hammingSphereVolume_two_eq_choose] at hvol
  have hpos : (0 : ℝ) < n.choose l := Nat.cast_pos.mpr (Nat.choose_pos hl)
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos hvol
  rwa [Nat.cast_ofNat, Real.logb_rpow (by norm_num) (by norm_num)] at hlog

/-- Binary-entropy lower bound on `Real.logb 2 (n.choose l)` for `1 ≤ n` and `l ≤ n`. -/
theorem qaryEntropyBase_sub_logb_le_logb_choose {n l : ℕ} (hn : 1 ≤ n) (hl : l ≤ n) :
    (n : ℝ) * Real.qaryEntropyBase 2 ((l : ℝ) / n) - Real.logb 2 (n + 1) ≤
      Real.logb 2 (n.choose l) := by
  have hvol := TauCeti.rpow_qaryEntropyBase_div_le_hammingSphereVolume (q := 2) (by decide) hn hl
  rw [hammingSphereVolume_two_eq_choose, Nat.cast_ofNat] at hvol
  have hnum_pos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase 2 ((l : ℝ) / n)) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hden_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (div_pos hnum_pos hden_pos) hvol
  rwa [Real.logb_div hnum_pos.ne' hden_pos.ne',
    Real.logb_rpow (by norm_num) (by norm_num)] at hlog

/-- Two-sided binary-entropy sandwich for `Real.logb 2 (n.choose l)` (`1 ≤ n`, `l ≤ n`). -/
theorem logb_choose_entropy_sandwich {n l : ℕ} (hn : 1 ≤ n) (hl : l ≤ n) :
    (n : ℝ) * Real.qaryEntropyBase 2 ((l : ℝ) / n) - Real.logb 2 (n + 1) ≤
        Real.logb 2 (n.choose l) ∧
      Real.logb 2 (n.choose l) ≤ (n : ℝ) * Real.qaryEntropyBase 2 ((l : ℝ) / n) :=
  ⟨qaryEntropyBase_sub_logb_le_logb_choose hn hl, logb_choose_le_qaryEntropyBase hn hl⟩

/-- General asymptotic binary-entropy inequality for linearly-decodable `A`-feasible pairs
(`A.Nonempty`, `0 < ν`), clamping `lam` to `min lam ν`. -/
theorem logb_card_le_min_add_qaryEntropyBase {A : Finset ℝ} (hA : A.Nonempty) {ν lam : ℝ}
    (hfeas : IsLinearDecFeasible (A : Set ℝ) ν lam) (hν : 0 < ν) :
    Real.logb 2 A.card ≤
      min lam ν * Real.logb 2 A.card + ν * Real.qaryEntropyBase 2 (min lam ν / ν) := by
  obtain ⟨k, n, l, hk, hP, hlim⟩ := isLinearDecFeasible_iff.mp hfeas
  have hn_lim : Filter.Tendsto (fun i ↦ (n i : ℝ) / (k i : ℝ)) Filter.atTop (nhds ν) :=
    (continuous_fst.tendsto (ν, lam)).comp hlim
  have hl_lim : Filter.Tendsto (fun i ↦ (l i : ℝ) / (k i : ℝ)) Filter.atTop (nhds lam) :=
    (continuous_snd.tendsto (ν, lam)).comp hlim
  let l' : ℕ → ℕ := fun i ↦ min (l i) (n i)
  have hl'_eq : ∀ i, (l' i : ℝ) / (k i : ℝ) =
      min ((l i : ℝ) / (k i : ℝ)) ((n i : ℝ) / (k i : ℝ)) := fun i ↦ by
    have hk_nonneg : (0 : ℝ) ≤ k i := Nat.cast_nonneg (k i)
    rw [min_div_div_right hk_nonneg]; simp [l']
  have hl'_lim : Filter.Tendsto (fun i ↦ (l' i : ℝ) / (k i : ℝ)) Filter.atTop
      (nhds (min lam ν)) := by
    simpa [← hl'_eq] using hl_lim.min hn_lim
  have hrat_lim : Filter.Tendsto (fun i ↦ ((l' i : ℝ) / (k i : ℝ)) / ((n i : ℝ) / (k i : ℝ)))
      Filter.atTop (nhds (min lam ν / ν)) := hl'_lim.div hn_lim hν.ne'
  have hev_k : ∀ᶠ i in Filter.atTop, 1 ≤ k i :=
    (Filter.tendsto_atTop.mp hk.tendsto_atTop 1)
  have hev_n : ∀ᶠ i in Filter.atTop, 1 ≤ n i := by
    filter_upwards [hn_lim.eventually (lt_mem_nhds hν)] with i hi
    by_contra hni
    have hn0 : n i = 0 := by omega
    simp [hn0] at hi
  have hdiv_ev : (fun i ↦ (l' i : ℝ) / (n i : ℝ)) =ᶠ[Filter.atTop]
      (fun i ↦ ((l' i : ℝ) / (k i : ℝ)) / ((n i : ℝ) / (k i : ℝ))) := by
    filter_upwards [hev_k] with i hki
    have hk0 : (k i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact (div_div_div_cancel_right₀ hk0 (l' i : ℝ) (n i : ℝ)).symm
  have hl'n_lim : Filter.Tendsto (fun i ↦ (l' i : ℝ) / (n i : ℝ)) Filter.atTop
      (nhds (min lam ν / ν)) := hrat_lim.congr' hdiv_ev.symm
  have hrhs_lim : Filter.Tendsto
      (fun i ↦ (l' i : ℝ) / (k i : ℝ) * Real.logb 2 A.card +
        ((n i : ℝ) / (k i : ℝ)) * Real.qaryEntropyBase 2 ((l' i : ℝ) / (n i : ℝ)))
      Filter.atTop
      (nhds (min lam ν * Real.logb 2 A.card + ν * Real.qaryEntropyBase 2 (min lam ν / ν))) :=
    (hl'_lim.mul_const _).add (hn_lim.mul ((Real.qaryEntropyBase_continuous 2).tendsto _ |>.comp
      hl'n_lim))
  refine le_of_tendsto_of_tendsto tendsto_const_nhds hrhs_lim ?_
  filter_upwards [hev_k, hev_n] with i hki hni
  obtain ⟨Pi, hPi⟩ := hP i
  have hlog := logb_card_le_div_add_logb_choose_div hA hki (min_le_right (l i) (n i))
    hPi.clampBound
  have hent := logb_choose_le_qaryEntropyBase hni (min_le_right (l i) (n i))
  have hk_pos : (0 : ℝ) < k i := Nat.cast_pos.mpr hki
  have hent_div : Real.logb 2 ((n i).choose (l' i)) / (k i : ℝ) ≤
      ((n i : ℝ) / (k i : ℝ)) * Real.qaryEntropyBase 2 ((l' i : ℝ) / (n i : ℝ)) := by
    have hd := div_le_div_of_nonneg_right hent hk_pos.le
    simpa only [mul_div_right_comm] using hd
  linarith

/-- Asymptotic binary-entropy lower bound for linearly-decodable `A`-feasible pairs
(`A.Nonempty`, `0 < ν`, `lam ≤ ν`):
`(1 - lam) * Real.logb 2 A.card / ν ≤ Real.qaryEntropyBase 2 (lam / ν)`. -/
theorem logb_card_mul_one_sub_div_le_qaryEntropyBase {A : Finset ℝ} (hA : A.Nonempty) {ν lam : ℝ}
    (hfeas : IsLinearDecFeasible (A : Set ℝ) ν lam) (hν : 0 < ν) (hlam : lam ≤ ν) :
    (1 - lam) * Real.logb 2 A.card / ν ≤ Real.qaryEntropyBase 2 (lam / ν) := by
  have h := logb_card_le_min_add_qaryEntropyBase hA hfeas hν
  rw [min_eq_left hlam] at h
  rw [div_le_iff₀ hν]
  linarith

/-- Asymptotic binary-entropy lower bound for linearly-decodable `pmOneSet`-feasible pairs
(`0 < ν`, `lam ≤ ν`): `(1 - lam) / ν ≤ Real.qaryEntropyBase 2 (lam / ν)`. -/
theorem one_sub_div_le_qaryEntropyBase_pmOne {ν lam : ℝ}
    (hfeas : IsLinearDecFeasible pmOneSet ν lam) (hν : 0 < ν) (hlam : lam ≤ ν) :
    (1 - lam) / ν ≤ Real.qaryEntropyBase 2 (lam / ν) := by
  have hne : pmOneFinset.Nonempty := Finset.card_pos.mp (by simp)
  have hfeas' : IsLinearDecFeasible (pmOneFinset : Set ℝ) ν lam := by
    simpa [coe_pmOneFinset] using hfeas
  have h := logb_card_mul_one_sub_div_le_qaryEntropyBase hne hfeas' hν hlam
  have hlog2 : Real.logb 2 (2 : ℝ) = 1 := Real.logb_self_eq_one (by norm_num)
  simpa [card_pmOneFinset, hlog2] using h

/-- Asymptotic binary-entropy lower bound for linearly-decodable `TwoValuedProtocol` families
(`0 < ν`, `lam ≤ ν`): `(1 - lam) / ν ≤ Real.qaryEntropyBase 2 (lam / ν)`. -/
theorem one_sub_div_le_qaryEntropyBase_twoValued {ν lam : ℝ}
    (hfeas : ∃ (k n l : ℕ → ℕ), StrictMono k ∧
      (∀ i, ∃ P : TwoValuedProtocol (k i) (n i) (l i), P.HasLinearDecoding) ∧
      Filter.Tendsto (fun i ↦ ((n i : ℝ) / (k i : ℝ), (l i : ℝ) / (k i : ℝ)))
        Filter.atTop (nhds (ν, lam)))
    (hν : 0 < ν) (hlam : lam ≤ ν) : (1 - lam) / ν ≤ Real.qaryEntropyBase 2 (lam / ν) :=
  one_sub_div_le_qaryEntropyBase_pmOne (isLinearDecFeasible_pmOne_iff_twoValued.mpr hfeas) hν hlam

/-- Asymptotic binary-entropy lower bound for linearly-decodable `A`-feasible pairs when
`A.card = 2 ^ m` (`0 < ν`, `lam ≤ ν`):
`(m : ℝ) * (1 - lam) / ν ≤ Real.qaryEntropyBase 2 (lam / ν)`. -/
theorem mul_one_sub_div_le_qaryEntropyBase_two_pow {A : Finset ℝ} {m : ℕ}
    (hcard : A.card = 2 ^ m) {ν lam : ℝ} (hfeas : IsLinearDecFeasible (A : Set ℝ) ν lam)
    (hν : 0 < ν) (hlam : lam ≤ ν) :
    (m : ℝ) * (1 - lam) / ν ≤ Real.qaryEntropyBase 2 (lam / ν) := by
  have hA : A.Nonempty := Finset.card_pos.mp (by rw [hcard]; positivity)
  have h := logb_card_mul_one_sub_div_le_qaryEntropyBase hA hfeas hν hlam
  have hlog : Real.logb 2 (A.card : ℝ) = m := by
    rw [hcard, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num),
      mul_one]
  rw [hlog, mul_comm] at h
  exact h

/-! ### 5. Intended-domain non-vacuity witnesses -/

/-- Concrete non-vacuity witness instantiating the systematic `pmOneSet` finite bound on
`(trivialZeroOneProtocol 5).pmOneOfPair` (`k = 5, n = 7, l = 4`) and the asymptotic
binary-entropy lower bound at `(ν, lam) = (7 / 5, 4 / 5)`. -/
theorem witness_lower_bounds_pmOne :
    (∃ P : AccessProtocol pmOneSet 5 7 4, P.IsSystematic ∧ P.HasLinearDecoding ∧
      2 ^ (5 - 4) ≤ (7 : ℕ).choose 4 - (5 : ℕ).choose 4) ∧
    (IsLinearDecFeasible pmOneSet (7 / 5) (4 / 5) ∧
      (1 - (4 / 5 : ℝ)) / (7 / 5) ≤ Real.qaryEntropyBase 2 ((4 / 5 : ℝ) / (7 / 5))) := by
  let P : AccessProtocol pmOneSet 5 7 4 :=
    (trivialZeroOneProtocol 5).pmOneOfPair (by norm_num : (0 : ℝ) ≠ 1)
  have hsys : P.IsSystematic :=
    (isSystematic_trivialZeroOneProtocol 5).pmOneOfPair (by norm_num)
  have hdec : P.HasLinearDecoding :=
    (hasLinearDecoding_trivialZeroOneProtocol 5).pmOneOfPair (by norm_num)
  have hfeas : IsLinearDecFeasible pmOneSet (7 / 5) (4 / 5) := by
    simpa using isLinearDecFeasible_of_finite_protocol (by decide : 0 < 5) hdec
  exact ⟨⟨P, hsys, hdec, two_pow_sub_le_choose_sub_choose_pmOne (by decide) hsys hdec⟩,
    ⟨hfeas, one_sub_div_le_qaryEntropyBase_pmOne hfeas (by norm_num) (by norm_num)⟩⟩

end Papers.arxiv_2305_06101
