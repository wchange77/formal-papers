module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frederic Matter, Tobias Fischer, Marius
   Pesavento, Marc E. Pfetsch, "Ambiguities in Direction-of-Arrival Estimation with Linear
   Arrays", arXiv:2110.10756 (v1), https://arxiv.org/abs/2110.10756, DOI:
   https://doi.org/10.1109/TSP.2022.3200548. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Perm.Basic
public import Papers.arxiv_2110_10756.Defs

import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basic

/-!
# MIP Theory for Linear-Array DoA Ambiguities

This module formalizes Section 4 of `TSP_identifiability.tex` (`arXiv:2110.10756v1`) under
standard Lean axioms:

1. **Global phase rotation (`eq:FixingPhi`)**: `sum_cexp_two_pi_mul_add`,
   `eval_diagramSchurPoly_cexp_shift`, `eval_diagramSchurPoly_cexp_shift_eq_zero_iff`.
2. **Ordering and fixing (`thm:OrderingFixing`)**: literal disproof
   `not_orderingFixing_literal` (for `r = ![0, 1, 3]`, `d = 1`,
   `Φ = ![-Real.pi, -Real.pi / 3, Real.pi / 3]`, `τ = Equiv.swap 0 2`), paired with sharp
   repairs `AmbiguityMIPSolution.permutePhi`, `orderingFixing_unordered`,
   `orderingFixing_stabilizer_hasBoundX`, `hasBoundX_of_first_eq`, and `orderingFixing_sort`.
3. **MIP soundness (`lem:FeasSoluMIPisDoA`)**: `sum_cexp_I_mul_σ_eq_zero`,
   `eval_diagramSchurPoly_of_mipSolution`, `det_steeringMatrix_of_mipSolution`,
   `feasSoluMIP_isAmbiguousElec`, `feasSoluMIP_isAmbiguousDoA`.
4. **MIP completeness (`lem:DoAisFeasSoluMIP`)**: `doaMIPSolutionOfPartition`,
   `doaIsFeasSoluMIP`, `doaIsFeasSoluMIP_sort`.
5. **Uniform ambiguities (`thm:uniformpartamb`)**: `uniformPartAngle`,
   `uniformPartAngle_mem_elecAngleDomain`, `steeringMatrix_uniformPartAngle_row_eq_smul`,
   `uniformPartAmb_isAmbiguousElec`, `uniformPartAmb_isAmbiguousDoA`.
6. **Uniform AGS recovery (`prop:FindAllUniformAGS`)**: `findAllUniformAGS`,
   `findAllUniformAGS_of_strictMono`.
7. **Partition decomposition (`rem:DivideIntoPartitions`)**: `PartitionChoice`,
   `MIPFeasibleForPartition`, `mipFeasible_iff_exists_partition`.

## Formalization notes

* Theorem 4.1 (`thm:OrderingFixing`, `TSP_identifiability.tex:1190-1199`): the literal statement
  claims that any feasible solution `X` of `(9)` (`eq:FeasibilityProblem`) and any `τ ∈ S_M` yield
  a feasible solution with `Φ' = Φ ∘ τ`. This fails for `(9j)` (`HasUniquePhi`) when `τ ≠ 1`,
  and fails for `(9k)` (`HasBoundX`) when `τ 0 ≠ 0` (`not_orderingFixing_literal`). Sharp repairs
  are `orderingFixing_unordered`, `orderingFixing_stabilizer_hasBoundX`, `orderingFixing_sort`.
-/

public section

namespace Papers.arxiv_2110_10756

/-! ### Private algebraic and combinatorial helpers -/

private lemma cexp_two_pi_int (k : ℤ) :
    Complex.exp (Complex.I * ↑(2 * Real.pi * (k : ℝ))) = 1 := by
  rw [show Complex.I * ↑(2 * Real.pi * (k : ℝ)) = (k : ℂ) * (2 * ↑Real.pi * Complex.I) by
      push_cast; ring,
    Complex.exp_int_mul_two_pi_mul_I]

private lemma cexp_I_mul_sub_two_pi_int (a : ℝ) (k : ℤ) :
    Complex.exp (Complex.I * ↑(a - 2 * Real.pi * (k : ℝ))) = Complex.exp (Complex.I * ↑a) := by
  rw [show a - 2 * Real.pi * (k : ℝ) = a + 2 * Real.pi * ((-k : ℤ) : ℝ) by push_cast; ring,
    Complex.ofReal_add, mul_add, Complex.exp_add, cexp_two_pi_int (-k), mul_one]

private lemma cexp_I_mul_sum_weight {M : ℕ} (w : Fin M → ℕ) (Φ : Fin M → ℝ) :
    Complex.exp (Complex.I * ↑(∑ m : Fin M, (w m : ℝ) * Φ m)) =
      ∏ m : Fin M, Complex.exp (Complex.I * ↑(Φ m)) ^ w m := by
  push_cast; rw [Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun m _ ↦ ?_
  rw [← Complex.exp_nat_mul]; congr 1; ring

private lemma norm_normalizedMVS_entry_eq_one {p : ℕ}
    (t : Complex.normalizedMinimalVanishingSums p) (k : Fin p) :
    ‖((t.1 k : ℂˣ) : ℂ)‖ = 1 := by
  have hpow : ((t.1 k : ℂˣ) : ℂ) ^ primorial p = 1 := by
    simpa [← Units.val_pow_eq_pow_val] using congrArg (fun u : ℂˣ ↦ (u : ℂ)) (t.1 k).2
  exact Complex.norm_eq_one_of_pow_eq_one hpow (primorial_pos p).ne'

private lemma exists_unique_of_sum_eq_one {ι : Type*} [Fintype ι] {f : ι → ℕ}
    (hf : ∑ i : ι, f i = 1) : ∃ i₀ : ι, f i₀ = 1 ∧ ∀ i : ι, i ≠ i₀ → f i = 0 := by
  classical
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ i : ι, f i ≠ 0)
  have hsplit := Finset.add_sum_erase Finset.univ f (Finset.mem_univ i₀)
  have hrest : ∑ i ∈ Finset.univ.erase i₀, f i = 0 := by omega
  rw [Finset.sum_eq_zero_iff] at hrest
  exact ⟨i₀, by omega, fun i hi ↦ hrest i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)⟩

private lemma list_count_eq_card_filter (L : List ℕ) (p : ℕ) :
    L.count p = (Finset.univ.filter (fun i : Fin L.length ↦ L[i] = p)).card := by
  rw [Finset.card_filter]
  induction L with
  | nil => simp
  | cons a tl ih =>
    rw [List.count_cons, ih, add_comm,
      show (∑ i : Fin (a :: tl).length, if (a :: tl)[i] = p then 1 else 0) =
        (if a = p then 1 else 0) + ∑ i : Fin tl.length, if tl[i] = p then 1 else 0 from
        Fin.sum_univ_succ _]
    by_cases h : a = p <;> simp [h]

private lemma sum_sigma_triple {α : Type*} [AddCommMonoid α] {L : ℕ}
    (T : Fin L → Type*) [∀ i, Fintype (T i)] (K : Fin L → ℕ)
    (f : ∀ i : Fin L, T i → Fin (K i) → α) :
    (∑ i : Fin L, ∑ t : T i, ∑ k : Fin (K i), f i t k) =
      ∑ u : (Σ i : Fin L, Σ _t : T i, Fin (K i)), f u.1 u.2.1 u.2.2 := by
  simp_rw [Fintype.sum_sigma]

private lemma isMinimalVanishingSum_comp_equiv {R : Type*} [CommRing R] {ι ι' : Type*}
    [Fintype ι] [Fintype ι'] {a : ℤ} (e : ι' ≃ ι) {ν : ι → R}
    (h : rootsOfUnity.IsMinimalVanishingSum R (fun _ ↦ a) ν) :
    rootsOfUnity.IsMinimalVanishingSum R (fun _ ↦ a) (ν ∘ e) := by
  classical
  rw [rootsOfUnity.isMinimalVanishingSum_iff] at h ⊢
  rcases h with ⟨hne, ha, hη, hsum, hsub⟩
  refine ⟨⟨e.symm hne.some⟩, fun _ ↦ ha hne.some, fun i' ↦ hη (e i'), ?_, fun S hSne hSuniv ↦ ?_⟩
  · simpa only [Function.comp_apply] using (e.sum_comp (fun i ↦ (a : R) * ν i)).trans hsum
  · have hTuniv : S.image e ≠ Finset.univ := fun heq ↦ by
      have hlt := Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ S, hSuniv⟩)
      have hU := congrArg Finset.card heq
      rw [Finset.card_image_of_injective S e.injective, Finset.card_univ] at hU
      rw [Finset.card_univ, Fintype.card_congr e] at hlt; omega
    have hsum_eq : ∑ i' ∈ S, (a : R) * (ν ∘ e) i' = ∑ i ∈ S.image e, (a : R) * ν i := by
      simpa only [Function.comp_apply] using
        (Finset.sum_image (f := fun i ↦ (a : R) * ν i) (fun x _ y _ h ↦ e.injective h)).symm
    rw [hsum_eq]; exact hsub (S.image e) (hSne.image e) hTuniv

private lemma le_and_monotone_sub_of_strictMono {M : ℕ} {r : Fin M → ℕ} (hr : StrictMono r) :
    (∀ i : Fin M, i.1 ≤ r i) ∧ Monotone (fun i : Fin M ↦ r i - i.1) := by
  have hle : ∀ k (hk : k < M), k ≤ r ⟨k, hk⟩ := fun k ↦ by
    induction k with
    | zero => exact fun _ ↦ Nat.zero_le _
    | succ k ih =>
      intro hk
      have := hr (Fin.lt_def.mpr (Nat.lt_succ_self k) :
        (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin M) < ⟨k + 1, hk⟩)
      have := ih (Nat.lt_of_succ_lt hk); omega
  refine ⟨fun i ↦ hle i.1 i.isLt, ?_⟩
  cases M with
  | zero => exact fun i ↦ i.elim0
  | succ n =>
    refine Fin.monotone_iff_le_succ.mpr fun i ↦ ?_
    have := hr (Fin.castSucc_lt_succ (i := i)); have := hle i.castSucc.1 i.castSucc.isLt
    have : i.succ.1 = i.castSucc.1 + 1 := Fin.val_succ i; omega

private lemma exists_slotOf_partition {N : ℕ} (parts : Finset (Finset (Fin N)))
    (hparts_disj : (parts : Set (Finset (Fin N))).PairwiseDisjoint id)
    (hparts_univ : parts.biUnion id = Finset.univ)
    (hcard_bounds : ∀ B ∈ parts, 2 ≤ B.card ∧ B.card ≠ 4) :
    ∃ slotOf : parts → Fin (mipBlockSizes N).length,
      Function.Injective slotOf ∧ ∀ B : parts, (mipBlockSizes N)[slotOf B] = B.1.card := by
  classical
  let partsByCard (p : ℕ) := parts.filter (fun B ↦ B.card = p)
  let slotsByCard (p : ℕ) :=
    Finset.univ.filter (fun i : Fin (mipBlockSizes N).length ↦ (mipBlockSizes N)[i] = p)
  have hbi : ∑ B ∈ parts, B.card = N := by
    have h := Finset.card_biUnion (fun B₁ h₁ B₂ h₂ hne ↦ hparts_disj h₁ h₂ hne)
    rw [hparts_univ, Finset.card_univ, Fintype.card_fin] at h; simpa using h.symm
  have hcard_le : ∀ p, (partsByCard p).Nonempty → (partsByCard p).card ≤ (slotsByCard p).card :=
    fun p ⟨B₀, hB₀⟩ ↦ by
      have hB₀m := Finset.mem_filter.mp hB₀
      obtain ⟨hp2, hp4⟩ := hB₀m.2 ▸ hcard_bounds B₀ hB₀m.1
      have hpN : p ≤ N := by simpa [hB₀m.2] using Finset.card_le_card (Finset.subset_univ B₀)
      have hmul_le : (partsByCard p).card * p ≤ N := calc
        (partsByCard p).card * p = ∑ _B ∈ partsByCard p, p := by
            rw [Finset.sum_const, smul_eq_mul]
        _ = ∑ B ∈ partsByCard p, B.card :=
            Finset.sum_congr rfl fun B hB ↦ (Finset.mem_filter.mp hB).2.symm
        _ ≤ ∑ B ∈ parts, B.card := Finset.sum_le_sum_of_subset (Finset.filter_subset _ parts)
        _ = N := hbi
      rw [show (slotsByCard p).card = (mipBlockSizes N).count p from by
        simpa [slotsByCard] using (list_count_eq_card_filter (mipBlockSizes N) p).symm]
      exact ((Nat.le_div_iff_mul_le (by omega)).mpr hmul_le).trans
        (count_mipBlockSizes hp2 hpN hp4).ge
  let slotOfCard (p : ℕ) (B : partsByCard p) : Fin (mipBlockSizes N).length :=
    let idx := (partsByCard p).equivFin B
    ((slotsByCard p).equivFin.symm ⟨idx.1, lt_of_lt_of_le idx.isLt (hcard_le p ⟨B.1, B.2⟩)⟩).1
  have hslot_c : ∀ p (B : partsByCard p), (mipBlockSizes N)[slotOfCard p B] = p := fun p B ↦
    (Finset.mem_filter.mp ((slotsByCard p).equivFin.symm _).2).2
  have hinj_c : ∀ p, Function.Injective (slotOfCard p) := fun p B₁ B₂ h ↦ by
    have hidx := congrArg (fun x : slotsByCard p ↦ ((slotsByCard p).equivFin x).1) (Subtype.ext h)
    simp only [Equiv.apply_symm_apply] at hidx
    exact (partsByCard p).equivFin.injective (Fin.ext hidx)
  let slotOf : parts → Fin (mipBlockSizes N).length := fun B ↦
    slotOfCard B.1.card ⟨B.1, Finset.mem_filter.mpr ⟨B.2, rfl⟩⟩
  refine ⟨slotOf, fun B₁ B₂ h ↦ ?_, fun B ↦ hslot_c B.1.card _⟩
  have hp : B₁.1.card = B₂.1.card :=
    (hslot_c _ _).symm.trans ((congrArg (fun i ↦ (mipBlockSizes N)[i]) h).trans (hslot_c _ _))
  have hcongr : ∀ {p₁ p₂} (_ : p₁ = p₂) (X₁ : partsByCard p₁) (X₂ : partsByCard p₂),
      X₁.1 = X₂.1 → slotOfCard p₁ X₁ = slotOfCard p₂ X₂ := by
    rintro p _ rfl ⟨x, _⟩ ⟨y, _⟩ rfl; rfl
  have heq := h.trans (hcongr hp.symm ⟨B₂.1, Finset.mem_filter.mpr ⟨B₂.2, rfl⟩⟩
    ⟨B₂.1, Finset.mem_filter.mpr ⟨B₂.2, hp.symm⟩⟩ rfl)
  exact Subtype.ext (congrArg (fun x : partsByCard B₁.1.card ↦ x.1) (hinj_c B₁.1.card heq))

private lemma exists_mipSolutionOfPartition {M N : ℕ} (α : Fin N → Fin M → ℕ) (d : ℝ)
    (Φ : Fin M → ℝ) (hΦ_mem : ∀ m, Φ m ∈ Set.Icc (-Real.pi * d) (Real.pi * d))
    (parts : Finset (Finset (Fin N)))
    (hparts_disj : (parts : Set (Finset (Fin N))).PairwiseDisjoint id)
    (hparts_univ : parts.biUnion id = Finset.univ)
    (ζ : Finset (Fin N) → ℂ) (hζ : ∀ B ∈ parts, ‖ζ B‖ = 1)
    (ν : (B : Finset (Fin N)) → B → ℂ)
    (hν_min : ∀ B ∈ parts, rootsOfUnity.IsMinimalVanishingSum ℂ (fun _ ↦ (1 : ℤ)) (ν B))
    (hmatch : ∀ B ∈ parts, ∀ b : B,
      Complex.exp (Complex.I * ↑(∑ m : Fin M, (α b.1 m : ℝ) * Φ m)) = ζ B * ν B b) :
    ∃ X : AmbiguityMIPSolution α d, X.Φ = Φ := by
  classical
  obtain ⟨slotOf, hslot_inj, hslot_card⟩ :=
    exists_slotOf_partition parts hparts_disj hparts_univ fun B hB ↦
      ⟨by rw [← Fintype.card_coe B]
          exact rootsOfUnity.two_le_card_of_isMinimalVanishingSum (hν_min B hB),
       fun h4 ↦ rootsOfUnity.not_minimalVanishingSum_unit_four
        (by rw [Fintype.card_coe, h4]) (ν B) (hν_min B hB)⟩
  let hasBlock (i : Fin (mipBlockSizes N).length) : Prop := ∃ B : parts, slotOf B = i
  let blockEquiv (i : Fin (mipBlockSizes N).length) (hi : hasBlock i) :
      Fin (mipBlockSizes N)[i] ≃ hi.choose.1 :=
    (finCongr ((congrArg (fun j ↦ (mipBlockSizes N)[j]) hi.choose_spec).symm.trans
      (hslot_card hi.choose))).trans hi.choose.1.equivFin.symm
  have hnorm_exists : ∀ i (hi : hasBlock i),
      ∃ t : Complex.normalizedMinimalVanishingSums (mipBlockSizes N)[i], ∃ ξ : ℂ, ‖ξ‖ = 1 ∧
        ∀ k, Complex.exp (Complex.I * ↑(∑ m, (α (blockEquiv i hi k).1 m : ℝ) * Φ m)) =
          ξ * ((t.1 k : ℂˣ) : ℂ) := fun i hi ↦ by
    let B := hi.choose; let e := blockEquiv i hi
    have hne := ((rootsOfUnity.isMinimalVanishingSum_iff ℂ _ _).mp (hν_min B.1 B.2)).1
    have hP : 0 < (mipBlockSizes N)[i] := by
      have hc : 0 < B.1.card := Finset.card_pos.mpr ⟨hne.some.1, hne.some.2⟩
      have := (congrArg (fun j ↦ (mipBlockSizes N)[j]) hi.choose_spec).symm.trans (hslot_card B)
      omega
    obtain ⟨t, ht_mem, ht_eq⟩ := Complex.exists_mem_normalizedMinimalVanishingSums hP
      (isMinimalVanishingSum_comp_equiv e (hν_min B.1 B.2))
    obtain ⟨n, hn_pos, hn_pow⟩ :=
      ((rootsOfUnity.isMinimalVanishingSum_iff ℂ _ _).mp (hν_min B.1 B.2)).2.2.1 (e ⟨0, hP⟩)
    refine ⟨⟨t, ht_mem⟩, ζ B.1 * ν B.1 (e ⟨0, hP⟩), ?_, fun k ↦ ?_⟩
    · rw [norm_mul, hζ B.1 B.2, Complex.norm_eq_one_of_pow_eq_one hn_pow hn_pos.ne', mul_one]
    · have hk := congrFun ht_eq k; simp only [Function.comp_apply] at hk
      rw [hmatch B.1 B.2 (e k), hk, mul_assoc]
  choose chosenT chosenXi hchosenXi_norm hchosen_eq using hnorm_exists
  let qFun (i : Fin (mipBlockSizes N).length)
      (t : Complex.normalizedMinimalVanishingSums (mipBlockSizes N)[i]) : ℕ :=
    if ∃ hi : hasBlock i, t = chosenT i hi then 1 else 0
  let bFun (i : Fin (mipBlockSizes N).length)
      (t : Complex.normalizedMinimalVanishingSums (mipBlockSizes N)[i])
      (k : Fin (mipBlockSizes N)[i]) (l : Fin N) : ℕ :=
    if ∃ hi : hasBlock i, t = chosenT i hi ∧ (blockEquiv i hi k).1 = l then 1 else 0
  let vFun (i : Fin (mipBlockSizes N).length)
      (_ : Complex.normalizedMinimalVanishingSums (mipBlockSizes N)[i]) : ℝ :=
    if hi : hasBlock i then mvsAngle (chosenXi i hi) else 0
  let wFun (i : Fin (mipBlockSizes N).length)
      (t : Complex.normalizedMinimalVanishingSums (mipBlockSizes N)[i])
      (k : Fin (mipBlockSizes N)[i]) (l : Fin N) : ℝ := (bFun i t k l : ℝ) * vFun i t
  have hl_block : ∀ l : Fin N, ∃ B : parts, l ∈ B.1 := fun l ↦
    let ⟨B, hB, hlB⟩ := Finset.mem_biUnion.mp (hparts_univ ▸ Finset.mem_univ l); ⟨⟨B, hB⟩, hlB⟩
  choose blockL hblockL using hl_block
  let slotL (l : Fin N) := slotOf (blockL l)
  have hhas_slotL : ∀ l : Fin N, hasBlock (slotL l) := fun l ↦ ⟨blockL l, rfl⟩
  let idxL (l : Fin N) : Fin (mipBlockSizes N)[slotL l] :=
    (blockEquiv (slotL l) (hhas_slotL l)).symm
      ⟨l, by rw [hslot_inj (hhas_slotL l).choose_spec]; exact hblockL l⟩
  have hidxL_val : ∀ l : Fin N, (blockEquiv (slotL l) (hhas_slotL l) (idxL l)).1 = l :=
    fun l ↦ congrArg Subtype.val ((blockEquiv (slotL l) (hhas_slotL l)).apply_symm_apply _)
  let Triple := Σ i : Fin (mipBlockSizes N).length,
    Σ _t : Complex.normalizedMinimalVanishingSums (mipBlockSizes N)[i], Fin (mipBlockSizes N)[i]
  have hb_iff : ∀ (l : Fin N) (u : Triple),
      bFun u.1 u.2.1 u.2.2 l = 1 ↔ u = ⟨slotL l, chosenT (slotL l) (hhas_slotL l), idxL l⟩ :=
    fun l u ↦ ⟨fun hb1 ↦ by
      rcases u with ⟨i, t, k⟩
      obtain ⟨hi, ht, hk⟩ : ∃ hi : hasBlock i, t = chosenT i hi ∧ (blockEquiv i hi k).1 = l := by
        by_contra hc; simp [bFun, hc] at hb1
      have hB_eq : hi.choose = blockL l := Subtype.ext <| by
        by_contra hne
        exact (Finset.disjoint_left.mp (hparts_disj hi.choose.2 (blockL l).2 hne))
          (hk ▸ (blockEquiv i hi k).2) (hblockL l)
      have hi_eq : i = slotL l := by rw [← hi.choose_spec, hB_eq]
      subst hi_eq
      have hk' := (blockEquiv (slotL l) (hhas_slotL l)).injective
        (Subtype.ext (hk.trans (hidxL_val l).symm))
      subst ht hk'; rfl,
     fun hu ↦ by
      rw [hu]; dsimp only [bFun]
      exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hhas_slotL l, rfl, hidxL_val l⟩ h⟩
  have hb0 : ∀ (l : Fin N) (u : Triple),
      u ≠ ⟨slotL l, chosenT (slotL l) (hhas_slotL l), idxL l⟩ →
      bFun u.1 u.2.1 u.2.2 l = 0 := fun l u hu ↦ by
    dsimp only [bFun]
    exact ite_eq_right_iff.mpr fun h ↦ absurd ((hb_iff l u).mp (by
      dsimp only [bFun]; exact ite_eq_left_iff.mpr fun hn ↦ absurd h hn)) hu
  let rawPhase (l : Fin N) : ℝ := vFun (slotL l) (chosenT (slotL l) (hhas_slotL l)) +
    mvsAngle ((((chosenT (slotL l) (hhas_slotL l)).1 (idxL l) : ℂˣ) : ℂ))
  let zFun (l : Fin N) : ℕ := if rawPhase l < 2 * Real.pi then 0 else 1
  let σFun (l : Fin N) : ℝ := rawPhase l - 2 * Real.pi * (zFun l : ℝ)
  have hv_mem : ∀ i t, vFun i t ∈ Set.Ico 0 (2 * Real.pi) := fun i _ ↦ by
    dsimp only [vFun]; split_ifs
    · exact mvsAngle_mem_Ico _
    · exact ⟨le_rfl, Real.two_pi_pos⟩
  have hx_exists : ∀ l : Fin N,
      ∃ k : ℤ, (∑ m : Fin M, (α l m : ℝ) * Φ m) - 2 * Real.pi * (k : ℝ) = σFun l := fun l ↦ by
    have hcexp : Complex.exp (Complex.I * ↑(∑ m : Fin M, (α l m : ℝ) * Φ m)) =
        Complex.exp (Complex.I * ↑(σFun l)) := by
      have h1 := hchosen_eq (slotL l) (hhas_slotL l) (idxL l); rw [hidxL_val l] at h1
      have hξ : Complex.exp (Complex.I * ↑(vFun (slotL l) (chosenT (slotL l) (hhas_slotL l)))) =
          chosenXi (slotL l) (hhas_slotL l) := by
        dsimp only [vFun]; split_ifs with h
        · exact cexp_I_mul_mvsAngle (hchosenXi_norm (slotL l) (hhas_slotL l))
        · exact absurd (hhas_slotL l) h
      have hσ_exp : Complex.exp (Complex.I * ↑(σFun l)) =
          Complex.exp (Complex.I * ↑(rawPhase l)) := by
        dsimp only [σFun]; rw [← Int.cast_natCast (zFun l)]; exact cexp_I_mul_sub_two_pi_int _ _
      rw [h1, hσ_exp, ← hξ, ← cexp_I_mul_mvsAngle (norm_normalizedMVS_entry_eq_one _ _),
        ← Complex.exp_add]; congr 1; dsimp only [rawPhase]; push_cast; ring
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hcexp
    have him := congrArg Complex.im hk
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, one_mul, add_zero, Complex.add_im, Complex.intCast_im,
      Complex.mul_re, Complex.intCast_re, sub_zero, mul_zero, zero_add] at him
    rw [show (2 : ℂ).re = 2 from rfl] at him; exact ⟨k, by linarith⟩
  choose xFun hxFun using hx_exists
  have hq_sum : ∀ i, ∑ t, qFun i t = if hasBlock i then 1 else 0 := fun i ↦ by
    by_cases hi : hasBlock i
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h), Finset.sum_eq_single (chosenT i hi)]
      · simp [qFun, hi]
      · intro t _ ht; simp [qFun, ht]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi)]
      exact Finset.sum_eq_zero fun t _ ↦ by simp [qFun, hi]
  let sol : AmbiguityMIPSolution α d := {
    q := qFun, b := bFun, x := xFun, z := zFun, v := vFun, w := wFun, Φ := Φ, σ := σFun,
    q_bin := fun i t ↦ by dsimp only [qFun]; split_ifs <;> simp,
    b_bin := fun i t k l ↦ by dsimp only [bFun]; split_ifs <;> simp,
    z_bin := fun l ↦ by dsimp only [zFun]; split_ifs <;> simp,
    v_mem := hv_mem, Φ_mem := hΦ_mem,
    w_mem := fun i t k l ↦ by
      dsimp only [wFun, bFun]; split_ifs
      · simpa using hv_mem i t
      · simp [Real.pi_pos],
    σ_mem := fun l ↦ by
      have hv := hv_mem (slotL l) (chosenT (slotL l) (hhas_slotL l))
      have hm := mvsAngle_mem_Ico ((((chosenT (slotL l) (hhas_slotL l)).1 (idxL l) : ℂˣ) : ℂ))
      dsimp only [σFun, zFun, rawPhase]
      split_ifs <;> simp only [Nat.cast_zero, Nat.cast_one, mul_zero, mul_one, sub_zero] <;>
        constructor <;> linarith [hv.1, hv.2, hm.1, hm.2],
    partition_sum := by
      have hbi : (parts.biUnion id).card = ∑ B ∈ parts, B.card :=
        Finset.card_biUnion (fun B₁ h₁ B₂ h₂ hne ↦ hparts_disj h₁ h₂ hne)
      rw [hparts_univ, Finset.card_univ, Fintype.card_fin] at hbi
      calc ∑ i, (mipBlockSizes N)[i] * ∑ t, qFun i t
          = ∑ i, if hasBlock i then (mipBlockSizes N)[i] else 0 :=
            Finset.sum_congr rfl fun i _ ↦ by rw [hq_sum i]; split_ifs <;> simp
        _ = ∑ i ∈ Finset.univ.filter hasBlock, (mipBlockSizes N)[i] :=
            (Finset.sum_filter hasBlock _).symm
        _ = ∑ B : parts, (mipBlockSizes N)[slotOf B] := by
            rw [show Finset.univ.filter hasBlock = Finset.univ.image slotOf by
              ext i; simp [hasBlock]]
            exact Finset.sum_image (fun x _ y _ h ↦ hslot_inj h)
        _ = N := ((Finset.sum_congr rfl fun B _ ↦ hslot_card B).trans
            (Finset.sum_coe_sort parts _)).trans hbi.symm,
    partition_le_one := fun i ↦ by rw [hq_sum i]; split_ifs <;> omega,
    couple_bq := fun i t k l ↦ by
      dsimp only [bFun, qFun]; split_ifs with h1 h2
      · exact le_rfl
      · exact absurd ⟨h1.choose, h1.choose_spec.1⟩ h2
      all_goals exact Nat.zero_le _,
    choose_roots_sum := fun l ↦ by
      rw [sum_sigma_triple _ _ (fun i t k ↦ bFun i t k l),
        Finset.sum_eq_single ⟨slotL l, chosenT (slotL l) (hhas_slotL l), idxL l⟩]
      · exact (hb_iff l _).mpr rfl
      · exact fun u _ hu ↦ hb0 l u hu
      · exact fun hnot ↦ absurd (Finset.mem_univ _) hnot,
    choose_roots_le_one := fun i t k ↦ by
      by_cases hcond : ∃ hi : hasBlock i, t = chosenT i hi
      · obtain ⟨hi, rfl⟩ := hcond
        rw [Finset.sum_eq_single (blockEquiv i hi k).1]
        · simp [bFun, hi]
        · intro l _ hl; by_contra hne
          have hb1 : bFun i (chosenT i hi) k l = 1 := by
            dsimp only [bFun] at hne ⊢; split_ifs at hne ⊢ <;> omega
          simp only [bFun] at hb1; split_ifs at hb1 with hc; exact hl hc.choose_spec.2.symm
        · exact fun hnot ↦ absurd (Finset.mem_univ _) hnot
      · exact (Finset.sum_eq_zero fun l _ ↦ by
          dsimp only [bFun]
          exact ite_eq_right_iff.mpr fun ⟨hi, ht, _⟩ ↦ absurd ⟨hi, ht⟩ hcond).le.trans
          (Nat.zero_le 1),
    assign_roots_eq := fun l ↦ by
      rw [sum_sigma_triple _ _ (fun i t k ↦
          wFun i t k l + (bFun i t k l : ℝ) * mvsAngle ((t.1 k : ℂˣ) : ℂ)),
        Finset.sum_eq_single ⟨slotL l, chosenT (slotL l) (hhas_slotL l), idxL l⟩]
      · have hb1 := (hb_iff l _).mpr rfl; simp only [wFun, hb1, Nat.cast_one, one_mul]; rfl
      · intro u _ hu; simp [wFun, hb0 l u hu]
      · exact fun hnot ↦ absurd (Finset.mem_univ _) hnot,
    assign_roots_upper := fun i t k l ↦ by
      dsimp only [wFun, bFun]; split_ifs
      · simpa using (hv_mem i t).2.le
      · simp,
    assign_roots_linear := fun i t k l ↦ by
      dsimp only [wFun, bFun]; split_ifs
      · simp
      · simp only [Nat.cast_zero, sub_zero, add_zero, mul_one]
        exact ⟨by linarith [(hv_mem i t).1, Real.pi_pos], by linarith [(hv_mem i t).2]⟩,
    young_tableaux_eq := hxFun }
  exact ⟨sol, rfl⟩

/-! ### 1. Global rotation of phase sums (`eq:FixingPhi`) -/

/-- Global phase shift identity (`eq:FixingPhi`): rotating every phase `2π v_l` by `μ` factors
`exp(I * μ)` out of the exponential sum. -/
theorem sum_cexp_two_pi_mul_add {ι : Type*} [Fintype ι] (v : ι → ℝ) (μ : ℝ) :
    ∑ l : ι, Complex.exp (Complex.I * ↑(2 * Real.pi * v l + μ)) =
      ∑ l : ι, Complex.exp (Complex.I * ↑(2 * Real.pi * v l)) * Complex.exp (Complex.I * ↑μ) :=
  Finset.sum_congr rfl fun l _ ↦ by rw [Complex.ofReal_add, mul_add, Complex.exp_add]

/-- Global rotation `Φ ↦ fun m ↦ Φ m + δ` multiplies the Schur polynomial evaluation
`eval (fun m ↦ exp(I * Φ m)) (diagramSchurPoly M ℂ (arrayShape r))` by `exp(I * δ) ^ K`, where
`K = (arrayShape r).card` is the homogeneous degree of `diagramSchurPoly`. -/
theorem eval_diagramSchurPoly_cexp_shift {M : ℕ} (r : Fin M → ℕ) (Φ : Fin M → ℝ) (δ : ℝ) :
    MvPolynomial.eval (fun m ↦ Complex.exp (Complex.I * ↑(Φ m + δ)))
        (TauCeti.diagramSchurPoly M ℂ (arrayShape r)) =
      Complex.exp (Complex.I * ↑δ) ^ (arrayShape r).card *
        MvPolynomial.eval (fun m ↦ Complex.exp (Complex.I * ↑(Φ m)))
          (TauCeti.diagramSchurPoly M ℂ (arrayShape r)) := by
  rw [eval_diagramSchurPoly_eq_sum_ssytWeightMatrix,
    eval_diagramSchurPoly_eq_sum_ssytWeightMatrix, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hterm : (∏ m : Fin M, Complex.exp (Complex.I * ↑(Φ m + δ)) ^ ssytWeightMatrix r l m) =
      ∏ m : Fin M, (Complex.exp (Complex.I * ↑(Φ m)) ^ ssytWeightMatrix r l m *
        Complex.exp (Complex.I * ↑δ) ^ ssytWeightMatrix r l m) :=
    Finset.prod_congr rfl fun m _ ↦ by rw [Complex.ofReal_add, mul_add, Complex.exp_add, mul_pow]
  rw [hterm, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    show ∑ m : Fin M, ssytWeightMatrix r l m = (arrayShape r).card from by
      simpa only [ssytWeightMatrix_apply] using TauCeti.BoundedSSYT.sum_weight (ssytEnum r l),
    mul_comm]

/-- Invariance of Schur polynomial roots under global phase shift `Φ ↦ fun m ↦ Φ m + δ`
(`eq:FixingPhi`). -/
theorem eval_diagramSchurPoly_cexp_shift_eq_zero_iff {M : ℕ} (r : Fin M → ℕ) (Φ : Fin M → ℝ)
    (δ : ℝ) :
    MvPolynomial.eval (fun m ↦ Complex.exp (Complex.I * ↑(Φ m + δ)))
        (TauCeti.diagramSchurPoly M ℂ (arrayShape r)) = 0 ↔
      MvPolynomial.eval (fun m ↦ Complex.exp (Complex.I * ↑(Φ m)))
        (TauCeti.diagramSchurPoly M ℂ (arrayShape r)) = 0 := by
  rw [eval_diagramSchurPoly_cexp_shift, mul_eq_zero,
    or_iff_right (pow_ne_zero _ (Complex.exp_ne_zero _))]

/-! ### 2. Ordering and fixing (`thm:OrderingFixing`: Repairs and Literal Disproof) -/

/-- Whenever an `AmbiguityMIPSolution` satisfies `Φ ⟨0, hM⟩ = -Real.pi * d`, the integer wrap
bounds `(9k)` (`HasBoundX`) follow automatically from `(9i)` (`young_tableaux_eq`) and the
variable-domain constraints (`Φ_mem`, `σ_mem`). -/
theorem hasBoundX_of_first_eq {M N : ℕ} {α : Fin N → Fin M → ℕ} {d : ℝ}
    (X : AmbiguityMIPSolution α d) (hfirst : ∀ hM : 0 < M, X.Φ ⟨0, hM⟩ = -Real.pi * d) :
    X.HasBoundX := by
  rw [AmbiguityMIPSolution.hasBoundX_iff]
  intro hM l; let i₀ : Fin M := ⟨0, hM⟩
  have hyt := X.young_tableaux_eq l; have hσ := X.σ_mem l
  have hlow_sum : -Real.pi * d * (∑ m : Fin M, (α l m : ℝ)) ≤
      ∑ m : Fin M, (α l m : ℝ) * X.Φ m := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun m _ ↦ ?_
    rw [show -Real.pi * d * (α l m : ℝ) = (α l m : ℝ) * (-Real.pi * d) by ring]
    exact mul_le_mul_of_nonneg_left (X.Φ_mem m).1 (Nat.cast_nonneg _)
  have hupp_sum : ∑ m : Fin M, (α l m : ℝ) * X.Φ m ≤
      Real.pi * d * ((∑ m ∈ Finset.univ.erase i₀, (α l m : ℝ)) - (α l i₀ : ℝ)) := by
    rw [← Finset.add_sum_erase Finset.univ (fun m ↦ (α l m : ℝ) * X.Φ m) (Finset.mem_univ i₀),
      hfirst hM]
    have hrest : ∑ m ∈ Finset.univ.erase i₀, (α l m : ℝ) * X.Φ m ≤
        (Real.pi * d) * ∑ m ∈ Finset.univ.erase i₀, (α l m : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun m _ ↦ ?_
      rw [mul_comm (Real.pi * d)]
      exact mul_le_mul_of_nonneg_left (X.Φ_mem m).2 (Nat.cast_nonneg _)
    linarith
  exact ⟨le_of_mul_le_mul_left (by linarith [hσ.2]) Real.two_pi_pos,
    le_of_mul_le_mul_left (by linarith [hσ.1]) Real.two_pi_pos⟩

/-- Permute the electrical-angle vector `X.Φ` of an unordered `AmbiguityMIPSolution` by
`τ : Equiv.Perm (Fin M)` using `TauCeti.BoundedSSYT.permEquiv` (Sharp Repair (a) of
`thm:OrderingFixing`). -/
noncomputable def AmbiguityMIPSolution.permutePhi {M : ℕ} {r : Fin M → ℕ} {d : ℝ}
    (X : AmbiguityMIPSolution (ssytWeightMatrix r) d) (τ : Equiv.Perm (Fin M)) :
    AmbiguityMIPSolution (ssytWeightMatrix r) d :=
  let eT := TauCeti.BoundedSSYT.permEquiv M (arrayShape r) τ
  let γ : Equiv.Perm (Fin (ssytCard r)) := (ssytEnum r).trans (eT.trans (ssytEnum r).symm)
  { q := X.q, b := fun i t k l' ↦ X.b i t k (γ l'), x := X.x ∘ γ, z := X.z ∘ γ,
    v := X.v, w := fun i t k l' ↦ X.w i t k (γ l'), Φ := X.Φ ∘ τ, σ := X.σ ∘ γ,
    q_bin := X.q_bin, b_bin := fun i t k l' ↦ X.b_bin i t k (γ l'),
    z_bin := fun l' ↦ X.z_bin (γ l'), v_mem := X.v_mem,
    w_mem := fun i t k l' ↦ X.w_mem i t k (γ l'), Φ_mem := fun m ↦ X.Φ_mem (τ m),
    σ_mem := fun l' ↦ X.σ_mem (γ l'), partition_sum := X.partition_sum,
    partition_le_one := X.partition_le_one, couple_bq := fun i t k l' ↦ X.couple_bq i t k (γ l'),
    choose_roots_sum := fun l' ↦ X.choose_roots_sum (γ l'),
    choose_roots_le_one := fun i t k ↦ by
      simpa only [Equiv.sum_comp] using X.choose_roots_le_one i t k,
    assign_roots_eq := fun l' ↦ X.assign_roots_eq (γ l'),
    assign_roots_upper := fun i t k l' ↦ X.assign_roots_upper i t k (γ l'),
    assign_roots_linear := fun i t k l' ↦ X.assign_roots_linear i t k (γ l'),
    young_tableaux_eq := fun l' ↦ by
      have hwt : ∀ m, ssytWeightMatrix r (γ l') m = ssytWeightMatrix r l' (τ⁻¹ m) := fun m ↦ by
        simp only [ssytWeightMatrix_apply, γ, Equiv.trans_apply, Equiv.apply_symm_apply, eT]
        exact TauCeti.BoundedSSYT.weight_permEquiv (ssytEnum r l') τ m
      have hsum : ∑ m, (ssytWeightMatrix r l' m : ℝ) * X.Φ (τ m) =
          ∑ m, (ssytWeightMatrix r (γ l') m : ℝ) * X.Φ m :=
        (Equiv.sum_comp τ⁻¹ (fun m ↦ (ssytWeightMatrix r l' m : ℝ) * X.Φ (τ m))).symm.trans
          (Finset.sum_congr rfl fun m _ ↦ by simp [hwt m])
      simp only [Function.comp_apply]; rw [hsum]; exact X.young_tableaux_eq (γ l') }

/-- `AmbiguityMIPSolution.permutePhi` transports `X.Φ` to `X.Φ ∘ τ`. -/
@[simp]
theorem AmbiguityMIPSolution.permutePhi_Φ {M : ℕ} {r : Fin M → ℕ} {d : ℝ}
    (X : AmbiguityMIPSolution (ssytWeightMatrix r) d) (τ : Equiv.Perm (Fin M)) :
    (X.permutePhi τ).Φ = X.Φ ∘ τ := by rfl

/-- **Sharp Repair (a) of `thm:OrderingFixing`**: the unordered MIP constraints `(9a)`–`(9i)` and
the variable-domain constraints are invariant under arbitrary permutations `τ ∈ S_M` of `Φ`. -/
theorem orderingFixing_unordered {M : ℕ} {r : Fin M → ℕ} {d : ℝ}
    (X : AmbiguityMIPSolution (ssytWeightMatrix r) d) (τ : Equiv.Perm (Fin M)) :
    ∃ X' : AmbiguityMIPSolution (ssytWeightMatrix r) d, X'.Φ = X.Φ ∘ τ :=
  ⟨X.permutePhi τ, X.permutePhi_Φ τ⟩

/-- **Sharp Repair (b) of `thm:OrderingFixing`**: if `τ` fixes the first index `0` and `X`
satisfies `(9k)` (`HasBoundX`), then `X.permutePhi τ` also satisfies `(9k)`. -/
theorem orderingFixing_stabilizer_hasBoundX {M : ℕ} {r : Fin M → ℕ} {d : ℝ}
    (X : AmbiguityMIPSolution (ssytWeightMatrix r) d) (τ : Equiv.Perm (Fin M))
    (hτ0 : ∀ hM : 0 < M, τ ⟨0, hM⟩ = ⟨0, hM⟩) (hX : X.HasBoundX) :
    (X.permutePhi τ).HasBoundX := by
  rw [AmbiguityMIPSolution.hasBoundX_iff] at hX ⊢; intro hM l'; let i₀ : Fin M := ⟨0, hM⟩
  let eT := TauCeti.BoundedSSYT.permEquiv M (arrayShape r) τ
  let γ : Equiv.Perm (Fin (ssytCard r)) := (ssytEnum r).trans (eT.trans (ssytEnum r).symm)
  have hwt : ∀ m, ssytWeightMatrix r (γ l') m = ssytWeightMatrix r l' (τ⁻¹ m) := fun m ↦ by
    simp only [ssytWeightMatrix_apply, γ, Equiv.trans_apply, Equiv.apply_symm_apply, eT]
    exact TauCeti.BoundedSSYT.weight_permEquiv (ssytEnum r l') τ m
  have hsum_all : ∑ m, (ssytWeightMatrix r (γ l') m : ℝ) = ∑ m, (ssytWeightMatrix r l' m : ℝ) :=
    (Finset.sum_congr rfl fun m _ ↦ by rw [hwt m]).trans
      (Equiv.sum_comp τ⁻¹ (fun m ↦ (ssytWeightMatrix r l' m : ℝ)))
  have hwt_i₀ : ssytWeightMatrix r (γ l') i₀ = ssytWeightMatrix r l' i₀ := by
    rw [hwt i₀, Equiv.Perm.inv_eq_iff_eq.mpr (hτ0 hM).symm]
  have hsum_erase : ∑ m ∈ Finset.univ.erase i₀, (ssytWeightMatrix r (γ l') m : ℝ) =
      ∑ m ∈ Finset.univ.erase i₀, (ssytWeightMatrix r l' m : ℝ) := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i₀),
      Finset.sum_erase_eq_sub (Finset.mem_univ i₀), hsum_all, hwt_i₀]
  have hbound := hX hM (γ l')
  rw [show X.x (γ l') = (X.permutePhi τ).x l' from rfl, hsum_all, hsum_erase, hwt_i₀] at hbound
  exact hbound

/-- **Sharp Repair (c) of `thm:OrderingFixing`**: any unordered solution `X` whose electrical
angles are pairwise distinct and attain `-π d` can be sorted by `τ ∈ S_M` into a full feasible
solution `X'` satisfying `(9a)`–`(9k)` and the variable-domain constraints (`X'.IsFull`) with
`X'.Φ = X.Φ ∘ τ`. -/
theorem orderingFixing_sort {M : ℕ} {r : Fin M → ℕ} {d : ℝ}
    (X : AmbiguityMIPSolution (ssytWeightMatrix r) d) (hinj : Function.Injective X.Φ)
    (hfirst : 0 < M → ∃ m₀ : Fin M, X.Φ m₀ = -Real.pi * d) :
    ∃ (τ : Equiv.Perm (Fin M)) (X' : AmbiguityMIPSolution (ssytWeightMatrix r) d),
      X'.IsFull ∧ X'.Φ = X.Φ ∘ τ := by
  classical
  let S : Finset ℝ := Finset.univ.image X.Φ
  let eS : Fin M ≃o S :=
    S.orderIsoOfFin (by rw [Finset.card_image_of_injective Finset.univ hinj, Finset.card_fin])
  let eImg : Fin M ≃ S :=
    Equiv.ofBijective (fun m ↦ ⟨X.Φ m, Finset.mem_image_of_mem X.Φ (Finset.mem_univ m)⟩)
      ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h),
       fun ⟨_, hy⟩ ↦ let ⟨m, _, hm⟩ := Finset.mem_image.mp hy; ⟨m, Subtype.ext hm⟩⟩
  let τ : Equiv.Perm (Fin M) := eS.toEquiv.trans eImg.symm
  have hmono : StrictMono (X.Φ ∘ τ) := fun a b hab ↦ by
    have hΦ_τ : ∀ i, X.Φ (τ i) = (eS i).1 := fun i ↦
      congrArg Subtype.val (eImg.apply_symm_apply _)
    simp only [Function.comp_apply, hΦ_τ]; exact eS.strictMono hab
  have hfirst' : ∀ hM : 0 < M, (X.Φ ∘ τ) ⟨0, hM⟩ = -Real.pi * d := fun hM ↦ by
    obtain ⟨m₀, hm₀⟩ := hfirst hM
    have hle : (X.Φ ∘ τ) ⟨0, hM⟩ ≤ (X.Φ ∘ τ) (τ⁻¹ m₀) :=
      hmono.monotone (Fin.le_def.mpr (Nat.zero_le _))
    exact le_antisymm (hle.trans_eq (by simp [hm₀])) (X.Φ_mem (τ ⟨0, hM⟩)).1
  let X' := X.permutePhi τ; have hX'_Φ : X'.Φ = X.Φ ∘ τ := X.permutePhi_Φ τ
  have hX'_first : ∀ hM : 0 < M, X'.Φ ⟨0, hM⟩ = -Real.pi * d := fun hM ↦ hX'_Φ ▸ hfirst' hM
  exact ⟨τ, X', (X'.isFull_iff).mpr ⟨(X'.hasUniquePhi_iff).mpr
    ⟨hX'_first, by rw [hX'_Φ]; exact hmono⟩, hasBoundX_of_first_eq X' hX'_first⟩, hX'_Φ⟩

/-- **Literal disproof of `thm:OrderingFixing`**: for `M = 3`, `r = ![0, 1, 3]`, `d = 1`,
there exists a full feasible MIP solution `X` with `X.Φ = ![-Real.pi, -Real.pi / 3, Real.pi / 3]`
and `τ = Equiv.swap 0 2` such that NO MIP solution `X'` with `X'.Φ = X.Φ ∘ τ` satisfies `(9k)`
(`HasBoundX`), and in particular none satisfies `(9a)`–`(9k)` and the variable-domain constraints
(`IsFull`). -/
theorem not_orderingFixing_literal :
    ∃ (r : Fin 3 → ℕ) (X : AmbiguityMIPSolution (ssytWeightMatrix r) 1)
      (τ : Equiv.Perm (Fin 3)),
      r = ![0, 1, 3] ∧ X.Φ = ![-Real.pi, -Real.pi / 3, Real.pi / 3] ∧
      τ = Equiv.swap (0 : Fin 3) 2 ∧ X.IsFull ∧
      (¬ ∃ X' : AmbiguityMIPSolution (ssytWeightMatrix r) 1, X'.HasBoundX ∧ X'.Φ = X.Φ ∘ τ) ∧
      (¬ ∃ X' : AmbiguityMIPSolution (ssytWeightMatrix r) 1, X'.IsFull ∧ X'.Φ = X.Φ ∘ τ) := by
  let r : Fin 3 → ℕ := ![0, 1, 3]
  let Φ : Fin 3 → ℝ := ![-Real.pi, -Real.pi / 3, Real.pi / 3]
  have hr_mono : Monotone (fun i : Fin 3 ↦ r i - i.1) := Fin.monotone_iff_le_succ.mpr (by decide)
  have hrow : ∀ a : ℕ, (arrayShape r).rowLen a = if a = 0 then 1 else 0 := fun a ↦ by
    rcases a with _ | _ | _ | a <;> rw [arrayShape_def]
    · simpa [r] using YoungDiagram.rowLen_diagramOfArray_rev_of_monotone hr_mono 2
    · simpa [r] using YoungDiagram.rowLen_diagramOfArray_rev_of_monotone hr_mono 1
    · simpa [r] using YoungDiagram.rowLen_diagramOfArray_rev_of_monotone hr_mono 0
    · rw [YoungDiagram.rowLen_diagramOfArray_eq_zero_of_le r (by omega)]; simp
  have hmem00 : ∀ {a b : ℕ}, (a, b) ∈ arrayShape r ↔ (a, b) = (0, 0) := fun {a b} ↦ by
    rw [YoungDiagram.mem_iff_lt_rowLen, hrow, Prod.mk.injEq]; split_ifs with h <;> simp_all
  have hcells : (arrayShape r).cells = {(0, 0)} := by
    ext ⟨a, b⟩; rw [YoungDiagram.mem_cells, Finset.mem_singleton]; exact hmem00
  let mkTab : Fin 3 → TauCeti.BoundedSSYT 3 (arrayShape r) := fun k ↦
    ⟨{ entry := fun a b ↦ if (a, b) = (0, 0) then k.1 else 0
       row_weak' := fun _ hmem ↦ by rcases hmem00.mp hmem with ⟨rfl, rfl⟩; omega
       col_strict' := fun _ hmem ↦ by rcases hmem00.mp hmem with ⟨rfl, rfl⟩; omega
       zeros' := fun {a b} hnot ↦ ite_eq_right_iff.mpr fun h ↦ absurd (hmem00.mpr h) hnot },
     fun {a b} hmem ↦ by
      rcases hmem00.mp hmem with ⟨rfl, rfl⟩
      change (if ((0, 0) : ℕ × ℕ) = (0, 0) then k.1 else 0) < 3; simp⟩
  have hmkTab_wt : ∀ k m : Fin 3, (mkTab k).weight m = if m = k then 1 else 0 := fun k m ↦ by
    simp only [TauCeti.BoundedSSYT.weight_apply, SemistandardYoungTableau.content_apply, hcells,
      Finset.filter_singleton]
    have h0 : (mkTab k).1 0 0 = k.1 := by
      change (if ((0, 0) : ℕ × ℕ) = (0, 0) then k.1 else 0) = k.1; simp
    rw [h0]; split_ifs with h1 h2 <;> simp_all [Fin.ext_iff]
  let e3 : Fin (ssytCard r) ≃ Fin 3 :=
    Equiv.ofBijective (fun l ↦ ⟨(ssytEnum r l).1 0 0, (ssytEnum r l).entry_lt (hmem00.mpr rfl)⟩)
      ⟨fun l₁ l₂ h ↦ (ssytEnum r).injective (Subtype.ext
        (SemistandardYoungTableau.ext fun a b ↦ by
          by_cases hab : (a, b) ∈ arrayShape r
          · rcases hmem00.mp hab with ⟨rfl, rfl⟩; exact congrArg Fin.val h
          · rw [(ssytEnum r l₁).1.zeros hab, (ssytEnum r l₂).1.zeros hab])),
       fun k ↦ ⟨(ssytEnum r).symm (mkTab k), Fin.ext (by
        change ((ssytEnum r ((ssytEnum r).symm (mkTab k))).1 0 0) = k.1
        rw [Equiv.apply_symm_apply]
        change (if ((0, 0) : ℕ × ℕ) = (0, 0) then k.1 else 0) = k.1; simp)⟩⟩
  have hwt_ssyt : ∀ l m, ssytWeightMatrix r l m = if m = e3 l then 1 else 0 := fun l m ↦ by
    have hT : ssytEnum r l = mkTab (e3 l) :=
      Subtype.ext (SemistandardYoungTableau.ext fun a b ↦ by
        by_cases hab : (a, b) ∈ arrayShape r
        · rcases hmem00.mp hab with ⟨rfl, rfl⟩
          change (ssytEnum r l).1 0 0 = if ((0, 0) : ℕ × ℕ) = (0, 0) then (e3 l).1 else 0
          simp; rfl
        · rw [(ssytEnum r l).1.zeros hab, (mkTab (e3 l)).1.zeros hab])
    rw [ssytWeightMatrix_apply, hT]; exact hmkTab_wt (e3 l) m
  have hsum_Φ : ∀ l, ∑ m : Fin 3, (ssytWeightMatrix r l m : ℝ) * Φ m = Φ (e3 l) := fun l ↦ by
    rw [Finset.sum_eq_single (e3 l)]
    · simp [hwt_ssyt]
    · exact fun m _ hm ↦ by simp [hwt_ssyt, hm]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  let parts : Finset (Finset (Fin (ssytCard r))) := {Finset.univ}
  let ζ : Finset (Fin (ssytCard r)) → ℂ := fun _ ↦ (-1 : ℂ)
  let ν : (B : Finset (Fin (ssytCard r))) → B → ℂ := fun _ b ↦
    -Complex.exp (Complex.I * ↑(Φ (e3 b.1)))
  have hcard3 : ssytCard r = 3 := by simpa only [Fintype.card_fin] using Fintype.card_congr e3
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
  have hΦ_val : Φ 0 = -Real.pi ∧ Φ 1 = -Real.pi / 3 ∧ Φ 2 = Real.pi / 3 := ⟨rfl, rfl, rfl⟩
  have hneg1 : (-1 : ℂ) = Complex.exp (Complex.I * ↑Real.pi) := by
    rw [mul_comm, Complex.exp_pi_mul_I]
  have hν_val : ∀ k : Fin 3, -Complex.exp (Complex.I * ↑(Φ k)) = ω ^ k.1 := fun k ↦ by
    rw [neg_eq_neg_one_mul, hneg1, ← Complex.exp_add, ← Complex.exp_nat_mul]
    congr 1; fin_cases k <;> simp [Φ] <;> ring
  have hω3 : ω ^ 3 = 1 := (Complex.isPrimitiveRoot_exp 3 (by decide)).pow_eq_one
  have hν_pow : ∀ b : (Finset.univ : Finset (Fin (ssytCard r))), (ν Finset.univ b) ^ 3 = 1 :=
    fun b ↦ by dsimp only [ν]; rw [hν_val (e3 b.1), ← pow_mul, mul_comm, pow_mul, hω3, one_pow]
  have hν_sum : ∑ b : (Finset.univ : Finset (Fin (ssytCard r))), ν Finset.univ b = 0 := by
    have h1 : ∑ b : (Finset.univ : Finset (Fin (ssytCard r))), ν Finset.univ b =
        ∑ l : Fin (ssytCard r), -Complex.exp (Complex.I * ↑(Φ (e3 l))) := by
      simpa only [Finset.univ_eq_attach] using
        Finset.sum_attach Finset.univ (fun l ↦ -Complex.exp (Complex.I * ↑(Φ (e3 l))))
    rw [h1, e3.sum_comp (fun k : Fin 3 ↦ -Complex.exp (Complex.I * ↑(Φ k)))]; simp_rw [hν_val]
    simpa [Fin.sum_univ_three, Finset.sum_range_succ, add_assoc] using
      (Complex.isPrimitiveRoot_exp 3 (by decide)).geom_sum_eq_zero (by decide : 1 < 3)
  have hν_min : ∀ B ∈ parts, rootsOfUnity.IsMinimalVanishingSum ℂ (fun _ ↦ (1 : ℤ)) (ν B) := by
    intro B hB; rcases Finset.mem_singleton.mp hB with rfl
    rw [rootsOfUnity.isMinimalVanishingSum_iff]
    refine ⟨⟨⟨e3.symm 0, Finset.mem_univ _⟩⟩, fun _ ↦ by decide,
      fun b ↦ ⟨3, by decide, hν_pow b⟩, by simpa using hν_sum, fun S hSne hSuniv ↦ ?_⟩
    have hlt := Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ S, hSuniv⟩)
    simp only [Fintype.card_coe, Finset.card_univ, Fintype.card_fin, hcard3] at hlt
    have hScard_pos := hSne.card_pos
    have hne_zero : ∀ b : (Finset.univ : Finset (Fin (ssytCard r))), ν Finset.univ b ≠ 0 :=
      fun b h0 ↦ by have h := hν_pow b; rw [h0] at h; norm_num at h
    rcases (by omega : S.card = 1 ∨ S.card = 2) with h1 | h2
    · obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp h1; simpa using hne_zero b
    · have hcomp_card : (Finset.univ \ S).card = 1 := by
        have hsub := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
        simp only [Finset.card_univ, Fintype.card_coe, Fintype.card_fin, hcard3] at hsub; omega
      obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hcomp_card
      have hsum_add := Finset.sum_sdiff (Finset.subset_univ S)
        (f := fun x : (Finset.univ : Finset (Fin (ssytCard r))) ↦ ((1 : ℤ) : ℂ) * ν Finset.univ x)
      rw [hb, Finset.sum_singleton, Int.cast_one, one_mul] at hsum_add
      have htot : ∑ x : (Finset.univ : Finset (Fin (ssytCard r))),
          ((1 : ℤ) : ℂ) * ν Finset.univ x = 0 := by simpa using hν_sum
      intro hS0; rw [Int.cast_one] at htot hS0; rw [hS0, add_zero] at hsum_add
      exact hne_zero b (hsum_add.trans htot)
  have hΦ_mem : ∀ m : Fin 3, Φ m ∈ Set.Icc (-Real.pi * 1) (Real.pi * 1) := fun m ↦ by
    constructor <;> (fin_cases m <;> simp [Φ] <;> linarith [Real.pi_pos])
  obtain ⟨X, hX_Φ⟩ := exists_mipSolutionOfPartition (ssytWeightMatrix r) 1 Φ hΦ_mem parts
    (by simp [parts]) (by simp [parts]) ζ (fun _ _ ↦ by simp [ζ]) ν hν_min
    (fun B hB b ↦ by rcases Finset.mem_singleton.mp hB with rfl; rw [hsum_Φ b.1]; simp [ζ, ν])
  have hX_first : ∀ hM : 0 < 3, X.Φ ⟨0, hM⟩ = -Real.pi * 1 := fun _ ↦ by
    rw [hX_Φ]; change Φ 0 = _; rw [hΦ_val.1]; ring
  have hX_mono : StrictMono X.Φ := by
    rw [hX_Φ]; refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
    fin_cases i <;> simp [Φ] <;> linarith [Real.pi_pos]
  let τ : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) 2
  have hnot_bound : ¬ ∃ X' : AmbiguityMIPSolution (ssytWeightMatrix r) 1,
      X'.HasBoundX ∧ X'.Φ = X.Φ ∘ τ := by
    rintro ⟨X', hX'_bound, hX'_Φ⟩
    let l₀ : Fin (ssytCard r) := e3.symm 0
    have hl₀_wt : ∀ m : Fin 3, ssytWeightMatrix r l₀ m = if m = 0 then 1 else 0 := fun m ↦ by
      rw [hwt_ssyt l₀ m]; simp [l₀]
    have hl₀_sum : ∑ m : Fin 3, (ssytWeightMatrix r l₀ m : ℝ) * X'.Φ m = Real.pi / 3 := by
      rw [Finset.sum_eq_single 0]
      · have hτ0 : τ 0 = 2 := by decide
        have hl₀0 : ssytWeightMatrix r l₀ 0 = 1 := by simp [hl₀_wt 0]
        rw [hl₀0, Nat.cast_one, one_mul, hX'_Φ, hX_Φ, Function.comp_apply, hτ0, hΦ_val.2.2]
      · exact fun m _ hm ↦ by simp [hl₀_wt m, hm]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    have hyt := X'.young_tableaux_eq l₀; rw [hl₀_sum] at hyt; have hσ := X'.σ_mem l₀
    have h1 : (-1 : ℤ) < X'.x l₀ := by
      exact_mod_cast lt_of_mul_lt_mul_left (by linarith [Real.pi_pos, hσ.2] :
        2 * Real.pi * (-1 : ℝ) < 2 * Real.pi * (X'.x l₀ : ℝ)) Real.two_pi_pos.le
    have h2 : X'.x l₀ < 1 := by
      exact_mod_cast lt_of_mul_lt_mul_left (by linarith [Real.pi_pos, hσ.1] :
        2 * Real.pi * (X'.x l₀ : ℝ) < 2 * Real.pi * (1 : ℝ)) Real.two_pi_pos.le
    have hx0 : X'.x l₀ = 0 := by omega
    have hkb := ((X'.hasBoundX_iff).mp hX'_bound (by decide : 0 < 3) l₀).2
    have herase : ∑ m ∈ Finset.univ.erase (0 : Fin 3), (ssytWeightMatrix r l₀ m : ℝ) = 0 :=
      Finset.sum_eq_zero fun m hm ↦ by simp [hl₀_wt m, (Finset.mem_erase.mp hm).1]
    have hl₀0 : ssytWeightMatrix r l₀ 0 = 1 := by simp [hl₀_wt 0]
    rw [show (⟨0, by decide⟩ : Fin 3) = 0 from rfl, hx0, Int.cast_zero, herase, hl₀0,
      Nat.cast_one] at hkb
    linarith
  exact ⟨r, X, τ, rfl, hX_Φ, rfl,
    (X.isFull_iff).mpr ⟨(X.hasUniquePhi_iff).mpr ⟨hX_first, hX_mono⟩,
      hasBoundX_of_first_eq X hX_first⟩,
    hnot_bound, fun ⟨X', hF, hΦ⟩ ↦ hnot_bound ⟨X', ((X'.isFull_iff).mp hF).2, hΦ⟩⟩

/-! ### 3. MIP feasibility implies ambiguity (`lem:FeasSoluMIPisDoA`) -/

/-- Every feasible solution `X` of the MIP constraints `(9a)`–`(9h)` and the variable-domain
constraints induces a vanishing exponential sum `∑ l, exp(I * X.σ l) = 0`. -/
theorem sum_cexp_I_mul_σ_eq_zero {M N : ℕ} {α : Fin N → Fin M → ℕ} {d : ℝ}
    (X : AmbiguityMIPSolution α d) :
    ∑ l : Fin N, Complex.exp (Complex.I * ↑(X.σ l)) = 0 := by
  classical
  let Triple := Σ i : Fin (mipBlockSizes N).length,
    Σ _t : Complex.normalizedMinimalVanishingSums (mipBlockSizes N)[i],
      Fin (mipBlockSizes N)[i]
  have htriple_sum : ∀ {β : Type} [AddCommMonoid β]
      (f : ∀ i : Fin (mipBlockSizes N).length,
        Complex.normalizedMinimalVanishingSums (mipBlockSizes N)[i] →
          Fin (mipBlockSizes N)[i] → β),
      (∑ u : Triple, f u.1 u.2.1 u.2.2) = ∑ i, ∑ t, ∑ k, f i t k := fun f ↦ by
    change (∑ u : (Σ i, Σ _t : Complex.normalizedMinimalVanishingSums (mipBlockSizes N)[i],
      Fin (mipBlockSizes N)[i]), f u.1 u.2.1 u.2.2) = _
    simp_rw [Fintype.sum_sigma]
  have hsum_b : ∑ l : Fin N, ∑ u : Triple, X.b u.1 u.2.1 u.2.2 l = N := by
    calc ∑ l : Fin N, ∑ u : Triple, X.b u.1 u.2.1 u.2.2 l
        = ∑ l : Fin N, ∑ i, ∑ t, ∑ k, X.b i t k l :=
          Finset.sum_congr rfl fun l _ ↦ htriple_sum (fun i t k ↦ X.b i t k l)
      _ = ∑ _l : Fin N, 1 := Finset.sum_congr rfl fun l _ ↦ X.choose_roots_sum l
      _ = N := by simp
  have hsum_q : ∑ u : Triple, X.q u.1 u.2.1 = N := by
    rw [htriple_sum (fun i t _ ↦ X.q i t)]
    calc ∑ i, ∑ t, ∑ _k : Fin (mipBlockSizes N)[i], X.q i t
        = ∑ i, (mipBlockSizes N)[i] * ∑ t, X.q i t := Finset.sum_congr rfl fun i _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by simp
      _ = N := X.partition_sum
  have hle_term : ∀ u : Triple, ∑ l : Fin N, X.b u.1 u.2.1 u.2.2 l ≤ X.q u.1 u.2.1 :=
    fun ⟨i, t, k⟩ ↦ by
      rcases X.q_bin i t with hq0 | hq1
      · change ∑ l : Fin N, X.b i t k l ≤ X.q i t
        rw [hq0]; exact (Finset.sum_eq_zero fun l _ ↦ by have := X.couple_bq i t k l; omega).le
      · change ∑ l : Fin N, X.b i t k l ≤ X.q i t
        rw [hq1]; exact X.choose_roots_le_one i t k
  have heq_term : ∀ u : Triple, ∑ l : Fin N, X.b u.1 u.2.1 u.2.2 l = X.q u.1 u.2.1 := fun u ↦
    (Finset.sum_eq_sum_iff_of_le (fun v _ ↦ hle_term v)).mp
      (by rw [Finset.sum_comm]; exact hsum_b.trans hsum_q.symm) u (Finset.mem_univ u)
  have hu_of_l : ∀ l : Fin N, ∃! u : Triple, X.b u.1 u.2.1 u.2.2 l = 1 := fun l ↦ by
    obtain ⟨u₀, hu₀, hrest⟩ :=
      exists_unique_of_sum_eq_one ((htriple_sum _).trans (X.choose_roots_sum l))
    exact ⟨u₀, hu₀, fun u hu ↦ by by_contra hne; have := hrest u hne; omega⟩
  let activeTriples : Finset Triple := Finset.univ.filter (fun u : Triple ↦ X.q u.1 u.2.1 = 1)
  let mapL : Fin N → activeTriples := fun l ↦
    let u := (hu_of_l l).choose
    ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, (X.q_bin u.1 u.2.1).resolve_left fun h0 ↦ by
      have hcp : X.b u.1 u.2.1 u.2.2 l ≤ 0 := (X.couple_bq u.1 u.2.1 u.2.2 l).trans_eq h0
      have hu1 : X.b u.1 u.2.1 u.2.2 l = 1 := (hu_of_l l).choose_spec.1; omega⟩⟩
  let eL : Fin N ≃ activeTriples := Equiv.ofBijective mapL
    ⟨fun l₁ l₂ heq ↦ by
      let u := (hu_of_l l₁).choose
      have hb₁ : X.b u.1 u.2.1 u.2.2 l₁ = 1 := (hu_of_l l₁).choose_spec.1
      have hb₂ : X.b u.1 u.2.1 u.2.2 l₂ = 1 :=
        (congrArg (fun v : Triple ↦ X.b v.1 v.2.1 v.2.2 l₂)
          (congrArg Subtype.val heq)).trans (hu_of_l l₂).choose_spec.1
      have hle1 := X.choose_roots_le_one u.1 u.2.1 u.2.2
      by_contra hne
      have hge : 2 ≤ ∑ l : Fin N, X.b u.1 u.2.1 u.2.2 l :=
        (Finset.sum_le_sum_of_subset (Finset.subset_univ {l₁, l₂})).trans'
          (by rw [Finset.sum_pair hne]; omega)
      omega,
     fun ⟨u, hu⟩ ↦ by
      obtain ⟨l, hl1, _⟩ :=
        exists_unique_of_sum_eq_one ((heq_term u).trans (Finset.mem_filter.mp hu).2)
      exact ⟨l, Subtype.ext ((hu_of_l l).choose_spec.2 u hl1).symm⟩⟩
  have hσ_eq : ∀ l : Fin N, Complex.exp (Complex.I * ↑(X.σ l)) =
      Complex.exp (Complex.I * ↑(X.v (eL l).1.1 (eL l).1.2.1)) *
        ((((eL l).1.2.1).1 (eL l).1.2.2 : ℂˣ) : ℂ) := fun l ↦ by
    let u₀ := (hu_of_l l).choose
    have hu₀_b : X.b u₀.1 u₀.2.1 u₀.2.2 l = 1 := (hu_of_l l).choose_spec.1
    have hother_b : ∀ u : Triple, u ≠ u₀ → X.b u.1 u.2.1 u.2.2 l = 0 := fun u hu ↦
      (X.b_bin u.1 u.2.1 u.2.2 l).resolve_right (fun h1 ↦ hu ((hu_of_l l).choose_spec.2 u h1))
    have hw_other : ∀ u : Triple, u ≠ u₀ → X.w u.1 u.2.1 u.2.2 l = 0 := fun u hu ↦ by
      have hupp := X.assign_roots_upper u.1 u.2.1 u.2.2 l
      rw [hother_b u hu, Nat.cast_zero, zero_mul] at hupp
      linarith [(X.w_mem u.1 u.2.1 u.2.2 l).1]
    have hw_u₀ : X.w u₀.1 u₀.2.1 u₀.2.2 l = X.v u₀.1 u₀.2.1 := by
      have hlin := X.assign_roots_linear u₀.1 u₀.2.1 u₀.2.2 l
      rw [hu₀_b, Nat.cast_one] at hlin; linarith
    have hassign := X.assign_roots_eq l
    rw [← htriple_sum (fun i t k ↦ X.w i t k l + (X.b i t k l : ℝ) * mvsAngle ((t.1 k : ℂˣ) : ℂ)),
      Finset.sum_eq_single u₀] at hassign
    · rw [hw_u₀, hu₀_b, Nat.cast_one, one_mul] at hassign
      rw [← hassign, ← Int.cast_natCast (X.z l), cexp_I_mul_sub_two_pi_int, Complex.ofReal_add,
        mul_add, Complex.exp_add, cexp_I_mul_mvsAngle (norm_normalizedMVS_entry_eq_one _ _)]
      rfl
    · intro u _ hu; rw [hw_other u hu, hother_b u hu, Nat.cast_zero, zero_mul, add_zero]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  let term (u : Triple) : ℂ :=
    Complex.exp (Complex.I * ↑(X.v u.1 u.2.1)) * ((u.2.1.1 u.2.2 : ℂˣ) : ℂ)
  calc ∑ l : Fin N, Complex.exp (Complex.I * ↑(X.σ l))
      = ∑ l : Fin N, term (eL l).1 := Finset.sum_congr rfl fun l _ ↦ hσ_eq l
    _ = ∑ a : activeTriples, term a.1 := eL.sum_comp (fun a : activeTriples ↦ term a.1)
    _ = ∑ u ∈ activeTriples, term u := Finset.sum_coe_sort activeTriples term
    _ = ∑ u : Triple, if X.q u.1 u.2.1 = 1 then term u else 0 := Finset.sum_filter _ _
    _ = ∑ i, ∑ t, ∑ k, if X.q i t = 1 then term ⟨i, t, k⟩ else 0 :=
        htriple_sum (fun i t k ↦ if X.q i t = 1 then term ⟨i, t, k⟩ else 0)
    _ = 0 := Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun t _ ↦ by
        by_cases hqt : X.q i t = 1
        · simp only [hqt, ↓reduceIte, term, ← Finset.mul_sum]
          have hmin := (rootsOfUnity.isMinimalVanishingSum_iff ℂ _ _).mp
            ((Complex.mem_normalizedMinimalVanishingSums_iff _ t.1).mp t.2).2
          rw [show (∑ k, ((t.1 k : ℂˣ) : ℂ)) = 0 from by simpa using hmin.2.2.2.1, mul_zero]
        · exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hqt

/-- Any MIP solution `X : AmbiguityMIPSolution (ssytWeightMatrix r) d` produces a root
`z m = exp(I * X.Φ m)` of the Schur polynomial `diagramSchurPoly M ℂ (arrayShape r)`. -/
theorem eval_diagramSchurPoly_of_mipSolution {M : ℕ} {r : Fin M → ℕ} {d : ℝ}
    (X : AmbiguityMIPSolution (ssytWeightMatrix r) d) :
    MvPolynomial.eval (fun m ↦ Complex.exp (Complex.I * ↑(X.Φ m)))
        (TauCeti.diagramSchurPoly M ℂ (arrayShape r)) = 0 := by
  rw [eval_diagramSchurPoly_eq_sum_ssytWeightMatrix]
  rw [Finset.sum_congr rfl fun l _ ↦ show
      (∏ m : Fin M, Complex.exp (Complex.I * ↑(X.Φ m)) ^ ssytWeightMatrix r l m) =
        Complex.exp (Complex.I * ↑(X.σ l)) from by
      rw [← cexp_I_mul_sum_weight, ← X.young_tableaux_eq l, cexp_I_mul_sub_two_pi_int]]
  exact sum_cexp_I_mul_σ_eq_zero X

/-- Any MIP solution `X : AmbiguityMIPSolution (ssytWeightMatrix r) d` yields a singular
steering matrix `(steeringMatrix (fun m ↦ (r m : ℝ)) X.Φ).det = 0`. -/
theorem det_steeringMatrix_of_mipSolution {M : ℕ} {r : Fin M → ℕ}
    (hr_ge : ∀ i : Fin M, i.1 ≤ r i) (hr_mono : Monotone (fun i : Fin M ↦ r i - i.1))
    {d : ℝ} (X : AmbiguityMIPSolution (ssytWeightMatrix r) d) :
    (steeringMatrix (fun m ↦ (r m : ℝ)) X.Φ).det = 0 := by
  rw [det_steeringMatrix_nat_eq]
  refine Matrix.det_genVandermonde_eq_zero_of_eval_diagramSchurPoly_eq_zero hr_ge hr_mono ?_
  rw [← arrayShape_def]; exact eval_diagramSchurPoly_of_mipSolution X

/-- **Lemma 4.2 (`lem:FeasSoluMIPisDoA`)**, electrical-angle version: every feasible solution
`X : AmbiguityMIPSolution (ssytWeightMatrix r) d` induces an ambiguous vector `X.Φ` of
electrical angles (`IsAmbiguousElec`). -/
theorem feasSoluMIP_isAmbiguousElec {M : ℕ} {r : Fin M → ℕ}
    (hr_ge : ∀ i : Fin M, i.1 ≤ r i) (hr_mono : Monotone (fun i : Fin M ↦ r i - i.1))
    {d : ℝ} (X : AmbiguityMIPSolution (ssytWeightMatrix r) d) :
    IsAmbiguousElec (fun m ↦ (r m : ℝ)) X.Φ :=
  (isAmbiguousElec_square_iff_det_eq_zero _ _).mpr
    (det_steeringMatrix_of_mipSolution hr_ge hr_mono X)

/-- **Lemma 4.2 (`lem:FeasSoluMIPisDoA`)**, DoA corollary: when `0 < d ≤ 1` and every `X.Φ m`
lies in `elecAngleDomain d`, `X.Φ` corresponds to an ambiguous vector `Θ` of DoAs in
`doaAngleDomain d`. -/
theorem feasSoluMIP_isAmbiguousDoA {M : ℕ} {r : Fin M → ℕ}
    (hr_ge : ∀ i : Fin M, i.1 ≤ r i) (hr_mono : Monotone (fun i : Fin M ↦ r i - i.1))
    {d : ℝ} (hd_pos : 0 < d) (hd_le : d ≤ 1)
    (X : AmbiguityMIPSolution (ssytWeightMatrix r) d)
    (hdom : ∀ m : Fin M, X.Φ m ∈ elecAngleDomain d) :
    ∃ Θ : Fin M → ℝ, (∀ m, Θ m ∈ doaAngleDomain d) ∧
      (∀ m, electricalAngle d (Θ m) = X.Φ m) ∧
      IsAmbiguousDoA d (fun m ↦ (r m : ℝ)) Θ := by
  choose Θ hΘ_mem hΘ_eq using fun m ↦ (electricalAngle_bijOn hd_pos hd_le).surjOn (hdom m)
  have hmat : doaSteeringMatrix d (fun m ↦ (r m : ℝ)) Θ =
      steeringMatrix (fun m ↦ (r m : ℝ)) X.Φ := by
    rw [doaSteeringMatrix_def]; congr 1; exact funext hΘ_eq
  have hamb := (isAmbiguousElec_iff _ _).mp (feasSoluMIP_isAmbiguousElec hr_ge hr_mono X)
  exact ⟨Θ, hΘ_mem, hΘ_eq, (isAmbiguousDoA_iff _ _ _).mpr ⟨hamb.1, by rw [hmat]; exact hamb.2⟩⟩

/-! ### 4. Schur roots from rotated minimal vanishing sums yield MIP solutions
(`lem:DoAisFeasSoluMIP`) -/

/-- Explicit MIP solution constructed from a partition of the SSYT exponential sum into rotated
unit-coefficient minimal vanishing sums (without requiring `(9j)` or `(9k)`). -/
noncomputable def doaMIPSolutionOfPartition {M : ℕ} (r : Fin M → ℕ) (d : ℝ) (Φ : Fin M → ℝ)
    (hΦ_mem : ∀ m, Φ m ∈ Set.Icc (-Real.pi * d) (Real.pi * d))
    (parts : Finset (Finset (Fin (ssytCard r))))
    (hparts_disj : (parts : Set (Finset (Fin (ssytCard r)))).PairwiseDisjoint id)
    (hparts_univ : parts.biUnion id = Finset.univ)
    (ζ : Finset (Fin (ssytCard r)) → ℂ) (hζ : ∀ B ∈ parts, ‖ζ B‖ = 1)
    (ν : (B : Finset (Fin (ssytCard r))) → B → ℂ)
    (hν_min : ∀ B ∈ parts, rootsOfUnity.IsMinimalVanishingSum ℂ (fun _ ↦ (1 : ℤ)) (ν B))
    (hmatch : ∀ B ∈ parts, ∀ b : B,
      Complex.exp (Complex.I * ↑(∑ m : Fin M, (ssytWeightMatrix r b.1 m : ℝ) * Φ m)) =
        ζ B * ν B b) :
    AmbiguityMIPSolution (ssytWeightMatrix r) d :=
  (exists_mipSolutionOfPartition (ssytWeightMatrix r) d Φ hΦ_mem parts hparts_disj hparts_univ
    ζ hζ ν hν_min hmatch).choose

/-- `doaMIPSolutionOfPartition` preserves the electrical-angle vector `Φ`. -/
@[simp]
theorem doaMIPSolutionOfPartition_Φ {M : ℕ} (r : Fin M → ℕ) (d : ℝ) (Φ : Fin M → ℝ)
    (hΦ_mem : ∀ m, Φ m ∈ Set.Icc (-Real.pi * d) (Real.pi * d))
    (parts : Finset (Finset (Fin (ssytCard r))))
    (hparts_disj : (parts : Set (Finset (Fin (ssytCard r)))).PairwiseDisjoint id)
    (hparts_univ : parts.biUnion id = Finset.univ)
    (ζ : Finset (Fin (ssytCard r)) → ℂ) (hζ : ∀ B ∈ parts, ‖ζ B‖ = 1)
    (ν : (B : Finset (Fin (ssytCard r))) → B → ℂ)
    (hν_min : ∀ B ∈ parts, rootsOfUnity.IsMinimalVanishingSum ℂ (fun _ ↦ (1 : ℤ)) (ν B))
    (hmatch : ∀ B ∈ parts, ∀ b : B,
      Complex.exp (Complex.I * ↑(∑ m : Fin M, (ssytWeightMatrix r b.1 m : ℝ) * Φ m)) =
        ζ B * ν B b) :
    (doaMIPSolutionOfPartition r d Φ hΦ_mem parts hparts_disj hparts_univ ζ hζ ν hν_min
      hmatch).Φ = Φ :=
  (exists_mipSolutionOfPartition (ssytWeightMatrix r) d Φ hΦ_mem parts hparts_disj hparts_univ
    ζ hζ ν hν_min hmatch).choose_spec

/-- **Lemma 4.3 (`lem:DoAisFeasSoluMIP`)**: any ordered electrical-angle vector `Φ` with
`Φ 0 = -π d`, `StrictMono Φ`, `Φ m ∈ [-π d, π d]`, whose SSYT exponentials decompose into rotated
unit-coefficient minimal vanishing sums admits a full feasible MIP solution `X` with `X.IsFull`
and `X.Φ = Φ` (hence `MIPFeasible r d Φ`). -/
theorem doaIsFeasSoluMIP {M : ℕ} {r : Fin M → ℕ} {d : ℝ} (Φ : Fin M → ℝ)
    (hfirst : ∀ hM : 0 < M, Φ ⟨0, hM⟩ = -Real.pi * d) (hmono : StrictMono Φ)
    (hΦ_mem : ∀ m, Φ m ∈ Set.Icc (-Real.pi * d) (Real.pi * d))
    (parts : Finset (Finset (Fin (ssytCard r))))
    (hparts_disj : (parts : Set (Finset (Fin (ssytCard r)))).PairwiseDisjoint id)
    (hparts_univ : parts.biUnion id = Finset.univ)
    (ζ : Finset (Fin (ssytCard r)) → ℂ) (hζ : ∀ B ∈ parts, ‖ζ B‖ = 1)
    (ν : (B : Finset (Fin (ssytCard r))) → B → ℂ)
    (hν_min : ∀ B ∈ parts, rootsOfUnity.IsMinimalVanishingSum ℂ (fun _ ↦ (1 : ℤ)) (ν B))
    (hmatch : ∀ B ∈ parts, ∀ b : B,
      Complex.exp (Complex.I * ↑(∑ m : Fin M, (ssytWeightMatrix r b.1 m : ℝ) * Φ m)) =
        ζ B * ν B b) :
    MIPFeasible r d Φ := by
  let X := doaMIPSolutionOfPartition r d Φ hΦ_mem parts hparts_disj hparts_univ ζ hζ ν hν_min
    hmatch
  have hX_Φ : X.Φ = Φ := doaMIPSolutionOfPartition_Φ ..
  have hX_first : ∀ hM : 0 < M, X.Φ ⟨0, hM⟩ = -Real.pi * d := fun hM ↦ hX_Φ ▸ hfirst hM
  exact (mipFeasible_iff r d Φ).mpr ⟨X, (X.isFull_iff).mpr
    ⟨(X.hasUniquePhi_iff).mpr ⟨hX_first, by rw [hX_Φ]; exact hmono⟩,
      hasBoundX_of_first_eq X hX_first⟩, hX_Φ⟩

/-- Unordered-to-ordered variant of `lem:DoAisFeasSoluMIP`: if `Φ` has pairwise distinct entries
attaining `-π d` and decomposes into rotated minimal vanishing sums, sorting `Φ` via
`orderingFixing_sort` produces a full feasible MIP solution `MIPFeasible r d (Φ ∘ τ)`. -/
theorem doaIsFeasSoluMIP_sort {M : ℕ} {r : Fin M → ℕ} {d : ℝ} (Φ : Fin M → ℝ)
    (hinj : Function.Injective Φ) (hfirst : 0 < M → ∃ m₀ : Fin M, Φ m₀ = -Real.pi * d)
    (hΦ_mem : ∀ m, Φ m ∈ Set.Icc (-Real.pi * d) (Real.pi * d))
    (parts : Finset (Finset (Fin (ssytCard r))))
    (hparts_disj : (parts : Set (Finset (Fin (ssytCard r)))).PairwiseDisjoint id)
    (hparts_univ : parts.biUnion id = Finset.univ)
    (ζ : Finset (Fin (ssytCard r)) → ℂ) (hζ : ∀ B ∈ parts, ‖ζ B‖ = 1)
    (ν : (B : Finset (Fin (ssytCard r))) → B → ℂ)
    (hν_min : ∀ B ∈ parts, rootsOfUnity.IsMinimalVanishingSum ℂ (fun _ ↦ (1 : ℤ)) (ν B))
    (hmatch : ∀ B ∈ parts, ∀ b : B,
      Complex.exp (Complex.I * ↑(∑ m : Fin M, (ssytWeightMatrix r b.1 m : ℝ) * Φ m)) =
        ζ B * ν B b) :
    ∃ τ : Equiv.Perm (Fin M), StrictMono (Φ ∘ τ) ∧ MIPFeasible r d (Φ ∘ τ) := by
  let X := doaMIPSolutionOfPartition r d Φ hΦ_mem parts hparts_disj hparts_univ ζ hζ ν hν_min
    hmatch
  have hX_Φ : X.Φ = Φ := doaMIPSolutionOfPartition_Φ ..
  obtain ⟨τ, X', hX'_full, hX'_Φ⟩ :=
    orderingFixing_sort X (by rw [hX_Φ]; exact hinj) (by simpa [hX_Φ] using hfirst)
  rw [hX_Φ] at hX'_Φ
  have hmono : StrictMono (Φ ∘ τ) := by
    rw [← hX'_Φ]; exact ((X'.hasUniquePhi_iff).mp ((X'.isFull_iff).mp hX'_full).1).2
  exact ⟨τ, hmono, (mipFeasible_iff r d (Φ ∘ τ)).mpr ⟨X', hX'_full, hX'_Φ⟩⟩

/-! ### 5. Uniform ambiguities (`thm:uniformpartamb`, Manikas & Proukakis Thm. 2.2) -/

/-- Uniform-partition electrical angle vector
`Φ l = -π * (1 - 2 * c l / |r i - r j|)` (`thm:uniformpartamb`). -/
noncomputable def uniformPartAngle {M : ℕ} (r : Fin M → ℝ) (i j : Fin M) (c : Fin M → ℕ)
    (l : Fin M) : ℝ :=
  -Real.pi * (1 - 2 * (c l : ℝ) / |r i - r j|)

/-- Definitional unfolding of `uniformPartAngle`. -/
theorem uniformPartAngle_def {M : ℕ} (r : Fin M → ℝ) (i j : Fin M) (c : Fin M → ℕ) :
    uniformPartAngle r i j c = fun l ↦ -Real.pi * (1 - 2 * (c l : ℝ) / |r i - r j|) := by
  rfl

/-- Evaluation of `uniformPartAngle`. -/
@[simp]
theorem uniformPartAngle_apply {M : ℕ} (r : Fin M → ℝ) (i j : Fin M) (c : Fin M → ℕ)
    (l : Fin M) :
    uniformPartAngle r i j c l = -Real.pi * (1 - 2 * (c l : ℝ) / |r i - r j|) := by rfl

/-- Every component of `uniformPartAngle r i j c` lies in `elecAngleDomain 1 = [-π, π)` when
`r i ≠ r j` and `∀ l, (c l : ℝ) < |r i - r j|`. -/
theorem uniformPartAngle_mem_elecAngleDomain {M : ℕ} (r : Fin M → ℝ) {i j : Fin M}
    (hrij : r i ≠ r j) (c : Fin M → ℕ) (hc : ∀ l : Fin M, (c l : ℝ) < |r i - r j|)
    (l : Fin M) :
    uniformPartAngle r i j c l ∈ elecAngleDomain 1 := by
  rw [elecAngleDomain_one, Set.mem_Ico, uniformPartAngle_apply]
  have hΔ : 0 < |r i - r j| := abs_pos.mpr (sub_ne_zero.mpr hrij)
  have hcl_lt : (c l : ℝ) / |r i - r j| < 1 := (div_lt_one hΔ).mpr (hc l)
  have hdiv_nonneg : 0 ≤ (c l : ℝ) / |r i - r j| := div_nonneg (Nat.cast_nonneg _) hΔ.le
  have hmul : 2 * (c l : ℝ) / |r i - r j| = 2 * ((c l : ℝ) / |r i - r j|) := by ring
  constructor <;> nlinarith [Real.pi_pos]

/-- `uniformPartAngle r i j c` is strictly increasing whenever `c` is strictly increasing and
`r i ≠ r j`. -/
theorem uniformPartAngle_strictMono {M : ℕ} (r : Fin M → ℝ) {i j : Fin M}
    (hrij : r i ≠ r j) {c : Fin M → ℕ} (hc : StrictMono c) :
    StrictMono (uniformPartAngle r i j c) := fun a b hab ↦ by
  simp only [uniformPartAngle_apply]
  have hΔ : 0 < |r i - r j| := abs_pos.mpr (sub_ne_zero.mpr hrij)
  have hdiv := div_lt_div_of_pos_right (Nat.cast_lt.mpr (hc hab)) hΔ
  nlinarith [Real.pi_pos,
    show 2 * (c a : ℝ) / |r i - r j| = 2 * ((c a : ℝ) / |r i - r j|) by ring,
    show 2 * (c b : ℝ) / |r i - r j| = 2 * ((c b : ℝ) / |r i - r j|) by ring]

/-- `uniformPartAngle r i j c` is injective whenever `c` is injective and `r i ≠ r j`. -/
theorem uniformPartAngle_injective {M : ℕ} (r : Fin M → ℝ) {i j : Fin M}
    (hrij : r i ≠ r j) {c : Fin M → ℕ} (hc : Function.Injective c) :
    Function.Injective (uniformPartAngle r i j c) := fun a b hab ↦ by
  simp only [uniformPartAngle_apply] at hab
  have hΔ : 0 < |r i - r j| := abs_pos.mpr (sub_ne_zero.mpr hrij)
  have heq1 : 1 - 2 * (c a : ℝ) / |r i - r j| = 1 - 2 * (c b : ℝ) / |r i - r j| :=
    mul_left_cancel₀ (neg_ne_zero.mpr Real.pi_ne_zero) hab
  have heq2 : 2 * (c a : ℝ) / |r i - r j| = 2 * (c b : ℝ) / |r i - r j| := by linarith
  exact hc (Nat.cast_injective (by field_simp [hΔ.ne'] at heq2; exact heq2))

/-- Row proportionality in `steeringMatrix`: for `Φ = uniformPartAngle r i j c`, row `i` equals
`exp(-I * π * (r i - r j)) • row j`. -/
theorem steeringMatrix_uniformPartAngle_row_eq_smul {M : ℕ} (r : Fin M → ℝ) {i j : Fin M}
    (hrij : r i ≠ r j) (c : Fin M → ℕ) :
    steeringMatrix r (uniformPartAngle r i j c) i =
      Complex.exp (-Complex.I * ↑(Real.pi * (r i - r j))) •
        steeringMatrix r (uniformPartAngle r i j c) j := by
  ext l; simp only [steeringMatrix_apply, uniformPartAngle_apply, Pi.smul_apply, smul_eq_mul]
  have hsub_ne : r i - r j ≠ 0 := sub_ne_zero.mpr hrij
  let sgn : ℤ := if 0 ≤ r i - r j then 1 else -1
  have hsgn_eq : (r i - r j) / |r i - r j| = (sgn : ℝ) := by
    dsimp only [sgn]; split_ifs with h
    · rw [abs_of_nonneg h, div_self hsub_ne, Int.cast_one]
    · rw [abs_of_neg (lt_of_not_ge h), div_neg, div_self hsub_ne, Int.cast_neg, Int.cast_one]
  have hsgn2 : (r i - r j) * (2 * (c l : ℝ) / |r i - r j|) =
      2 * (((c l : ℤ) * sgn : ℤ) : ℝ) := by
    rw [show (r i - r j) * (2 * (c l : ℝ) / |r i - r j|) =
      2 * (c l : ℝ) * ((r i - r j) / |r i - r j|) by ring, hsgn_eq]; push_cast; ring
  have hdiff : r i * (-Real.pi * (1 - 2 * (c l : ℝ) / |r i - r j|)) =
      -(Real.pi * (r i - r j)) + 2 * Real.pi * (((c l : ℤ) * sgn : ℤ) : ℝ) +
        r j * (-Real.pi * (1 - 2 * (c l : ℝ) / |r i - r j|)) := by
    linear_combination Real.pi * hsgn2
  rw [hdiff, Complex.ofReal_add, Complex.ofReal_add, mul_add, mul_add, Complex.exp_add,
    Complex.exp_add, cexp_two_pi_int, mul_one]; congr 2; push_cast; ring

/-- **Theorem 4.4 (`thm:uniformpartamb`, Manikas & Proukakis Thm. 2.2)**, electrical-angle form:
every `M`-element subvector `Φ = uniformPartAngle r i j c` yields a rank-deficient steering matrix
(`IsAmbiguousElec r Φ` and `rank ≤ M - 1`). -/
theorem uniformPartAmb_isAmbiguousElec {M : ℕ} (r : Fin M → ℝ) {i j : Fin M}
    (hij : i ≠ j) (hrij : r i ≠ r j) (c : Fin M → ℕ) :
    IsAmbiguousElec r (uniformPartAngle r i j c) ∧
      (steeringMatrix r (uniformPartAngle r i j c)).rank ≤ M - 1 := by
  let A := steeringMatrix r (uniformPartAngle r i j c)
  let α : ℂ := Complex.exp (-Complex.I * ↑(Real.pi * (r i - r j)))
  have hnot_li : ¬ LinearIndependent ℂ (fun m : Fin M ↦ A m) := fun hli ↦ by
    have hlc : Finsupp.linearCombination ℂ (fun m : Fin M ↦ A m)
        (Finsupp.single i (1 : ℂ) - Finsupp.single j α) = 0 := by
      simp [A, α, steeringMatrix_uniformPartAngle_row_eq_smul r hrij c]
    have hf0 := linearIndependent_iff.mp hli _ hlc
    have heval := congrArg (fun g : Fin M →₀ ℂ ↦ g i) hf0; simp [hij] at heval
  have hamb : IsAmbiguousElec r (uniformPartAngle r i j c) :=
    (isAmbiguousElec_square_iff_det_eq_zero _ _).mpr
      (by by_contra hdet; exact hnot_li (Matrix.linearIndependent_rows_of_det_ne_zero hdet))
  have hrank := ((isAmbiguousElec_iff _ _).mp hamb).2
  have hM : 0 < M := lt_of_le_of_lt (Nat.zero_le i.1) i.isLt
  exact ⟨hamb, by omega⟩

/-- **Theorem 4.4 (`thm:uniformpartamb`)**, DoA corollary: `uniformPartAngle r i j c` lifts to an
ambiguous DoA vector `Θ` in `doaAngleDomain 1` (injective whenever `c` is injective). -/
theorem uniformPartAmb_isAmbiguousDoA {M : ℕ} (r : Fin M → ℝ) {i j : Fin M}
    (hij : i ≠ j) (hrij : r i ≠ r j) (c : Fin M → ℕ)
    (hc : ∀ l : Fin M, (c l : ℝ) < |r i - r j|) :
    ∃ Θ : Fin M → ℝ, (∀ l, Θ l ∈ doaAngleDomain 1) ∧
      (∀ l, electricalAngle 1 (Θ l) = uniformPartAngle r i j c l) ∧
      IsAmbiguousDoA 1 r Θ ∧ (Function.Injective c → Function.Injective Θ) := by
  choose Θ hΘ_mem hΘ_eq using fun l ↦ (electricalAngle_bijOn (by norm_num : (0 : ℝ) < 1)
    le_rfl).surjOn (uniformPartAngle_mem_elecAngleDomain r hrij c hc l)
  have hmat : doaSteeringMatrix 1 r Θ = steeringMatrix r (uniformPartAngle r i j c) := by
    rw [doaSteeringMatrix_def]; congr 1; exact funext hΘ_eq
  have hamb := (isAmbiguousElec_iff _ _).mp (uniformPartAmb_isAmbiguousElec r hij hrij c).1
  refine ⟨Θ, hΘ_mem, hΘ_eq, (isAmbiguousDoA_iff _ _ _).mpr ⟨hamb.1, by rw [hmat]; exact hamb.2⟩,
    fun hcinj a b hab ↦ uniformPartAngle_injective r hrij hcinj
      (by rw [← hΘ_eq a, ← hΘ_eq b, hab])⟩

/-! ### 6. Recovery of all uniform ambiguities (`prop:FindAllUniformAGS`) -/

/-- **Proposition 4.5 (`prop:FindAllUniformAGS`)**: for any array `r : Fin M → ℕ` (`2 ≤ M`,
`i ≤ r i`, `Monotone (r - id)`), baseline `0 < d ≤ 1`, distinct sensors `i ≠ j` (`r i ≠ r j`),
and uniform-partition subvector `c` (`StrictMono c`, `c l < |d r_i - d r_j|`), the shifted
uniform-partition angle vector `Φ` satisfies `-π d = Φ 0 < Φ 1 < ... < Φ (M - 1) < π d`,
gives a Schur polynomial root whose summands factor as `exp(-I * π * d * K)` times roots of unity
of order dividing `|r i - r j|`, and is realized by a full MIP solution (`MIPFeasible r d Φ`). -/
theorem findAllUniformAGS {M : ℕ} (hM : 2 ≤ M) {r : Fin M → ℕ}
    (hr_ge : ∀ i : Fin M, i.1 ≤ r i) (hr_mono : Monotone (fun i : Fin M ↦ r i - i.1))
    {d : ℝ} (hd_pos : 0 < d) (hd_le : d ≤ 1) {i j : Fin M} (hij : i ≠ j) (hrij : r i ≠ r j)
    {c : Fin M → ℕ} (hc_mono : StrictMono c)
    (hc_lt : ∀ l : Fin M, (c l : ℝ) < |d * (r i : ℝ) - d * (r j : ℝ)|) :
    let i₀ : Fin M := ⟨0, by omega⟩
    let r_scaled : Fin M → ℝ := fun m ↦ d * (r m : ℝ)
    let Φ_orig : Fin M → ℝ := fun l ↦
      d * (-Real.pi * (1 - 2 * (c l : ℝ) / |r_scaled i - r_scaled j|))
    let Φ : Fin M → ℝ := fun l ↦ Φ_orig l - (Φ_orig i₀ + Real.pi * d)
    Φ i₀ = -Real.pi * d ∧
      StrictMono Φ ∧
      (∀ m, Φ m ∈ Set.Ico (-Real.pi * d) (Real.pi * d)) ∧
      (c i₀ = 0 → Φ = Φ_orig) ∧
      MvPolynomial.eval (fun m ↦ Complex.exp (Complex.I * ↑(Φ m)))
        (TauCeti.diagramSchurPoly M ℂ (arrayShape r)) = 0 ∧
      (∀ l : Fin (ssytCard r), ∃ η : ℂ,
        η ^ Int.natAbs ((r i : ℤ) - (r j : ℤ)) = 1 ∧
        Complex.exp (Complex.I * ↑(∑ m : Fin M, (ssytWeightMatrix r l m : ℝ) * Φ m)) =
          Complex.exp (-Complex.I * ↑(Real.pi * d * ((arrayShape r).card : ℝ))) * η) ∧
      MIPFeasible r d Φ := by
  dsimp only; let i₀ : Fin M := ⟨0, by omega⟩
  let r_scaled : Fin M → ℝ := fun m ↦ d * (r m : ℝ)
  let Φ_orig : Fin M → ℝ := fun l ↦
    d * (-Real.pi * (1 - 2 * (c l : ℝ) / |r_scaled i - r_scaled j|))
  let Φ : Fin M → ℝ := fun l ↦ Φ_orig l - (Φ_orig i₀ + Real.pi * d)
  let D : ℕ := Int.natAbs ((r i : ℤ) - (r j : ℤ))
  have hD_pos : 0 < D := Int.natAbs_pos.mpr (sub_ne_zero.mpr (Int.ofNat_inj.ne.mpr hrij))
  have hD_real : (D : ℝ) = |(r i : ℝ) - (r j : ℝ)| := by
    rcases le_total (r i) (r j) with h | h
    · have hD : (D : ℝ) = (r j : ℝ) - (r i : ℝ) := by
        exact_mod_cast (show (D : ℤ) = (r j : ℤ) - (r i : ℤ) by dsimp only [D]; omega)
      rw [hD, abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr h))]; ring
    · have hD : (D : ℝ) = (r i : ℝ) - (r j : ℝ) := by
        exact_mod_cast (show (D : ℤ) = (r i : ℤ) - (r j : ℤ) by dsimp only [D]; omega)
      rw [hD, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
  have hr_abs : |r_scaled i - r_scaled j| = d * (D : ℝ) := by
    rw [hD_real]; dsimp only [r_scaled]; rw [← mul_sub, abs_mul, abs_of_pos hd_pos]
  have hr_scaled_ne : r_scaled i ≠ r_scaled j :=
    fun heq ↦ hrij (Nat.cast_injective (mul_left_cancel₀ hd_pos.ne' heq))
  have hΦ_orig_eq : ∀ l, Φ_orig l = -Real.pi * d + 2 * Real.pi * (c l : ℝ) / (D : ℝ) := fun l ↦ by
    dsimp only [Φ_orig]; rw [hr_abs]
    have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
    have hd_ne : d ≠ 0 := hd_pos.ne'; field_simp; ring
  have hΦ_eq : ∀ l, Φ l = -Real.pi * d + 2 * Real.pi * ((c l : ℝ) - (c i₀ : ℝ)) / (D : ℝ) :=
    fun l ↦ by dsimp only [Φ]; rw [hΦ_orig_eq l, hΦ_orig_eq i₀]; ring
  have hΦ_first : Φ i₀ = -Real.pi * d := by rw [hΦ_eq i₀]; simp
  have hΦ_mono : StrictMono Φ := fun a b hab ↦ by
    rw [hΦ_eq a, hΦ_eq b]
    linarith [div_lt_div_of_pos_right (mul_lt_mul_of_pos_left
      (sub_lt_sub_right (Nat.cast_lt.mpr (hc_mono hab)) (c i₀ : ℝ)) Real.two_pi_pos)
      (Nat.cast_pos.mpr hD_pos)]
  have hΦ_Ico : ∀ m, Φ m ∈ Set.Ico (-Real.pi * d) (Real.pi * d) := fun m ↦ by
    rw [Set.mem_Ico, hΦ_eq m]
    have hD_posR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD_pos
    have hc_sub_nonneg : 0 ≤ (c m : ℝ) - (c i₀ : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr
      (hc_mono.monotone (Fin.le_def.mpr (Nat.zero_le m.1))))
    have hcm_lt : (c m : ℝ) < d * (D : ℝ) := by simpa only [← hr_abs] using hc_lt m
    have hsub_lt : (c m : ℝ) - (c i₀ : ℝ) < d * (D : ℝ) := by
      have : (0 : ℝ) ≤ (c i₀ : ℝ) := Nat.cast_nonneg _; linarith
    have hmul_lt : 2 * Real.pi * ((c m : ℝ) - (c i₀ : ℝ)) / (D : ℝ) < 2 * Real.pi * d := by
      rw [div_lt_iff₀ hD_posR]
      calc 2 * Real.pi * ((c m : ℝ) - (c i₀ : ℝ))
          < 2 * Real.pi * (d * (D : ℝ)) := mul_lt_mul_of_pos_left hsub_lt Real.two_pi_pos
        _ = 2 * Real.pi * d * (D : ℝ) := by ring
    exact ⟨by
      have h0 := div_nonneg (mul_nonneg Real.two_pi_pos.le hc_sub_nonneg) hD_posR.le; linarith,
      by linarith⟩
  have hc0_eq : c i₀ = 0 → Φ = Φ_orig := fun hc0 ↦ funext fun l ↦ by
    dsimp only [Φ]; rw [hΦ_orig_eq i₀, hc0, Nat.cast_zero, mul_zero, zero_div, add_zero]; ring
  have hΦ_dom : ∀ m, Φ m ∈ elecAngleDomain d := fun m ↦ by
    by_cases hd1 : d = 1
    · subst hd1; simpa [elecAngleDomain_one] using hΦ_Ico m
    · rw [elecAngleDomain_of_ne_one hd1]; exact Set.Ico_subset_Icc_self (hΦ_Ico m)
  have hΦ_inj_exp : Function.Injective (fun m ↦ Complex.exp (Complex.I * ↑(Φ m))) := fun a b hab ↦
    hΦ_mono.injective (injOn_cexp_I_mul_elecAngleDomain hd_pos hd_le (hΦ_dom a) (hΦ_dom b) hab)
  have hdet0 : (steeringMatrix (fun m ↦ (r m : ℝ)) Φ).det = 0 := by
    have hdet_scaled : (steeringMatrix r_scaled (uniformPartAngle r_scaled i j c)).det = 0 :=
      (isAmbiguousElec_square_iff_det_eq_zero _ _).mp
        (uniformPartAmb_isAmbiguousElec r_scaled hij hr_scaled_ne c).1
    have hmat_orig : steeringMatrix (fun m ↦ (r m : ℝ)) Φ_orig =
        steeringMatrix r_scaled (uniformPartAngle r_scaled i j c) := by
      simpa only [r_scaled, Φ_orig, uniformPartAngle_apply] using
        (steeringMatrix_rescale_baseline d (fun m ↦ (r m : ℝ))
          (uniformPartAngle r_scaled i j c)).symm
    have hshift : steeringMatrix (fun m ↦ (r m : ℝ)) Φ = Matrix.diagonal
        (fun m ↦ Complex.exp (Complex.I * ↑((r m : ℝ) * -(Φ_orig i₀ + Real.pi * d)))) *
          steeringMatrix (fun m ↦ (r m : ℝ)) Φ_orig := by
      simpa only [Φ, sub_eq_add_neg] using
        steeringMatrix_shift_elec (fun m ↦ (r m : ℝ)) Φ_orig (-(Φ_orig i₀ + Real.pi * d))
    rw [hshift, Matrix.det_mul, hmat_orig, hdet_scaled, mul_zero]
  have hschur0 : MvPolynomial.eval (fun m ↦ Complex.exp (Complex.I * ↑(Φ m)))
      (TauCeti.diagramSchurPoly M ℂ (arrayShape r)) = 0 := by
    rw [arrayShape_def, ← Matrix.det_genVandermonde_eq_zero_iff_eval_diagramSchurPoly_eq_zero
      hr_ge hr_mono hΦ_inj_exp, ← det_steeringMatrix_nat_eq]; exact hdet0
  let K : ℕ := (arrayShape r).card
  let ω₀ : ℂ := Complex.exp (-Complex.I * ↑(Real.pi * d * (K : ℝ)))
  let expVal (l : Fin (ssytCard r)) : ℕ := ∑ m : Fin M, ssytWeightMatrix r l m * (c m - c i₀)
  let η (l : Fin (ssytCard r)) : ℂ :=
    Complex.exp (Complex.I * ↑(2 * Real.pi * (expVal l : ℝ) / (D : ℝ)))
  have hη_pow : ∀ l, η l ^ D = 1 := fun l ↦ by
    dsimp only [η]; rw [← Complex.exp_nat_mul]
    have hD_ne : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
    rw [show (D : ℂ) * (Complex.I * ↑(2 * Real.pi * (expVal l : ℝ) / (D : ℝ))) =
      Complex.I * ↑(2 * Real.pi * ((expVal l : ℤ) : ℝ)) by push_cast; field_simp [hD_ne],
      cexp_two_pi_int]
  have hterm_fac : ∀ l, Complex.exp (Complex.I * ↑(∑ m, (ssytWeightMatrix r l m : ℝ) * Φ m)) =
      ω₀ * η l := fun l ↦ by
    have hwt_sum : ∑ m, (ssytWeightMatrix r l m : ℝ) = (K : ℝ) := by
      exact_mod_cast (by simpa only [ssytWeightMatrix_apply] using
        TauCeti.BoundedSSYT.sum_weight (ssytEnum r l) : (∑ m, ssytWeightMatrix r l m : ℕ) = K)
    have hsum_split : ∑ m, (ssytWeightMatrix r l m : ℝ) * Φ m =
        -(Real.pi * d * (K : ℝ)) + 2 * Real.pi * (expVal l : ℝ) / (D : ℝ) := by
      have h1 : ∀ m, (ssytWeightMatrix r l m : ℝ) * Φ m =
          (ssytWeightMatrix r l m : ℝ) * (-Real.pi * d) +
            (ssytWeightMatrix r l m : ℝ) *
              (2 * Real.pi * ((c m - c i₀ : ℕ) : ℝ) / (D : ℝ)) := fun m ↦ by
        rw [hΦ_eq m, Nat.cast_sub (hc_mono.monotone (Fin.le_def.mpr (Nat.zero_le m.1)))]; ring
      rw [Finset.sum_congr rfl fun m _ ↦ h1 m, Finset.sum_add_distrib, ← Finset.sum_mul, hwt_sum]
      have h2 : ∑ m, (ssytWeightMatrix r l m : ℝ) *
            (2 * Real.pi * ((c m - c i₀ : ℕ) : ℝ) / (D : ℝ)) =
          2 * Real.pi * (expVal l : ℝ) / (D : ℝ) := by
        calc _ = (2 * Real.pi / (D : ℝ)) *
                ∑ m, (ssytWeightMatrix r l m : ℝ) * ((c m - c i₀ : ℕ) : ℝ) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by ring
          _ = 2 * Real.pi * (expVal l : ℝ) / (D : ℝ) := by dsimp only [expVal]; push_cast; ring
      rw [h2]; ring
    rw [hsum_split, Complex.ofReal_add, mul_add, Complex.exp_add]
    congr 1; dsimp only [ω₀]; congr 1; push_cast; ring
  have hsum_η : ∑ l : Fin (ssytCard r), ((1 : ℤ) : ℂ) * η l = 0 := by
    have heval_fac : MvPolynomial.eval (fun m ↦ Complex.exp (Complex.I * ↑(Φ m)))
        (TauCeti.diagramSchurPoly M ℂ (arrayShape r)) = ω₀ * ∑ l : Fin (ssytCard r), η l := by
      rw [eval_diagramSchurPoly_eq_sum_ssytWeightMatrix, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [← cexp_I_mul_sum_weight, hterm_fac l]
    rw [hschur0] at heval_fac
    simpa only [Int.cast_one, one_mul] using
      (mul_eq_zero.mp heval_fac.symm).resolve_left (Complex.exp_ne_zero _)
  have hmip : MIPFeasible r d Φ := by
    obtain ⟨parts, ζ₀, ν₀, _, hparts_disj, hparts_univ, hparts_prop⟩ :=
      rootsOfUnity.exists_partition_minimalVanishingSum (fun _ ↦ by decide : ∀ _, (1 : ℤ) ≠ 0)
        (fun l ↦ ⟨D, hD_pos, hη_pow l⟩) hsum_η
    let ζ (B : Finset (Fin (ssytCard r))) : ℂ := ω₀ * ζ₀ B
    have hζ_norm : ∀ B ∈ parts, ‖ζ B‖ = 1 := fun B hB ↦ by
      obtain ⟨_, ⟨n, hn_pos, hn_pow⟩, _, _⟩ := hparts_prop B hB
      have hω_norm : ‖ω₀‖ = 1 := by
        dsimp only [ω₀]
        rw [show -Complex.I * ↑(Real.pi * d * (K : ℝ)) =
            ↑(-(Real.pi * d * (K : ℝ))) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, hω_norm, Complex.norm_eq_one_of_pow_eq_one hn_pow hn_pos.ne', mul_one]
    refine doaIsFeasSoluMIP Φ (fun _ ↦ hΦ_first) hΦ_mono
      (fun m ↦ Set.Ico_subset_Icc_self (hΦ_Ico m)) parts hparts_disj hparts_univ ζ hζ_norm
      (fun _ b ↦ ν₀ b.1) (fun B hB ↦ (hparts_prop B hB).1) fun B hB b ↦ ?_
    obtain ⟨_, _, hη_eq, _⟩ := hparts_prop B hB
    rw [hterm_fac b.1, hη_eq b.1 b.2]; dsimp only [ζ]; ring
  exact ⟨hΦ_first, hΦ_mono, hΦ_Ico, hc0_eq, hschur0, fun l ↦ ⟨η l, hη_pow l, hterm_fac l⟩, hmip⟩

/-- Specialization of `findAllUniformAGS` to strictly increasing sensor arrays `StrictMono r`. -/
theorem findAllUniformAGS_of_strictMono {M : ℕ} (hM : 2 ≤ M) {r : Fin M → ℕ}
    (hr : StrictMono r) {d : ℝ} (hd_pos : 0 < d) (hd_le : d ≤ 1) {i j : Fin M}
    (hij : i ≠ j) {c : Fin M → ℕ} (hc_mono : StrictMono c)
    (hc_lt : ∀ l : Fin M, (c l : ℝ) < |d * (r i : ℝ) - d * (r j : ℝ)|) :
    let i₀ : Fin M := ⟨0, by omega⟩
    let r_scaled : Fin M → ℝ := fun m ↦ d * (r m : ℝ)
    let Φ_orig : Fin M → ℝ := fun l ↦
      d * (-Real.pi * (1 - 2 * (c l : ℝ) / |r_scaled i - r_scaled j|))
    let Φ : Fin M → ℝ := fun l ↦ Φ_orig l - (Φ_orig i₀ + Real.pi * d)
    MIPFeasible r d Φ := by
  obtain ⟨hr_ge, hr_mono⟩ := le_and_monotone_sub_of_strictMono hr
  exact (findAllUniformAGS hM hr_ge hr_mono hd_pos hd_le hij (hr.injective.ne hij) hc_mono
    hc_lt).2.2.2.2.2.2

/-! ### 7. Partition decomposition (`rem:DivideIntoPartitions`) -/

/-- A valid choice of block sizes from `mipBlockSizes N` summing to `N`
(`rem:DivideIntoPartitions`). There are only finitely many such choices (`Fintype`). -/
@[expose] def PartitionChoice (N : ℕ) : Type :=
  {p : Fin (mipBlockSizes N).length → Bool //
    ∑ i : Fin (mipBlockSizes N).length, (if p i then (mipBlockSizes N)[i] else 0) = N}

/-- `PartitionChoice N` is finite (`Fintype`). -/
instance instFintypePartitionChoice (N : ℕ) : Fintype (PartitionChoice N) := Subtype.fintype _

/-- Definitional unfolding of `PartitionChoice`. -/
theorem partitionChoice_def (N : ℕ) :
    PartitionChoice N = {p : Fin (mipBlockSizes N).length → Bool //
      ∑ i : Fin (mipBlockSizes N).length, (if p i then (mipBlockSizes N)[i] else 0) = N} := by rfl

/-- An electrical-angle vector `Φ` is feasible for the fixed-partition sub-MIP associated with
`p : PartitionChoice (ssytCard r)` (`rem:DivideIntoPartitions`). -/
def MIPFeasibleForPartition {M : ℕ} (r : Fin M → ℕ) (d : ℝ)
    (p : PartitionChoice (ssytCard r)) (Φ : Fin M → ℝ) : Prop :=
  ∃ X : AmbiguityMIPSolution (ssytWeightMatrix r) d,
    X.IsFull ∧ X.Φ = Φ ∧
      ∀ i : Fin (mipBlockSizes (ssytCard r)).length, ∑ t, X.q i t = if p.1 i then 1 else 0

/-- Definitional unfolding of `MIPFeasibleForPartition`. -/
theorem mipFeasibleForPartition_def {M : ℕ} (r : Fin M → ℕ) (d : ℝ)
    (p : PartitionChoice (ssytCard r)) (Φ : Fin M → ℝ) :
    MIPFeasibleForPartition r d p Φ =
      (∃ X : AmbiguityMIPSolution (ssytWeightMatrix r) d,
        X.IsFull ∧ X.Φ = Φ ∧
          ∀ i : Fin (mipBlockSizes (ssytCard r)).length,
            ∑ t, X.q i t = if p.1 i then 1 else 0) := by rfl

/-- Characterization equivalence for `MIPFeasibleForPartition`. -/
@[simp]
theorem mipFeasibleForPartition_iff {M : ℕ} (r : Fin M → ℕ) (d : ℝ)
    (p : PartitionChoice (ssytCard r)) (Φ : Fin M → ℝ) :
    MIPFeasibleForPartition r d p Φ ↔
      ∃ X : AmbiguityMIPSolution (ssytWeightMatrix r) d,
        X.IsFull ∧ X.Φ = Φ ∧
          ∀ i : Fin (mipBlockSizes (ssytCard r)).length,
            ∑ t, X.q i t = if p.1 i then 1 else 0 := Iff.rfl

/-- **Remark 4.6 (`rem:DivideIntoPartitions`)**: full MIP feasibility decomposes equivalently into
the finite union of fixed-partition subproblems `MIPFeasibleForPartition r d p Φ`. -/
theorem mipFeasible_iff_exists_partition {M : ℕ} (r : Fin M → ℕ) (d : ℝ) (Φ : Fin M → ℝ) :
    MIPFeasible r d Φ ↔ ∃ p : PartitionChoice (ssytCard r), MIPFeasibleForPartition r d p Φ := by
  rw [mipFeasible_iff]; constructor
  · rintro ⟨X, hfull, hΦ⟩
    let pFun (i : Fin (mipBlockSizes (ssytCard r)).length) : Bool := decide (∑ t, X.q i t = 1)
    have hq_eq : ∀ i, ∑ t, X.q i t = if pFun i then 1 else 0 := fun i ↦ by
      have hle := X.partition_le_one i; dsimp only [pFun]; split_ifs with h
      · exact of_decide_eq_true h
      · simp only [decide_eq_true_eq] at h; omega
    have hsum : ∑ i : Fin (mipBlockSizes (ssytCard r)).length,
        (if pFun i then (mipBlockSizes (ssytCard r))[i] else 0) = ssytCard r := by
      calc ∑ i, (if pFun i then (mipBlockSizes (ssytCard r))[i] else 0)
          = ∑ i, (mipBlockSizes (ssytCard r))[i] * (if pFun i then 1 else 0) :=
            Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
        _ = ∑ i, (mipBlockSizes (ssytCard r))[i] * ∑ t, X.q i t :=
            Finset.sum_congr rfl fun i _ ↦ by rw [hq_eq i]
        _ = ssytCard r := X.partition_sum
    exact ⟨⟨pFun, hsum⟩, (mipFeasibleForPartition_iff _ _ _ _).mpr ⟨X, hfull, hΦ, hq_eq⟩⟩
  · rintro ⟨p, h⟩; obtain ⟨X, hfull, hΦ, _⟩ := (mipFeasibleForPartition_iff _ _ _ _).mp h
    exact ⟨X, hfull, hΦ⟩

end Papers.arxiv_2110_10756
