module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Ramanujam, "Reasoning about Emergence of
   Collective Memory", arXiv:2106.11505v1, https://arxiv.org/abs/2106.11505v1, DOI:
   https://doi.org/10.4204/EPTCS.335.26. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Mathlib.ModelTheory.Arithmetic.Presburger.Semilinear.Defs
public import Papers.arxiv_2106_11505.ConeChambers

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.ModelTheory.Arithmetic.Presburger.Semilinear.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid
import Papers.arxiv_2106_11505.ConeWalls

/-!
# Leroux Cone-Chamber Semilinear Extraction Theorem

This module proves `isSemilinearSet_of_hasAffineSubmonoidPumping`: every `Y : Set (Fin k → ℕ)`
satisfying `HasAffineSubmonoidPumping Y` is semilinear (`IsSemilinearSet Y`), combining
Hahn–Banach cone separation, open chamber purity (`ConeChambers.open_chamber_pure`), and the
rational-wall theorem (`ConeWalls.trueWall_is_rational`).
-/

public section

namespace Papers.arxiv_2106_11505

open scoped Pointwise

section ConeExtraction

/-- Hahn–Banach separation for two limit cones `coneClosure M` and `coneClosure N` where
`interior (coneClosure M)` is nonempty and disjoint from `coneClosure N`: produces a nonzero
hyperplane normal `w : Fin k → ℝ` that is `≤ 0` on `coneClosure M` and `≥ 0` on `coneClosure N`. -/
private theorem exists_separating_wall_cones {k : ℕ}
    {M N : AddSubmonoid (Fin k → ℕ)}
    (hint_ne : (interior (coneClosure M)).Nonempty)
    (hdisj : Disjoint (interior (coneClosure M)) (coneClosure N)) :
    ∃ w : Fin k → ℝ, w ≠ 0 ∧
      (∀ x ∈ coneClosure M, w ⬝ᵥ x ≤ 0) ∧
      (∀ y ∈ coneClosure N, 0 ≤ w ⬝ᵥ y) := by
  obtain ⟨f, u, hfM, hfN⟩ :=
    geometric_hahn_banach_open (convex_coneClosure M).interior isOpen_interior
      (convex_coneClosure N) hdisj
  have hu_le : u ≤ 0 := by
    have h0 := hfN 0 (zero_mem_coneClosure N)
    rwa [map_zero] at h0
  obtain ⟨x₀, hx₀⟩ := hint_ne
  -- Prove `hsmul_int` directly via `mem_interior`.
  have hsmul_int : ∀ t : ℝ, 0 < t → t • x₀ ∈ interior (coneClosure M) := by
    intro t ht
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
    refine mem_interior.mpr ⟨Metric.ball (t • x₀) (t * δ), ?_, Metric.isOpen_ball,
      Metric.mem_ball_self (mul_pos ht hδ)⟩
    intro y hy
    have hy' : t⁻¹ • y ∈ Metric.ball x₀ δ := by
      rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
      have heq : t⁻¹ • y - x₀ = t⁻¹ • (y - t • x₀) := by
        rw [smul_sub, smul_smul, inv_mul_cancel₀ (ne_of_gt ht), one_smul]
      rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht),
        inv_mul_lt_iff₀ ht]
      exact hy
    have hmem := hball.trans interior_subset hy'
    have hy_eq : y = t • (t⁻¹ • y) := by
      rw [smul_smul, mul_inv_cancel₀ (ne_of_gt ht), one_smul]
    rw [hy_eq]
    exact smul_mem_coneClosure (le_of_lt ht) hmem
  have hu_ge : 0 ≤ u := by
    by_contra hu_neg
    push Not at hu_neg
    let t : ℝ := (-u) / (2 * (|f x₀| + 1))
    have ht_pos : 0 < t := div_pos (neg_pos.mpr hu_neg) (by positivity)
    have hft : f (t • x₀) < u := hfM (t • x₀) (hsmul_int t ht_pos)
    rw [map_smul, smul_eq_mul] at hft
    have h1 : -(t * |f x₀|) ≤ t * f x₀ := by
      have := neg_abs_le (f x₀)
      nlinarith
    have h2 : t * |f x₀| ≤ -u / 2 := by
      dsimp only [t]
      have hden : 0 < 2 * (|f x₀| + 1) := by positivity
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
      nlinarith [abs_nonneg (f x₀)]
    linarith
  have hu0 : u = 0 := le_antisymm hu_le hu_ge
  subst hu0
  let w : Fin k → ℝ := fun r ↦ f (Pi.single r 1)
  have hf_dot : ∀ x : Fin k → ℝ, f x = w ⬝ᵥ x := by
    intro x
    have hx_sum : x = ∑ r : Fin k, x r • Pi.single r (1 : ℝ) := by
      funext s
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx_sum]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, dotProduct, w]
    refine Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
  have hw_ne : w ≠ 0 := by
    intro h0
    have := hfM x₀ hx₀
    rw [hf_dot, h0, zero_dotProduct] at this
    exact lt_irrefl 0 this
  have hw_M : ∀ x ∈ coneClosure M, w ⬝ᵥ x ≤ 0 := by
    have hcl_eq : closure (interior (coneClosure M)) = coneClosure M := by
      rw [(convex_coneClosure M).closure_interior_eq_closure_of_nonempty_interior ⟨x₀, hx₀⟩,
        (isClosed_coneClosure M).closure_eq]
    have hcl_le : IsClosed { x : Fin k → ℝ | w ⬝ᵥ x ≤ 0 } := by
      have hcont : Continuous (fun x : Fin k → ℝ ↦ w ⬝ᵥ x) := by
        simp only [dotProduct]
        exact continuous_finsetSum _ fun r _ ↦ continuous_const.mul (continuous_apply r)
      exact isClosed_le hcont continuous_const
    intro x hx
    rw [← hcl_eq] at hx
    exact (hcl_le.closure_subset_iff.mpr fun y hy ↦ le_of_lt (hf_dot y ▸ hfM y hy)) hx
  have hw_N : ∀ y ∈ coneClosure N, 0 ≤ w ⬝ᵥ y := fun y hy ↦ hf_dot y ▸ hfN y hy
  exact ⟨w, hw_ne, hw_M, hw_N⟩

/-- Every residue class `r_nat + D • ℕ^k` is a linear (hence semilinear) set. -/
private theorem isSemilinearSet_residueClass {k : ℕ} (r_nat : Fin k → ℕ) (D : ℕ) :
    IsSemilinearSet { z : Fin k → ℕ | ∃ m : Fin k → ℕ, z = r_nat + D • m } := by
  let S : Finset (Fin k → ℕ) := Finset.univ.image fun c : Fin k ↦ D • Pi.single c 1
  have heq : { z : Fin k → ℕ | ∃ m : Fin k → ℕ, z = r_nat + D • m } =
      r_nat +ᵥ (AddSubmonoid.closure (S : Set (Fin k → ℕ)) : Set (Fin k → ℕ)) := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_vadd_set, vadd_eq_add, SetLike.mem_coe]
    constructor
    · rintro ⟨m, rfl⟩
      refine ⟨D • m, ?_, rfl⟩
      have hm_sum : D • m = ∑ c : Fin k, m c • (D • Pi.single c 1) := by
        funext r
        simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Pi.single_apply, mul_ite,
          mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        ring
      rw [hm_sum]
      exact AddSubmonoid.sum_mem _ fun c _ ↦ AddSubmonoid.nsmul_mem _
        (AddSubmonoid.subset_closure (Finset.mem_coe.mpr (Finset.mem_image_of_mem _
          (Finset.mem_univ c)))) _
    · rintro ⟨v, hv, rfl⟩
      induction hv using AddSubmonoid.closure_induction with
      | mem x hx =>
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨c, _, rfl⟩
        exact ⟨Pi.single c 1, rfl⟩
      | zero => exact ⟨0, by simp⟩
      | add x y _ _ ihx ihy =>
        rcases ihx with ⟨mx, hmx⟩
        rcases ihy with ⟨my, hmy⟩
        have hx' : x = D • mx := add_left_cancel hmx
        have hy' : y = D • my := add_left_cancel hmy
        refine ⟨mx + my, ?_⟩
        rw [hx', hy', smul_add]
  rw [heq]
  exact IsLinearSet.isSemilinearSet ⟨r_nat, (S : Set (Fin k → ℕ)), S.finite_toSet, rfl⟩

/-- **Main Leroux Cone-Chamber / Rational-Wall Extraction Theorem**:
Every set `Y : Set (Fin k → ℕ)` satisfying `HasAffineSubmonoidPumping Y` is semilinear. -/
theorem isSemilinearSet_of_hasAffineSubmonoidPumping {k : ℕ} {Y : Set (Fin k → ℕ)}
    (hY : HasAffineSubmonoidPumping Y) : IsSemilinearSet Y := by
  classical
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk : k = 0
    · subst hk
      exact IsSemilinearSet.of_finite (Set.toFinite Y)
    have hk_pos : 0 < k := Nat.pos_of_ne_zero hk
    -- Step 1: Finite submonoid-coset covers of `Y` and `Yᶜ`.
    have hY_id := hY k 0 (AddMonoidHom.id (Fin k → ℕ))
    obtain ⟨nA, xA, MA, hY_eq⟩ := hY_id.1.1
    obtain ⟨nB, yB, NB, hYc_eq⟩ := hY_id.2.1
    have hY_cov : Y = ⋃ i : Fin nA, xA i +ᵥ (MA i : Set (Fin k → ℕ)) := by
      simpa using hY_eq
    have hYc_cov : Yᶜ = ⋃ j : Fin nB, yB j +ᵥ (NB j : Set (Fin k → ℕ)) := by
      simpa [Set.compl_def] using hYc_eq
    -- Step 2: Classify every submonoid as full-rank or thin (contained in a rational hyperplane).
    let isFullA (i : Fin nA) : Prop :=
      ∃ b : Fin k → Fin k → ℕ, (∀ t, b t ∈ MA i) ∧
        (Matrix.of fun r t : Fin k ↦ (b t r : ℤ)).det ≠ 0
    let isFullB (j : Fin nB) : Prop :=
      ∃ b : Fin k → Fin k → ℕ, (∀ t, b t ∈ NB j) ∧
        (Matrix.of fun r t : Fin k ↦ (b t r : ℤ)).det ≠ 0
    have hA_class := fun i : Fin nA ↦ exists_basis_or_rat_hyperplane (MA i)
    have hB_class := fun j : Fin nB ↦ exists_basis_or_rat_hyperplane (NB j)
    let thinA : List ((Fin k → ℤ) × ℤ) :=
      (List.finRange nA).filterMap fun i ↦
        if h : isFullA i then none
        else some (((hA_class i).resolve_left h).choose,
          intDot ((hA_class i).resolve_left h).choose (xA i))
    let thinB : List ((Fin k → ℤ) × ℤ) :=
      (List.finRange nB).filterMap fun j ↦
        if h : isFullB j then none
        else some (((hB_class j).resolve_left h).choose,
          intDot ((hB_class j).resolve_left h).choose (yB j))
    let thin : List ((Fin k → ℤ) × ℤ) := thinA ++ thinB
    have hthin_ne : ∀ h ∈ thin, h.1 ≠ 0 := by
      intro h hh
      rcases List.mem_append.mp hh with hA | hB
      · rcases List.mem_filterMap.mp hA with ⟨i, _, hi⟩
        split_ifs at hi with hf
        injection hi with hpair
        rw [← hpair]
        exact ((hA_class i).resolve_left hf).choose_spec.1
      · rcases List.mem_filterMap.mp hB with ⟨j, _, hj⟩
        split_ifs at hj with hf
        injection hj with hpair
        rw [← hpair]
        exact ((hB_class j).resolve_left hf).choose_spec.1
    -- Every thin coset lies inside `T_thin := ⋃ h ∈ thin, { z | intDot h.1 z = h.2 }`.
    let T_thin : Set (Fin k → ℕ) := ⋃ h ∈ thin, { z : Fin k → ℕ | intDot h.1 z = h.2 }
    have hthinA_sub : ∀ i : Fin nA, ¬ isFullA i →
        xA i +ᵥ (MA i : Set (Fin k → ℕ)) ⊆ T_thin := by
      intro i hnot z hz
      rcases hz with ⟨m, hm, rfl⟩
      let f := ((hA_class i).resolve_left hnot).choose
      have hf_zero : intDot f m = 0 := ((hA_class i).resolve_left hnot).choose_spec.2 m hm
      have hmem : (f, intDot f (xA i)) ∈ thin := by
        refine List.mem_append_left _ (List.mem_filterMap.mpr ⟨i, List.mem_finRange i, ?_⟩)
        simp [hnot, f]
      refine Set.mem_iUnion₂.mpr ⟨(f, intDot f (xA i)), hmem, ?_⟩
      change intDot f (xA i + m) = intDot f (xA i)
      rw [intDot_add, hf_zero, add_zero]
    have hthinB_sub : ∀ j : Fin nB, ¬ isFullB j →
        yB j +ᵥ (NB j : Set (Fin k → ℕ)) ⊆ T_thin := by
      intro j hnot z hz
      rcases hz with ⟨n, hn, rfl⟩
      let f := ((hB_class j).resolve_left hnot).choose
      have hf_zero : intDot f n = 0 := ((hB_class j).resolve_left hnot).choose_spec.2 n hn
      have hmem : (f, intDot f (yB j)) ∈ thin := by
        refine List.mem_append_right _ (List.mem_filterMap.mpr ⟨j, List.mem_finRange j, ?_⟩)
        simp [hnot, f]
      refine Set.mem_iUnion₂.mpr ⟨(f, intDot f (yB j)), hmem, ?_⟩
      change intDot f (yB j + n) = intDot f (yB j)
      rw [intDot_add, hf_zero, add_zero]
    -- Step 3: Common lattice modulus `D > 0` divisible by every full-rank basis determinant.
    let detA (i : Fin nA) : ℕ :=
      if h : isFullA i then (Matrix.of fun r t : Fin k ↦ (h.choose t r : ℤ)).det.natAbs else 1
    let detB (j : Fin nB) : ℕ :=
      if h : isFullB j then (Matrix.of fun r t : Fin k ↦ (h.choose t r : ℤ)).det.natAbs else 1
    let D : ℕ := (∏ i : Fin nA, detA i) * (∏ j : Fin nB, detB j)
    have hdetA_pos : ∀ i : Fin nA, 0 < detA i := by
      intro i; dsimp only [detA]
      split_ifs with h
      · exact Int.natAbs_pos.mpr h.choose_spec.2
      · exact zero_lt_one
    have hdetB_pos : ∀ j : Fin nB, 0 < detB j := by
      intro j; dsimp only [detB]
      split_ifs with h
      · exact Int.natAbs_pos.mpr h.choose_spec.2
      · exact zero_lt_one
    have hDpos : 0 < D :=
      mul_pos (Finset.prod_pos fun i _ ↦ hdetA_pos i) (Finset.prod_pos fun j _ ↦ hdetB_pos j)
    have hdetA_dvd : ∀ (i : Fin nA) (h : isFullA i),
        (Matrix.of fun r t : Fin k ↦ (h.choose t r : ℤ)).det ∣ (D : ℤ) := by
      intro i h
      have h1 : detA i ∣ D :=
        dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem detA (Finset.mem_univ i)) _
      have h2 : (detA i : ℤ) ∣ (D : ℤ) := Int.ofNat_dvd.mpr h1
      have h3 : (Matrix.of fun r t : Fin k ↦ (h.choose t r : ℤ)).det ∣ (detA i : ℤ) := by
        simp only [detA, h, ↓reduceDIte]
        exact Int.dvd_natAbs_self
      exact dvd_trans h3 h2
    have hdetB_dvd : ∀ (j : Fin nB) (h : isFullB j),
        (Matrix.of fun r t : Fin k ↦ (h.choose t r : ℤ)).det ∣ (D : ℤ) := by
      intro j h
      have h1 : detB j ∣ D :=
        dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem detB (Finset.mem_univ j)) _
      have h2 : (detB j : ℤ) ∣ (D : ℤ) := Int.ofNat_dvd.mpr h1
      have h3 : (Matrix.of fun r t : Fin k ↦ (h.choose t r : ℤ)).det ∣ (detB j : ℤ) := by
        simp only [detB, h, ↓reduceDIte]
        exact Int.dvd_natAbs_self
      exact dvd_trans h3 h2
    -- Step 4: Semilinearity of `T_thin`, `Y ∩ T_thin`, and any slice `Y ∩ {intDot f z = b}`.
    have hslice_semi : ∀ (f : Fin k → ℤ) (b : ℤ), f ≠ 0 →
        IsSemilinearSet (Y ∩ { z : Fin k → ℕ | intDot f z = b }) :=
      fun f b hf ↦ isSemilinearSet_inter_ratHyperplane (fun m hm Z hZ ↦ ih m hm hZ) hY hf b
    have hT_thin_semi : IsSemilinearSet T_thin := by
      have heq : T_thin = ⋃ h ∈ (thin.toFinset : Set ((Fin k → ℤ) × ℤ)),
          { z : Fin k → ℕ | intDot h.1 z = h.2 } := by
        ext z; simp [T_thin]
      rw [heq]
      exact IsSemilinearSet.biUnion thin.toFinset.finite_toSet
        fun h _ ↦ isSemilinearSet_intDot_eq h.1 h.2
    have hY_thin_semi : IsSemilinearSet (Y ∩ T_thin) := by
      have heq : Y ∩ T_thin = ⋃ h ∈ (thin.toFinset : Set ((Fin k → ℤ) × ℤ)),
          (Y ∩ { z : Fin k → ℕ | intDot h.1 z = h.2 }) := by
        ext z; simp [T_thin]
      rw [heq]
      exact IsSemilinearSet.biUnion thin.toFinset.finite_toSet
        fun h hh ↦ hslice_semi h.1 h.2 (hthin_ne h (List.mem_toFinset.mp hh))
    -- Step 5: Decompose `Y` across `T_thin` and all residue classes `r : Fin k → Fin D`.
    have hY_decomp : Y = (Y ∩ T_thin) ∪ ⋃ r : Fin k → Fin D,
        (Y ∩ ({ z : Fin k → ℕ | ∃ m : Fin k → ℕ, z = (fun c ↦ (r c).val) + D • m } \ T_thin)) := by
      ext z
      simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_sdiff, Set.mem_ofPred_eq]
      constructor
      · intro hzY
        by_cases hzt : z ∈ T_thin
        · exact Or.inl ⟨hzY, hzt⟩
        · right
          refine ⟨fun c ↦ ⟨z c % D, Nat.mod_lt _ hDpos⟩, hzY, ⟨fun c ↦ z c / D, ?_⟩, hzt⟩
          funext c
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have := Nat.mod_add_div (z c) D
          omega
      · rintro (⟨hzY, _⟩ | ⟨_, hzY, _, _⟩)
        · exact hzY
        · exact hzY
    rw [hY_decomp]
    refine hY_thin_semi.union (IsSemilinearSet.iUnion fun r ↦ ?_)
    -- Step 6: Fix a residue class `r : Fin k → Fin D` and prove `Y ∩ (R_r \ T_thin)` is semilinear.
    let r_nat : Fin k → ℕ := fun c ↦ (r c).val
    let R_r : Set (Fin k → ℕ) := { z : Fin k → ℕ | ∃ m : Fin k → ℕ, z = r_nat + D • m }
    have hRr_diff_semi : IsSemilinearSet (R_r \ T_thin) :=
      (isSemilinearSet_residueClass r_nat D).sdiff hT_thin_semi
    -- Filter full-rank cosets of `Y` and `Yᶜ` that actually intersect `R_r`.
    let I_r : Finset (Fin nA) :=
      Finset.univ.filter fun i ↦ isFullA i ∧ (R_r ∩ (xA i +ᵥ (MA i : Set (Fin k → ℕ)))).Nonempty
    let J_r : Finset (Fin nB) :=
      Finset.univ.filter fun j ↦ isFullB j ∧ (R_r ∩ (yB j +ᵥ (NB j : Set (Fin k → ℕ)))).Nonempty
    let eI : Fin I_r.card ≃ { i // i ∈ I_r } :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe I_r)).symm
    let eJ : Fin J_r.card ≃ { j // j ∈ J_r } :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe J_r)).symm
    let mA := I_r.card
    let mB := J_r.card
    let xA' : Fin mA → Fin k → ℕ := fun i ↦ xA (eI i).1
    let MA' : Fin mA → AddSubmonoid (Fin k → ℕ) := fun i ↦ MA (eI i).1
    let yB' : Fin mB → Fin k → ℕ := fun j ↦ yB (eJ j).1
    let NB' : Fin mB → AddSubmonoid (Fin k → ℕ) := fun j ↦ NB (eJ j).1
    have hcov_r : ∀ z : Fin k → ℕ, (∃ m : Fin k → ℕ, z = r_nat + D • m) →
        (∀ h ∈ thin, intDot h.1 z ≠ h.2) →
        (z ∈ Y → ∃ i : Fin mA, z ∈ xA' i +ᵥ (MA' i : Set (Fin k → ℕ))) ∧
        (z ∉ Y → ∃ j : Fin mB, z ∈ yB' j +ᵥ (NB' j : Set (Fin k → ℕ))) := by
      intro z hzR hz_notthin
      have hz_nT : z ∉ T_thin := by
        intro hmem
        rcases Set.mem_iUnion₂.mp hmem with ⟨h, hh, heq⟩
        exact hz_notthin h hh heq
      constructor
      · intro hzY
        rw [hY_cov] at hzY
        rcases Set.mem_iUnion.mp hzY with ⟨i, hi⟩
        have hfull : isFullA i := by
          by_contra hnot
          exact hz_nT (hthinA_sub i hnot hi)
        have hiI : i ∈ I_r := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hfull, ⟨z, hzR, hi⟩⟩
        refine ⟨eI.symm ⟨i, hiI⟩, ?_⟩
        simpa [xA', MA'] using hi
      · intro hzNY
        have hzYc : z ∈ Yᶜ := hzNY
        rw [hYc_cov] at hzYc
        rcases Set.mem_iUnion.mp hzYc with ⟨j, hj⟩
        have hfull : isFullB j := by
          by_contra hnot
          exact hz_nT (hthinB_sub j hnot hj)
        have hjJ : j ∈ J_r := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hfull, ⟨z, hzR, hj⟩⟩
        refine ⟨eJ.symm ⟨j, hjJ⟩, ?_⟩
        simpa [yB', NB'] using hj
    let A : Set (Fin k → ℝ) := ⋃ i : Fin mA, coneClosure (MA' i)
    let B : Set (Fin k → ℝ) := ⋃ j : Fin mB, coneClosure (NB' j)
    have hA_closed : IsClosed A := isClosed_iUnion_of_finite fun i ↦ isClosed_coneClosure (MA' i)
    have hB_closed : IsClosed B := isClosed_iUnion_of_finite fun j ↦ isClosed_coneClosure (NB' j)
    have hcov_AB : { x : Fin k → ℝ | ∀ c : Fin k, 0 ≤ x c } ⊆ A ∪ B :=
      nonneg_subset_union_cones hDpos r_nat thin hthin_ne fun z hzR hznt ↦ by
        by_cases hzY : z ∈ Y
        · exact Or.inl ((hcov_r z hzR hznt).1 hzY)
        · exact Or.inr ((hcov_r z hzR hznt).2 hzY)
    -- Claim 1 on every active full-rank pair `(i, j) : Fin mA × Fin mB`.
    have hdisj_AB : ∀ (i : Fin mA) (j : Fin mB),
        Disjoint (interior (coneClosure (MA' i))) (coneClosure (NB' j)) := by
      intro i j
      have hi_prop := (Finset.mem_filter.mp (eI i).2).2
      have hj_prop := (Finset.mem_filter.mp (eJ j).2).2
      obtain ⟨a₀, ⟨ma, hma⟩, ha_coset⟩ := hi_prop.2
      obtain ⟨b₀, ⟨mb, hmb⟩, hb_coset⟩ := hj_prop.2
      have hcong : ∃ z : Fin k → ℤ, ∀ c : Fin k, (b₀ c : ℤ) - (a₀ c : ℤ) = (D : ℤ) * z c := by
        refine ⟨fun c ↦ (mb c : ℤ) - (ma c : ℤ), fun c ↦ ?_⟩
        have ha1 : a₀ c = r_nat c + D * ma c := congrFun hma c
        have hb1 : b₀ c = r_nat c + D * mb c := congrFun hmb c
        have ha2 : (a₀ c : ℤ) = (r_nat c : ℤ) + (D : ℤ) * (ma c : ℤ) := by exact_mod_cast ha1
        have hb2 : (b₀ c : ℤ) = (r_nat c : ℤ) + (D : ℤ) * (mb c : ℤ) := by exact_mod_cast hb1
        linarith
      have hdisj_cosets : Disjoint (a₀ +ᵥ (MA' i : Set (Fin k → ℕ)))
          (b₀ +ᵥ (NB' j : Set (Fin k → ℕ))) := by
        rw [Set.disjoint_left]
        intro w hwa hwb
        rcases ha_coset with ⟨m₁, hm₁, rfl⟩
        rcases hwa with ⟨m₂, hm₂, rfl⟩
        rcases hb_coset with ⟨n₁, hn₁, rfl⟩
        rcases hwb with ⟨n₂, hn₂, hweq⟩
        simp only [vadd_eq_add] at hweq
        have hwY : (xA' i + m₁) + m₂ ∈ Y := by
          rw [hY_cov]
          refine Set.mem_iUnion.mpr ⟨(eI i).1, m₁ + m₂, (MA' i).add_mem hm₁ hm₂, ?_⟩
          simp [xA', add_assoc]
        have hwYc : (xA' i + m₁) + m₂ ∈ Yᶜ := by
          rw [hYc_cov]
          change (xA (eI i).1 + m₁) + m₂ ∈ ⋃ j, yB j +ᵥ (NB j : Set (Fin k → ℕ))
          rw [← hweq]
          refine Set.mem_iUnion.mpr ⟨(eJ j).1, n₁ + n₂, (NB' j).add_mem hn₁ hn₂, ?_⟩
          simp [add_assoc]
        exact hwYc hwY
      exact disjoint_interior_coneClosure hk_pos hi_prop.1.choose_spec.1
        (hdetA_dvd (eI i).1 hi_prop.1) hcong hdisj_cosets
    have hdisj_BA : ∀ (j : Fin mB) (i : Fin mA),
        Disjoint (interior (coneClosure (NB' j))) (coneClosure (MA' i)) := by
      intro j i
      have hi_prop := (Finset.mem_filter.mp (eI i).2).2
      have hj_prop := (Finset.mem_filter.mp (eJ j).2).2
      obtain ⟨a₀, ⟨ma, hma⟩, ha_coset⟩ := hi_prop.2
      obtain ⟨b₀, ⟨mb, hmb⟩, hb_coset⟩ := hj_prop.2
      have hcong : ∃ z : Fin k → ℤ, ∀ c : Fin k, (a₀ c : ℤ) - (b₀ c : ℤ) = (D : ℤ) * z c := by
        refine ⟨fun c ↦ (ma c : ℤ) - (mb c : ℤ), fun c ↦ ?_⟩
        have ha1 : a₀ c = r_nat c + D * ma c := congrFun hma c
        have hb1 : b₀ c = r_nat c + D * mb c := congrFun hmb c
        have ha2 : (a₀ c : ℤ) = (r_nat c : ℤ) + (D : ℤ) * (ma c : ℤ) := by exact_mod_cast ha1
        have hb2 : (b₀ c : ℤ) = (r_nat c : ℤ) + (D : ℤ) * (mb c : ℤ) := by exact_mod_cast hb1
        linarith
      have hdisj_cosets : Disjoint (b₀ +ᵥ (NB' j : Set (Fin k → ℕ)))
          (a₀ +ᵥ (MA' i : Set (Fin k → ℕ))) := by
        rw [Set.disjoint_left]
        intro w hwb hwa
        rcases ha_coset with ⟨m₁, hm₁, rfl⟩
        rcases hwa with ⟨m₂, hm₂, hweq⟩
        rcases hb_coset with ⟨n₁, hn₁, rfl⟩
        rcases hwb with ⟨n₂, hn₂, rfl⟩
        simp only [vadd_eq_add] at hweq
        have hwY : (yB' j + n₁) + n₂ ∈ Y := by
          rw [hY_cov]
          change (yB (eJ j).1 + n₁) + n₂ ∈ ⋃ i, xA i +ᵥ (MA i : Set (Fin k → ℕ))
          rw [← hweq]
          refine Set.mem_iUnion.mpr ⟨(eI i).1, m₁ + m₂, (MA' i).add_mem hm₁ hm₂, ?_⟩
          simp [add_assoc]
        have hwYc : (yB' j + n₁) + n₂ ∈ Yᶜ := by
          rw [hYc_cov]
          refine Set.mem_iUnion.mpr ⟨(eJ j).1, n₁ + n₂, (NB' j).add_mem hn₁ hn₂, ?_⟩
          simp [yB', add_assoc]
        exact hwYc hwY
      exact disjoint_interior_coneClosure hk_pos hj_prop.1.choose_spec.1
        (hdetB_dvd (eJ j).1 hj_prop.1) hcong hdisj_cosets
    -- Nonempty interiors and density `A ⊆ closure (A \ B)`, `B ⊆ closure (B \ A)`.
    have hintA_ne : ∀ i : Fin mA, (interior (coneClosure (MA' i))).Nonempty := by
      intro i
      have hi_prop := (Finset.mem_filter.mp (eI i).2).2.1
      have hdet_q : (Matrix.of fun r t : Fin k ↦ (hi_prop.choose t r : ℚ)).det ≠ 0 := by
        have heq : (Matrix.of fun r t : Fin k ↦ (hi_prop.choose t r : ℚ)) =
            (Int.castRingHom ℚ).mapMatrix
              (Matrix.of fun r t : Fin k ↦ (hi_prop.choose t r : ℤ)) := by
          ext r t; simp
        rw [heq, ← RingHom.map_det, Int.coe_castRingHom]
        exact Int.cast_ne_zero.mpr hi_prop.choose_spec.2
      exact nonempty_interior_coneClosure_of_basis hi_prop.choose hi_prop.choose_spec.1 hdet_q
    have hintB_ne : ∀ j : Fin mB, (interior (coneClosure (NB' j))).Nonempty := by
      intro j
      have hj_prop := (Finset.mem_filter.mp (eJ j).2).2.1
      have hdet_q : (Matrix.of fun r t : Fin k ↦ (hj_prop.choose t r : ℚ)).det ≠ 0 := by
        have heq : (Matrix.of fun r t : Fin k ↦ (hj_prop.choose t r : ℚ)) =
            (Int.castRingHom ℚ).mapMatrix
              (Matrix.of fun r t : Fin k ↦ (hj_prop.choose t r : ℤ)) := by
          ext r t; simp
        rw [heq, ← RingHom.map_det, Int.coe_castRingHom]
        exact Int.cast_ne_zero.mpr hj_prop.choose_spec.2
      exact nonempty_interior_coneClosure_of_basis hj_prop.choose hj_prop.choose_spec.1 hdet_q
    have hAdense : A ⊆ closure (A \ B) := by
      intro x hx
      rcases Set.mem_iUnion.mp hx with ⟨i, hxi⟩
      have hsub : interior (coneClosure (MA' i)) ⊆ A \ B := by
        intro y hy
        refine ⟨Set.mem_iUnion.mpr ⟨i, interior_subset hy⟩, fun hyB ↦ ?_⟩
        rcases Set.mem_iUnion.mp hyB with ⟨j, hyj⟩
        exact Set.disjoint_left.mp (hdisj_AB i j) hy hyj
      have hcl := closure_mono hsub
      rw [(convex_coneClosure (MA' i)).closure_interior_eq_closure_of_nonempty_interior
          (hintA_ne i),
        (isClosed_coneClosure (MA' i)).closure_eq] at hcl
      exact hcl hxi
    have hBdense : B ⊆ closure (B \ A) := by
      intro x hx
      rcases Set.mem_iUnion.mp hx with ⟨j, hxj⟩
      have hsub : interior (coneClosure (NB' j)) ⊆ B \ A := by
        intro y hy
        refine ⟨Set.mem_iUnion.mpr ⟨j, interior_subset hy⟩, fun hyA ↦ ?_⟩
        rcases Set.mem_iUnion.mp hyA with ⟨i, hyi⟩
        exact Set.disjoint_left.mp (hdisj_BA j i) hy hyi
      have hcl := closure_mono hsub
      rw [(convex_coneClosure (NB' j)).closure_interior_eq_closure_of_nonempty_interior
          (hintB_ne j),
        (isClosed_coneClosure (NB' j)).closure_eq] at hcl
      exact hcl hxj
    -- Step 7: Build separating hyperplane family `H` via Hahn–Banach on each pair `(i, j)`.
    have hsep_pair : ∀ p : Fin mA × Fin mB, ∃ w : Fin k → ℝ, w ≠ 0 ∧
        (∀ x ∈ coneClosure (MA' p.1), w ⬝ᵥ x ≤ 0) ∧
        (∀ y ∈ coneClosure (NB' p.2), 0 ≤ w ⬝ᵥ y) :=
      fun p ↦ exists_separating_wall_cones (hintA_ne p.1) (hdisj_AB p.1 p.2)
    choose wPair hwPair_ne hwPair_A hwPair_B using hsep_pair
    let H : Finset (Fin k → ℝ) := Finset.univ.image wPair
    have hH_ne : ∀ w ∈ H, w ≠ 0 := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨p, _, rfl⟩
      exact hwPair_ne p
    have hH_sep : ∀ x ∈ A ∩ B, ∃ w ∈ H, w ⬝ᵥ x = 0 := by
      rintro x ⟨hxA, hxB⟩
      rcases Set.mem_iUnion.mp hxA with ⟨i, hxi⟩
      rcases Set.mem_iUnion.mp hxB with ⟨j, hxj⟩
      refine ⟨wPair (i, j), Finset.mem_image_of_mem _ (Finset.mem_univ (i, j)), ?_⟩
      exact le_antisymm (hwPair_A (i, j) x hxi) (hwPair_B (i, j) x hxj)
    -- Step 8: Every true wall in `H` is a positive scalar multiple of a nonzero integer vector!
    let W_true := { w : Fin k → ℝ // w ∈ H ∧ IsTrueWall A B w }
    have : Fintype W_true :=
      Fintype.subtype (H.filter fun w ↦ IsTrueWall A B w) (fun _ ↦ Finset.mem_filter)
    have hwall_int : ∀ w : W_true, ∃ (c : ℝ) (v : Fin k → ℤ),
        0 < c ∧ v ≠ 0 ∧ w.1 = c • (fun j : Fin k ↦ (v j : ℝ)) := by
      intro w
      obtain ⟨c, v, hc_pos, hv_ne, hwc⟩ :=
        trueWall_is_rational hY hDpos r_nat thin hthin_ne hcov_r (hH_ne w.1 w.2.1) w.2.2
      exact ⟨c, v, hc_pos, hv_ne, funext fun j ↦ hwc j⟩
    choose cW vW hcW_pos hvW_ne hw_eq_vW using hwall_int
    -- Step 9: Deep-chamber margins `K_coord` and `K_wall`, boundary slab, and pure deep chambers.
    let K_coord : ℕ :=
      1 + (∑ i : Fin mA, ∑ c : Fin k, xA' i c) + (∑ j : Fin mB, ∑ c : Fin k, yB' j c)
    let K_wall : ℕ :=
      1 + ∑ w : W_true,
        ((∑ i : Fin mA, (intDot (vW w) (xA' i)).natAbs) +
         (∑ j : Fin mB, (intDot (vW w) (yB' j)).natAbs))
    have hxA'_lt_K : ∀ (i : Fin mA) (c : Fin k), xA' i c < K_coord := by
      intro i c
      have h1 : xA' i c ≤ ∑ c' : Fin k, xA' i c' :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ c)
      have h2 : ∑ c' : Fin k, xA' i c' ≤ ∑ i' : Fin mA, ∑ c' : Fin k, xA' i' c' :=
        Finset.single_le_sum (f := fun i' : Fin mA ↦ ∑ c' : Fin k, xA' i' c')
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      dsimp only [K_coord]; omega
    have hyB'_lt_K : ∀ (j : Fin mB) (c : Fin k), yB' j c < K_coord := by
      intro j c
      have h1 : yB' j c ≤ ∑ c' : Fin k, yB' j c' :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ c)
      have h2 : ∑ c' : Fin k, yB' j c' ≤ ∑ j' : Fin mB, ∑ c' : Fin k, yB' j' c' :=
        Finset.single_le_sum (f := fun j' : Fin mB ↦ ∑ c' : Fin k, yB' j' c')
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
      dsimp only [K_coord]; omega
    have hxA'_wall_le : ∀ (w : W_true) (i : Fin mA), |intDot (vW w) (xA' i)| ≤ (K_wall : ℤ) := by
      intro w i
      have h1 : (intDot (vW w) (xA' i)).natAbs ≤ ∑ i' : Fin mA, (intDot (vW w) (xA' i')).natAbs :=
        Finset.single_le_sum (f := fun i' : Fin mA ↦ (intDot (vW w) (xA' i')).natAbs)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      have h2 : (∑ i' : Fin mA, (intDot (vW w) (xA' i')).natAbs) +
          (∑ j' : Fin mB, (intDot (vW w) (yB' j')).natAbs) ≤
          ∑ w' : W_true, ((∑ i' : Fin mA, (intDot (vW w') (xA' i')).natAbs) +
            (∑ j' : Fin mB, (intDot (vW w') (yB' j')).natAbs)) :=
        Finset.single_le_sum (f := fun w' : W_true ↦
            (∑ i' : Fin mA, (intDot (vW w') (xA' i')).natAbs) +
              (∑ j' : Fin mB, (intDot (vW w') (yB' j')).natAbs))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ w)
      have habs : |intDot (vW w) (xA' i)| = ((intDot (vW w) (xA' i)).natAbs : ℤ) :=
        Int.abs_eq_natAbs _
      dsimp only [K_wall]; omega
    have hyB'_wall_le : ∀ (w : W_true) (j : Fin mB), |intDot (vW w) (yB' j)| ≤ (K_wall : ℤ) := by
      intro w j
      have h1 : (intDot (vW w) (yB' j)).natAbs ≤ ∑ j' : Fin mB, (intDot (vW w) (yB' j')).natAbs :=
        Finset.single_le_sum (f := fun j' : Fin mB ↦ (intDot (vW w) (yB' j')).natAbs)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
      have h2 : (∑ i' : Fin mA, (intDot (vW w) (xA' i')).natAbs) +
          (∑ j' : Fin mB, (intDot (vW w) (yB' j')).natAbs) ≤
          ∑ w' : W_true, ((∑ i' : Fin mA, (intDot (vW w') (xA' i')).natAbs) +
            (∑ j' : Fin mB, (intDot (vW w') (yB' j')).natAbs)) :=
        Finset.single_le_sum (f := fun w' : W_true ↦
            (∑ i' : Fin mA, (intDot (vW w') (xA' i')).natAbs) +
              (∑ j' : Fin mB, (intDot (vW w') (yB' j')).natAbs))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ w)
      have habs : |intDot (vW w) (yB' j)| = ((intDot (vW w) (yB' j)).natAbs : ℤ) :=
        Int.abs_eq_natAbs _
      dsimp only [K_wall]; omega
    -- Boundary slab: finitely many integer hyperplanes around coordinate axes and true walls.
    let SlabCoord : Set (Fin k → ℕ) :=
      ⋃ c : Fin k, ⋃ b : Fin (K_coord + 1),
        { z : Fin k → ℕ | intDot (Pi.single c 1) z = (b.val : ℤ) }
    let SlabWall : Set (Fin k → ℕ) :=
      ⋃ w : W_true, ⋃ b : Fin (2 * K_wall + 1),
        { z : Fin k → ℕ | intDot (vW w) z = (b.val : ℤ) - (K_wall : ℤ) }
    let Slab : Set (Fin k → ℕ) := SlabCoord ∪ SlabWall
    have hY_Slab_semi : IsSemilinearSet (Y ∩ Slab) := by
      have hC : IsSemilinearSet (Y ∩ SlabCoord) := by
        have heq : Y ∩ SlabCoord = ⋃ p : Fin k × Fin (K_coord + 1),
            (Y ∩ { z : Fin k → ℕ | intDot (Pi.single p.1 1) z = (p.2.val : ℤ) }) := by
          ext z; simp [SlabCoord]
        rw [heq]
        refine IsSemilinearSet.iUnion fun p ↦
          hslice_semi (Pi.single p.1 1) (p.2.val : ℤ) ?_
        intro h0
        have := congrFun h0 p.1
        simp at this
      have hW : IsSemilinearSet (Y ∩ SlabWall) := by
        have heq : Y ∩ SlabWall = ⋃ p : W_true × Fin (2 * K_wall + 1),
            (Y ∩ { z : Fin k → ℕ | intDot (vW p.1) z = (p.2.val : ℤ) - (K_wall : ℤ) }) := by
          ext z; simp [SlabWall]
        rw [heq]
        exact IsSemilinearSet.iUnion fun p ↦
          hslice_semi (vW p.1) ((p.2.val : ℤ) - (K_wall : ℤ)) (hvW_ne p.1)
      rw [Set.inter_union_distrib_left]
      exact hC.union hW
    -- Deep chambers `D_σ` for each sign vector `σ : W_true → Bool`.
    let U_ch (σ : W_true → Bool) : Set (Fin k → ℝ) :=
      { x | (∀ c : Fin k, 0 < x c) ∧
        ∀ w : W_true, if σ w then 0 < w.1 ⬝ᵥ x else w.1 ⬝ᵥ x < 0 }
    let D_ch (σ : W_true → Bool) : Set (Fin k → ℕ) :=
      { z | (∀ c : Fin k, (K_coord : ℤ) + 1 ≤ intDot (Pi.single c 1) z) ∧
        ∀ w : W_true, if σ w then (K_wall : ℤ) + 1 ≤ intDot (vW w) z
          else intDot (vW w) z ≤ -((K_wall : ℤ) + 1) }
    have hD_ch_semi : ∀ σ : W_true → Bool, IsSemilinearSet (D_ch σ) := by
      intro σ
      have h1 : IsSemilinearSet { z : Fin k → ℕ |
          ∀ c : Fin k, (K_coord : ℤ) + 1 ≤ intDot (Pi.single c 1) z } := by
        have heq : { z : Fin k → ℕ | ∀ c : Fin k, (K_coord : ℤ) + 1 ≤ intDot (Pi.single c 1) z } =
            ⋂ c ∈ (Set.univ : Set (Fin k)),
              { z : Fin k → ℕ | (K_coord : ℤ) + 1 ≤ intDot (Pi.single c 1) z } := by
          ext z; simp
        rw [heq]
        exact IsSemilinearSet.biInter (Set.toFinite Set.univ) fun c _ ↦
          isSemilinearSet_intDot_ge (Pi.single c 1) ((K_coord : ℤ) + 1)
      have h2 : IsSemilinearSet { z : Fin k → ℕ |
          ∀ w : W_true, if σ w then (K_wall : ℤ) + 1 ≤ intDot (vW w) z
            else intDot (vW w) z ≤ -((K_wall : ℤ) + 1) } := by
        have heq : { z : Fin k → ℕ |
            ∀ w : W_true, if σ w then (K_wall : ℤ) + 1 ≤ intDot (vW w) z
              else intDot (vW w) z ≤ -((K_wall : ℤ) + 1) } =
            ⋂ w ∈ (Set.univ : Set W_true),
              { z : Fin k → ℕ | if σ w then (K_wall : ℤ) + 1 ≤ intDot (vW w) z
                else intDot (vW w) z ≤ -((K_wall : ℤ) + 1) } := by
          ext z; simp
        rw [heq]
        refine IsSemilinearSet.biInter (Set.toFinite Set.univ) fun w _ ↦ ?_
        cases hσ : σ w
        · simpa using isSemilinearSet_intDot_le (vW w) (-((K_wall : ℤ) + 1))
        · simpa using isSemilinearSet_intDot_ge (vW w) ((K_wall : ℤ) + 1)
      exact h1.inter h2
    -- Deep-chamber purity: if `U_ch σ ⊆ A \ B` then `D_ch σ ∩ (R_r \ T_thin) ⊆ Y`;
    -- if `U_ch σ ⊆ B \ A` then `D_ch σ ∩ (R_r \ T_thin) ⊆ Yᶜ`.
    have hD_pure_A : ∀ σ : W_true → Bool, U_ch σ ⊆ A \ B →
        D_ch σ ∩ (R_r \ T_thin) ⊆ Y := by
      intro σ hU z ⟨hzD, hzR, hznT⟩
      by_contra hzNY
      have hz_nt : ∀ h ∈ thin, intDot h.1 z ≠ h.2 := fun h hh heq ↦
        hznT (Set.mem_iUnion₂.mpr ⟨h, hh, heq⟩)
      obtain ⟨j, n, hn_NB, hzj⟩ := (hcov_r z hzR hz_nt).2 hzNY
      simp only [vadd_eq_add] at hzj
      have hn_U : toRealVec n ∈ U_ch σ := by
        refine ⟨fun c ↦ ?_, fun w ↦ ?_⟩
        · have hzc : (K_coord : ℤ) + 1 ≤ (z c : ℤ) := by
            have := hzD.1 c
            rwa [intDot_single_one] at this
          have hsum : yB' j c + n c = z c := congrFun hzj c
          have hlt := hyB'_lt_K j c
          have hn_pos : 0 < n c := by omega
          exact Nat.cast_pos.mpr hn_pos
        · have hdot_add : intDot (vW w) (yB' j) + intDot (vW w) n = intDot (vW w) z := by
            rw [← intDot_add, hzj]
          have hyb := hyB'_wall_le w j
          have hdot_real : w.1 ⬝ᵥ toRealVec n = cW w * (intDot (vW w) n : ℝ) := by
            rw [hw_eq_vW w, smul_dotProduct, smul_eq_mul]
            congr 1
            exact (intDot_cast_real (vW w) n).symm
          rw [hdot_real]
          have hzw := hzD.2 w
          cases hσ : σ w <;> simp only [hσ, Bool.false_eq_true, ↓reduceIte] at hzw ⊢
          · have hneg : intDot (vW w) n < 0 := by
              have := (abs_le.mp hyb).1; linarith
            exact mul_neg_of_pos_of_neg (hcW_pos w) (by exact_mod_cast hneg)
          · have hpos : 0 < intDot (vW w) n := by
              have := (abs_le.mp hyb).2; linarith
            exact mul_pos (hcW_pos w) (by exact_mod_cast hpos)
      exact (hU hn_U).2 (Set.mem_iUnion.mpr ⟨j, toRealVec_mem_coneClosure hn_NB⟩)
    have hD_pure_B : ∀ σ : W_true → Bool, U_ch σ ⊆ B \ A →
        Disjoint (D_ch σ ∩ (R_r \ T_thin)) Y := by
      intro σ hU
      rw [Set.disjoint_left]
      intro z ⟨hzD, hzR, hznT⟩ hzY
      have hz_nt : ∀ h ∈ thin, intDot h.1 z ≠ h.2 := fun h hh heq ↦
        hznT (Set.mem_iUnion₂.mpr ⟨h, hh, heq⟩)
      obtain ⟨i, m, hm_MA, hzi⟩ := (hcov_r z hzR hz_nt).1 hzY
      simp only [vadd_eq_add] at hzi
      have hm_U : toRealVec m ∈ U_ch σ := by
        refine ⟨fun c ↦ ?_, fun w ↦ ?_⟩
        · have hzc : (K_coord : ℤ) + 1 ≤ (z c : ℤ) := by
            have := hzD.1 c
            rwa [intDot_single_one] at this
          have hsum : xA' i c + m c = z c := congrFun hzi c
          have hlt := hxA'_lt_K i c
          have hm_pos : 0 < m c := by omega
          exact Nat.cast_pos.mpr hm_pos
        · have hdot_add : intDot (vW w) (xA' i) + intDot (vW w) m = intDot (vW w) z := by
            rw [← intDot_add, hzi]
          have hxa := hxA'_wall_le w i
          have hdot_real : w.1 ⬝ᵥ toRealVec m = cW w * (intDot (vW w) m : ℝ) := by
            rw [hw_eq_vW w, smul_dotProduct, smul_eq_mul]
            congr 1
            exact (intDot_cast_real (vW w) m).symm
          rw [hdot_real]
          have hzw := hzD.2 w
          cases hσ : σ w <;> simp only [hσ, Bool.false_eq_true, ↓reduceIte] at hzw ⊢
          · have hneg : intDot (vW w) m < 0 := by
              have := (abs_le.mp hxa).1; linarith
            exact mul_neg_of_pos_of_neg (hcW_pos w) (by exact_mod_cast hneg)
          · have hpos : 0 < intDot (vW w) m := by
              have := (abs_le.mp hxa).2; linarith
            exact mul_pos (hcW_pos w) (by exact_mod_cast hpos)
      exact (hU hm_U).2 (Set.mem_iUnion.mpr ⟨i, toRealVec_mem_coneClosure hm_MA⟩)
    -- Step 10: Express `Y ∩ (R_r \ T_thin)` as `(Y ∩ Slab) ∩ (R_r \ T_thin)` plus the `A`-chambers!
    let posChambers : Finset (W_true → Bool) := Finset.univ.filter fun σ ↦ U_ch σ ⊆ A \ B
    have hY_res_eq : Y ∩ (R_r \ T_thin) =
        ((Y ∩ Slab) ∩ (R_r \ T_thin)) ∪
          ⋃ σ ∈ (posChambers : Set (W_true → Bool)), (D_ch σ ∩ (R_r \ T_thin)) := by
      ext z
      simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_iUnion, Finset.mem_coe, posChambers,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hzY, hzRT⟩
        by_cases hzS : z ∈ Slab
        · exact Or.inl ⟨⟨hzY, hzS⟩, hzRT⟩
        · right
          let σ : W_true → Bool := fun w ↦ decide (0 < intDot (vW w) z)
          have hzD : z ∈ D_ch σ := by
            refine ⟨fun c ↦ ?_, fun w ↦ ?_⟩
            · by_contra hlt
              push Not at hlt
              have hzc_le : z c ≤ K_coord := by
                have := intDot_single_one c z
                omega
              apply hzS; left
              refine Set.mem_iUnion.mpr ⟨c, Set.mem_iUnion.mpr ⟨⟨z c, by omega⟩, ?_⟩⟩
              exact intDot_single_one c z
            · have hnot_wall : ¬ |intDot (vW w) z| ≤ (K_wall : ℤ) := by
                intro hle
                apply hzS; right
                have hlo := (abs_le.mp hle).1
                have hhi := (abs_le.mp hle).2
                let b_nat : ℕ := (intDot (vW w) z + (K_wall : ℤ)).toNat
                have hb_lt : b_nat < 2 * K_wall + 1 := by omega
                refine Set.mem_iUnion.mpr ⟨w, Set.mem_iUnion.mpr ⟨⟨b_nat, hb_lt⟩, ?_⟩⟩
                change intDot (vW w) z = (b_nat : ℤ) - (K_wall : ℤ)
                have : (b_nat : ℤ) = intDot (vW w) z + (K_wall : ℤ) :=
                  Int.toNat_of_nonneg (by omega)
                linarith
              push Not at hnot_wall
              cases hσ : σ w <;> simp only [Bool.false_eq_true, ↓reduceIte]
              · have hle0 : intDot (vW w) z ≤ 0 := by
                  simp only [σ, decide_eq_false_iff_not, not_lt] at hσ; exact hσ
                rw [abs_of_nonpos hle0] at hnot_wall; omega
              · have hgt0 : 0 < intDot (vW w) z := by
                  simp only [σ, decide_eq_true_eq] at hσ; exact hσ
                rw [abs_of_pos hgt0] at hnot_wall; omega
          have hpure := open_chamber_pure hA_closed hB_closed hcov_AB hAdense hBdense
            H hH_ne hH_sep σ
          rcases hpure with hUA | hUB
          · exact ⟨σ, hUA, hzD, hzRT⟩
          · exact absurd hzY (Set.disjoint_left.mp (hD_pure_B σ hUB) ⟨hzD, hzRT⟩)
      · rintro (⟨⟨hzY, _⟩, hzRT⟩ | ⟨σ, hUA, hzD, hzRT⟩)
        · exact ⟨hzY, hzRT⟩
        · exact ⟨hD_pure_A σ hUA ⟨hzD, hzRT⟩, hzRT⟩
    rw [hY_res_eq]
    exact (hY_Slab_semi.inter hRr_diff_semi).union
      (IsSemilinearSet.biUnion posChambers.finite_toSet fun σ _ ↦
        (hD_ch_semi σ).inter hRr_diff_semi)

end ConeExtraction

end Papers.arxiv_2106_11505
