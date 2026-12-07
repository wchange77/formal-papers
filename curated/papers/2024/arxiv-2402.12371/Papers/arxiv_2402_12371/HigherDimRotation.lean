module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Gärtner, Fatime Rasiti, Patrick
   Schnider, "Computing Enclosing Depth", arXiv:2402.12371, https://arxiv.org/abs/2402.12371.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_12371.HigherDimSeparation

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Halfspace Rotation and Enclosing Characterization (`arXiv:2402.12371`, Lemmas 5, 9, 10)

Rotation of separating halfspaces onto `d - 1` boundary points of `S` (Lemma 9 / `lem:rotation`,
`main.tex:246-254`), converse enclosingness (Lemma 10 / `lem:simplex_enclosing`,
`main.tex:258-264`), and the full iff characterization (Lemma 5 / `lem:halfspaces_strong`,
`main.tex:206-210`).
-/

public section

namespace Papers.arxiv_2402_12371

open scoped BigOperators RealInnerProductSpace

section SeparatingAndRotation

variable {d : ℕ}

private def cycNext {d : ℕ} (i : Fin (d + 1)) : Fin (d + 1) :=
  ⟨(i.val + 1) % (d + 1), Nat.mod_lt _ (Nat.succ_pos d)⟩

private theorem cycNext_ne {d : ℕ} (hd : 1 ≤ d) (i : Fin (d + 1)) : cycNext i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  dsimp [cycNext] at hv
  by_cases hi : i.val + 1 < d + 1
  · rw [Nat.mod_eq_of_lt hi] at hv; omega
  · have : i.val + 1 = d + 1 := by omega
    rw [this, Nat.mod_self] at hv; omega

/-- Helper: cyclic induction around `Fin (d + 1)` via `cycNext`. -/
private theorem cycNext_forall {d : ℕ} {P : Fin (d + 1) → Prop}
    {k : Fin (d + 1)} (hk : P k) (hstep : ∀ i, P i → P (cycNext i)) : ∀ i, P i := by
  have hiter : ∀ m : ℕ, P ⟨(k.val + m) % (d + 1), Nat.mod_lt _ (Nat.succ_pos d)⟩ := by
    intro m
    induction m with
    | zero => simpa [Nat.mod_eq_of_lt k.isLt] using hk
    | succ m ih =>
      have hnext := hstep _ ih
      have heq : cycNext ⟨(k.val + m) % (d + 1), Nat.mod_lt _ (Nat.succ_pos d)⟩ =
          ⟨(k.val + (m + 1)) % (d + 1), Nat.mod_lt _ (Nat.succ_pos d)⟩ := by
        ext
        dsimp [cycNext]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
      exact heq ▸ hnext
  intro i
  have hm := hiter (i.val + (d + 1) - k.val)
  have heq : (⟨(k.val + (i.val + (d + 1) - k.val)) % (d + 1),
      Nat.mod_lt _ (Nat.succ_pos d)⟩ : Fin (d + 1)) = i := by
    ext
    have h1 : k.val + (i.val + (d + 1) - k.val) = i.val + (d + 1) := by omega
    simp only [h1, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  exact heq ▸ hm

/-- Cyclic positive-edge invariant maintained during the halfspace rotation step of Lemma 9. -/
private def RotationInv {d : ℕ} {q : EuclideanSpace ℝ (Fin d)}
    (P : Fin (d + 1) → Finset (EuclideanSpace ℝ (Fin d)))
    (s : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (H : Fin (d + 1) → ClosedHalfspace d q) : Prop :=
  (∀ k, ∀ x ∈ (Finset.univ.erase k).biUnion P, 0 ≤ inner ℝ (H k).normal (x - q)) ∧
  (∃ μ : Fin (d + 1) → ℝ, (∀ i, 0 < μ i) ∧ ∑ i, μ i • (H i).normal = 0) ∧
  (∀ k, 0 < inner ℝ (H k).normal (s (cycNext k) - q))

/-- Helper: if `{f i : i ≠ 0}` is linearly independent in `ℝ^d`, every vector `v ∈ ℝ^d` is a
linear combination `∑ i : Fin (d + 1), c i • f i`. -/
private theorem exists_sum_eq_of_linearIndependent_ne_zero {d : ℕ}
    (f : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (hli : LinearIndependent ℝ (fun i : {i : Fin (d + 1) // i ≠ 0} ↦ f i.1))
    (v : EuclideanSpace ℝ (Fin d)) :
    ∃ c : Fin (d + 1) → ℝ, v = ∑ i : Fin (d + 1), c i • f i := by
  let B : Module.Basis {i : Fin (d + 1) // i ≠ 0} ℝ (EuclideanSpace ℝ (Fin d)) :=
    basisOfLinearIndependentOfCardEqFinrank' _ hli
      (by rw [finrank_euclideanSpace_fin]; simp [Fintype.card_subtype_compl])
  let c : Fin (d + 1) → ℝ := fun i ↦ if hi : i = 0 then 0 else B.repr v ⟨i, hi⟩
  refine ⟨c, ?_⟩
  have hrep := (B.sum_repr v).symm
  have hBi : ∀ i : {i : Fin (d + 1) // i ≠ 0}, B i = f i.1 := fun i ↦ by
    change basisOfLinearIndependentOfCardEqFinrank' _ hli _ i = f i.1
    rw [coe_basisOfLinearIndependentOfCardEqFinrank']
  rw [hrep]
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin (d + 1)))
    (fun i ↦ c i • f i) (Finset.mem_univ (0 : Fin (d + 1)))
  rw [show c 0 = 0 by simp [c], zero_smul, zero_add] at hsplit
  rw [← hsplit]
  refine Finset.sum_bij (fun i _ ↦ i.1)
    (fun i _ ↦ Finset.mem_erase.mpr ⟨i.2, Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun b hb ↦ ⟨⟨b, (Finset.mem_erase.mp hb).1⟩, Finset.mem_univ _, rfl⟩)
    (fun i _ ↦ by simp [c, i.2, hBi i])

/-- Claim A: `RotationInv P s H` implies `⋂ i, (H i).carrier = {q}`. -/
private theorem rotationInv_iInter_eq_singleton {d : ℕ} (hd : 1 ≤ d)
    {S : Finset (EuclideanSpace ℝ (Fin d))} {q : EuclideanSpace ℝ (Fin d)}
    (hgp : InGeneralPositionSet (insert q (S : Set (EuclideanSpace ℝ (Fin d)))))
    (hq : q ∉ S)
    {P : Fin (d + 1) → Finset (EuclideanSpace ℝ (Fin d))}
    {s : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    (hs : ∀ i, s i ∈ P i) (hsS : ∀ i, s i ∈ (S : Set _)) (hsinj : Function.Injective s)
    {lam : Fin (d + 1) → ℝ} (hlam_pos : ∀ i, 0 < lam i)
    (hlam_sum : ∑ i, lam i • (s i - q) = 0)
    {H : Fin (d + 1) → ClosedHalfspace d q} (hInv : RotationInv P s H) :
    (⋂ i, (H i).carrier) = {q} := by
  classical
  rcases hInv with ⟨hTk, ⟨μ, hμpos, hμsum⟩, hcyc⟩
  have hli0 := linearIndependent_sub_of_inGeneralPosition hgp hq
    (ι := {i : Fin (d + 1) // i ≠ 0}) (by simp [Fintype.card_subtype_compl])
    (p := fun i ↦ s i.1) (fun i ↦ hsS i.1) (fun a b h ↦ Subtype.ext (hsinj h))
  ext x
  simp only [Set.mem_iInter, ClosedHalfspace.mem_carrier_iff, Set.mem_singleton_iff]
  constructor
  · intro hx
    have hsum0 : ∑ i : Fin (d + 1), μ i * inner ℝ (H i).normal (x - q) = 0 := by
      have := congrArg (fun u ↦ inner ℝ u (x - q)) hμsum
      simpa [sum_inner, inner_smul_left] using this
    have hall0 : ∀ i : Fin (d + 1), inner ℝ (H i).normal (x - q) = 0 := fun i ↦ by
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ ↦ mul_nonneg (hμpos j).le (hx j))).mp hsum0 i (Finset.mem_univ i)
      exact (mul_eq_zero.mp hzero).resolve_left (hμpos i).ne'
    obtain ⟨c, hx_eq⟩ := exists_sum_eq_of_linearIndependent_ne_zero (fun i ↦ s i - q) hli0 (x - q)
    let y : Fin (d + 1) → ℝ := fun j ↦ c j / lam j
    obtain ⟨m₀, _, hm₀_max⟩ :=
      Finset.exists_max_image (Finset.univ : Finset (Fin (d + 1))) y Finset.univ_nonempty
    have hy_eq : ∀ i, y i = y m₀ := by
      refine cycNext_forall (k := m₀) rfl fun i hi ↦ ?_
      have h0 : ∑ j ∈ Finset.univ.erase i,
          (y j - y i) * lam j * inner ℝ (H i).normal (s j - q) = 0 := by
        have h1 : inner ℝ (H i).normal (x - q - y i • (∑ j, lam j • (s j - q))) = 0 := by
          rw [hlam_sum, smul_zero, sub_zero, hall0 i]
        have h2 : x - q - y i • (∑ j, lam j • (s j - q)) =
            ∑ j : Fin (d + 1), ((y j - y i) * lam j) • (s j - q) := by
          rw [hx_eq, Finset.smul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hcj : c j = y j * lam j := by dsimp [y]; field_simp [(hlam_pos j).ne']
          rw [hcj, smul_smul, ← sub_smul, sub_mul]
        rw [h2, inner_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h1
        simp only [sub_self, zero_mul, zero_smul, inner_zero_right, zero_add] at h1
        simpa [inner_smul_right] using h1
      have hnonpos : ∀ j ∈ Finset.univ.erase i,
          (y j - y i) * lam j * inner ℝ (H i).normal (s j - q) ≤ 0 := by
        intro j hj
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        have hy_le : y j - y i ≤ 0 := by linarith [hm₀_max j (Finset.mem_univ j)]
        have hs_in : s j ∈ (Finset.univ.erase i).biUnion P :=
          Finset.mem_biUnion.mpr ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩, hs j⟩
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg hy_le (hlam_pos j).le)
          (hTk i (s j) hs_in)
      have hnext_zero :
          (y (cycNext i) - y i) * lam (cycNext i) * inner ℝ (H i).normal (s (cycNext i) - q) =
            0 := by
        have hneg : ∑ j ∈ Finset.univ.erase i,
            -((y j - y i) * lam j * inner ℝ (H i).normal (s j - q)) = 0 := by
          rw [Finset.sum_neg_distrib, h0, neg_zero]
        have hitem := (Finset.sum_eq_zero_iff_of_nonneg
          (fun j hj ↦ neg_nonneg.mpr (hnonpos j hj))).mp hneg (cycNext i)
          (Finset.mem_erase.mpr ⟨cycNext_ne hd i, Finset.mem_univ _⟩)
        exact neg_eq_zero.mp hitem
      have hsub0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp hnext_zero).resolve_right (hcyc i).ne')).resolve_right
          (hlam_pos (cycNext i)).ne'
      linarith
    have hx0 : x - q = 0 := by
      rw [hx_eq]
      calc
        ∑ j : Fin (d + 1), c j • (s j - q)
          = ∑ j : Fin (d + 1), (y m₀ * lam j) • (s j - q) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hcj : c j = y j * lam j := by dsimp [y]; field_simp [(hlam_pos j).ne']
            rw [hcj, hy_eq j]
        _ = y m₀ • ∑ j : Fin (d + 1), lam j • (s j - q) := by
            rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul]
        _ = 0 := by rw [hlam_sum, smul_zero]
    exact sub_eq_zero.mp hx0
  · rintro rfl i; simp

/-- Claim B (Miracle Lemma): Under `RotationInv P s H`, any normal `g` nonnegative on
`⋃_{j ≠ k} P j` satisfies `g + ∑_{i ≠ k} ν_i • H i.normal = 0` with `ν_i ≥ 0`. -/
private theorem rotationInv_miracle {d : ℕ} (hd : 1 ≤ d)
    {S : Finset (EuclideanSpace ℝ (Fin d))} {q : EuclideanSpace ℝ (Fin d)}
    (hgp : InGeneralPositionSet (insert q (S : Set (EuclideanSpace ℝ (Fin d)))))
    (hq : q ∉ S)
    {P : Fin (d + 1) → Finset (EuclideanSpace ℝ (Fin d))}
    {s : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    (hs : ∀ i, s i ∈ P i) (hsS : ∀ i, s i ∈ (S : Set _)) (hsinj : Function.Injective s)
    {lam : Fin (d + 1) → ℝ} (hlam_pos : ∀ i, 0 < lam i)
    (hlam_sum : ∑ i, lam i • (s i - q) = 0)
    {H : Fin (d + 1) → ClosedHalfspace d q} (hInv : RotationInv P s H)
    (k : Fin (d + 1)) (g : EuclideanSpace ℝ (Fin d))
    (hg : ∀ x ∈ (Finset.univ.erase k).biUnion P, 0 ≤ inner ℝ g (x - q)) :
    ∃ ν : Fin (d + 1) → ℝ, (∀ i, i ≠ k → 0 ≤ ν i) ∧
      g + ∑ i ∈ Finset.univ.erase k, ν i • (H i).normal = 0 := by
  classical
  have hinter := rotationInv_iInter_eq_singleton hd hgp hq hs hsS hsinj hlam_pos hlam_sum hInv
  have hgpH := halfspacesInGeneralPosition_of_iInter_eq_singleton hinter
  have hli_k : LinearIndependent ℝ (fun i : {i : Fin (d + 1) // i ≠ k} ↦ (H i.1).normal) := by
    have hs_card : (Finset.univ.erase k : Finset (Fin (d + 1))).card ≤ d := by simp
    let e : {i : Fin (d + 1) // i ≠ k} ↪ (Finset.univ.erase k : Finset (Fin (d + 1))) :=
      ⟨fun i ↦ ⟨i.1, Finset.mem_erase.mpr ⟨i.2, Finset.mem_univ _⟩⟩,
        fun _ _ h ↦ Subtype.ext (congrArg (fun z : Finset.univ.erase k ↦ z.1) h)⟩
    exact (halfspacesInGeneralPosition_iff.mp hgpH _ hs_card).comp e e.injective
  have hcard_k : Fintype.card {i : Fin (d + 1) // i ≠ k} = d := by
    simp [Fintype.card_subtype_compl]
  let B : Module.Basis {i : Fin (d + 1) // i ≠ k} ℝ (EuclideanSpace ℝ (Fin d)) :=
    basisOfLinearIndependentOfCardEqFinrank' _ hli_k (by rw [finrank_euclideanSpace_fin, hcard_k])
  let ν : Fin (d + 1) → ℝ := fun i ↦ if hi : i = k then 0 else -B.repr g ⟨i, hi⟩
  have hg_sum : g + ∑ i ∈ Finset.univ.erase k, ν i • (H i).normal = 0 := by
    have hrep := (B.sum_repr g).symm
    have hBi : ∀ i : {i : Fin (d + 1) // i ≠ k}, B i = (H i.1).normal := fun i ↦ by
      change basisOfLinearIndependentOfCardEqFinrank' _ hli_k _ i = (H i.1).normal
      rw [coe_basisOfLinearIndependentOfCardEqFinrank']
    have hsum_eq : ∑ i ∈ Finset.univ.erase k, ν i • (H i).normal = -g := by
      rw [hrep, ← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun i hi ↦ ⟨i, (Finset.mem_erase.mp hi).1⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun b _ ↦ ⟨b.1, Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩, rfl⟩)
        (fun i hi ↦ by
          have hik : i ≠ k := (Finset.mem_erase.mp hi).1
          simp [ν, hik, hBi ⟨i, hik⟩, neg_smul])
    rw [hsum_eq, add_neg_cancel]
  refine ⟨ν, fun m hmk ↦ ?_, hg_sum⟩
  obtain ⟨vm, hvm⟩ := exists_inner_eq_of_linearIndependent hli_k hcard_k
    (fun i ↦ if i.1 = m then (-1 : ℝ) else 0)
  have hvm_g : inner ℝ g vm = ν m := by
    have h0 := congrArg (fun u ↦ inner ℝ u vm) hg_sum
    rw [inner_add_left, sum_inner, inner_zero_left] at h0
    have herase : ∑ i ∈ Finset.univ.erase k, inner ℝ (ν i • (H i).normal) vm = -ν m := by
      rw [Finset.sum_eq_single m]
      · rw [inner_smul_left, RCLike.conj_to_real, hvm ⟨m, hmk⟩]
        simp only [↓reduceIte]; ring
      · intro i hi him
        rw [inner_smul_left, RCLike.conj_to_real, hvm ⟨i, (Finset.mem_erase.mp hi).1⟩]
        simp only [him, ↓reduceIte, mul_zero]
      · intro hm_not; exact False.elim (hm_not (Finset.mem_erase.mpr ⟨hmk, Finset.mem_univ m⟩))
    linarith
  have hli_s0 := linearIndependent_sub_of_inGeneralPosition hgp hq
    (ι := {i : Fin (d + 1) // i ≠ 0}) (by simp [Fintype.card_subtype_compl])
    (p := fun i ↦ s i.1) (fun i ↦ hsS i.1) (fun a b h ↦ Subtype.ext (hsinj h))
  obtain ⟨c0, hvm_eq⟩ := exists_sum_eq_of_linearIndependent_ne_zero (fun i ↦ s i - q) hli_s0 vm
  obtain ⟨r, _, hr_min⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (Fin (d + 1))) (fun i ↦ c0 i / lam i)
      Finset.univ_nonempty
  let t : ℝ := c0 r / lam r
  let dcoef : Fin (d + 1) → ℝ := fun j ↦ c0 j - t * lam j
  have hd_nonneg : ∀ j, 0 ≤ dcoef j := fun j ↦ by
    have hle := mul_le_mul_of_nonneg_right (hr_min j (Finset.mem_univ j)) (hlam_pos j).le
    rw [div_mul_cancel₀ _ (hlam_pos j).ne'] at hle; dsimp [dcoef]; linarith
  have hdr : dcoef r = 0 := by dsimp [dcoef, t]; field_simp [(hlam_pos r).ne']; ring
  have hvm_cone : vm = ∑ j : Fin (d + 1), dcoef j • (s j - q) := by
    have h0 : t • (∑ j : Fin (d + 1), lam j • (s j - q)) = 0 := by rw [hlam_sum, smul_zero]
    calc
      vm = (∑ j, c0 j • (s j - q)) - t • (∑ j, lam j • (s j - q)) := by rw [hvm_eq, h0, sub_zero]
      _ = ∑ j, dcoef j • (s j - q) := by
        rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by dsimp [dcoef]; rw [smul_smul, sub_smul]
  have hdk : dcoef k = 0 := by
    by_contra hdk_ne
    have hdk_pos : 0 < dcoef k := lt_of_le_of_ne (hd_nonneg k) (Ne.symm hdk_ne)
    let J : Finset (Fin (d + 1)) := Finset.univ.filter fun j ↦ 0 < dcoef j
    have hkJ : k ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hdk_pos⟩
    have hrJ : r ∉ J := by simp [J, hdr]
    have hmJ : m ∈ J := by
      by_contra hm_not
      have hdm0 : dcoef m = 0 := by
        have hle : dcoef m ≤ 0 := by simpa [J] using hm_not
        exact le_antisymm hle (hd_nonneg m)
      have hm_val : inner ℝ (H m).normal vm = -1 := by
        have := hvm ⟨m, hmk⟩; simpa using this
      have hnonneg : 0 ≤ inner ℝ (H m).normal vm := by
        rw [hvm_cone, inner_sum]
        refine Finset.sum_nonneg fun j _ ↦ ?_
        by_cases hjm : j = m
        · subst hjm; simp [hdm0]
        · rw [inner_smul_right]
          exact mul_nonneg (hd_nonneg j) (hInv.1 m (s j)
            (Finset.mem_biUnion.mpr ⟨j, Finset.mem_erase.mpr ⟨hjm, Finset.mem_univ j⟩, hs j⟩))
      linarith
    have hJcard : J.card ≤ d := by
      have hsub_er : J ⊆ Finset.univ.erase r := fun j hj ↦
        Finset.mem_erase.mpr ⟨fun h ↦ hrJ (h ▸ hj), Finset.mem_univ j⟩
      have := Finset.card_le_card hsub_er
      simpa using this
    let Jc : Finset (Fin (d + 1)) := Finset.univ \ J
    have hJc_orth : ∀ i ∈ Jc, (H i).normal ∈
        (Submodule.span ℝ (Set.range (fun j : J ↦ s j.1 - q)))ᗮ := by
      intro i hi
      have hiJ : i ∉ J := (Finset.mem_sdiff.mp hi).2
      have hik : i ≠ k := fun h ↦ hiJ (h ▸ hkJ)
      have him : i ≠ m := fun h ↦ hiJ (h ▸ hmJ)
      have hi_val : inner ℝ (H i).normal vm = 0 := by
        have := hvm ⟨i, hik⟩; simpa [him] using this
      have hsum_J : ∑ j ∈ J, dcoef j * inner ℝ (H i).normal (s j - q) = 0 := by
        rw [hvm_cone, inner_sum] at hi_val
        rw [← hi_val]
        symm
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ 0 < dcoef j)]
        have h2 : ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ 0 < dcoef j),
            inner ℝ (H i).normal (dcoef j • (s j - q)) = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            have h0 : dcoef j = 0 :=
              le_antisymm (not_lt.mp (Finset.mem_filter.mp hj).2) (hd_nonneg j)
            simp [h0]
        rw [h2, add_zero]
        refine Finset.sum_congr rfl fun j _ ↦ by rw [inner_smul_right]
      have hall_orth : ∀ j ∈ J, inner ℝ (H i).normal (s j - q) = 0 := by
        intro j hj
        have hnonneg : ∀ l ∈ J, 0 ≤ dcoef l * inner ℝ (H i).normal (s l - q) := fun l hl ↦ by
          have hli : l ≠ i := fun h ↦ hiJ (h ▸ hl)
          exact mul_nonneg (hd_nonneg l) (hInv.1 i (s l)
            (Finset.mem_biUnion.mpr ⟨l, Finset.mem_erase.mpr ⟨hli, Finset.mem_univ l⟩, hs l⟩))
        have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_J j hj
        exact (mul_eq_zero.mp h0).resolve_left (Finset.mem_filter.mp hj).2.ne'
      rw [Submodule.mem_orthogonal']
      intro u hu
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨j, rfl⟩; exact hall_orth j.1 j.2
      · simp
      · intro a b _ _ ha hb; rw [inner_add_right, ha, hb, add_zero]
      · intro c a _ ha; rw [inner_smul_right, ha, mul_zero]
    have hli_r : LinearIndependent ℝ (fun j : {j : Fin (d + 1) // j ≠ r} ↦ s j.1 - q) :=
      linearIndependent_sub_of_inGeneralPosition hgp hq
        (ι := {j : Fin (d + 1) // j ≠ r}) (by simp [Fintype.card_subtype_compl])
        (p := fun j ↦ s j.1) (fun j ↦ hsS j.1) (fun a b h ↦ Subtype.ext (hsinj h))
    have hli_J : LinearIndependent ℝ (fun j : J ↦ s j.1 - q) := by
      let eJ : J ↪ {j : Fin (d + 1) // j ≠ r} :=
        ⟨fun j ↦ ⟨j.1, fun h ↦ hrJ (h ▸ j.2)⟩,
          fun _ _ h ↦ Subtype.ext (congrArg (fun z : {j : Fin (d + 1) // j ≠ r} ↦ z.1) h)⟩
      exact hli_r.comp eJ eJ.injective
    have hW_dim : Module.finrank ℝ (Submodule.span ℝ (Set.range (fun j : J ↦ s j.1 - q))) =
        J.card := by rw [finrank_span_eq_card hli_J, Fintype.card_coe]
    have hW_orth_dim : Module.finrank ℝ
        (Submodule.span ℝ (Set.range (fun j : J ↦ s j.1 - q)))ᗮ = d - J.card := by
      have hsum := Submodule.finrank_add_finrank_orthogonal
        (Submodule.span ℝ (Set.range (fun j : J ↦ s j.1 - q)))
      rw [hW_dim, finrank_euclideanSpace_fin] at hsum; omega
    have hJc_sub_k : ∀ i ∈ Jc, i ≠ k := fun i hi h ↦ (Finset.mem_sdiff.mp hi).2 (h ▸ hkJ)
    have hli_Jc : LinearIndependent ℝ (fun i : Jc ↦ (H i.1).normal) := by
      let e : Jc ↪ {i : Fin (d + 1) // i ≠ k} :=
        ⟨fun i ↦ ⟨i.1, hJc_sub_k i.1 i.2⟩,
          fun _ _ h ↦ Subtype.ext (congrArg (fun z : {i : Fin (d + 1) // i ≠ k} ↦ z.1) h)⟩
      exact hli_k.comp e e.injective
    have hspan_le : Submodule.span ℝ (Set.range (fun i : Jc ↦ (H i.1).normal)) ≤
        (Submodule.span ℝ (Set.range (fun j : J ↦ s j.1 - q)))ᗮ := by
      rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact hJc_orth i.1 i.2
    have hdim_le := Submodule.finrank_mono hspan_le
    rw [finrank_span_eq_card hli_Jc, Fintype.card_coe, hW_orth_dim] at hdim_le
    have hJc_card : Jc.card = d + 1 - J.card := by
      dsimp [Jc]
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    omega
  rw [← hvm_g, hvm_cone, inner_sum]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  by_cases hjk : j = k
  · subst hjk; simp [hdk]
  · rw [inner_smul_right]
    exact mul_nonneg (hd_nonneg j) (hg (s j)
      (Finset.mem_biUnion.mpr ⟨j, Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩, hs j⟩))

/-- Claim C (Single rotation step): Rotate `H k` onto `d - 1` points of `S` while preserving
`RotationInv`. -/
private theorem rotationInv_rotate_one {d : ℕ} (hd : 1 ≤ d)
    {S : Finset (EuclideanSpace ℝ (Fin d))} {q : EuclideanSpace ℝ (Fin d)}
    (hgp : InGeneralPositionSet (insert q (S : Set (EuclideanSpace ℝ (Fin d)))))
    (hq : q ∉ S)
    {P : Fin (d + 1) → Finset (EuclideanSpace ℝ (Fin d))} (hsub : ∀ i, P i ⊆ S)
    {s : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    (hs : ∀ i, s i ∈ P i) (hsS : ∀ i, s i ∈ (S : Set _)) (hsinj : Function.Injective s)
    {lam : Fin (d + 1) → ℝ} (hlam_pos : ∀ i, 0 < lam i)
    (hlam_sum : ∑ i, lam i • (s i - q) = 0)
    {H : Fin (d + 1) → ClosedHalfspace d q} (hInv : RotationInv P s H) (k : Fin (d + 1)) :
    ∃ Hk : ClosedHalfspace d q,
      BoundaryContainsPoints Hk S ∧ RotationInv P s (Function.update H k Hk) := by
  classical
  let Tk : Finset (EuclideanSpace ℝ (Fin d)) := (Finset.univ.erase k).biUnion P
  have hTk_sub : Tk ⊆ S := fun x hx ↦ by
    rcases Finset.mem_biUnion.mp hx with ⟨j, _, hxj⟩; exact hsub j hxj
  have hli_s : LinearIndependent ℝ (fun j : {j : Fin (d + 1) // j ≠ k} ↦ s j.1 - q) :=
    linearIndependent_sub_of_inGeneralPosition hgp hq
      (ι := {j : Fin (d + 1) // j ≠ k}) (by simp [Fintype.card_subtype_compl])
      (p := fun j ↦ s j.1) (fun j ↦ hsS j.1) (fun a b h ↦ Subtype.ext (hsinj h))
  have hspan_s : Submodule.span ℝ
      (Set.range (fun j : {j : Fin (d + 1) // j ≠ k} ↦ s j.1 - q)) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by
      rw [finrank_span_eq_card hli_s, finrank_euclideanSpace_fin]
      simp [Fintype.card_subtype_compl])
  have hinner_rot : ∀ m : ℕ, ∀ v : EuclideanSpace ℝ (Fin d),
      (∀ x ∈ Tk, 0 ≤ inner ℝ v (x - q)) →
      0 < inner ℝ v (s (cycNext k) - q) →
      d - 1 - Module.finrank ℝ (Submodule.span ℝ
        ((fun x ↦ x - q) '' (Tk.filter (fun x ↦ inner ℝ v (x - q) = 0) : Set _))) ≤ m →
      ∃ v' : EuclideanSpace ℝ (Fin d),
        (∀ x ∈ Tk, 0 ≤ inner ℝ v' (x - q)) ∧
        0 < inner ℝ v' (s (cycNext k) - q) ∧
        Module.finrank ℝ (Submodule.span ℝ
          ((fun x ↦ x - q) '' (Tk.filter (fun x ↦ inner ℝ v' (x - q) = 0) : Set _))) ≥ d - 1 := by
    intro m
    induction m with
    | zero =>
      intro v hv hvs hm
      exact ⟨v, hv, hvs, by omega⟩
    | succ m ih =>
      intro v hv hvs hm
      let Z : Finset (EuclideanSpace ℝ (Fin d)) := Tk.filter (fun x ↦ inner ℝ v (x - q) = 0)
      let W : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
        Submodule.span ℝ ((fun x ↦ x - q) '' (Z : Set _))
      by_cases hdone : d - 1 ≤ Module.finrank ℝ W
      · exact ⟨v, hv, hvs, hdone⟩
      · have hW_lt : Module.finrank ℝ W < d - 1 := not_le.mp hdone
        let W' : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
          W ⊔ Submodule.span ℝ {s (cycNext k) - q}
        have hW'_lt : Module.finrank ℝ W' < d := by
          have h1 := Submodule.finrank_sup_add_finrank_inf_eq W
            (Submodule.span ℝ {s (cycNext k) - q})
          have h2 : Module.finrank ℝ (Submodule.span ℝ {s (cycNext k) - q}) ≤ 1 := by
            have hle := finrank_span_le_card (R := ℝ)
              ({s (cycNext k) - q} : Set (EuclideanSpace ℝ (Fin d)))
            simpa using hle
          dsimp only [W']
          omega
        have hW'_ne : W' ≠ ⊤ := fun htop ↦ by
          rw [htop, finrank_top, finrank_euclideanSpace_fin] at hW'_lt; omega
        have horth_ne : W'ᗮ ≠ ⊥ := fun hbot ↦ hW'_ne (Submodule.orthogonal_eq_bot_iff.mp hbot)
        obtain ⟨h₀, hh₀_mem, hh₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
        have hex_ne : ∃ x ∈ Tk, inner ℝ h₀ (x - q) ≠ 0 := by
          by_contra hall
          push Not at hall
          have horth_h₀ : h₀ ∈ (Submodule.span ℝ
              (Set.range (fun j : {j : Fin (d + 1) // j ≠ k} ↦ s j.1 - q)))ᗮ := by
            rw [Submodule.mem_orthogonal']
            intro u hu
            refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
            · rintro _ ⟨j, rfl⟩
              exact hall (s j.1) (Finset.mem_biUnion.mpr
                ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ j.1⟩, hs j.1⟩)
            · simp
            · intro a b _ _ ha hb; rw [inner_add_right, ha, hb, add_zero]
            · intro c a _ ha; rw [inner_smul_right, ha, mul_zero]
          rw [hspan_s, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at horth_h₀
          exact hh₀_ne horth_h₀
        rcases hex_ne with ⟨x₀, hx₀T, hx₀_ne⟩
        let h : EuclideanSpace ℝ (Fin d) := if inner ℝ h₀ (x₀ - q) < 0 then h₀ else -h₀
        have hh_orth : h ∈ W'ᗮ := by
          dsimp [h]; split_ifs
          · exact hh₀_mem
          · exact Submodule.neg_mem _ hh₀_mem
        have hh_Z : ∀ x ∈ Z, inner ℝ h (x - q) = 0 := fun x hx ↦
          (Submodule.mem_orthogonal' W' h).mp hh_orth (x - q)
            (Submodule.mem_sup_left (Submodule.subset_span ⟨x, Finset.mem_coe.mpr hx, rfl⟩))
        have hh_s : inner ℝ h (s (cycNext k) - q) = 0 :=
          (Submodule.mem_orthogonal' W' h).mp hh_orth (s (cycNext k) - q)
            (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))
        let NegSet : Finset (EuclideanSpace ℝ (Fin d)) :=
          Tk.filter (fun x ↦ inner ℝ h (x - q) < 0)
        have hNeg_ne : NegSet.Nonempty := by
          refine ⟨x₀, Finset.mem_filter.mpr ⟨hx₀T, ?_⟩⟩
          dsimp [h]; split_ifs with hlt
          · exact hlt
          · rw [inner_neg_left]; linarith [lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hx₀_ne)]
        obtain ⟨x_star, hx_star, hx_star_min⟩ :=
          Finset.exists_min_image NegSet (fun x ↦ inner ℝ v (x - q) / (-inner ℝ h (x - q))) hNeg_ne
        let t_star : ℝ := inner ℝ v (x_star - q) / (-inner ℝ h (x_star - q))
        have hx_star_T : x_star ∈ Tk := (Finset.mem_filter.mp hx_star).1
        have hx_star_neg : inner ℝ h (x_star - q) < 0 := (Finset.mem_filter.mp hx_star).2
        have ht_nonneg : 0 ≤ t_star := div_nonneg (hv x_star hx_star_T) (by linarith)
        let v₁ : EuclideanSpace ℝ (Fin d) := v + t_star • h
        have hv₁_nonneg : ∀ x ∈ Tk, 0 ≤ inner ℝ v₁ (x - q) := by
          intro x hx
          rw [show inner ℝ v₁ (x - q) = inner ℝ v (x - q) + t_star * inner ℝ h (x - q) by
            simp [v₁, inner_add_left, inner_smul_left]]
          by_cases hhx : inner ℝ h (x - q) < 0
          · have hle := hx_star_min x (Finset.mem_filter.mpr ⟨hx, hhx⟩)
            have hmul := mul_le_mul_of_nonneg_right hle (by linarith : 0 ≤ -inner ℝ h (x - q))
            rw [div_mul_cancel₀ _ (by linarith : -inner ℝ h (x - q) ≠ 0)] at hmul
            dsimp [t_star]
            linarith
          · exact add_nonneg (hv x hx) (mul_nonneg ht_nonneg (not_lt.mp hhx))
        have hv₁_s : 0 < inner ℝ v₁ (s (cycNext k) - q) := by
          simp [v₁, inner_add_left, inner_smul_left, hh_s, hvs]
        have hv₁_star : inner ℝ v₁ (x_star - q) = 0 := by
          dsimp [v₁, t_star]
          rw [inner_add_left, inner_smul_left, RCLike.conj_to_real]
          have hne0 : inner ℝ h (x_star - q) ≠ 0 := by linarith
          field_simp [hne0]; ring
        let Z₁ : Finset (EuclideanSpace ℝ (Fin d)) := Tk.filter (fun x ↦ inner ℝ v₁ (x - q) = 0)
        let W₁ : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
          Submodule.span ℝ ((fun x ↦ x - q) '' (Z₁ : Set _))
        have hW_le_W₁ : W ≤ W₁ := by
          refine Submodule.span_mono ?_
          rintro _ ⟨x, hx, rfl⟩
          refine ⟨x, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, ?_⟩),
            rfl⟩
          simp [v₁, inner_add_left, inner_smul_left, (Finset.mem_filter.mp hx).2, hh_Z x hx]
        have hx_star_notW : x_star - q ∉ W := by
          intro hmem
          have horth := (Submodule.mem_orthogonal' W' h).mp hh_orth (x_star - q)
            (Submodule.mem_sup_left hmem)
          linarith
        have hx_star_W₁ : x_star - q ∈ W₁ :=
          Submodule.subset_span ⟨x_star, Finset.mem_coe.mpr
            (Finset.mem_filter.mpr ⟨hx_star_T, hv₁_star⟩), rfl⟩
        have hW_lt_W₁ : Module.finrank ℝ W < Module.finrank ℝ W₁ :=
          Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hW_le_W₁ fun heq ↦
            hx_star_notW (heq ▸ hx_star_W₁))
        exact ih v₁ hv₁_nonneg hv₁_s (by dsimp only [W, W₁, Z, Z₁] at hW_lt_W₁; omega)
  obtain ⟨ek, hek_nonneg, hek_s, hek_dim⟩ :=
    hinner_rot (d - 1) (H k).normal (hInv.1 k) (hInv.2.2 k) (by omega)
  have hek_ne : ek ≠ 0 := fun h ↦ by rw [h, inner_zero_left] at hek_s; linarith
  let Hk : ClosedHalfspace d q := ⟨ek, hek_ne⟩
  have hbdy_Hk : BoundaryContainsPoints Hk S := by
    rw [boundaryContainsPoints_iff]
    let Z : Finset (EuclideanSpace ℝ (Fin d)) := Tk.filter (fun x ↦ inner ℝ ek (x - q) = 0)
    have hcard_ge : d - 1 ≤ Z.card := by
      have hle : Module.finrank ℝ (Submodule.span ℝ ((fun x ↦ x - q) '' (Z : Set _))) ≤
          (Z.image (fun x ↦ x - q)).card := by
        let Zimg : Finset (EuclideanSpace ℝ (Fin d)) := Z.image (fun x ↦ x - q)
        let Zset : Set (EuclideanSpace ℝ (Fin d)) := Zimg
        have h : Module.finrank ℝ (Submodule.span ℝ Zset) ≤ Zimg.card := by
          have h0 := finrank_span_le_card (R := ℝ) Zset
          simpa [Zset] using h0
        have hZeq : Zset = (fun x ↦ x - q) '' (Z : Set _) := by
          dsimp [Zset, Zimg]; exact Finset.coe_image
        rwa [hZeq] at h
      have hle2 : (Z.image (fun x ↦ x - q)).card ≤ Z.card := Finset.card_image_le
      have hdim : d - 1 ≤ Module.finrank ℝ (Submodule.span ℝ ((fun x ↦ x - q) '' (Z : Set _))) :=
        hek_dim
      omega
    obtain ⟨U, hUZ, hUcard⟩ := Finset.exists_subset_card_eq hcard_ge
    refine ⟨U, fun x hx ↦ hTk_sub (Finset.mem_filter.mp (hUZ hx)).1, hUcard, fun x hx ↦ ?_⟩
    exact (ClosedHalfspace.mem_boundary_iff Hk).mpr (Finset.mem_filter.mp (hUZ hx)).2
  obtain ⟨ν, hν_nonneg, hν_sum⟩ :=
    rotationInv_miracle hd hgp hq hs hsS hsinj hlam_pos hlam_sum hInv k ek hek_nonneg
  let μ' : Fin (d + 1) → ℝ := fun i ↦ if i = k then 1 else ν i
  have hμ'_sum : ∑ i : Fin (d + 1), μ' i • (Function.update H k Hk i).normal = 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    simp only [μ', ↓reduceIte, one_smul, Function.update_self]
    have herase : ∑ i ∈ Finset.univ.erase k,
        (if i = k then (1 : ℝ) else ν i) • (Function.update H k Hk i).normal =
        ∑ i ∈ Finset.univ.erase k, ν i • (H i).normal := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik : i ≠ k := (Finset.mem_erase.mp hi).1
      simp [hik]
    rw [herase]
    exact hν_sum
  have hH'_Tk : ∀ i, ∀ x ∈ (Finset.univ.erase i).biUnion P,
      0 ≤ inner ℝ (Function.update H k Hk i).normal (x - q) := by
    intro i x hx
    by_cases hik : i = k
    · subst hik; simpa [Hk] using hek_nonneg x hx
    · rw [Function.update_of_ne hik]; exact hInv.1 i x hx
  have hH'_cyc : ∀ i, 0 < inner ℝ (Function.update H k Hk i).normal (s (cycNext i) - q) := by
    intro i
    by_cases hik : i = k
    · subst hik; simpa [Hk] using hek_s
    · rw [Function.update_of_ne hik]; exact hInv.2.2 i
  have hμ'_nonneg : ∀ i, 0 ≤ μ' i := fun i ↦ by
    by_cases hik : i = k
    · simp [μ', hik]
    · simp [μ', hik, hν_nonneg i hik]
  have hμ'_pos : ∀ i, 0 < μ' i := by
    refine cycNext_forall (k := k) (by simp [μ']) fun i hi ↦ ?_
    have h0 : ∑ r : Fin (d + 1),
        μ' r * inner ℝ (Function.update H k Hk r).normal (s (cycNext i) - q) = 0 := by
      have := congrArg (fun u ↦ inner ℝ u (s (cycNext i) - q)) hμ'_sum
      simpa [sum_inner, inner_smul_left] using this
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (cycNext i))] at h0
    have hi_mem : i ∈ Finset.univ.erase (cycNext i) :=
      Finset.mem_erase.mpr ⟨(cycNext_ne hd i).symm, Finset.mem_univ i⟩
    have hpos_sum : 0 < ∑ r ∈ Finset.univ.erase (cycNext i),
        μ' r * inner ℝ (Function.update H k Hk r).normal (s (cycNext i) - q) := by
      rw [← Finset.add_sum_erase _ _ hi_mem]
      have h1 : 0 < μ' i * inner ℝ (Function.update H k Hk i).normal (s (cycNext i) - q) :=
        mul_pos hi (hH'_cyc i)
      have h2 : 0 ≤ ∑ r ∈ (Finset.univ.erase (cycNext i)).erase i,
          μ' r * inner ℝ (Function.update H k Hk r).normal (s (cycNext i) - q) := by
        refine Finset.sum_nonneg fun r hr ↦ ?_
        have hr_ne : r ≠ cycNext i := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hr)).1
        exact mul_nonneg (hμ'_nonneg r) (hH'_Tk r (s (cycNext i))
          (Finset.mem_biUnion.mpr ⟨cycNext i,
            Finset.mem_erase.mpr ⟨hr_ne.symm, Finset.mem_univ _⟩, hs (cycNext i)⟩))
      linarith
    have hneg : μ' (cycNext i) *
        inner ℝ (Function.update H k Hk (cycNext i)).normal (s (cycNext i) - q) < 0 := by
      linarith
    have hne0 : μ' (cycNext i) ≠ 0 := fun h ↦ by rw [h, zero_mul] at hneg; linarith
    exact lt_of_le_of_ne (hμ'_nonneg (cycNext i)) (Ne.symm hne0)
  exact ⟨Hk, hbdy_Hk, hH'_Tk, ⟨μ', hμ'_pos, hμ'_sum⟩, hH'_cyc⟩

/-- **Lemma 9 (`lem:rotation`, `main.tex:246-254`)**: For nonempty subsets `S₀, …, S_d ⊆ S`
enclosing `q` with `q ∉ S` and `S ∪ {q}` in general position, there exist `d + 1` closed halfspaces
`H⁺₀, …, H⁺_d` such that each `H⁺_i` contains `q` and `d - 1` points of `S` on its boundary,
`S_i ⊆ (⋂ j ≠ i, H⁺_j) ∩ S` for each `i`, and `⋂ i, H⁺_i = {q}`. -/
theorem exists_rotated_halfspaces
    {S : Finset (EuclideanSpace ℝ (Fin d))} {q : EuclideanSpace ℝ (Fin d)}
    (hgp : InGeneralPositionSet (insert q (S : Set (EuclideanSpace ℝ (Fin d)))))
    (hq : q ∉ S)
    {P : Fin (d + 1) → Finset (EuclideanSpace ℝ (Fin d))}
    (hsub : ∀ i, P i ⊆ S) (hne : ∀ i, (P i).Nonempty) (henc : Encloses P q) :
    ∃ H : Fin (d + 1) → ClosedHalfspace d q,
      (∀ i, BoundaryContainsPoints (H i) S) ∧
      (∀ i, (P i : Set _) ⊆ (⋂ j ≠ i, (H j).carrier) ∩ (S : Set _)) ∧
      (⋂ i, (H i).carrier) = {q} := by
  classical
  have hd : 1 ≤ d := by
    by_contra hlt
    have hd0 : d = 0 := by omega
    subst hd0
    rcases hne 0 with ⟨x, hx⟩
    exact hq (Subsingleton.elim x q ▸ hsub 0 hx)
  rcases encloses_iff.mp henc with ⟨henc_disj, henc_trans⟩
  choose s hs using fun i ↦ hne i
  have hsS : ∀ i, s i ∈ (S : Set _) := fun i ↦ Finset.mem_coe.mpr (hsub i (hs i))
  have hsinj : Function.Injective s := fun i j hij ↦ by
    by_contra hne_ij
    exact Finset.disjoint_left.mp (henc_disj hne_ij) (hs i) (hij ▸ hs j)
  obtain ⟨lam, hlam_pos, _, hlam_sum⟩ :=
    mem_convexHull_pos_weights_of_inGeneralPosition hgp hq hsS hsinj (henc_trans s hs)
  have hgp_sub : InGeneralPositionSet (insert q ((Finset.univ.biUnion P : Finset _) : Set _)) :=
    hgp.subset fun x hx ↦ by
      rcases Set.mem_insert_iff.mp hx with rfl | hx'
      · exact Set.mem_insert _ _
      · rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hx') with ⟨i, _, hxi⟩
        exact Set.mem_insert_of_mem q (Finset.mem_coe.mpr (hsub i hxi))
  have hq_sub : q ∉ Finset.univ.biUnion P := fun h ↦ by
    rcases Finset.mem_biUnion.mp h with ⟨i, _, hqi⟩; exact hq (hsub i hqi)
  obtain ⟨H_neg, _, _, hneg_open, _, _, hinter_opp⟩ :=
    exists_separating_halfspaces hgp_sub hq_sub hne henc
  let H₀ : Fin (d + 1) → ClosedHalfspace d q := fun i ↦ (H_neg i).opposite
  obtain ⟨_, μ₀, hμ₀_pos, hμ₀_sum⟩ :=
    iInter_carrier_eq_singleton_iff_exists_pos_linear_dep.mp hinter_opp
  have hInv₀ : RotationInv P s H₀ := by
    refine ⟨fun k x hx ↦ ?_, ⟨μ₀, hμ₀_pos, hμ₀_sum⟩, fun k ↦ ?_⟩
    · rcases Finset.mem_biUnion.mp hx with ⟨j, hj, hxj⟩
      exact ((ClosedHalfspace.mem_openCarrier_iff (H₀ k)).mp
        (hneg_open k j (Finset.mem_erase.mp hj).1.symm x hxj)).le
    · exact (ClosedHalfspace.mem_openCarrier_iff (H₀ k)).mp
        (hneg_open k (cycNext k) (cycNext_ne hd k).symm (s (cycNext k)) (hs (cycNext k)))
  have hstep_ind : ∀ r : ℕ, r ≤ d + 1 →
      ∃ H : Fin (d + 1) → ClosedHalfspace d q,
        (∀ i : Fin (d + 1), i.val < r → BoundaryContainsPoints (H i) S) ∧ RotationInv P s H := by
    intro r
    induction r with
    | zero => intro _; exact ⟨H₀, fun _ h ↦ (Nat.not_lt_zero _ h).elim, hInv₀⟩
    | succ r ih =>
      intro hr
      obtain ⟨H, hHbdy, hHinv⟩ := ih (Nat.le_of_succ_le hr)
      let kr : Fin (d + 1) := ⟨r, hr⟩
      obtain ⟨Hkr, hkr_bdy, hkr_inv⟩ :=
        rotationInv_rotate_one hd hgp hq hsub hs hsS hsinj hlam_pos hlam_sum hHinv kr
      refine ⟨Function.update H kr Hkr, fun i hi ↦ ?_, hkr_inv⟩
      by_cases hik : i = kr
      · subst hik; simpa using hkr_bdy
      · rw [Function.update_of_ne hik]
        have hne_val : i.val ≠ r := fun h ↦ hik (Fin.ext h)
        exact hHbdy i (by omega)
  obtain ⟨H_fin, hH_bdy, hH_inv⟩ := hstep_ind (d + 1) le_rfl
  refine ⟨H_fin, fun i ↦ hH_bdy i i.isLt, fun i x hx ↦ ?_,
    rotationInv_iInter_eq_singleton hd hgp hq hs hsS hsinj hlam_pos hlam_sum hH_inv⟩
  refine ⟨Set.mem_iInter.mpr fun j ↦ Set.mem_iInter.mpr fun hji ↦ ?_,
    Finset.mem_coe.mpr (hsub i (Finset.mem_coe.mp hx))⟩
  exact (ClosedHalfspace.mem_carrier_iff (H_fin j)).mpr (hH_inv.1 j x (Finset.mem_biUnion.mpr
    ⟨i, Finset.mem_erase.mpr ⟨Ne.symm hji, Finset.mem_univ i⟩, Finset.mem_coe.mp hx⟩))

/-- **Lemma 10 (`lem:simplex_enclosing`, `main.tex:258-264`)**: If `H⁺₀, …, H⁺_d` are closed
halfspaces through `q` with `⋂ i, H⁺_i = {q}`, and `q ∉ S`, then the sets
`S_i = (⋂ j ≠ i, H⁺_j) ∩ S` enclose `q`. -/
theorem encloses_of_iInter_halfspaces_eq_singleton
    {S : Finset (EuclideanSpace ℝ (Fin d))} {q : EuclideanSpace ℝ (Fin d)}
    (hq : q ∉ S) {H : Fin (d + 1) → ClosedHalfspace d q}
    [∀ i, DecidablePred (fun x ↦ ∀ j ≠ i, x ∈ (H j).carrier)]
    (hinter : (⋂ i, (H i).carrier) = {q}) :
    Encloses (fun i ↦ S.filter (fun x ↦ ∀ j ≠ i, x ∈ (H j).carrier)) q := by
  classical
  obtain ⟨_, μ, hμpos, hμsum⟩ :=
    iInter_carrier_eq_singleton_iff_exists_pos_linear_dep.mp hinter
  rw [encloses_iff]
  refine ⟨fun i k hik ↦ Finset.disjoint_left.mpr fun x hxi hxk ↦ ?_, fun p hp ↦ ?_⟩
  · have hxS : x ∈ S := (Finset.mem_filter.mp hxi).1
    have hxq : x ∈ ⋂ j, (H j).carrier := by
      rw [Set.mem_iInter]
      intro j
      by_cases hji : j = i
      · exact hji ▸ (Finset.mem_filter.mp hxk).2 i hik
      · exact (Finset.mem_filter.mp hxi).2 j hji
    rw [hinter, Set.mem_singleton_iff] at hxq
    exact hq (hxq ▸ hxS)
  · by_contra hnot
    have hcomp : IsCompact (convexHull ℝ (Set.range p)) :=
      (Set.finite_range p).isCompact_convexHull ℝ
    obtain ⟨f, u, hfuq, hfup⟩ :=
      geometric_hahn_banach_point_closed (convex_convexHull ℝ (Set.range p)) hcomp.isClosed hnot
    let g : EuclideanSpace ℝ (Fin d) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm f
    have hg_pos : ∀ i : Fin (d + 1), 0 < inner ℝ g (p i - q) := fun i ↦ by
      rw [InnerProductSpace.toDual_symm_apply, map_sub]
      have h1 := hfup (p i) (subset_convexHull ℝ _ ⟨i, rfl⟩)
      linarith
    have hgpH := halfspacesInGeneralPosition_of_iInter_eq_singleton hinter
    have hli0 : LinearIndependent ℝ (fun i : {i : Fin (d + 1) // i ≠ 0} ↦ (H i.1).normal) := by
      have hs : (Finset.univ.erase (0 : Fin (d + 1))).card ≤ d := by simp
      let e : {i : Fin (d + 1) // i ≠ 0} ↪ Finset.univ.erase (0 : Fin (d + 1)) :=
        ⟨fun i ↦ ⟨i.1, Finset.mem_erase.mpr ⟨i.2, Finset.mem_univ _⟩⟩,
          fun _ _ h ↦ Subtype.ext (congrArg (fun z : Finset.univ.erase (0 : Fin (d + 1)) ↦ z.1) h)⟩
      exact (halfspacesInGeneralPosition_iff.mp hgpH _ hs).comp e e.injective
    obtain ⟨c, hng_eq⟩ :=
      exists_sum_eq_of_linearIndependent_ne_zero (fun i ↦ (H i).normal) hli0 (-g)
    obtain ⟨k, _, hk_min⟩ :=
      Finset.exists_min_image (Finset.univ : Finset (Fin (d + 1))) (fun i ↦ c i / μ i)
        Finset.univ_nonempty
    let t : ℝ := c k / μ k
    have hng_shift : -g = ∑ j ∈ Finset.univ.erase k, (c j - t * μ j) • (H j).normal := by
      have h0 : t • (∑ j : Fin (d + 1), μ j • (H j).normal) = 0 := by rw [hμsum, smul_zero]
      have h1 : -g = ∑ j : Fin (d + 1), (c j - t * μ j) • (H j).normal := by
        calc
          -g = (∑ j, c j • (H j).normal) - t • (∑ j, μ j • (H j).normal) := by
            rw [hng_eq, h0, sub_zero]
          _ = ∑ j, (c j - t * μ j) • (H j).normal := by
            rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, sub_smul]
      rw [h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      have htk : c k - t * μ k = 0 := by dsimp [t]; field_simp [(hμpos k).ne']; ring
      rw [htk, zero_smul, zero_add]
    have hnonneg : 0 ≤ inner ℝ (-g) (p k - q) := by
      rw [hng_shift, sum_inner]
      refine Finset.sum_nonneg fun j hj ↦ ?_
      rw [inner_smul_left, RCLike.conj_to_real]
      have hcj : 0 ≤ c j - t * μ j := by
        have hle := mul_le_mul_of_nonneg_right (hk_min j (Finset.mem_univ j)) (hμpos j).le
        rw [div_mul_cancel₀ _ (hμpos j).ne'] at hle; linarith
      exact mul_nonneg hcj ((ClosedHalfspace.mem_carrier_iff (H j)).mp
        ((Finset.mem_filter.mp (hp k)).2 j (Finset.mem_erase.mp hj).1))
    rw [inner_neg_left] at hnonneg
    linarith [hg_pos k]

/-- **Lemma 5 (`lem:halfspaces_strong`, `main.tex:206-210`)**: For nonempty subsets
`S₀, …, S_d ⊆ S` with `q ∉ S` and `S ∪ {q}` in general position, `S₀, …, S_d` enclose `q` if and
only if there exist `d + 1` closed halfspaces `H'₀, …, H'_d` whose boundaries each contain `q` and
`d - 1` points of `S`, with `S_i ⊆ ⋂ j ≠ i, H'_j` for each `i` and `⋂ i, H'_i = {q}`. -/
theorem encloses_iff_exists_boundary_halfspaces
    {S : Finset (EuclideanSpace ℝ (Fin d))} {q : EuclideanSpace ℝ (Fin d)}
    (hgp : InGeneralPositionSet (insert q (S : Set (EuclideanSpace ℝ (Fin d)))))
    (hq : q ∉ S)
    {P : Fin (d + 1) → Finset (EuclideanSpace ℝ (Fin d))}
    (hsub : ∀ i, P i ⊆ S) (hne : ∀ i, (P i).Nonempty) :
    Encloses P q ↔
      ∃ H : Fin (d + 1) → ClosedHalfspace d q,
        (∀ i, BoundaryContainsPoints (H i) S) ∧
        (∀ i, (P i : Set _) ⊆ ⋂ j ≠ i, (H j).carrier) ∧
        (⋂ i, (H i).carrier) = {q} := by
  classical
  constructor
  · intro henc
    obtain ⟨H, hbdy, hinc, hinter⟩ := exists_rotated_halfspaces hgp hq hsub hne henc
    exact ⟨H, hbdy, fun i x hx ↦ (hinc i hx).1, hinter⟩
  · rintro ⟨H, _, hinc, hinter⟩
    have hbig := encloses_of_iInter_halfspaces_eq_singleton hq hinter
    refine hbig.mono fun i x hx ↦ Finset.mem_filter.mpr ⟨hsub i hx, fun j hji ↦ ?_⟩
    exact Set.mem_iInter.mp (Set.mem_iInter.mp (hinc i (Finset.mem_coe.mpr hx)) j) hji

end SeparatingAndRotation

end Papers.arxiv_2402_12371
