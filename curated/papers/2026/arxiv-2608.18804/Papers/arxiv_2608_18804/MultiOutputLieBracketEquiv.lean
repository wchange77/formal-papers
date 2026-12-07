module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu Haotian, Xinquan Shao, Liu Shuai,
   "Simple Verification and Implementation of Observer Error Dynamics Linearization: A Pascal's
   Triangle--Hessian Matrix Criterion", arXiv:2608.18804 (v1), https://arxiv.org/abs/2608.18804.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18804.MultiOutputLieBracket

import PaperLib.Geometry.Manifold.CommutingFrameRectification
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.VectorField

/-!
# Multi-Output Observer Lie-Bracket Involutivity Criterion

Establishes the multi-output observer-form equivalence between pairwise Lie-bracket commutativity of
`multiObserverTauVec ω v hv p i k` (`i : Fin ω`, `k : Fin v`) and `SatisfiesMultiPascalHessian` on
arbitrary open sets `Ω ⊆ ℝ^{ω v}`, using `VectorField.exists_commutingFrameRectification` for the
converse local FMS reconstruction.

## Main declarations

- `Papers.arxiv_2608_18804.thm_multiObserver_lieBracket_commute_iff_pascalHessian`: equivalence
  between pairwise commuting brackets `[τ_{i, k}, τ_{j, m}] = 0` on an open set `Ω ⊆ ℝ^{ω v}` and
  `SatisfiesMultiPascalHessian ω v hv p Ω`.

## Source correspondence

- `FMCF_arXiv.tex` Appendix B (`lem:straightening`, `thm:Lie_PH_equiv`) and Appendix C (`app3`,
  repaired at `FMCF_arXiv.tex:1128`).
-/

public section

namespace Papers.arxiv_2608_18804

open scoped Matrix Topology

private lemma fderiv_coordProj_multiObserverVectorField {ω v : ℕ} (hv : 0 < v)
    (p : Fin ω → (Fin (ω * v) → ℝ) → ℝ) (m : Fin (ω * v)) (x : Fin (ω * v) → ℝ) :
    fderiv ℝ (fun y : Fin (ω * v) → ℝ ↦ y m) x (multiObserverVectorField ω v hv p x) =
      multiObserverVectorField ω v hv p x m := by
  let proj := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (ω * v) ↦ ℝ) m
  have hp : (fun y : Fin (ω * v) → ℝ ↦ y m) = proj := rfl
  rw [hp, proj.fderiv]; rfl

private lemma fderiv_along_multiObsVF_iter {ω v m : ℕ} (hv : 0 < v)
    (hm : m + 1 < v) {F : (Fin ω → ℝ) → ℝ}
    (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F)
    (p : Fin ω → (Fin (ω * v) → ℝ) → ℝ) (x : Fin (ω * v) → ℝ) :
    fderiv ℝ (iterMultiTotalDeriv ω v m (fun w ↦ F (multiOutputProj ω v hv w))) x
      (multiObserverVectorField ω v hv p x) =
      iterMultiTotalDeriv ω v (m + 1) (fun w ↦ F (multiOutputProj ω v hv w)) x := by
  let g := iterMultiTotalDeriv ω v m (fun w ↦ F (multiOutputProj ω v hv w))
  have hvec : multiObserverVectorField ω v hv p x =
      ∑ idx : Fin (ω * v), multiObserverVectorField ω v hv p x idx • Pi.single idx 1 := by
    ext q; simp [Finset.sum_apply, Pi.single_apply]
  rw [hvec, map_sum]
  simp_rw [map_smul, smul_eq_mul, ← partialCoord_def]
  have hbij :
      (∑ idx : Fin (ω * v), multiObserverVectorField ω v hv p x idx * partialCoord idx g x) =
      ∑ b : Fin ω, ∑ r : Fin v,
        multiObserverVectorField ω v hv p x
          ⟨v * b.val + r.val, block_offset_lt b.isLt r.isLt⟩ *
        partialCoord ⟨v * b.val + r.val, block_offset_lt b.isLt r.isLt⟩ g x := by
    rw [← Fintype.sum_prod_type']
    refine Finset.sum_bij (fun idx _ ↦
      (⟨idx.val / v, (Nat.div_lt_iff_lt_mul hv).mpr idx.isLt⟩,
       ⟨idx.val % v, Nat.mod_lt _ hv⟩))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun idx₁ _ idx₂ _ h ↦ by
        ext
        have h1 : idx₁.val / v = idx₂.val / v := congrArg (fun q : Fin ω × Fin v ↦ q.1.val) h
        have h2 : idx₁.val % v = idx₂.val % v := congrArg (fun q : Fin ω × Fin v ↦ q.2.val) h
        have hdm1 : v * (idx₁.val / v) + idx₁.val % v = idx₁.val := Nat.div_add_mod idx₁.val v
        have hdm2 : v * (idx₂.val / v) + idx₂.val % v = idx₂.val := Nat.div_add_mod idx₂.val v
        rw [h1, h2] at hdm1; omega)
      (fun br _ ↦ ⟨⟨v * br.1.val + br.2.val, block_offset_lt br.1.isLt br.2.isLt⟩,
        Finset.mem_univ _, by
        ext
        · exact block_div_eq hv br.2.isLt
        · exact block_mod_eq br.1.val br.2.isLt⟩)
      (fun idx _ ↦ by
        have heq : (⟨v * (idx.val / v) + idx.val % v,
            block_offset_lt ((Nat.div_lt_iff_lt_mul hv).mpr idx.isLt) (Nat.mod_lt _ hv)⟩ :
            Fin (ω * v)) = idx := by
          ext; exact Nat.div_add_mod idx.val v
        simp [heq])
  rw [hbij, iterMultiTotalDeriv_succ, multiTotalDerivOp_def]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hv_eq : v - 1 + 1 = v := Nat.sub_add_cancel hv
  have hsplit_v :
      (∑ r : Fin v,
        multiObserverVectorField ω v hv p x
          ⟨v * b.val + r.val, block_offset_lt b.isLt r.isLt⟩ *
        partialCoord ⟨v * b.val + r.val, block_offset_lt b.isLt r.isLt⟩ g x) =
      (∑ l : Fin (v - 1),
        multiObserverVectorField ω v hv p x
          ⟨v * b.val + l.val, block_offset_lt b.isLt (by omega)⟩ *
        partialCoord ⟨v * b.val + l.val, block_offset_lt b.isLt (by omega)⟩ g x) +
      multiObserverVectorField ω v hv p x
        ⟨v * b.val + (v - 1), block_offset_lt b.isLt (Nat.sub_lt hv Nat.one_pos)⟩ *
      partialCoord ⟨v * b.val + (v - 1), block_offset_lt b.isLt (Nat.sub_lt hv Nat.one_pos)⟩
        g x := by
    rw [← Equiv.sum_comp (finCongr hv_eq), Fin.sum_univ_castSucc]
    simp [finCongr]
  rw [hsplit_v]
  have hlast_zero : partialCoord
      ⟨v * b.val + (v - 1), block_offset_lt b.isLt (Nat.sub_lt hv Nat.one_pos)⟩ g x = 0 := by
    dsimp only [g]
    rw [partialCoord_iterMultiTotalDeriv ω v hv m hF _ x,
      block_mod_eq b.val (Nat.sub_lt hv Nat.one_pos)]
    have hnle : ¬ v - 1 ≤ m := by omega
    simp [hnle]
  rw [hlast_zero, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [multiObserverVectorField_apply_lt hv p x _ (by
    rw [block_mod_eq b.val (by omega)]; omega)]

private lemma exists_shifted_multi_rectification {ω v : ℕ} (hv : 0 < v)
    {W : Set (Fin (ω * v) → ℝ)} (hW : IsOpen W) {x₀ : Fin (ω * v) → ℝ} (hx₀ : x₀ ∈ W)
    {p : Fin ω → (Fin (ω * v) → ℝ) → ℝ}
    (hp : ∀ a, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (p a))
    (hComm : ∀ (i j : Fin ω) (k m : Fin v), ∀ x ∈ W,
      VectorField.lieBracket ℝ
        (multiObserverTauVec ω v hv p i k.val)
        (multiObserverTauVec ω v hv p j m.val) x = 0) :
    ∃ φ : OpenPartialHomeomorph (Fin (ω * v) → ℝ) (Fin (ω * v) → ℝ),
      x₀ ∈ φ.source ∧
      φ.source ⊆ W ∧
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ φ.source ∧
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ.symm φ.target ∧
      (∀ (i : Fin ω) (k : Fin v), ∀ x ∈ φ.source,
        fderiv ℝ φ x (multiObserverTauVec ω v hv p i k.val x) =
          Pi.single ⟨v * i.val + k.val, block_offset_lt i.isLt k.isLt⟩ 1) ∧
      (∀ a : Fin ω, ∀ x ∈ φ.source,
        φ x ⟨v * a.val + (v - 1), block_offset_lt a.isLt (Nat.sub_lt hv Nat.one_pos)⟩ =
          x ⟨v * a.val, block_start_lt hv a.isLt⟩) := by
  let τ' : Fin (ω * v) → (Fin (ω * v) → ℝ) → (Fin (ω * v) → ℝ) := fun q x ↦
    multiObserverTauVec ω v hv p
      ⟨q.val / v, (Nat.div_lt_iff_lt_mul hv).mpr q.isLt⟩ (q.val % v) x
  obtain ⟨φ₀, hx₀_φ₀, hφ₀_sub, hφ₀, hφ₀_symm, hrect₀⟩ :=
    VectorField.exists_commutingFrameRectification hW hx₀
      (fun q ↦ (contDiff_multiObserverTauVec hv hp _ _).contDiffOn)
      (fun x _ ↦ linearIndependent_multiObserverTauVec_fin hv hp x)
      (fun q₁ q₂ x hx ↦ hComm
        ⟨q₁.val / v, (Nat.div_lt_iff_lt_mul hv).mpr q₁.isLt⟩
        ⟨q₂.val / v, (Nat.div_lt_iff_lt_mul hv).mpr q₂.isLt⟩
        ⟨q₁.val % v, Nat.mod_lt _ hv⟩ ⟨q₂.val % v, Nat.mod_lt _ hv⟩ x hx)
  let first : Fin ω → Fin (ω * v) := fun a ↦ ⟨v * a.val, block_start_lt hv a.isLt⟩
  let last : Fin ω → Fin (ω * v) :=
    fun a ↦ ⟨v * a.val + (v - 1), block_offset_lt a.isLt (Nat.sub_lt hv Nat.one_pos)⟩
  obtain ⟨r₀, hr₀, hball₀⟩ :=
    Metric.nhds_basis_ball.mem_iff.mp (φ₀.open_target.mem_nhds (φ₀.map_source hx₀_φ₀))
  have hshift_eq : ∀ (a : Fin ω) (s : Fin (ω * v) → ℝ), s ∈ Metric.ball (φ₀ x₀) r₀ →
      φ₀.symm s (first a) - s (last a) = x₀ (first a) - φ₀ x₀ (last a) := by
    intro a s hs
    let g : (Fin (ω * v) → ℝ) → ℝ := fun w ↦ φ₀.symm w (first a) - w (last a)
    have hg_diff : ∀ w ∈ Metric.ball (φ₀ x₀) r₀,
        DifferentiableWithinAt ℝ g (Metric.ball (φ₀ x₀) r₀) w := by
      intro w hw
      have h1 :=
        (hφ₀_symm.contDiffAt (φ₀.open_target.mem_nhds (hball₀ hw))).differentiableAt (by simp)
      have hp1 : DifferentiableAt ℝ (fun z : Fin (ω * v) → ℝ ↦ z (first a)) (φ₀.symm w) :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (ω * v) ↦ ℝ)
          (first a)).differentiableAt
      have hp2 : DifferentiableAt ℝ (fun z : Fin (ω * v) → ℝ ↦ z (last a)) w :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (ω * v) ↦ ℝ)
          (last a)).differentiableAt
      exact ((hp1.comp w h1).sub hp2).differentiableWithinAt
    have hg_deriv0 : ∀ w ∈ Metric.ball (φ₀ x₀) r₀,
        fderivWithin ℝ g (Metric.ball (φ₀ x₀) r₀) w = 0 := by
      intro w hw
      rw [fderivWithin_eq_fderiv (Metric.isOpen_ball.uniqueDiffWithinAt hw)
        ((hg_diff w hw).differentiableAt (Metric.isOpen_ball.mem_nhds hw))]
      ext u
      have hu_sum : u = ∑ q : Fin (ω * v), u q • Pi.single q (1 : ℝ) := by
        ext m; simp [Finset.sum_apply, Pi.single_apply]
      rw [hu_sum, map_sum, zero_apply]
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      rw [map_smul, smul_eq_mul]
      suffices hdir : fderiv ℝ g w (Pi.single q (1 : ℝ)) = 0 by rw [hdir, mul_zero]
      have hw_tgt : w ∈ φ₀.target := hball₀ hw
      have hx_src : φ₀.symm w ∈ φ₀.source := φ₀.map_target hw_tgt
      have h1 := (hφ₀_symm.contDiffAt (φ₀.open_target.mem_nhds hw_tgt)).differentiableAt (by simp)
      have hp1 : DifferentiableAt ℝ (fun z : Fin (ω * v) → ℝ ↦ z (first a)) (φ₀.symm w) :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (ω * v) ↦ ℝ)
          (first a)).differentiableAt
      have hp1' : DifferentiableAt ℝ (fun y : Fin (ω * v) → ℝ ↦ φ₀.symm y (first a)) w :=
        hp1.comp w h1
      have hp2 : DifferentiableAt ℝ (fun z : Fin (ω * v) → ℝ ↦ z (last a)) w :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (ω * v) ↦ ℝ)
          (last a)).differentiableAt
      dsimp [g]
      rw [fderiv_fun_sub hp1' hp2, sub_apply]
      let i : Fin ω := ⟨q.val / v, (Nat.div_lt_iff_lt_mul hv).mpr q.isLt⟩
      let k : Fin v := ⟨q.val % v, Nat.mod_lt _ hv⟩
      have ht1 : fderiv ℝ (fun z : Fin (ω * v) → ℝ ↦ φ₀.symm z (first a)) w
          (Pi.single q (1 : ℝ)) =
          multiObserverTauVec ω v hv p i k.val (φ₀.symm w) (first a) := by
        let projF := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (ω * v) ↦ ℝ) (first a)
        have hc := (projF.hasFDerivAt.comp w h1.hasFDerivAt).fderiv
        change (fderiv ℝ (projF ∘ φ₀.symm) w (Pi.single q (1 : ℝ))) = _
        rw [hc, ContinuousLinearMap.comp_apply]
        change (fderiv ℝ φ₀.symm w (Pi.single q (1 : ℝ))) (first a) = _
        have hsymm_w := openPartialHomeomorph_fderiv_symm_left hφ₀ hφ₀_symm hx_src
          (τ' q (φ₀.symm w))
        rw [φ₀.right_inv hw_tgt, hrect₀ q (φ₀.symm w) hx_src] at hsymm_w
        rw [hsymm_w]
      have ht2 : fderiv ℝ (fun z : Fin (ω * v) → ℝ ↦ z (last a)) w (Pi.single q (1 : ℝ)) =
          if q = last a then 1 else 0 := by rw [← partialCoord_def, partialCoord_coordProj]
      rw [ht1, ht2]
      by_cases hql : q = last a
      · have hia : i = a := by
          ext; dsimp [i]; rw [hql]; exact block_div_eq hv (Nat.sub_lt hv Nat.one_pos)
        have hkv : k.val = v - 1 := by
          dsimp [k]; rw [hql]; exact block_mod_eq a.val (Nat.sub_lt hv Nat.one_pos)
        have hdiag := (multiObserverTauVec_triangular hv hp i k.val k.isLt (φ₀.symm w)).1 a
        have hidx : (⟨v * a.val + (v - 1 - k.val),
            block_offset_lt a.isLt (by omega)⟩ : Fin (ω * v)) = first a := by
          ext; dsimp [first]; omega
        rw [hidx] at hdiag
        rw [hdiag]; simp only [hql, hia.symm, ↓reduceIte, sub_self]
      · have hk_or_i : k.val < v - 1 ∨ i ≠ a := by
          by_cases hkv : k.val = v - 1
          · right; intro hia; apply hql; ext
            have hdm := Nat.div_add_mod q.val v
            dsimp [i, k] at hia hkv
            dsimp [last]; rw [← hia, ← hkv, hdm]
          · left; have := k.isLt; omega
        simp only [hql, ↓reduceIte, sub_zero]
        rcases hk_or_i with hk_lt | hne_i
        · have hidx : first a = ⟨v * a.val + 0, block_offset_lt a.isLt hv⟩ := by
            ext; dsimp [first]
          rw [hidx]
          exact (multiObserverTauVec_triangular hv hp i k.val k.isLt (φ₀.symm w)).2 a ⟨0, hv⟩
            (by dsimp; omega)
        · by_cases hkv : k.val = v - 1
          · have hidx : first a = ⟨v * a.val + (v - 1 - k.val),
                block_offset_lt a.isLt (by omega)⟩ := by
              ext; dsimp [first]; omega
            rw [hidx, (multiObserverTauVec_triangular hv hp i k.val k.isLt (φ₀.symm w)).1 a]
            simp [hne_i.symm]
          · have hidx : first a = ⟨v * a.val + 0, block_offset_lt a.isLt hv⟩ := by
              ext; dsimp [first]
            rw [hidx]
            exact (multiObserverTauVec_triangular hv hp i k.val k.isLt (φ₀.symm w)).2 a ⟨0, hv⟩
              (by dsimp; have := k.isLt; omega)
    have hconst := (convex_ball (φ₀ x₀) r₀).is_const_of_fderivWithin_eq_zero hg_diff hg_deriv0
      (Metric.mem_ball_self hr₀) hs
    have h0 : g (φ₀ x₀) = x₀ (first a) - φ₀ x₀ (last a) := by
      dsimp [g]; rw [φ₀.left_inv hx₀_φ₀]
    exact hconst.symm.trans h0
  let shiftVec : Fin (ω * v) → ℝ := fun q ↦
    if q.val % v + 1 = v then
      let a : Fin ω := ⟨q.val / v, (Nat.div_lt_iff_lt_mul hv).mpr q.isLt⟩
      x₀ (first a) - φ₀ x₀ (last a)
    else 0
  let T : (Fin (ω * v) → ℝ) ≃ₜ (Fin (ω * v) → ℝ) := Homeomorph.addRight shiftVec
  let V₁ : Set (Fin (ω * v) → ℝ) := φ₀.source ∩ φ₀ ⁻¹' Metric.ball (φ₀ x₀) r₀
  have hV₁_open : IsOpen V₁ :=
    φ₀.continuousOn_toFun.isOpen_inter_preimage φ₀.open_source Metric.isOpen_ball
  let φ : OpenPartialHomeomorph (Fin (ω * v) → ℝ) (Fin (ω * v) → ℝ) :=
    (φ₀.restrOpen V₁ hV₁_open).transHomeomorph T
  refine ⟨φ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [φ, V₁, hx₀_φ₀, hr₀]
  · intro x hx; exact hφ₀_sub hx.1
  · have hsub : φ.source ⊆ φ₀.source := fun x hx ↦ hx.1
    exact (hφ₀.mono hsub).add contDiffOn_const
  · intro s hs
    have hs1 : T.symm s ∈ (φ₀.restrOpen V₁ hV₁_open).target := hs
    have htrans : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w : Fin (ω * v) → ℝ ↦ T.symm w) s :=
      contDiffAt_id.sub contDiffAt_const
    exact ((hφ₀_symm.contDiffAt (φ₀.open_target.mem_nhds hs1.1)).comp s htrans).contDiffWithinAt
  · intro i k x hx
    have hx₀' : x ∈ φ₀.source := hx.1
    have hev : (φ : (Fin (ω * v) → ℝ) → (Fin (ω * v) → ℝ)) =ᶠ[𝓝 x] fun y ↦ φ₀ y + shiftVec := by
      filter_upwards [φ.open_source.mem_nhds hx] with _ _; rfl
    rw [hev.fderiv_eq]
    have hdiff0 := (hφ₀.contDiffAt (φ₀.open_source.mem_nhds hx₀')).differentiableAt (by simp)
    rw [fderiv_fun_add hdiff0 (differentiableAt_const _), fderiv_const_apply, add_zero]
    let q : Fin (ω * v) := ⟨v * i.val + k.val, block_offset_lt i.isLt k.isLt⟩
    have hτq : τ' q x = multiObserverTauVec ω v hv p i k.val x := by
      dsimp [τ']
      have hi_eq : (⟨q.val / v, (Nat.div_lt_iff_lt_mul hv).mpr q.isLt⟩ : Fin ω) = i :=
        Fin.ext (block_div_eq hv k.isLt)
      have hk_eq : q.val % v = k.val := block_mod_eq i.val k.isLt
      rw [hi_eq, hk_eq]
    rw [← hτq]
    exact hrect₀ q x hx₀'
  · intro a x hx
    have hx_ball : φ₀ x ∈ Metric.ball (φ₀ x₀) r₀ := hx.2.2
    have hsh := hshift_eq a (φ₀ x) hx_ball
    rw [φ₀.left_inv hx.1] at hsh
    change (φ₀ x + shiftVec : Fin (ω * v) → ℝ) (last a) = x (first a)
    have hmod_last : (last a).val % v + 1 = v := by
      dsimp [last]; rw [block_mod_eq a.val (Nat.sub_lt hv Nat.one_pos)]; omega
    have hdiv_last : (⟨(last a).val / v,
        (Nat.div_lt_iff_lt_mul hv).mpr (last a).isLt⟩ : Fin ω) = a := by
      ext; dsimp [last]; exact block_div_eq hv (Nat.sub_lt hv Nat.one_pos)
    have hshift_a : shiftVec (last a) = x₀ (first a) - φ₀ x₀ (last a) := by
      dsimp only [shiftVec]
      simp only [hmod_last, ↓reduceIte, hdiv_last]
    rw [Pi.add_apply, hshift_a]
    linarith

private lemma exists_rectified_multi_output_injection {ω v : ℕ} (hv : 0 < v)
    {p : Fin ω → (Fin (ω * v) → ℝ) → ℝ}
    (hp : ∀ a, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (p a))
    {φ : OpenPartialHomeomorph (Fin (ω * v) → ℝ) (Fin (ω * v) → ℝ)}
    (hφ : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ φ.source)
    (hφ_symm : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ.symm φ.target)
    {x₀ : Fin (ω * v) → ℝ} (hx₀ : x₀ ∈ φ.source)
    (hrect : ∀ (i : Fin ω) (k : Fin v), ∀ x ∈ φ.source,
      fderiv ℝ φ x (multiObserverTauVec ω v hv p i k.val x) =
        Pi.single ⟨v * i.val + k.val, block_offset_lt i.isLt k.isLt⟩ 1) :
    ∃ (r₁ : ℝ) (B : Fin ω → Fin v → (Fin ω → ℝ) → ℝ),
      0 < r₁ ∧
      Metric.ball (φ x₀) r₁ ⊆ φ.target ∧
      (∀ a r, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (B a r)) ∧
      ∀ (b : Fin ω) (r : Fin v) (s : Fin (ω * v) → ℝ), s ∈ Metric.ball (φ x₀) (r₁ / 4) →
        (fderiv ℝ φ (φ.symm s) (multiObserverVectorField ω v hv p (φ.symm s)))
          ⟨v * b.val + r.val, block_offset_lt b.isLt r.isLt⟩ =
          (if hr0 : r.val = 0 then 0
            else s ⟨v * b.val + (r.val - 1), block_offset_lt b.isLt (by omega)⟩) +
            B b r (fun i ↦ s ⟨v * i.val + (v - 1),
              block_offset_lt i.isLt (Nat.sub_lt hv Nat.one_pos)⟩) := by
  classical
  let last : Fin ω → Fin (ω * v) :=
    fun a ↦ ⟨v * a.val + (v - 1), block_offset_lt a.isLt (Nat.sub_lt hv Nat.one_pos)⟩
  obtain ⟨r₁, hr₁, hball₁⟩ :=
    Metric.nhds_basis_ball.mem_iff.mp (φ.open_target.mem_nhds (φ.map_source hx₀))
  let a : (Fin (ω * v) → ℝ) → (Fin (ω * v) → ℝ) := fun s ↦
    fderiv ℝ φ (φ.symm s) (multiObserverVectorField ω v hv p (φ.symm s))
  have ha_smooth : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a φ.target := by
    intro s hs
    have hs_src : φ.symm s ∈ φ.source := φ.map_target hs
    have h1 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ φ) (φ.symm s) :=
      (hφ.contDiffAt (φ.open_source.mem_nhds hs_src)).fderiv_right (by simp)
    have h2 := hφ_symm.contDiffAt (φ.open_target.mem_nhds hs)
    have h3 := (contDiff_multiObserverVectorField hv hp).contDiffAt (x := φ.symm s)
    exact ((h1.comp s h2).clm_apply (h3.comp s h2)).contDiffWithinAt
  have hfp_push : ∀ x ∈ φ.source,
      fderiv ℝ φ x (multiObserverVectorField ω v hv p x) = a (φ x) := by
    intro x hx; dsimp [a]; rw [φ.left_inv hx]
  have ha_deriv : ∀ (i : Fin ω) (k : ℕ) (hk1 : k + 1 < v) (s : Fin (ω * v) → ℝ),
      s ∈ φ.target →
      fderiv ℝ a s (Pi.single ⟨v * i.val + k, block_offset_lt i.isLt (by omega)⟩ (1 : ℝ)) =
        Pi.single ⟨v * i.val + (k + 1), block_offset_lt i.isLt hk1⟩ 1 := by
    intro i k hk1 s hs
    have hx_src : φ.symm s ∈ φ.source := φ.map_target hs
    have h1 := hrect i ⟨k + 1, hk1⟩ (φ.symm s) hx_src
    rw [← h1, multiObserverTauVec_succ,
      fderiv_lieBracket_of_pushforward hφ hφ_symm hx_src
        contDiffAt_const
        (by rw [φ.right_inv hs]; exact ha_smooth.contDiffAt (φ.open_target.mem_nhds hs))
        (fun y hy ↦ hrect i ⟨k, by omega⟩ y hy) hfp_push]
    rw [φ.right_inv hs, VectorField.lieBracket_eq]; dsimp only
    rw [fderiv_const_apply]; simp
  let y₀ : Fin ω → ℝ := fun i ↦ φ x₀ (last i)
  let emb : (Fin ω → ℝ) → (Fin (ω * v) → ℝ) := fun y m ↦
    if m.val % v + 1 = v then y ⟨m.val / v, (Nat.div_lt_iff_lt_mul hv).mpr m.isLt⟩ else φ x₀ m
  have hemb_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) emb := by
    refine contDiff_pi' fun m ↦ ?_; dsimp only [emb]; split_ifs
    · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin ω ↦ ℝ) _).contDiff
    · exact contDiff_const
  have hemb_ball : ∀ y ∈ Metric.ball y₀ r₁, emb y ∈ Metric.ball (φ x₀) r₁ := by
    intro y hy
    rw [Metric.mem_ball, dist_pi_lt_iff hr₁]; intro m; dsimp only [emb]
    split_ifs with hm
    · let i : Fin ω := ⟨m.val / v, (Nat.div_lt_iff_lt_mul hv).mpr m.isLt⟩
      have hm_eq : m = last i := by
        ext; dsimp [last, i]; have hdm := Nat.div_add_mod m.val v; omega
      have hy₀_eq : φ x₀ m = y₀ i := by dsimp [y₀]; rw [hm_eq]
      rw [hy₀_eq]
      exact (dist_le_pi_dist y y₀ i).trans_lt (Metric.mem_ball.mp hy)
    · simpa using hr₁
  have hB_exists : ∀ (br : Fin ω × Fin v), ∃ Bbr : (Fin ω → ℝ) → ℝ,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Bbr ∧
      ∀ s ∈ Metric.ball (φ x₀) (r₁ / 4),
        a s ⟨v * br.1.val + br.2.val, block_offset_lt br.1.isLt br.2.isLt⟩ =
          (if br.2.val = 0 then 0
            else s ⟨v * br.1.val + (br.2.val - 1), block_offset_lt br.1.isLt (by omega)⟩) +
            Bbr (fun i ↦ s (last i)) := by
    intro ⟨b, r⟩
    let j : Fin (ω * v) := ⟨v * b.val + r.val, block_offset_lt b.isLt r.isLt⟩
    let hj : (Fin (ω * v) → ℝ) → ℝ := fun s ↦
      a s j - (if hr0 : r.val = 0 then 0
        else s ⟨v * b.val + (r.val - 1), block_offset_lt b.isLt (by omega)⟩)
    have h_hj_smooth : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) hj φ.target := by
      refine ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (ω * v) ↦ ℝ)
        j).contDiff.comp_contDiffOn ha_smooth).sub ?_
      split_ifs with hr0
      · exact contDiffOn_const
      · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (ω * v) ↦ ℝ)
          ⟨v * b.val + (r.val - 1), block_offset_lt b.isLt (by omega)⟩).contDiff.contDiffOn
    have h_hj_indep : ∀ s ∈ Metric.ball (φ x₀) r₁,
        hj s = hj (fun m ↦ if m.val % v + 1 = v then s m else φ x₀ m) := by
      intro s hs
      let sb : Fin (ω * v) → ℝ := fun m ↦ if m.val % v + 1 = v then s m else φ x₀ m
      have hsb_ball : sb ∈ Metric.ball (φ x₀) r₁ := by
        rw [Metric.mem_ball, dist_pi_lt_iff hr₁]; intro m; dsimp [sb]
        split_ifs
        · exact (dist_le_pi_dist s (φ x₀) m).trans_lt (Metric.mem_ball.mp hs)
        · simp [hr₁]
      let γ : ℝ → Fin (ω * v) → ℝ := fun t ↦ sb + t • (s - sb)
      let ψ : ℝ → ℝ := fun t ↦ hj (γ t)
      have hγ_ball : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Metric.ball (φ x₀) r₁ := fun t ht ↦ by
        simpa [γ] using (convex_ball (φ x₀) r₁).add_smul_sub_mem hsb_ball hs ht
      have hderiv_ψ : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ψ 0 t := by
        intro t ht
        have hline : HasDerivAt γ (s - sb) t := by
          simpa [γ] using ((hasDerivAt_id t).smul_const (s - sb)).const_add sb
        have hhj_at :=
          (h_hj_smooth.contDiffAt (φ.open_target.mem_nhds (hball₁ (hγ_ball t ht)))).differentiableAt
            (by simp)
        have hd := hhj_at.hasFDerivAt.comp_hasDerivAt t hline
        have hsum : s - sb = ∑ q : Fin (ω * v), (s q - sb q) • Pi.single q (1 : ℝ) := by
          ext m; simp [Finset.sum_apply, Pi.single_apply]
        have hval0 : fderiv ℝ hj (γ t) (s - sb) = 0 := by
          rw [hsum, map_sum]; refine Finset.sum_eq_zero fun q _ ↦ ?_
          rw [map_smul, smul_eq_mul]
          by_cases hql : q.val % v + 1 = v
          · simp [sb, hql]
          · have hk1 : q.val % v + 1 < v := by have := Nat.mod_lt q.val hv; omega
            let i : Fin ω := ⟨q.val / v, (Nat.div_lt_iff_lt_mul hv).mpr q.isLt⟩
            let k := q.val % v
            have hq_eq : q = ⟨v * i.val + k, block_offset_lt i.isLt (Nat.mod_lt _ hv)⟩ := by
              ext; exact (Nat.div_add_mod q.val v).symm
            have hγt_tgt := hball₁ (hγ_ball t ht)
            have ha_at :=
              (ha_smooth.contDiffAt (φ.open_target.mem_nhds hγt_tgt)).differentiableAt (by simp)
            have hpj : DifferentiableAt ℝ (fun w : Fin (ω * v) → ℝ ↦ w j) (a (γ t)) :=
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (ω * v) ↦ ℝ) j).differentiableAt
            have hpja : DifferentiableAt ℝ (fun w : Fin (ω * v) → ℝ ↦ a w j) (γ t) :=
              hpj.comp (γ t) ha_at
            have hdir_a : fderiv ℝ (fun w ↦ a w j) (γ t) (Pi.single q (1 : ℝ)) =
                if b = i ∧ r.val = k + 1 then 1 else 0 := by
              have hc := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (ω * v) ↦ ℝ)
                j).hasFDerivAt.comp (γ t) ha_at.hasFDerivAt).fderiv
              change (fderiv ℝ ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (ω * v) ↦ ℝ)
                j) ∘ a) (γ t)) (Pi.single q (1 : ℝ)) = _
              rw [hc, ContinuousLinearMap.comp_apply]
              change (fderiv ℝ a (γ t) (Pi.single q (1 : ℝ))) j = _
              rw [hq_eq, ha_deriv i k hk1 (γ t) hγt_tgt]; simp only [Pi.single_apply]
              by_cases hcond : b = i ∧ r.val = k + 1
              · have heq : j = ⟨v * i.val + (k + 1), block_offset_lt i.isLt hk1⟩ := by
                  ext; dsimp [j]; rw [hcond.1, hcond.2]
                simp [hcond, heq]
              · have hne : j ≠ ⟨v * i.val + (k + 1), block_offset_lt i.isLt hk1⟩ := by
                  intro h; apply hcond
                  have hv1 := congrArg (· / v) (congrArg Fin.val h)
                  have hv2 := congrArg (· % v) (congrArg Fin.val h)
                  dsimp [j] at hv1 hv2
                  rw [block_div_eq hv r.isLt, block_div_eq hv hk1] at hv1
                  rw [block_mod_eq b.val r.isLt, block_mod_eq i.val hk1] at hv2
                  exact ⟨Fin.ext hv1, hv2⟩
                simp [hcond, hne]
            have hdir_hj : fderiv ℝ hj (γ t) (Pi.single q (1 : ℝ)) = 0 := by
              dsimp [hj]; split_ifs with hr0
              · rw [fderiv_fun_sub hpja (differentiableAt_const _),
                  sub_apply, fderiv_const_apply, zero_apply, sub_zero, hdir_a]
                have hnot : ¬ (b = i ∧ r.val = k + 1) := by omega
                simp [hnot]
              · have hpjm1 : DifferentiableAt ℝ
                    (fun w : Fin (ω * v) → ℝ ↦ w ⟨v * b.val + (r.val - 1),
                      block_offset_lt b.isLt (by omega)⟩) (γ t) :=
                  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (ω * v) ↦ ℝ)
                    ⟨v * b.val + (r.val - 1), block_offset_lt b.isLt (by omega)⟩).differentiableAt
                rw [fderiv_fun_sub hpja hpjm1, sub_apply, hdir_a]
                have hpv : fderiv ℝ (fun w : Fin (ω * v) → ℝ ↦ w ⟨v * b.val + (r.val - 1),
                      block_offset_lt b.isLt (by omega)⟩) (γ t) (Pi.single q (1 : ℝ)) =
                    if b = i ∧ r.val = k + 1 then 1 else 0 := by
                  rw [← partialCoord_def, partialCoord_coordProj]
                  by_cases hcond : b = i ∧ r.val = k + 1
                  · have heq : q = ⟨v * b.val + (r.val - 1),
                        block_offset_lt b.isLt (by omega)⟩ :=
                      Fin.ext (by
                        have hdm := Nat.div_add_mod q.val v
                        have hi_eq : q.val / v = b.val := by
                          change i.val = b.val; rw [hcond.1]
                        dsimp; rw [← hdm, hi_eq]; dsimp [k] at hcond; omega)
                    simp [hcond, heq]
                  · have hne : q ≠ ⟨v * b.val + (r.val - 1),
                        block_offset_lt b.isLt (by omega)⟩ := by
                      intro h; apply hcond
                      have hv1 := congrArg (· / v) (congrArg Fin.val h)
                      have hv2 := congrArg (· % v) (congrArg Fin.val h)
                      dsimp at hv1 hv2
                      rw [hq_eq] at hv1 hv2; dsimp at hv1 hv2
                      rw [block_div_eq hv (Nat.mod_lt _ hv),
                        block_div_eq hv (by omega : r.val - 1 < v)] at hv1
                      rw [block_mod_eq i.val (Nat.mod_lt _ hv),
                        block_mod_eq b.val (by omega : r.val - 1 < v)] at hv2
                      exact ⟨Fin.ext hv1.symm, by omega⟩
                    simp [hcond, hne]
                rw [hpv, sub_self]
            rw [hdir_hj, mul_zero]
        rwa [hval0] at hd
      have hconst := (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
        (fun t ht ↦ (hderiv_ψ t ht).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by
          rw [fderivWithin_eq_fderiv
            (uniqueDiffOn_Icc zero_lt_one t ht) (hderiv_ψ t ht).differentiableAt]
          ext; simp [(hderiv_ψ t ht).deriv])
        (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
      have h0 : ψ 0 = hj sb := by simp [ψ, γ]
      have h1 : ψ 1 = hj s := by simp [ψ, γ]
      rw [← h1, ← hconst, h0]
    let g_y : (Fin ω → ℝ) → ℝ := fun y ↦ hj (emb y)
    have hg_y_smooth : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g_y (Metric.ball y₀ r₁) :=
      (h_hj_smooth.mono hball₁).comp hemb_smooth.contDiffOn hemb_ball
    obtain ⟨Bbr, hBbr_smooth, hBbr_eq⟩ := exists_smooth_extension_from_ball y₀ hr₁ hg_y_smooth
    refine ⟨Bbr, hBbr_smooth, fun s hs ↦ ?_⟩
    have hs_ball : s ∈ Metric.ball (φ x₀) r₁ :=
      Metric.mem_ball.mpr (by have := Metric.mem_ball.mp hs; linarith)
    let ys : Fin ω → ℝ := fun i ↦ s (last i)
    have hys_ball : ys ∈ Metric.ball y₀ (r₁ / 4) := by
      rw [Metric.mem_ball, dist_pi_lt_iff (by positivity)]
      intro i
      exact (dist_le_pi_dist s (φ x₀) (last i)).trans_lt (Metric.mem_ball.mp hs)
    have hemb_ys : emb ys = fun m ↦ if m.val % v + 1 = v then s m else φ x₀ m := by
      ext m; dsimp only [emb, ys]
      split_ifs with hm
      · let i : Fin ω := ⟨m.val / v, (Nat.div_lt_iff_lt_mul hv).mpr m.isLt⟩
        have hm_eq : m = last i := by
          ext; dsimp [last, i]; have hdm := Nat.div_add_mod m.val v; omega
        rw [← hm_eq]
      · rfl
    have hBbr_val : Bbr ys = hj s := by
      rw [hBbr_eq ys hys_ball]
      dsimp only [g_y]
      rw [hemb_ys, ← h_hj_indep s hs_ball]
    rw [hBbr_val]; dsimp [hj]; ring
  choose B hB_smooth ha_eq using hB_exists
  exact ⟨r₁, fun b r ↦ B (b, r), hr₁, hball₁, fun b r ↦ hB_smooth (b, r),
    fun b r s hs ↦ ha_eq (b, r) s hs⟩

private lemma exists_multi_fms_decomposition_of_commuting {ω v : ℕ} (hv : 0 < v)
    {W : Set (Fin (ω * v) → ℝ)} (hW : IsOpen W) {x₀ : Fin (ω * v) → ℝ} (hx₀ : x₀ ∈ W)
    {p : Fin ω → (Fin (ω * v) → ℝ) → ℝ}
    (hp : ∀ a, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (p a))
    (hComm : ∀ (i j : Fin ω) (k m : Fin v), ∀ x ∈ W,
      VectorField.lieBracket ℝ
        (multiObserverTauVec ω v hv p i k.val)
        (multiObserverTauVec ω v hv p j m.val) x = 0) :
    ∃ (U₀ : Set (Fin (ω * v) → ℝ)) (B : Fin ω → Fin v → (Fin ω → ℝ) → ℝ),
      IsOpen U₀ ∧
      x₀ ∈ U₀ ∧
      U₀ ⊆ W ∧
      (∀ a r, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (B a r)) ∧
      ∀ a, ∀ x ∈ U₀, p a x = ∑ r : Fin v,
        iterMultiTotalDeriv ω v r.val (fun y ↦ B a r (multiOutputProj ω v hv y)) x := by
  obtain ⟨φ, hx₀_φ, hφ_sub, hφ, hφ_symm, hrect, hφ_last⟩ :=
    exists_shifted_multi_rectification hv hW hx₀ hp hComm
  obtain ⟨r₁, B, hr₁, _, hB, ha_eq⟩ :=
    exists_rectified_multi_output_injection hv hp hφ hφ_symm hx₀_φ hrect
  let last : Fin ω → Fin (ω * v) :=
    fun a ↦ ⟨v * a.val + (v - 1), block_offset_lt a.isLt (Nat.sub_lt hv Nat.one_pos)⟩
  let U₀ : Set (Fin (ω * v) → ℝ) := φ.source ∩ φ ⁻¹' Metric.ball (φ x₀) (r₁ / 4)
  have hU₀_open : IsOpen U₀ :=
    φ.continuousOn_toFun.isOpen_inter_preimage φ.open_source Metric.isOpen_ball
  have hx₀_U₀ : x₀ ∈ U₀ := ⟨hx₀_φ, Metric.mem_ball_self (by positivity)⟩
  have hfp_push : ∀ (x : Fin (ω * v) → ℝ) (hx : x ∈ φ.source),
      fderiv ℝ φ x (multiObserverVectorField ω v hv p x) =
        fderiv ℝ φ (φ.symm (φ x)) (multiObserverVectorField ω v hv p (φ.symm (φ x))) := by
    intro x hx; rw [φ.left_inv hx]
  have hproj_last : ∀ x ∈ φ.source,
      (fun i : Fin ω ↦ φ x (last i)) = multiOutputProj ω v hv x := by
    intro x hx; ext i
    rw [hφ_last i x hx, multiOutputProj_apply]
  have hback : ∀ (m : ℕ) (hm : m < v) (a : Fin ω) (x : Fin (ω * v) → ℝ), x ∈ U₀ →
      x ⟨v * a.val + m, block_offset_lt a.isLt hm⟩ =
        φ x ⟨v * a.val + (v - 1 - m), block_offset_lt a.isLt (by omega)⟩ +
        ∑ r ∈ (Finset.Ico (v - m) v).attach,
          iterMultiTotalDeriv ω v (r.val - (v - m))
            (fun y ↦ B a ⟨r.val, (Finset.mem_Ico.mp r.property).2⟩
              (multiOutputProj ω v hv y)) x := by
    intro m; induction m with
    | zero =>
      intro _ a x hx
      have hsum0 : ∑ r ∈ (Finset.Ico (v - 0) v).attach,
          iterMultiTotalDeriv ω v (r.val - (v - 0))
            (fun y ↦ B a ⟨r.val, (Finset.mem_Ico.mp r.property).2⟩
              (multiOutputProj ω v hv y)) x = 0 := by
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        have hr := Finset.mem_Ico.mp r.property
        omega
      have hidx0 : (⟨v * a.val + 0, block_offset_lt a.isLt hv⟩ : Fin (ω * v)) =
          ⟨v * a.val, block_start_lt hv a.isLt⟩ := by ext; simp
      have hidx1 : (⟨v * a.val + (v - 1 - 0), block_offset_lt a.isLt (by omega)⟩ : Fin (ω * v)) =
          ⟨v * a.val + (v - 1), block_offset_lt a.isLt (Nat.sub_lt hv Nat.one_pos)⟩ := by
        ext; simp
      rw [hidx0, hidx1, hsum0, add_zero]
      exact (hφ_last a x hx.1).symm
    | succ m ih =>
      intro hm1 a x hx
      have hm : m < v := by omega
      have hev : (fun y : Fin (ω * v) → ℝ ↦ y ⟨v * a.val + m, block_offset_lt a.isLt hm⟩) =ᶠ[𝓝 x]
          fun y ↦ φ y ⟨v * a.val + (v - 1 - m), block_offset_lt a.isLt (by omega)⟩ +
            ∑ r ∈ (Finset.Ico (v - m) v).attach,
              iterMultiTotalDeriv ω v (r.val - (v - m))
                (fun z ↦ B a ⟨r.val, (Finset.mem_Ico.mp r.property).2⟩
                  (multiOutputProj ω v hv z)) y := by
        filter_upwards [hU₀_open.mem_nhds hx] with y hy; exact ih hm a y hy
      have hd_eq := congrArg
        (fun L : (Fin (ω * v) → ℝ) →L[ℝ] ℝ ↦ L (multiObserverVectorField ω v hv p x))
        (hev.fderiv_eq (𝕜 := ℝ))
      rw [fderiv_coordProj_multiObserverVectorField hv p
          ⟨v * a.val + m, block_offset_lt a.isLt hm⟩ x,
        multiObserverVectorField_apply_lt hv p x _ (by
          rw [block_mod_eq a.val hm]; exact hm1)] at hd_eq
      have hidx_next : (⟨(⟨v * a.val + m, block_offset_lt a.isLt hm⟩ : Fin (ω * v)).val + 1,
          block_offset_lt a.isLt hm1⟩ : Fin (ω * v)) =
          ⟨v * a.val + (m + 1), block_offset_lt a.isLt hm1⟩ := by
        ext; dsimp; omega
      rw [hidx_next] at hd_eq
      let k' : Fin v := ⟨v - 1 - m, by omega⟩
      let q' : Fin (ω * v) := ⟨v * a.val + k'.val, block_offset_lt a.isLt k'.isLt⟩
      have hk'_pos : 0 < k'.val := by dsimp [k']; omega
      have hφ_diff := (hφ.contDiffAt (φ.open_source.mem_nhds hx.1)).differentiableAt (by simp)
      have hpk' : DifferentiableAt ℝ (fun w : Fin (ω * v) → ℝ ↦ w q') (φ x) :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (ω * v) ↦ ℝ) q').differentiableAt
      have hφk'_diff : DifferentiableAt ℝ (fun y : Fin (ω * v) → ℝ ↦ φ y q') x :=
        hpk'.comp x hφ_diff
      have hterm_diff : ∀ r ∈ (Finset.Ico (v - m) v).attach, DifferentiableAt ℝ
          (iterMultiTotalDeriv ω v (r.val - (v - m))
            (fun z ↦ B a ⟨r.val, (Finset.mem_Ico.mp r.property).2⟩
              (multiOutputProj ω v hv z))) x := fun r _ ↦
        ((contDiff_infty_iff_fderiv.mp (contDiff_iterMultiTotalDeriv ω v (r.val - (v - m))
          ((hB _ _).comp (contDiff_multiOutputProj ω v hv)))).1 x)
      rw [fderiv_fun_add hφk'_diff (DifferentiableAt.fun_sum hterm_diff), add_apply] at hd_eq
      have hφ_k' : fderiv ℝ (fun y ↦ φ y q') x (multiObserverVectorField ω v hv p x) =
          φ x ⟨v * a.val + (v - 1 - (m + 1)), block_offset_lt a.isLt (by omega)⟩ +
            B a k' (multiOutputProj ω v hv x) := by
        let projK := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (ω * v) ↦ ℝ) q'
        have hc := (projK.hasFDerivAt.comp x hφ_diff.hasFDerivAt).fderiv
        change (fderiv ℝ (projK ∘ φ) x (multiObserverVectorField ω v hv p x)) = _
        rw [hc, ContinuousLinearMap.comp_apply]
        change (fderiv ℝ φ x (multiObserverVectorField ω v hv p x)) q' = _
        rw [hfp_push x hx.1, ha_eq a k' (φ x) hx.2,
          dite_eq_right_iff.mpr fun h0 ↦ absurd h0 (Nat.ne_of_gt hk'_pos), hproj_last x hx.1]
        have hidx : (⟨v * a.val + (k'.val - 1), block_offset_lt a.isLt (by omega)⟩ :
            Fin (ω * v)) = ⟨v * a.val + (v - 1 - (m + 1)), block_offset_lt a.isLt (by omega)⟩ := by
          ext; dsimp [k']; omega
        rw [hidx]
      have hsum_deriv : fderiv ℝ (fun y ↦ ∑ r ∈ (Finset.Ico (v - m) v).attach,
            iterMultiTotalDeriv ω v (r.val - (v - m))
              (fun z ↦ B a ⟨r.val, (Finset.mem_Ico.mp r.property).2⟩
                (multiOutputProj ω v hv z)) y) x
            (multiObserverVectorField ω v hv p x) =
          ∑ r ∈ (Finset.Ico (v - m) v).attach,
            iterMultiTotalDeriv ω v (r.val - (v - (m + 1)))
              (fun z ↦ B a ⟨r.val, (Finset.mem_Ico.mp r.property).2⟩
                (multiOutputProj ω v hv z)) x := by
        rw [fderiv_fun_sum hterm_diff, sum_apply]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hr_b := Finset.mem_Ico.mp r.property
        rw [fderiv_along_multiObsVF_iter hv (by omega) (hB _ _) p x]
        have hsub : r.val - (v - m) + 1 = r.val - (v - (m + 1)) := by omega
        simp [hsub]
      rw [hφ_k', hsum_deriv] at hd_eq; rw [hd_eq, add_assoc]; congr 1
      let k'sub : {r // r ∈ Finset.Ico (v - (m + 1)) v} :=
        ⟨v - 1 - m, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩
      rw [← Finset.add_sum_erase _
        (fun r : {r // r ∈ Finset.Ico (v - (m + 1)) v} ↦
          iterMultiTotalDeriv ω v (r.val - (v - (m + 1)))
            (fun z ↦ B a ⟨r.val, (Finset.mem_Ico.mp r.property).2⟩
              (multiOutputProj ω v hv z)) x)
        (Finset.mem_attach _ k'sub)]
      congr 1
      · have hsub0 : k'sub.val - (v - (m + 1)) = 0 := by dsimp [k'sub]; omega
        rw [hsub0, iterMultiTotalDeriv_zero]
      · refine Finset.sum_bij
          (fun r _ ↦ (⟨r.val, Finset.mem_Ico.mpr ⟨by
            have := (Finset.mem_Ico.mp r.property).1; omega,
            (Finset.mem_Ico.mp r.property).2⟩⟩ : {r // r ∈ Finset.Ico (v - (m + 1)) v}))
          (fun r _ ↦ Finset.mem_erase.mpr ⟨fun h ↦ by
            have hval := congrArg Subtype.val h; have := (Finset.mem_Ico.mp r.property).1
            dsimp [k'sub] at hval; omega, Finset.mem_attach _ _⟩)
          (fun _ _ _ _ h ↦ Subtype.ext
            (congrArg (Subtype.val : {r // r ∈ Finset.Ico (v - (m + 1)) v} → ℕ) h))
          (fun r hr ↦ ⟨⟨r.val, Finset.mem_Ico.mpr ⟨by
            have hne := (Finset.mem_erase.mp hr).1; have := (Finset.mem_Ico.mp r.property).1
            have : r.val ≠ v - 1 - m := fun h ↦ hne (Subtype.ext h); omega,
            (Finset.mem_Ico.mp r.property).2⟩⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩)
          (fun _ _ ↦ rfl)
  refine ⟨U₀, B, hU₀_open, hx₀_U₀, fun x hx ↦ hφ_sub hx.1, hB, fun a x hx ↦ ?_⟩
  have hev_last : (fun y : Fin (ω * v) → ℝ ↦ y (last a)) =ᶠ[𝓝 x]
      fun y ↦ φ y ⟨v * a.val + 0, block_offset_lt a.isLt hv⟩ +
        ∑ r ∈ (Finset.Ico 1 v).attach,
          iterMultiTotalDeriv ω v (r.val - 1)
            (fun z ↦ B a ⟨r.val, (Finset.mem_Ico.mp r.property).2⟩
              (multiOutputProj ω v hv z)) y := by
    filter_upwards [hU₀_open.mem_nhds hx] with y hy
    change y ⟨v * a.val + (v - 1), block_offset_lt a.isLt (Nat.sub_lt hv Nat.one_pos)⟩ = _
    rw [hback (v - 1) (Nat.sub_lt hv Nat.one_pos) a y hy]
    congr 1
    · exact congrArg (φ y) (Fin.ext (by simp))
    · refine Finset.sum_bij
        (fun r _ ↦ (⟨r.val, Finset.mem_Ico.mpr ⟨by
          have := (Finset.mem_Ico.mp r.property).1; omega,
          (Finset.mem_Ico.mp r.property).2⟩⟩ : {r // r ∈ Finset.Ico 1 v}))
        (fun _ _ ↦ Finset.mem_attach _ _)
        (fun _ _ _ _ h ↦ Subtype.ext (congrArg (Subtype.val : {r // r ∈ Finset.Ico 1 v} → ℕ) h))
        (fun r _ ↦ ⟨⟨r.val, Finset.mem_Ico.mpr ⟨by
          have := (Finset.mem_Ico.mp r.property).1; omega,
          (Finset.mem_Ico.mp r.property).2⟩⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩)
        (fun r _ ↦ by
          have := (Finset.mem_Ico.mp r.property).1
          have hsub : r.val - (v - (v - 1)) = r.val - 1 := by omega
          simp [hsub])
  have hd_last := congrArg
    (fun L : (Fin (ω * v) → ℝ) →L[ℝ] ℝ ↦ L (multiObserverVectorField ω v hv p x))
    (hev_last.fderiv_eq (𝕜 := ℝ))
  rw [fderiv_coordProj_multiObserverVectorField hv p (last a) x,
    multiObserverVectorField_apply_last hv p x a] at hd_last
  let first_a : Fin (ω * v) := ⟨v * a.val + 0, block_offset_lt a.isLt hv⟩
  have hφ_diff := (hφ.contDiffAt (φ.open_source.mem_nhds hx.1)).differentiableAt (by simp)
  have hpf : DifferentiableAt ℝ (fun w : Fin (ω * v) → ℝ ↦ w first_a) (φ x) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (ω * v) ↦ ℝ) first_a).differentiableAt
  have hφf_diff : DifferentiableAt ℝ (fun y : Fin (ω * v) → ℝ ↦ φ y first_a) x :=
    hpf.comp x hφ_diff
  have hterm_diff : ∀ r ∈ (Finset.Ico 1 v).attach, DifferentiableAt ℝ
      (iterMultiTotalDeriv ω v (r.val - 1)
        (fun z ↦ B a ⟨r.val, (Finset.mem_Ico.mp r.property).2⟩
          (multiOutputProj ω v hv z))) x := fun r _ ↦
    ((contDiff_infty_iff_fderiv.mp (contDiff_iterMultiTotalDeriv ω v (r.val - 1)
      ((hB _ _).comp (contDiff_multiOutputProj ω v hv)))).1 x)
  rw [fderiv_fun_add hφf_diff (DifferentiableAt.fun_sum hterm_diff), add_apply] at hd_last
  have hφ_first :
      fderiv ℝ (fun y ↦ φ y first_a) x (multiObserverVectorField ω v hv p x) =
        B a ⟨0, hv⟩ (multiOutputProj ω v hv x) := by
    let projF := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (ω * v) ↦ ℝ) first_a
    have hc := (projF.hasFDerivAt.comp x hφ_diff.hasFDerivAt).fderiv
    change (fderiv ℝ (projF ∘ φ) x (multiObserverVectorField ω v hv p x)) = _
    rw [hc, ContinuousLinearMap.comp_apply]
    change (fderiv ℝ φ x (multiObserverVectorField ω v hv p x)) first_a = _
    rw [hfp_push x hx.1, ha_eq a ⟨0, hv⟩ (φ x) hx.2,
      dite_eq_left_iff.mpr fun hne ↦ absurd rfl hne, zero_add, hproj_last x hx.1]
  have hsum_deriv : fderiv ℝ (fun y ↦ ∑ r ∈ (Finset.Ico 1 v).attach,
        iterMultiTotalDeriv ω v (r.val - 1)
          (fun z ↦ B a ⟨r.val, (Finset.mem_Ico.mp r.property).2⟩
            (multiOutputProj ω v hv z)) y) x
        (multiObserverVectorField ω v hv p x) =
      ∑ r ∈ (Finset.Ico 1 v).attach,
        iterMultiTotalDeriv ω v r.val
          (fun z ↦ B a ⟨r.val, (Finset.mem_Ico.mp r.property).2⟩
            (multiOutputProj ω v hv z)) x := by
    rw [fderiv_fun_sum hterm_diff, sum_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hr_b := Finset.mem_Ico.mp r.property
    rw [fderiv_along_multiObsVF_iter hv (by omega) (hB _ _) p x]
    have hsub : r.val - 1 + 1 = r.val := by omega
    simp [hsub]
  rw [hφ_first, hsum_deriv] at hd_last
  rw [hd_last, ← Finset.add_sum_erase Finset.univ
    (fun r : Fin v ↦ iterMultiTotalDeriv ω v r.val
      (fun y ↦ B a r (multiOutputProj ω v hv y)) x)
    (Finset.mem_univ ⟨0, hv⟩), iterMultiTotalDeriv_zero]
  congr 1
  refine Finset.sum_bij
    (fun r _ ↦ (⟨r.val, (Finset.mem_Ico.mp r.property).2⟩ : Fin v))
    (fun r _ ↦ Finset.mem_erase.mpr ⟨fun h ↦ by
      have hval := congrArg Fin.val h; have := (Finset.mem_Ico.mp r.property).1
      dsimp at hval; omega, Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ Subtype.ext (congrArg (Fin.val : Fin v → ℕ) h))
    (fun r hr ↦ ⟨⟨r.val, Finset.mem_Ico.mpr ⟨by
      have hne := (Finset.mem_erase.mp hr).1; have : r.val ≠ 0 := fun h0 ↦ hne (Fin.ext h0); omega,
      r.isLt⟩⟩, Finset.mem_attach _ _, Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)

/-- **Multi-Output Observer Lie-Bracket Involutivity Equivalence (`thm:Lie_PH_equiv` / `app3`)**:
on any open region `Ω ⊆ ℝ^{ω v}` (`0 < v`), smooth functions `p : Fin ω → ℝ^{ω v} → ℝ` satisfy
the multi-output Pascal--Hessian condition (`SatisfiesMultiPascalHessian ω v hv p Ω`) if and only
if the recursive Lie-bracket vector fields `multiObserverTauVec ω v hv p i k` (`i : Fin ω`,
`k : Fin v`) commute pairwise on `Ω`. -/
theorem thm_multiObserver_lieBracket_commute_iff_pascalHessian (ω v : ℕ) (hv : 0 < v)
    {Ω : Set (Fin (ω * v) → ℝ)} (hΩ_open : IsOpen Ω)
    {p : Fin ω → (Fin (ω * v) → ℝ) → ℝ}
    (hp : ∀ a, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (p a) Ω) :
    (∀ (i j : Fin ω) (k m : Fin v), ∀ x ∈ Ω,
      VectorField.lieBracket ℝ
        (multiObserverTauVec ω v hv p i k.val)
        (multiObserverTauVec ω v hv p j m.val) x = 0) ↔
    SatisfiesMultiPascalHessian ω v hv p Ω := by
  constructor
  · intro hComm
    rw [satisfiesMultiPascalHessian_def]
    intro a₀ x₀ hx₀ i j
    obtain ⟨ρ, hρ, hball_Ω⟩ := Metric.nhds_basis_ball.mem_iff.mp (hΩ_open.mem_nhds hx₀)
    choose p_ext hp_ext_smooth hp_ext_eq using fun a : Fin ω ↦
      exists_smooth_extension_from_ball x₀ hρ ((hp a).mono hball_Ω)
    have hp_nhds : ∀ a : Fin ω, p a =ᶠ[𝓝 x₀] p_ext a := by
      intro a
      filter_upwards
        [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity : 0 < ρ / 4))]
        with y hy
      exact (hp_ext_eq a y hy).symm
    have hComm_ext : ∀ (a b : Fin ω) (k m : Fin v), ∀ x ∈ Metric.ball x₀ (ρ / 4),
        VectorField.lieBracket ℝ
          (multiObserverTauVec ω v hv p_ext a k.val)
          (multiObserverTauVec ω v hv p_ext b m.val) x = 0 := by
      intro a b k m x hx
      have hp_x : ∀ c : Fin ω, p c =ᶠ[𝓝 x] p_ext c := fun c ↦ by
        filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
        exact (hp_ext_eq c y hy).symm
      have hev_a := multiObserverTauVec_congr_eventuallyEq hv hp_x a k.val
      have hev_b := multiObserverTauVec_congr_eventuallyEq hv hp_x b m.val
      rw [← hev_a.lieBracket_vectorField_eq hev_b]
      exact hComm a b k m x (hball_Ω (Metric.mem_ball.mpr
        (by have := Metric.mem_ball.mp hx; linarith)))
    obtain ⟨U₀, B, hU₀_open, hx₀_U₀, _, hB, hp_ext_sum⟩ :=
      exists_multi_fms_decomposition_of_commuting hv Metric.isOpen_ball
        (Metric.mem_ball_self (by positivity : 0 < ρ / 4)) hp_ext_smooth hComm_ext
    let g : Fin ω → (Fin (ω * v) → ℝ) → ℝ := fun a x ↦
      ∑ r : Fin v, iterMultiTotalDeriv ω v r.val
        (fun y ↦ B a r (multiOutputProj ω v hv y)) x
    have hg_fms : IsFullyMeasuredMultiOutput ω v hv g U₀ := by
      rw [isFullyMeasuredMultiOutput_def]
      exact ⟨B, fun a r ↦ (hB a r).contDiffOn, fun _ _ _ ↦ rfl⟩
    have hg_PH := satisfiesMultiPascalHessian_of_fms ω v hv hg_fms hU₀_open
    have hsec : ∀ u w : Fin (ω * v),
        secondPartialCoord u w (p a₀) x₀ = secondPartialCoord u w (g a₀) x₀ := by
      intro u w
      obtain ⟨V, hV_eq, hV_open, hxV⟩ := eventually_nhds_iff.mp (hp_nhds a₀)
      have hev_w : partialCoord w (p a₀) =ᶠ[𝓝 x₀] partialCoord w (g a₀) := by
        filter_upwards [(hV_open.inter hU₀_open).mem_nhds ⟨hxV, hx₀_U₀⟩] with y hy
        have hev_y : p a₀ =ᶠ[𝓝 y] g a₀ :=
          Filter.eventuallyEq_of_mem ((hV_open.inter hU₀_open).mem_nhds hy) fun z hz ↦
            (hV_eq z hz.1).trans (hp_ext_sum a₀ z hz.2)
        rw [partialCoord_def, partialCoord_def, hev_y.fderiv_eq]
      rw [secondPartialCoord_def, secondPartialCoord_def, partialCoord_def, partialCoord_def,
        hev_w.fderiv_eq]
    rw [satisfiesMultiPascalHessian_def] at hg_PH
    have hg_ij := hg_PH a₀ x₀ hx₀_U₀ i j
    dsimp only at hg_ij ⊢
    split_ifs at hg_ij ⊢ with h
    · rw [hsec i j, hsec _ _, hg_ij]
    · rw [hsec i j, hg_ij]
  · intro hPH i j k m x₀ hx₀
    obtain ⟨ρ, hρ, hball_Ω⟩ := Metric.nhds_basis_ball.mem_iff.mp (hΩ_open.mem_nhds hx₀)
    choose p_ext hp_ext_smooth hp_ext_eq using fun a : Fin ω ↦
      exists_smooth_extension_from_ball x₀ hρ ((hp a).mono hball_Ω)
    have hp_nhds : ∀ a : Fin ω, p a =ᶠ[𝓝 x₀] p_ext a := by
      intro a
      filter_upwards
        [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity : 0 < ρ / 4))]
        with y hy
      exact (hp_ext_eq a y hy).symm
    have hPH_ext : SatisfiesMultiPascalHessian ω v hv p_ext (Metric.ball x₀ (ρ / 4)) := by
      rw [satisfiesMultiPascalHessian_def] at hPH ⊢
      intro a x hx u w
      have hsec : ∀ α β : Fin (ω * v),
          secondPartialCoord α β (p_ext a) x = secondPartialCoord α β (p a) x := by
        intro α β
        have hev_β : partialCoord β (p_ext a) =ᶠ[𝓝 x] partialCoord β (p a) := by
          filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
          have hev_y : p_ext a =ᶠ[𝓝 y] p a :=
            Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hy)
              fun z hz ↦ hp_ext_eq a z hz
          rw [partialCoord_def, partialCoord_def, hev_y.fderiv_eq]
        rw [secondPartialCoord_def, secondPartialCoord_def, partialCoord_def, partialCoord_def,
          hev_β.fderiv_eq]
      have hx_Ω : x ∈ Ω := hball_Ω (Metric.mem_ball.mpr
        (by have := Metric.mem_ball.mp hx; linarith))
      have h1 := hPH a x hx_Ω u w
      dsimp only at h1 ⊢
      split_ifs at h1 ⊢ with h
      · rw [hsec u w, hsec _ _, h1]
      · rw [hsec u w, h1]
    obtain ⟨B, hB_on, hp_ext_sum⟩ :=
      exists_local_multi_fms_decomposition_of_pascalHessian ω v hv (by positivity : 0 < ρ / 4)
        hp_ext_smooth hPH_ext
    let y₀ : Fin ω → ℝ := multiOutputProj ω v hv x₀
    choose B_ext hB_ext_smooth hB_ext_eq using fun ar : Fin ω × Fin v ↦
      exists_smooth_extension_from_ball y₀ (by positivity : 0 < ρ / 4) (hB_on ar.1 ar.2)
    have hball_sum : ∀ a : Fin ω, ∀ x ∈ Metric.ball x₀ (ρ / 16),
        p_ext a x = ∑ r : Fin v, iterMultiTotalDeriv ω v r.val
          (fun w ↦ B_ext (a, r) (multiOutputProj ω v hv w)) x := by
      intro a x hx
      have hx4 : x ∈ Metric.ball x₀ (ρ / 4) :=
        Metric.mem_ball.mpr (by have := Metric.mem_ball.mp hx; linarith)
      rw [hp_ext_sum a x hx4]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hpre : multiOutputProj ω v hv ⁻¹' Metric.ball y₀ ((ρ / 4) / 4) ∈ 𝓝 x := by
        refine (contDiff_multiOutputProj ω v hv).continuous.continuousAt.preimage_mem_nhds
          (Metric.isOpen_ball.mem_nhds ?_)
        rw [Metric.mem_ball, dist_pi_lt_iff (by positivity)]
        intro q
        dsimp [y₀]
        rw [multiOutputProj_apply, multiOutputProj_apply]
        have hlt : dist (x ⟨v * q.val, block_start_lt hv q.isLt⟩)
            (x₀ ⟨v * q.val, block_start_lt hv q.isLt⟩) < ρ / 16 :=
          (dist_le_pi_dist x x₀ _).trans_lt (Metric.mem_ball.mp hx)
        linarith
      have hev_b : (fun w ↦ B a r (multiOutputProj ω v hv w)) =ᶠ[𝓝 x]
          fun w ↦ B_ext (a, r) (multiOutputProj ω v hv w) := by
        filter_upwards [hpre] with w hw
        exact (hB_ext_eq (a, r) (multiOutputProj ω v hv w) hw).symm
      exact (iterMultiTotalDeriv_congr_eventuallyEq r.val hev_b).self_of_nhds
    have hComm_ext := lieBracket_multiObserverTauVec_eq_zero_of_fms_on_open hv Metric.isOpen_ball
      (fun a r ↦ hB_ext_smooth (a, r)) hball_sum i j k m x₀
      (Metric.mem_ball_self (by positivity : 0 < ρ / 16))
    have hev_i := multiObserverTauVec_congr_eventuallyEq hv hp_nhds i k.val
    have hev_j := multiObserverTauVec_congr_eventuallyEq hv hp_nhds j m.val
    rw [hev_i.lieBracket_vectorField_eq hev_j]
    exact hComm_ext

end Papers.arxiv_2608_18804
