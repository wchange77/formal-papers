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

public import Papers.arxiv_2608_18804.MultiOutputMain
public import Mathlib.Topology.OpenPartialHomeomorph.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Topology.Homeomorph.Defs

/-!
# Multi-Output Observer Canonical Form Transformation (Appendix C)

Formalizes Appendix C (`app3`) of `arXiv:2608.18804v1`, constructing the block-wise coordinate
diffeomorphism `z = Ψ'(x)` and its explicit inverse `x = (Ψ')⁻¹(z)` from multi-output observer
form (`fms:mo`) into the Kronecker-structured multi-output Observer Canonical Form
`ż = (I_ω ⊗ A_0) z + α((I_ω ⊗ C_0) z)`, `y = (I_ω ⊗ C_0) z`:

- `multiObserverVectorField`, `multiObserverVectorField_apply_lt`,
  `multiObserverVectorField_apply_last`: multi-output observer-form vector field `f_p(x)`.
- `multiFmsToOcfCoord`, `multiFmsToOcfInvCoord`, `multiFmsToOcfHomeomorph`,
  `exists_multiFmsToOcfLocalHomeomorph`: block-wise FMS-to-OCF coordinate transformation
  `z = Ψ'(x)`, global `Homeomorph`, and local `OpenPartialHomeomorph` inverse.
- `multiFmsToOcf_transform`, `thm_multiPascalHessian_ocf_transform`: pushforward of
  `multiObserverVectorField` into Kronecker OCF and output readout `y = (I_ω ⊗ C_0) z`.

## Source correspondence

- `FMCF_arXiv.tex` §4 (`fms:mo`) and Appendix C (`app3`).
-/

public section

namespace Papers.arxiv_2608_18804

open scoped Matrix Topology

private theorem contDiff_coord_proj {n : ℕ} (i : Fin n) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : Fin n → ℝ ↦ x i) :=
  contDiff_pi.mp contDiff_id i

/-- Multi-output observer-form vector field `f_p(x)` on `ℝ^{ω v}` (`fms:mo`): within each block
`a < ω`, `ẋ_{v a + ℓ} = x_{v a + ℓ + 1}` for `0 ≤ ℓ < v - 1` and `ẋ_{v a + v - 1} = p_a(x)`. -/
def multiObserverVectorField (ω v : ℕ) (hv : 0 < v)
    (p : Fin ω → (Fin (ω * v) → ℝ) → ℝ) (x : Fin (ω * v) → ℝ) : Fin (ω * v) → ℝ :=
  fun i ↦
    if h : i.val % v + 1 < v then
      x ⟨i.val + 1, by
        have hdm := Nat.div_add_mod i.val v
        have hadiv : i.val / v < ω := (Nat.div_lt_iff_lt_mul hv).mpr i.isLt
        calc i.val + 1
            = v * (i.val / v) + (i.val % v + 1) := by omega
          _ < v * (i.val / v) + v := by omega
          _ = v * (i.val / v + 1) := by ring
          _ ≤ v * ω := Nat.mul_le_mul_left v hadiv
          _ = ω * v := Nat.mul_comm v ω⟩
    else
      p ⟨i.val / v, (Nat.div_lt_iff_lt_mul hv).mpr i.isLt⟩ x

theorem multiObserverVectorField_apply_lt {ω v : ℕ} (hv : 0 < v)
    (p : Fin ω → (Fin (ω * v) → ℝ) → ℝ) (x : Fin (ω * v) → ℝ)
    (i : Fin (ω * v)) (hi : i.val % v + 1 < v) :
    multiObserverVectorField ω v hv p x i =
      x ⟨i.val + 1, by
        have hdm := Nat.div_add_mod i.val v
        have hadiv : i.val / v < ω := (Nat.div_lt_iff_lt_mul hv).mpr i.isLt
        calc i.val + 1
            = v * (i.val / v) + (i.val % v + 1) := by omega
          _ < v * (i.val / v) + v := by omega
          _ = v * (i.val / v + 1) := by ring
          _ ≤ v * ω := Nat.mul_le_mul_left v hadiv
          _ = ω * v := Nat.mul_comm v ω⟩ := by
  unfold multiObserverVectorField
  simp [hi]

theorem multiObserverVectorField_apply_last {ω v : ℕ} (hv : 0 < v)
    (p : Fin ω → (Fin (ω * v) → ℝ) → ℝ) (x : Fin (ω * v) → ℝ) (a : Fin ω) :
    multiObserverVectorField ω v hv p x
      ⟨v * a.val + (v - 1), by
        calc v * a.val + (v - 1)
            < v * a.val + v := by omega
          _ = v * (a.val + 1) := by ring
          _ ≤ v * ω := Nat.mul_le_mul_left v a.isLt
          _ = ω * v := Nat.mul_comm v ω⟩ = p a x := by
  unfold multiObserverVectorField
  have hmod : (v * a.val + (v - 1)) % v = v - 1 :=
    block_mod_eq a.val (Nat.sub_lt hv Nat.one_pos)
  have hdiv : (v * a.val + (v - 1)) / v = a.val :=
    block_div_eq hv (Nat.sub_lt hv Nat.one_pos)
  have hnot : ¬ ((v * a.val + (v - 1)) % v + 1 < v) := by omega
  simp only [hnot, ↓reduceDIte]
  congr 1
  ext
  exact hdiv

/-- Block-wise coordinate transformation `z = Ψ'(x)` from multi-output observer coordinates `x` to
multi-output Observer Canonical Form coordinates `z ∈ ℝ^{ω v}` (`app3`). -/
noncomputable def multiFmsToOcfCoord (ω v : ℕ) (hv : 0 < v)
    (B : Fin ω → Fin v → (Fin ω → ℝ) → ℝ) (x : Fin (ω * v) → ℝ)
    (i : Fin (ω * v)) : ℝ :=
  let a : Fin ω := ⟨i.val / v, (Nat.div_lt_iff_lt_mul hv).mpr i.isLt⟩
  let k := i.val % v
  if hk : k + 1 = v then
    x ⟨v * a.val, by
      calc v * a.val
          < v * (a.val + 1) := Nat.lt_add_of_pos_right hv
        _ ≤ v * ω := Nat.mul_le_mul_left v a.isLt
        _ = ω * v := Nat.mul_comm v ω⟩
  else
    x ⟨v * a.val + (v - 1 - k), by
      have hk_lt : k < v := Nat.mod_lt _ hv
      calc v * a.val + (v - 1 - k)
          < v * a.val + v := by omega
        _ = v * (a.val + 1) := by ring
        _ ≤ v * ω := Nat.mul_le_mul_left v a.isLt
        _ = ω * v := Nat.mul_comm v ω⟩ -
      ∑ r ∈ (Finset.Ico (k + 1) v).attach,
        iterMultiTotalDeriv ω v (r.val - (k + 1))
          (fun w ↦ B a ⟨r.val, (Finset.mem_Ico.mp r.property).2⟩
            (multiOutputProj ω v hv w)) x

theorem multiFmsToOcfCoord_blockLast {ω v : ℕ} (hv : 0 < v)
    (B : Fin ω → Fin v → (Fin ω → ℝ) → ℝ) (x : Fin (ω * v) → ℝ) (a : Fin ω) :
    multiFmsToOcfCoord ω v hv B x
      ⟨v * a.val + (v - 1), by
        calc v * a.val + (v - 1)
            < v * a.val + v := by omega
          _ = v * (a.val + 1) := by ring
          _ ≤ v * ω := Nat.mul_le_mul_left v a.isLt
          _ = ω * v := Nat.mul_comm v ω⟩ =
      multiOutputProj ω v hv x a := by
  unfold multiFmsToOcfCoord
  have hmod : (v * a.val + (v - 1)) % v = v - 1 :=
    block_mod_eq a.val (Nat.sub_lt hv Nat.one_pos)
  have hdiv : (v * a.val + (v - 1)) / v = a.val :=
    block_div_eq hv (Nat.sub_lt hv Nat.one_pos)
  have hk : (v * a.val + (v - 1)) % v + 1 = v := by omega
  simp only [hk, ↓reduceDIte, multiOutputProj_apply]
  congr 1
  ext
  simp [hdiv]

theorem multiFmsToOcfCoord_blockLt {ω v : ℕ} (hv : 0 < v)
    (B : Fin ω → Fin v → (Fin ω → ℝ) → ℝ) (x : Fin (ω * v) → ℝ)
    (a : Fin ω) (k : ℕ) (hk : k + 1 < v) :
    multiFmsToOcfCoord ω v hv B x
      ⟨v * a.val + k, by
        calc v * a.val + k
            < v * a.val + v := by omega
          _ = v * (a.val + 1) := by ring
          _ ≤ v * ω := Nat.mul_le_mul_left v a.isLt
          _ = ω * v := Nat.mul_comm v ω⟩ =
      x ⟨v * a.val + (v - 1 - k), by
        calc v * a.val + (v - 1 - k)
            < v * a.val + v := by omega
          _ = v * (a.val + 1) := by ring
          _ ≤ v * ω := Nat.mul_le_mul_left v a.isLt
          _ = ω * v := Nat.mul_comm v ω⟩ -
        ∑ r ∈ (Finset.Ico (k + 1) v).attach,
          iterMultiTotalDeriv ω v (r.val - (k + 1))
            (fun w ↦ B a ⟨r.val, (Finset.mem_Ico.mp r.property).2⟩
              (multiOutputProj ω v hv w)) x := by
  unfold multiFmsToOcfCoord
  dsimp only
  have hmod : (v * a.val + k) % v = k := block_mod_eq a.val (by omega)
  have hdiv : (v * a.val + k) / v = a.val := block_div_eq hv (by omega)
  rw [dite_eq_right_iff.mpr (by omega)]
  congr 1
  · congr 1
    ext
    dsimp
    rw [hdiv, hmod]
  · have hico_eq : Finset.Ico ((v * a.val + k) % v + 1) v = Finset.Ico (k + 1) v := by rw [hmod]
    refine Finset.sum_bij'
      (fun r _ ↦ ⟨r.val, hico_eq ▸ r.property⟩)
      (fun r _ ↦ ⟨r.val, hico_eq.symm ▸ r.property⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ ↦ Subtype.ext rfl)
      (fun _ _ ↦ Subtype.ext rfl)
      (fun r _ ↦ by
        have hsub : r.val - ((v * a.val + k) % v + 1) = r.val - (k + 1) := by omega
        have ha_eq : (⟨(v * a.val + k) / v,
            (Nat.div_lt_iff_lt_mul hv).mpr (block_offset_lt a.isLt (by omega))⟩ : Fin ω) = a :=
          Fin.ext hdiv
        rw [hsub, ha_eq])

/-! ### Explicit Inverse Transformation `x = (Ψ')⁻¹(z)` and `OpenPartialHomeomorph` -/

/-- Recursive triangular inversion helper recovering coordinates `x_{v a + ℓ}` with `ℓ ≤ s`
from multi-output OCF coordinates `z ∈ ℝ^{ω v}`. -/
private noncomputable def multiFmsToOcfInvAux (ω v : ℕ) (hv : 0 < v)
    (B : Fin ω → Fin v → (Fin ω → ℝ) → ℝ) (z : Fin (ω * v) → ℝ) :
    ℕ → Fin (ω * v) → ℝ
  | 0 => fun i ↦
    if i.val % v = 0 then
      let a : Fin ω := ⟨i.val / v, (Nat.div_lt_iff_lt_mul hv).mpr i.isLt⟩
      z ⟨v * a.val + (v - 1), block_offset_lt a.isLt (Nat.sub_lt hv Nat.one_pos)⟩
    else 0
  | s + 1 => fun i ↦
    let l := i.val % v
    if l ≤ s then
      multiFmsToOcfInvAux ω v hv B z s i
    else
      let a : Fin ω := ⟨i.val / v, (Nat.div_lt_iff_lt_mul hv).mpr i.isLt⟩
      let hl : l < v := Nat.mod_lt _ hv
      z ⟨v * a.val + (v - 1 - l), block_offset_lt a.isLt (by omega)⟩ +
        ∑ r ∈ (Finset.Ico (v - l) v).attach,
          iterMultiTotalDeriv ω v (r.val - (v - l))
            (fun w ↦ B a ⟨r.val, (Finset.mem_Ico.mp r.property).2⟩
              (multiOutputProj ω v hv w))
            (multiFmsToOcfInvAux ω v hv B z s)

/-- Explicit inverse coordinate transformation `x = (Ψ')⁻¹(z)` mapping multi-output OCF
coordinates `z ∈ ℝ^{ω v}` back to multi-output observer coordinates `x ∈ ℝ^{ω v}`. -/
noncomputable def multiFmsToOcfInvCoord (ω v : ℕ) (hv : 0 < v)
    (B : Fin ω → Fin v → (Fin ω → ℝ) → ℝ) (z : Fin (ω * v) → ℝ) :
    Fin (ω * v) → ℝ :=
  multiFmsToOcfInvAux ω v hv B z (v - 1)

private def truncLowOffset (ω v d : ℕ) (x : Fin (ω * v) → ℝ) : Fin (ω * v) → ℝ :=
  fun q ↦ if q.val % v ≤ d then x q else 0

private lemma truncLowOffset_idem (ω v d : ℕ) (x : Fin (ω * v) → ℝ) :
    truncLowOffset ω v d (truncLowOffset ω v d x) = truncLowOffset ω v d x := by
  ext q
  unfold truncLowOffset
  split_ifs <;> rfl

private lemma truncLowOffset_of_le (ω v : ℕ) {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    (x : Fin (ω * v) → ℝ) :
    truncLowOffset ω v d₁ (truncLowOffset ω v d₂ x) = truncLowOffset ω v d₁ x := by
  ext q
  unfold truncLowOffset
  split_ifs with h1 h2
  · rfl
  · omega
  · rfl

private lemma multiOutputProj_truncLowOffset {ω v : ℕ} (hv : 0 < v) (d : ℕ)
    (x : Fin (ω * v) → ℝ) :
    multiOutputProj ω v hv (truncLowOffset ω v d x) = multiOutputProj ω v hv x := by
  ext a
  rw [multiOutputProj_apply, multiOutputProj_apply]
  unfold truncLowOffset
  rw [Nat.mul_mod_right]
  simp

private lemma iterMultiTotalDeriv_truncLowOffset {ω v : ℕ} (hv : 0 < v) (d : ℕ)
    {F : (Fin ω → ℝ) → ℝ} (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F)
    (x : Fin (ω * v) → ℝ) :
    iterMultiTotalDeriv ω v d (fun w ↦ F (multiOutputProj ω v hv w)) (truncLowOffset ω v d x) =
      iterMultiTotalDeriv ω v d (fun w ↦ F (multiOutputProj ω v hv w)) x := by
  induction d generalizing x with
  | zero =>
    rw [iterMultiTotalDeriv_zero, multiOutputProj_truncLowOffset hv]
  | succ d ih =>
    simp only [iterMultiTotalDeriv_succ, multiTotalDerivOp_def]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    let idx : Fin (ω * v) := ⟨v * a.val + l.val, block_offset_lt a.isLt (by omega)⟩
    have hidx_mod : idx.val % v = l.val := block_mod_eq a.val (by omega)
    by_cases hld : l.val ≤ d
    · have hnext_mod : (v * a.val + l.val + 1) % v = l.val + 1 := by
        rw [Nat.add_assoc]
        exact block_mod_eq a.val (by omega)
      have hx_next : truncLowOffset ω v (d + 1) x
          ⟨v * a.val + l.val + 1,
            by rw [Nat.add_assoc]; exact block_offset_lt a.isLt (by omega)⟩ =
          x ⟨v * a.val + l.val + 1,
            by rw [Nat.add_assoc]; exact block_offset_lt a.isLt (by omega)⟩ := by
        unfold truncLowOffset
        rw [hnext_mod, ite_eq_left_iff.mpr (by omega)]
      have hfderiv_eq : partialCoord idx
          (iterMultiTotalDeriv ω v d (fun w ↦ F (multiOutputProj ω v hv w)))
          (truncLowOffset ω v (d + 1) x) =
        partialCoord idx
          (iterMultiTotalDeriv ω v d (fun w ↦ F (multiOutputProj ω v hv w))) x := by
        rw [partialCoord_def, partialCoord_def]
        let L : (Fin (ω * v) → ℝ) →L[ℝ] (Fin (ω * v) → ℝ) :=
          ContinuousLinearMap.pi fun q : Fin (ω * v) ↦
            if q.val % v ≤ d then
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (ω * v) ↦ ℝ) q
            else 0
        have hlin : (truncLowOffset ω v d : (Fin (ω * v) → ℝ) → (Fin (ω * v) → ℝ)) = L := by
          ext w q
          unfold truncLowOffset
          simp only [L, ContinuousLinearMap.pi_apply]
          split_ifs <;> simp
        have hL_tr : L (truncLowOffset ω v (d + 1) x) = L x := by
          rw [← hlin]
          exact truncLowOffset_of_le ω v (Nat.le_succ d) x
        have hg_diff : Differentiable ℝ
            (iterMultiTotalDeriv ω v d (fun u ↦ F (multiOutputProj ω v hv u))) :=
          (contDiff_iterMultiTotalDeriv ω v d
            (hF.comp (contDiff_multiOutputProj ω v hv))).differentiable (by simp)
        have hg_eq_L :
            iterMultiTotalDeriv ω v d (fun u ↦ F (multiOutputProj ω v hv u)) =
            iterMultiTotalDeriv ω v d (fun u ↦ F (multiOutputProj ω v hv u)) ∘ L := by
          ext z
          change _ = iterMultiTotalDeriv ω v d _ (L z)
          rw [← hlin, ih z]
        have hfderiv_L : ∀ y : Fin (ω * v) → ℝ,
            fderiv ℝ (iterMultiTotalDeriv ω v d (fun u ↦ F (multiOutputProj ω v hv u)))
              y (Pi.single idx 1) =
            fderiv ℝ (iterMultiTotalDeriv ω v d (fun u ↦ F (multiOutputProj ω v hv u)))
              (L y) (L (Pi.single idx 1)) := by
          intro y
          conv_lhs => rw [hg_eq_L]
          rw [fderiv_comp y (hg_diff (L y)) L.differentiableAt,
            L.hasFDerivAt.fderiv, ContinuousLinearMap.comp_apply]
        rw [hfderiv_L (truncLowOffset ω v (d + 1) x), hfderiv_L x, hL_tr]
      rw [hx_next, hfderiv_eq]
    · have hg_diff : Differentiable ℝ
          (iterMultiTotalDeriv ω v d (fun u ↦ F (multiOutputProj ω v hv u))) :=
        (contDiff_iterMultiTotalDeriv ω v d
          (hF.comp (contDiff_multiOutputProj ω v hv))).differentiable (by simp)
      have h0_at : ∀ z : Fin (ω * v) → ℝ,
          partialCoord idx
            (iterMultiTotalDeriv ω v d (fun u ↦ F (multiOutputProj ω v hv u))) z = 0 := by
        intro z
        rw [partialCoord_def]
        have hconst_t : (fun t : ℝ ↦
            iterMultiTotalDeriv ω v d (fun u ↦ F (multiOutputProj ω v hv u))
              (z + t • Pi.single idx 1)) =
            fun _ ↦ iterMultiTotalDeriv ω v d (fun u ↦ F (multiOutputProj ω v hv u))
              (truncLowOffset ω v d z) := by
          ext t
          rw [← ih (z + t • Pi.single idx 1)]
          congr 1
          ext q
          unfold truncLowOffset
          simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
          split_ifs with hqd hq_eq
          · subst hq_eq; omega
          · simp
          · rfl
        have hd1 : HasDerivAt (fun t : ℝ ↦
            iterMultiTotalDeriv ω v d (fun u ↦ F (multiOutputProj ω v hv u))
              (z + t • Pi.single idx 1)) 0 0 := by
          rw [hconst_t]
          exact hasDerivAt_const 0 _
        have hfd : HasFDerivAt
            (iterMultiTotalDeriv ω v d (fun u ↦ F (multiOutputProj ω v hv u)))
            (fderiv ℝ (iterMultiTotalDeriv ω v d (fun u ↦ F (multiOutputProj ω v hv u))) z)
            (z + (0 : ℝ) • Pi.single idx 1) := by
          rw [zero_smul, add_zero]
          exact (hg_diff z).hasFDerivAt
        have hline : HasDerivAt (fun t : ℝ ↦ z + t • Pi.single idx 1) (Pi.single idx 1) 0 := by
          have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single idx 1)).const_add z
          rwa [one_smul] at h1
        have hd2 := hfd.comp_hasDerivAt (0 : ℝ) hline
        rw [Function.comp_def] at hd2
        exact hd2.unique hd1
      rw [h0_at _, h0_at _, mul_zero, mul_zero]

private lemma multiFmsToOcfInvAux_succ_of_le (ω v : ℕ) (hv : 0 < v)
    (B : Fin ω → Fin v → (Fin ω → ℝ) → ℝ) (z : Fin (ω * v) → ℝ)
    (s : ℕ) (i : Fin (ω * v)) (hi : i.val % v ≤ s) :
    multiFmsToOcfInvAux ω v hv B z (s + 1) i = multiFmsToOcfInvAux ω v hv B z s i := by
  simp [multiFmsToOcfInvAux, hi]

private lemma multiFmsToOcfInvAux_succ_of_gt (ω v : ℕ) (hv : 0 < v)
    (B : Fin ω → Fin v → (Fin ω → ℝ) → ℝ) (z : Fin (ω * v) → ℝ)
    (s : ℕ) (i : Fin (ω * v)) (hi : ¬ i.val % v ≤ s) :
    multiFmsToOcfInvAux ω v hv B z (s + 1) i =
      let a : Fin ω := ⟨i.val / v, (Nat.div_lt_iff_lt_mul hv).mpr i.isLt⟩
      let l : ℕ := i.val % v
      let hl : l < v := Nat.mod_lt _ hv
      z ⟨v * a.val + (v - 1 - l), block_offset_lt a.isLt (by omega)⟩ +
        ∑ r ∈ (Finset.Ico (v - l) v).attach,
          iterMultiTotalDeriv ω v (r.val - (v - l))
            (fun w ↦ B a ⟨r.val, (Finset.mem_Ico.mp r.property).2⟩
              (multiOutputProj ω v hv w))
            (multiFmsToOcfInvAux ω v hv B z s) := by
  unfold multiFmsToOcfInvAux
  dsimp only
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi]

private lemma multiFmsToOcfInvAux_of_le (ω v : ℕ) (hv : 0 < v)
    (B : Fin ω → Fin v → (Fin ω → ℝ) → ℝ) (z : Fin (ω * v) → ℝ)
    {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) (i : Fin (ω * v)) (hi : i.val % v ≤ s₁) :
    multiFmsToOcfInvAux ω v hv B z s₂ i = multiFmsToOcfInvAux ω v hv B z s₁ i := by
  induction s₂ with
  | zero =>
    have hs0 : s₁ = 0 := Nat.eq_zero_of_le_zero hs
    subst hs0
    rfl
  | succ s₂ ih =>
    rcases Nat.eq_or_lt_of_le hs with rfl | hlt
    · rfl
    · rw [multiFmsToOcfInvAux_succ_of_le ω v hv B z s₂ i (by omega)]
      exact ih (by omega)

/-- `multiFmsToOcfInvCoord ω v hv B` is a left inverse to `multiFmsToOcfCoord ω v hv B`. -/
theorem multiFmsToOcf_leftInverse {ω v : ℕ} (hv : 0 < v)
    {B : Fin ω → Fin v → (Fin ω → ℝ) → ℝ}
    (hB : ∀ a r, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (B a r))
    (x : Fin (ω * v) → ℝ) :
    multiFmsToOcfInvCoord ω v hv B (multiFmsToOcfCoord ω v hv B x) = x := by
  have hstrong : ∀ (s : ℕ), s < v → ∀ (i : Fin (ω * v)), i.val % v ≤ s →
      multiFmsToOcfInvAux ω v hv B (multiFmsToOcfCoord ω v hv B x) s i = x i := by
    intro s
    induction s with
    | zero =>
      intro hs i hi
      have hmod : i.val % v = 0 := Nat.eq_zero_of_le_zero hi
      unfold multiFmsToOcfInvAux
      rw [ite_eq_left_iff.mpr (by omega), multiFmsToOcfCoord_blockLast, multiOutputProj_apply]
      congr 1
      ext
      exact Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)
    | succ s ih =>
      intro hs i hi
      by_cases hls : i.val % v ≤ s
      · rw [multiFmsToOcfInvAux_succ_of_le ω v hv B _ s i hls]
        exact ih (by omega) i hls
      · unfold multiFmsToOcfInvAux
        dsimp only
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hls]
        have hl_eq : i.val % v = s + 1 := by omega
        let a : Fin ω := ⟨i.val / v, (Nat.div_lt_iff_lt_mul hv).mpr i.isLt⟩
        let k : ℕ := v - 1 - (i.val % v)
        have hk_lt1 : k + 1 < v := by dsimp [k]; omega
        rw [multiFmsToOcfCoord_blockLt hv B x a k hk_lt1]
        have hx_eq : x ⟨v * a.val + (v - 1 - k), block_offset_lt a.isLt (by omega)⟩ = x i := by
          congr 1
          ext
          dsimp [a, k]
          have hdm := Nat.div_add_mod i.val v
          omega
        have hico_eq : Finset.Ico (k + 1) v = Finset.Ico (v - i.val % v) v := by
          congr 1
          dsimp [k]
          omega
        have hsum_eq :
            (∑ r ∈ (Finset.Ico (v - i.val % v) v).attach,
              iterMultiTotalDeriv ω v (r.val - (v - i.val % v))
                (fun w ↦ B a ⟨r.val, (Finset.mem_Ico.mp r.property).2⟩
                  (multiOutputProj ω v hv w))
                (multiFmsToOcfInvAux ω v hv B (multiFmsToOcfCoord ω v hv B x) s)) =
            ∑ r ∈ (Finset.Ico (k + 1) v).attach,
              iterMultiTotalDeriv ω v (r.val - (k + 1))
                (fun w ↦ B a ⟨r.val, (Finset.mem_Ico.mp r.property).2⟩
                  (multiOutputProj ω v hv w)) x := by
          refine Finset.sum_bij'
            (fun r _ ↦ ⟨r.val, by rw [hico_eq]; exact r.property⟩)
            (fun r _ ↦ ⟨r.val, by rw [← hico_eq]; exact r.property⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ ↦ Subtype.ext rfl)
            (fun _ _ ↦ Subtype.ext rfl)
            (fun r _ ↦ ?_)
          have hr_mem := Finset.mem_Ico.mp r.property
          have hdeg_eq : r.val - (v - i.val % v) = r.val - (k + 1) := by dsimp [k]; omega
          rw [hdeg_eq,
            ← iterMultiTotalDeriv_truncLowOffset hv (r.val - (k + 1)) (hB a _)
              (multiFmsToOcfInvAux ω v hv B (multiFmsToOcfCoord ω v hv B x) s),
            ← iterMultiTotalDeriv_truncLowOffset hv (r.val - (k + 1)) (hB a _) x]
          congr 1
          ext q
          unfold truncLowOffset
          split_ifs with hqd
          · exact ih (by omega) q (by dsimp [k] at hqd; omega)
          · rfl
        rw [hx_eq, hsum_eq, sub_add_cancel]
  ext i
  exact hstrong (v - 1) (Nat.sub_lt hv Nat.one_pos) i (by have := Nat.mod_lt i.val hv; omega)

/-- `multiFmsToOcfInvCoord ω v hv B` is a right inverse to `multiFmsToOcfCoord ω v hv B`. -/
theorem multiFmsToOcf_rightInverse {ω v : ℕ} (hv : 0 < v)
    {B : Fin ω → Fin v → (Fin ω → ℝ) → ℝ}
    (hB : ∀ a r, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (B a r))
    (z : Fin (ω * v) → ℝ) :
    multiFmsToOcfCoord ω v hv B (multiFmsToOcfInvCoord ω v hv B z) = z := by
  ext i
  let a : Fin ω := ⟨i.val / v, (Nat.div_lt_iff_lt_mul hv).mpr i.isLt⟩
  let k : ℕ := i.val % v
  have hk_lt : k < v := Nat.mod_lt _ hv
  have hi_eq : i = ⟨v * a.val + k, block_offset_lt a.isLt hk_lt⟩ := by
    ext
    exact (Nat.div_add_mod i.val v).symm
  rw [hi_eq]
  by_cases hk1 : k + 1 = v
  · have hi_last : (⟨v * a.val + k, block_offset_lt a.isLt hk_lt⟩ : Fin (ω * v)) =
        ⟨v * a.val + (v - 1), block_offset_lt a.isLt (Nat.sub_lt hv Nat.one_pos)⟩ := by
      ext; dsimp; omega
    rw [hi_last, multiFmsToOcfCoord_blockLast, multiOutputProj_apply]
    have hinv_def : multiFmsToOcfInvCoord ω v hv B z = multiFmsToOcfInvAux ω v hv B z (v - 1) :=
      rfl
    rw [hinv_def, multiFmsToOcfInvAux_of_le ω v hv B z (Nat.zero_le (v - 1))
      ⟨v * a.val, block_start_lt hv a.isLt⟩ (by rw [Nat.mul_mod_right])]
    unfold multiFmsToOcfInvAux
    rw [ite_eq_left_iff.mpr (by rw [Nat.mul_mod_right]; omega)]
    refine congrArg z (Fin.ext ?_)
    dsimp
    rw [Nat.mul_div_cancel_left a.val hv]
  · have hk_lt1 : k + 1 < v := by omega
    rw [multiFmsToOcfCoord_blockLt hv B _ a k hk_lt1]
    let l : ℕ := v - 1 - k
    have hl_lt : l < v := by dsimp [l]; omega
    have hl_pos : 0 < l := by dsimp [l]; omega
    let idxL : Fin (ω * v) := ⟨v * a.val + l, block_offset_lt a.isLt hl_lt⟩
    have hidxL_mod : idxL.val % v = l := block_mod_eq a.val hl_lt
    have hidxL_div : idxL.val / v = a.val := block_div_eq hv hl_lt
    have hinv_def : multiFmsToOcfInvCoord ω v hv B z = multiFmsToOcfInvAux ω v hv B z (v - 1) :=
      rfl
    have hl_le : idxL.val % v ≤ v - 1 := by rw [hidxL_mod]; dsimp [l]; omega
    rw [hinv_def, multiFmsToOcfInvAux_of_le ω v hv B z hl_le idxL (le_refl _)]
    obtain ⟨l', hl'_eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hl_pos)
    have hnot_le : ¬ idxL.val % v ≤ l' := by rw [hidxL_mod]; omega
    rw [hidxL_mod, hl'_eq, multiFmsToOcfInvAux_succ_of_gt ω v hv B z l' idxL hnot_le]
    dsimp only
    have ha_idxL : (⟨idxL.val / v, (Nat.div_lt_iff_lt_mul hv).mpr idxL.isLt⟩ : Fin ω) = a :=
      Fin.ext hidxL_div
    have hz_idx : (⟨v * (idxL.val / v) + (v - 1 - idxL.val % v),
        block_offset_lt ((Nat.div_lt_iff_lt_mul hv).mpr idxL.isLt) (by omega)⟩ : Fin (ω * v)) =
        ⟨v * a.val + k, block_offset_lt a.isLt hk_lt⟩ := by
      apply Fin.ext
      dsimp only
      rw [hidxL_div, hidxL_mod]
      dsimp [l]
      omega
    rw [hz_idx, ha_idxL]
    have hmod_val : idxL.val % v = v - 1 - k := hidxL_mod
    have hl'_val : l' + 1 = v - 1 - k := by dsimp [l] at hl'_eq; omega
    have hsum_eq :
        (∑ r ∈ (Finset.Ico (v - idxL.val % v) v).attach,
          iterMultiTotalDeriv ω v (r.val - (v - idxL.val % v))
            (fun w ↦ B a ⟨r.val, (Finset.mem_Ico.mp r.property).2⟩
              (multiOutputProj ω v hv w))
            (multiFmsToOcfInvAux ω v hv B z l')) =
        ∑ r ∈ (Finset.Ico (k + 1) v).attach,
          iterMultiTotalDeriv ω v (r.val - (k + 1))
            (fun w ↦ B a ⟨r.val, (Finset.mem_Ico.mp r.property).2⟩
              (multiOutputProj ω v hv w))
            (multiFmsToOcfInvAux ω v hv B z (v - 1)) := by
      refine Finset.sum_bij'
        (fun r _ ↦ ⟨r.val, by
          have hm := Finset.mem_Ico.mp r.property
          exact Finset.mem_Ico.mpr ⟨by omega, hm.2⟩⟩)
        (fun r _ ↦ ⟨r.val, by
          have hm := Finset.mem_Ico.mp r.property
          exact Finset.mem_Ico.mpr ⟨by omega, hm.2⟩⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ ↦ Subtype.ext rfl)
        (fun _ _ ↦ Subtype.ext rfl)
        (fun r _ ↦ ?_)
      have hr_lt : r.val < v := (Finset.mem_Ico.mp r.property).2
      have hdeg_eq : r.val - (v - idxL.val % v) = r.val - (k + 1) := by omega
      rw [hdeg_eq,
        ← iterMultiTotalDeriv_truncLowOffset hv (r.val - (k + 1)) (hB a _)
          (multiFmsToOcfInvAux ω v hv B z l'),
        ← iterMultiTotalDeriv_truncLowOffset hv (r.val - (k + 1)) (hB a _)
          (multiFmsToOcfInvAux ω v hv B z (v - 1))]
      congr 1
      ext q
      unfold truncLowOffset
      split_ifs with hqd
      · exact (multiFmsToOcfInvAux_of_le ω v hv B z (by omega) q (by omega)).symm
      · rfl
    rw [hsum_eq, add_sub_cancel_right]

/-- Smoothness (`C^∞`) of the forward multi-output FMS-to-OCF coordinate transformation
`multiFmsToOcfCoord ω v hv B`. -/
theorem contDiff_multiFmsToOcfCoord {ω v : ℕ} (hv : 0 < v)
    {B : Fin ω → Fin v → (Fin ω → ℝ) → ℝ}
    (hB : ∀ a r, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (B a r)) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (multiFmsToOcfCoord ω v hv B) := by
  refine contDiff_pi.mpr fun i ↦ ?_
  unfold multiFmsToOcfCoord
  dsimp only
  split_ifs
  · exact contDiff_coord_proj _
  · exact (contDiff_coord_proj _).sub (ContDiff.sum fun r _ ↦
      contDiff_iterMultiTotalDeriv ω v _ ((hB _ _).comp (contDiff_multiOutputProj ω v hv)))

private theorem contDiff_multiFmsToOcfInvAux {ω v : ℕ} (hv : 0 < v)
    {B : Fin ω → Fin v → (Fin ω → ℝ) → ℝ}
    (hB : ∀ a r, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (B a r)) (s : ℕ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (multiFmsToOcfInvAux ω v hv B · s) := by
  induction s with
  | zero =>
    refine contDiff_pi.mpr fun i ↦ ?_
    unfold multiFmsToOcfInvAux
    dsimp only
    split_ifs
    · exact contDiff_coord_proj _
    · exact contDiff_const
  | succ s ih =>
    refine contDiff_pi.mpr fun i ↦ ?_
    unfold multiFmsToOcfInvAux
    dsimp only
    split_ifs
    · exact contDiff_pi.mp ih i
    · refine (contDiff_coord_proj _).add (ContDiff.sum fun r _ ↦ ?_)
      exact (contDiff_iterMultiTotalDeriv ω v _
        ((hB _ _).comp (contDiff_multiOutputProj ω v hv))).comp ih

/-- Smoothness (`C^∞`) of the inverse multi-output OCF-to-FMS coordinate transformation
`multiFmsToOcfInvCoord ω v hv B`. -/
theorem contDiff_multiFmsToOcfInvCoord {ω v : ℕ} (hv : 0 < v)
    {B : Fin ω → Fin v → (Fin ω → ℝ) → ℝ}
    (hB : ∀ a r, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (B a r)) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (multiFmsToOcfInvCoord ω v hv B) :=
  contDiff_multiFmsToOcfInvAux hv hB (v - 1)

/-- Global smooth diffeomorphism `z = Ψ'(x)` on `ℝ^{ω v}` for the block-wise multi-output
FMS-to-OCF coordinate transformation (`app3`). -/
noncomputable def multiFmsToOcfHomeomorph (ω v : ℕ) (hv : 0 < v)
    (B : Fin ω → Fin v → (Fin ω → ℝ) → ℝ)
    (hB : ∀ a r, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (B a r)) :
    OpenPartialHomeomorph (Fin (ω * v) → ℝ) (Fin (ω * v) → ℝ) :=
  (Homeomorph.mk
    { toFun := multiFmsToOcfCoord ω v hv B
      invFun := multiFmsToOcfInvCoord ω v hv B
      left_inv := multiFmsToOcf_leftInverse hv hB
      right_inv := multiFmsToOcf_rightInverse hv hB }
    (contDiff_multiFmsToOcfCoord hv hB).continuous
    (contDiff_multiFmsToOcfInvCoord hv hB).continuous).toOpenPartialHomeomorph

@[simp]
theorem multiFmsToOcfHomeomorph_apply (ω v : ℕ) (hv : 0 < v)
    (B : Fin ω → Fin v → (Fin ω → ℝ) → ℝ)
    (hB : ∀ a r, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (B a r)) (x : Fin (ω * v) → ℝ) :
    multiFmsToOcfHomeomorph ω v hv B hB x = multiFmsToOcfCoord ω v hv B x := by
  unfold multiFmsToOcfHomeomorph
  rfl

@[simp]
theorem multiFmsToOcfHomeomorph_symm_apply (ω v : ℕ) (hv : 0 < v)
    (B : Fin ω → Fin v → (Fin ω → ℝ) → ℝ)
    (hB : ∀ a r, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (B a r)) (z : Fin (ω * v) → ℝ) :
    (multiFmsToOcfHomeomorph ω v hv B hB).symm z = multiFmsToOcfInvCoord ω v hv B z := by
  unfold multiFmsToOcfHomeomorph
  rfl

@[simp]
theorem multiFmsToOcfHomeomorph_source (ω v : ℕ) (hv : 0 < v)
    (B : Fin ω → Fin v → (Fin ω → ℝ) → ℝ)
    (hB : ∀ a r, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (B a r)) :
    (multiFmsToOcfHomeomorph ω v hv B hB).source = Set.univ := by
  unfold multiFmsToOcfHomeomorph
  rfl

@[simp]
theorem multiFmsToOcfHomeomorph_target (ω v : ℕ) (hv : 0 < v)
    (B : Fin ω → Fin v → (Fin ω → ℝ) → ℝ)
    (hB : ∀ a r, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (B a r)) :
    (multiFmsToOcfHomeomorph ω v hv B hB).target = Set.univ := by
  unfold multiFmsToOcfHomeomorph
  rfl

theorem contDiffOn_multiFmsToOcfHomeomorph (ω v : ℕ) (hv : 0 < v)
    (B : Fin ω → Fin v → (Fin ω → ℝ) → ℝ)
    (hB : ∀ a r, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (B a r)) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (multiFmsToOcfHomeomorph ω v hv B hB) Set.univ :=
  (contDiff_multiFmsToOcfCoord hv hB).contDiffOn

theorem contDiffOn_multiFmsToOcfHomeomorph_symm (ω v : ℕ) (hv : 0 < v)
    (B : Fin ω → Fin v → (Fin ω → ℝ) → ℝ)
    (hB : ∀ a r, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (B a r)) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (multiFmsToOcfHomeomorph ω v hv B hB).symm Set.univ :=
  (contDiff_multiFmsToOcfInvCoord hv hB).contDiffOn

private theorem hasFDerivAt_sum_real {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → (Fin n → ℝ) → ℝ)
    (hf : ∀ u ∈ s, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f u)) (x : Fin n → ℝ) :
    HasFDerivAt (fun z : Fin n → ℝ ↦ ∑ u ∈ s, f u z) (∑ u ∈ s, fderiv ℝ (f u) x) x :=
  HasFDerivAt.fun_sum (𝕜 := ℝ) (F := ℝ) fun u hu ↦
    ((hf u hu).contDiffAt.differentiableAt (by simp)).hasFDerivAt

private theorem multiOcfMatrixC_mulVec_multiFmsToOcfCoord {ω v : ℕ} (hv : 0 < v)
    (B : Fin ω → Fin v → (Fin ω → ℝ) → ℝ) (x : Fin (ω * v) → ℝ) :
    multiOcfMatrixC ω v *ᵥ multiFmsToOcfCoord ω v hv B x = multiOutputProj ω v hv x := by
  ext a
  rw [Matrix.mulVec, dotProduct]
  let idxLast : Fin (ω * v) :=
    ⟨v * a.val + (v - 1), block_offset_lt a.isLt (Nat.sub_lt hv Nat.one_pos)⟩
  rw [Finset.sum_eq_single idxLast]
  · rw [multiOcfMatrixC_apply]
    have hdiv : idxLast.val / v = a.val := block_div_eq hv (Nat.sub_lt hv Nat.one_pos)
    have hmod : idxLast.val % v = v - 1 := block_mod_eq a.val (Nat.sub_lt hv Nat.one_pos)
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hdiv, by omega⟩ h), one_mul]
    exact multiFmsToOcfCoord_blockLast hv B x a
  · intro j _ hj_ne
    rw [multiOcfMatrixC_apply, ite_eq_right_iff.mpr, zero_mul]
    rintro ⟨hdiv, hmod⟩
    have hdm : v * (j.val / v) + j.val % v = j.val := Nat.div_add_mod j.val v
    rw [hdiv] at hdm
    have hval_eq : j.val = v * a.val + (v - 1) := by omega
    exact absurd (Fin.ext hval_eq) hj_ne
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

private theorem multiOcfMatrixA_mulVec_apply {ω v : ℕ} (hv : 0 < v) (z : Fin (ω * v) → ℝ)
    (a : Fin ω) (k : ℕ) (hk : k < v) :
    (multiOcfMatrixA ω v *ᵥ z) ⟨v * a.val + k, block_offset_lt a.isLt hk⟩ =
      if hk0 : k = 0 then 0 else z ⟨v * a.val + (k - 1), block_offset_lt a.isLt (by omega)⟩ := by
  rw [Matrix.mulVec, dotProduct]
  by_cases hk0 : k = 0
  · simp only [hk0, ↓reduceDIte]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [multiOcfMatrixA_apply, ite_eq_right_iff.mpr, zero_mul]
    rintro ⟨_, hmod⟩
    dsimp only at hmod
    rw [block_mod_eq a.val hv] at hmod
    omega
  · simp only [hk0, ↓reduceDIte]
    let j₀ : Fin (ω * v) := ⟨v * a.val + (k - 1), block_offset_lt a.isLt (by omega)⟩
    rw [Finset.sum_eq_single j₀]
    · rw [multiOcfMatrixA_apply, ite_eq_left_iff.mpr, one_mul]
      intro h
      exfalso
      apply h
      dsimp only [j₀]
      refine ⟨?_, ?_⟩
      · rw [block_div_eq hv hk, block_div_eq hv (by omega)]
      · rw [block_mod_eq a.val hk, block_mod_eq a.val (by omega)]
        omega
    · intro j _ hj_ne
      rw [multiOcfMatrixA_apply, ite_eq_right_iff.mpr, zero_mul]
      rintro ⟨hdiv, hmod⟩
      dsimp only at hdiv hmod
      have hdm : v * (j.val / v) + j.val % v = j.val := Nat.div_add_mod j.val v
      rw [block_div_eq hv hk] at hdiv
      rw [block_mod_eq a.val hk] at hmod
      rw [← hdiv] at hdm
      have hval_eq : j.val = v * a.val + (k - 1) := by omega
      exact absurd (Fin.ext hval_eq) hj_ne
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))

private theorem fderiv_along_multiObserverVectorField_iter {ω v m : ℕ} (hv : 0 < v)
    (hm : m + 1 < v) {F : (Fin ω → ℝ) → ℝ}
    (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F)
    (p : Fin ω → (Fin (ω * v) → ℝ) → ℝ) (x : Fin (ω * v) → ℝ) :
    fderiv ℝ (iterMultiTotalDeriv ω v m (fun w ↦ F (multiOutputProj ω v hv w))) x
      (multiObserverVectorField ω v hv p x) =
      iterMultiTotalDeriv ω v (m + 1) (fun w ↦ F (multiOutputProj ω v hv w)) x := by
  let g := iterMultiTotalDeriv ω v m (fun w ↦ F (multiOutputProj ω v hv w))
  have hvec : multiObserverVectorField ω v hv p x =
      ∑ idx : Fin (ω * v), multiObserverVectorField ω v hv p x idx • Pi.single idx 1 := by
    ext q
    simp [Finset.sum_apply, Pi.single_apply]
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
        rw [h1, h2] at hdm1
        omega)
      (fun br _ ↦ ⟨⟨v * br.1.val + br.2.val, block_offset_lt br.1.isLt br.2.isLt⟩,
        Finset.mem_univ _, by
        ext
        · exact block_div_eq hv br.2.isLt
        · exact block_mod_eq br.1.val br.2.isLt⟩)
      (fun idx _ ↦ by
        have heq : (⟨v * (idx.val / v) + idx.val % v,
            block_offset_lt ((Nat.div_lt_iff_lt_mul hv).mpr idx.isLt) (Nat.mod_lt _ hv)⟩ :
            Fin (ω * v)) = idx := by
          ext
          exact Nat.div_add_mod idx.val v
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
    rw [← Equiv.sum_comp (finCongr hv_eq)]
    rw [Fin.sum_univ_castSucc]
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
    rw [block_mod_eq b.val (by omega)]
    omega)]

/-- **Appendix C (`app3`)**: under the block-wise coordinate transformation
`z = multiFmsToOcfCoord ω v hv B x`, the multi-output high-order fully measured system
`ẋ = multiObserverVectorField ω v hv p x`, `y = multiOutputProj ω v hv x` transforms into the
Kronecker-structured multi-output Observer Canonical Form
`ż = (I_ω ⊗ A_0) z + α((I_ω ⊗ C_0) z)`, `y = (I_ω ⊗ C_0) z` with
`α_{a, k}(y) = B_{a, k}(y)`. -/
theorem multiFmsToOcf_transform (ω v : ℕ) (hv : 0 < v)
    {p : Fin ω → (Fin (ω * v) → ℝ) → ℝ}
    {B : Fin ω → Fin v → (Fin ω → ℝ) → ℝ}
    (hB_smooth : ∀ a r, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (B a r))
    {Ω : Set (Fin (ω * v) → ℝ)}
    (hp_fms : ∀ a, ∀ x ∈ Ω,
      p a x = ∑ r : Fin v,
        iterMultiTotalDeriv ω v r.val (fun w ↦ B a r (multiOutputProj ω v hv w)) x)
    {x : Fin (ω * v) → ℝ} (hx : x ∈ Ω) :
    fderiv ℝ (multiFmsToOcfCoord ω v hv B) x (multiObserverVectorField ω v hv p x) =
      multiOcfMatrixA ω v *ᵥ multiFmsToOcfCoord ω v hv B x +
        fun i ↦ B ⟨i.val / v, (Nat.div_lt_iff_lt_mul hv).mpr i.isLt⟩
          ⟨i.val % v, Nat.mod_lt _ hv⟩
          (multiOcfMatrixC ω v *ᵥ multiFmsToOcfCoord ω v hv B x) := by
  have hsmooth_coord : ∀ i : Fin (ω * v),
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z ↦ multiFmsToOcfCoord ω v hv B z i) := by
    intro i
    unfold multiFmsToOcfCoord
    dsimp only
    split_ifs
    · exact contDiff_coord_proj _
    · exact (contDiff_coord_proj _).sub (ContDiff.sum fun r _ ↦
        contDiff_iterMultiTotalDeriv ω v _ ((hB_smooth _ _).comp (contDiff_multiOutputProj ω v hv)))
  have hsmooth_map : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (multiFmsToOcfCoord ω v hv B) :=
    contDiff_pi.mpr hsmooth_coord
  rw [multiOcfMatrixC_mulVec_multiFmsToOcfCoord hv B x]
  ext i
  let a : Fin ω := ⟨i.val / v, (Nat.div_lt_iff_lt_mul hv).mpr i.isLt⟩
  let k := i.val % v
  have hk_lt : k < v := Nat.mod_lt _ hv
  have hi_eq : i = ⟨v * a.val + k, block_offset_lt a.isLt hk_lt⟩ := by
    ext
    exact (Nat.div_add_mod i.val v).symm
  have hfderiv_i :
      fderiv ℝ (multiFmsToOcfCoord ω v hv B) x (multiObserverVectorField ω v hv p x) i =
      fderiv ℝ (fun z ↦ multiFmsToOcfCoord ω v hv B z i) x
        (multiObserverVectorField ω v hv p x) := by
    have hd : HasDerivAt (fun t : ℝ ↦
        multiFmsToOcfCoord ω v hv B (x + t • multiObserverVectorField ω v hv p x))
        (fderiv ℝ (multiFmsToOcfCoord ω v hv B) x (multiObserverVectorField ω v hv p x)) 0 := by
      have hcomp :=
        ((hsmooth_map.contDiffAt.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt
          (0 : ℝ) (((hasDerivAt_id (0 : ℝ)).smul_const
            (multiObserverVectorField ω v hv p x)).const_add x)
      change HasDerivAt (fun t : ℝ ↦
        multiFmsToOcfCoord ω v hv B (x + t • multiObserverVectorField ω v hv p x)) _ 0 at hcomp
      simpa using hcomp
    have hd2 : HasDerivAt (fun t : ℝ ↦
        multiFmsToOcfCoord ω v hv B (x + t • multiObserverVectorField ω v hv p x) i)
        (fderiv ℝ (fun z ↦ multiFmsToOcfCoord ω v hv B z i) x
          (multiObserverVectorField ω v hv p x)) 0 := by
      have hcomp :=
        (((hsmooth_coord i).contDiffAt.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt
          (0 : ℝ) (((hasDerivAt_id (0 : ℝ)).smul_const
            (multiObserverVectorField ω v hv p x)).const_add x)
      change HasDerivAt (fun t : ℝ ↦
        multiFmsToOcfCoord ω v hv B (x + t • multiObserverVectorField ω v hv p x) i) _ 0 at hcomp
      simpa using hcomp
    have hcomp_i := (hasFDerivAt_apply i
      (multiFmsToOcfCoord ω v hv B
        (x + (0 : ℝ) • multiObserverVectorField ω v hv p x))).comp_hasDerivAt (0 : ℝ) hd
    exact hcomp_i.unique hd2
  rw [hfderiv_i, Pi.add_apply]
  rw [hi_eq, multiOcfMatrixA_mulVec_apply hv _ a k hk_lt]
  have ha_eq : (⟨(v * a.val + k) / v,
      (Nat.div_lt_iff_lt_mul hv).mpr (block_offset_lt a.isLt hk_lt)⟩ : Fin ω) = a :=
    Fin.ext (block_div_eq hv hk_lt)
  have hk_eq : (⟨(v * a.val + k) % v, Nat.mod_lt _ hv⟩ : Fin v) = ⟨k, hk_lt⟩ :=
    Fin.ext (block_mod_eq a.val hk_lt)
  simp only [ha_eq, hk_eq]
  by_cases hk0 : k = 0
  · simp only [hk0, ↓reduceDIte, zero_add]
    by_cases hv1 : v = 1
    · subst hv1
      have hfn : (fun z ↦ multiFmsToOcfCoord ω 1 hv B z
          ⟨1 * a.val + 0, block_offset_lt a.isLt hv⟩) =
          fun z ↦ z ⟨1 * a.val, block_start_lt hv a.isLt⟩ := by
        ext z
        have h1 : (⟨1 * a.val + 0, block_offset_lt a.isLt hv⟩ : Fin (ω * 1)) =
            ⟨1 * a.val + (1 - 1), block_offset_lt a.isLt (Nat.sub_lt hv Nat.one_pos)⟩ := by
          ext; simp
        rw [h1, multiFmsToOcfCoord_blockLast, multiOutputProj_apply]
      rw [hfn, (hasFDerivAt_apply _ x).fderiv, ContinuousLinearMap.proj_apply]
      have h1 : (⟨1 * a.val, block_start_lt hv a.isLt⟩ : Fin (ω * 1)) =
          ⟨1 * a.val + (1 - 1), block_offset_lt a.isLt (Nat.sub_lt hv Nat.one_pos)⟩ := by
        ext; simp
      rw [h1, multiObserverVectorField_apply_last hv p x a, hp_fms a x hx,
        Finset.sum_eq_single ⟨0, hv⟩]
      · rw [iterMultiTotalDeriv_zero]
      · intro r _ hr_ne
        exfalso
        apply hr_ne
        ext
        have := r.isLt
        omega
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    · have hv2 : 1 < v := by omega
      have hfn : (fun z ↦ multiFmsToOcfCoord ω v hv B z
          ⟨v * a.val + 0, block_offset_lt a.isLt hv⟩) =
          fun z ↦ z ⟨v * a.val + (v - 1 - 0), block_offset_lt a.isLt (by omega)⟩ -
            ∑ r ∈ (Finset.Ico (0 + 1) v).attach,
              iterMultiTotalDeriv ω v (r.val - (0 + 1))
                (fun w ↦ B a ⟨r.val, (Finset.mem_Ico.mp r.property).2⟩
                  (multiOutputProj ω v hv w)) z := by
        ext z
        exact multiFmsToOcfCoord_blockLt hv B z a 0 hv2
      rw [hfn]
      have h1_fd : HasFDerivAt
          (fun z : Fin (ω * v) → ℝ ↦
            z ⟨v * a.val + (v - 1 - 0), block_offset_lt a.isLt (by omega)⟩)
          (ContinuousLinearMap.proj (R := ℝ) (ι := Fin (ω * v)) (φ := fun _ ↦ ℝ)
            ⟨v * a.val + (v - 1 - 0), block_offset_lt a.isLt (by omega)⟩) x :=
        hasFDerivAt_apply (𝕜 := ℝ) (ι := Fin (ω * v)) (F' := fun _ ↦ ℝ) _ x
      have h2_fd : HasFDerivAt
          (fun z : Fin (ω * v) → ℝ ↦ ∑ r ∈ (Finset.Ico ((0 : ℕ) + 1) v).attach,
            iterMultiTotalDeriv ω v (r.val - ((0 : ℕ) + 1))
              (fun w ↦ B a ⟨r.val, (Finset.mem_Ico.mp r.property).2⟩
                (multiOutputProj ω v hv w)) z)
          (∑ r ∈ (Finset.Ico ((0 : ℕ) + 1) v).attach,
            fderiv ℝ (iterMultiTotalDeriv ω v (r.val - ((0 : ℕ) + 1))
              (fun w ↦ B a ⟨r.val, (Finset.mem_Ico.mp r.property).2⟩
                (multiOutputProj ω v hv w))) x) x :=
        hasFDerivAt_sum_real (Finset.Ico ((0 : ℕ) + 1) v).attach
          (fun r z ↦ iterMultiTotalDeriv ω v (r.val - ((0 : ℕ) + 1))
            (fun w ↦ B a ⟨r.val, (Finset.mem_Ico.mp r.property).2⟩
              (multiOutputProj ω v hv w)) z)
          (fun r _ ↦ contDiff_iterMultiTotalDeriv ω v _
            ((hB_smooth _ _).comp (contDiff_multiOutputProj ω v hv))) x
      rw [(h1_fd.fun_sub h2_fd).fderiv]
      simp only [sub_apply, ContinuousLinearMap.proj_apply, sum_apply]
      have hlast_idx : (⟨v * a.val + (v - 1 - 0), block_offset_lt a.isLt (by omega)⟩ :
          Fin (ω * v)) =
          ⟨v * a.val + (v - 1), block_offset_lt a.isLt (Nat.sub_lt hv Nat.one_pos)⟩ := by
        ext; simp
      rw [hlast_idx, multiObserverVectorField_apply_last hv p x a, hp_fms a x hx]
      have hderiv_sum :
          (∑ r ∈ (Finset.Ico (0 + 1) v).attach,
            fderiv ℝ (iterMultiTotalDeriv ω v (r.val - (0 + 1))
              (fun w ↦ B a ⟨r.val, (Finset.mem_Ico.mp r.property).2⟩
                (multiOutputProj ω v hv w))) x (multiObserverVectorField ω v hv p x)) =
          ∑ r ∈ Finset.Ico 1 v,
            iterMultiTotalDeriv ω v r
              (fun w ↦ if hr : r < v then B a ⟨r, hr⟩ (multiOutputProj ω v hv w) else 0) x := by
        have hrhs := (Finset.sum_attach (Finset.Ico 1 v)
          (fun r ↦ iterMultiTotalDeriv ω v r
            (fun w ↦ if hr : r < v then B a ⟨r, hr⟩ (multiOutputProj ω v hv w) else 0) x)).symm
        rw [hrhs]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hr_mem := Finset.mem_Ico.mp r.property
        rw [fderiv_along_multiObserverVectorField_iter hv (by omega) (hB_smooth _ _) p x]
        have hsub : r.val - (0 + 1) + 1 = r.val := by omega
        rw [hsub]
        congr 1
        ext w
        simp [hr_mem.2]
      rw [hderiv_sum]
      have hsplit_v :
          (∑ r : Fin v,
            iterMultiTotalDeriv ω v r.val (fun w ↦ B a r (multiOutputProj ω v hv w)) x) =
          B a ⟨0, hv⟩ (multiOutputProj ω v hv x) +
          ∑ r ∈ Finset.Ico 1 v,
            iterMultiTotalDeriv ω v r
              (fun w ↦ if hr : r < v then B a ⟨r, hr⟩ (multiOutputProj ω v hv w) else 0) x := by
        have hfin :
            (∑ r : Fin v,
              iterMultiTotalDeriv ω v r.val (fun w ↦ B a r (multiOutputProj ω v hv w)) x) =
            ∑ r ∈ Finset.range v,
              iterMultiTotalDeriv ω v r
                (fun w ↦ if hr : r < v then B a ⟨r, hr⟩ (multiOutputProj ω v hv w) else 0) x := by
          rw [← Fin.sum_univ_eq_sum_range (fun r ↦
            iterMultiTotalDeriv ω v r
              (fun w ↦ if hr : r < v then B a ⟨r, hr⟩ (multiOutputProj ω v hv w) else 0) x) v]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          congr 1
          ext w
          simp [r.isLt]
        rw [hfin, ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hv,
          iterMultiTotalDeriv_zero]
        simp [hv]
      rw [hsplit_v, add_sub_cancel_right]
  · simp only [hk0, ↓reduceDIte]
    obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    have hsub_k : k - 1 = m := by omega
    simp only [hsub_k]
    by_cases hm_last : m + 2 = v
    · have hfn : (fun z ↦ multiFmsToOcfCoord ω v hv B z
          ⟨v * a.val + k, block_offset_lt a.isLt hk_lt⟩) =
          fun z ↦ z ⟨v * a.val, block_start_lt hv a.isLt⟩ := by
        ext z
        have h1 : (⟨v * a.val + k, block_offset_lt a.isLt hk_lt⟩ : Fin (ω * v)) =
            ⟨v * a.val + (v - 1), block_offset_lt a.isLt (Nat.sub_lt hv Nat.one_pos)⟩ := by
          ext
          dsimp
          omega
        rw [h1, multiFmsToOcfCoord_blockLast, multiOutputProj_apply]
      rw [hfn, (hasFDerivAt_apply _ x).fderiv, ContinuousLinearMap.proj_apply]
      let i0 : Fin (ω * v) := ⟨v * a.val + 0, block_offset_lt a.isLt hv⟩
      have hstart_eq : (⟨v * a.val, block_start_lt hv a.isLt⟩ : Fin (ω * v)) = i0 := by
        ext; simp [i0]
      rw [hstart_eq, multiObserverVectorField_apply_lt hv p x i0 (by
        dsimp [i0]
        rw [Nat.mul_mod_right]
        omega)]
      rw [multiFmsToOcfCoord_blockLt hv B x a m (by omega)]
      have hico : Finset.Ico (m + 1) v = {m + 1} := by
        have hv_eq : v = m + 1 + 1 := by omega
        rw [hv_eq, Nat.Ico_succ_singleton]
      have hsum_single :
          (∑ r ∈ (Finset.Ico (m + 1) v).attach,
            iterMultiTotalDeriv ω v (r.val - (m + 1))
              (fun w ↦ B a ⟨r.val, (Finset.mem_Ico.mp r.property).2⟩
                (multiOutputProj ω v hv w)) x) =
          B a ⟨m + 1, by omega⟩ (multiOutputProj ω v hv x) := by
        rw [Finset.sum_eq_single ⟨m + 1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩]
        · simp [iterMultiTotalDeriv_zero]
        · intro r _ hr_ne
          exfalso
          apply hr_ne
          ext
          have hr_mem : r.val ∈ ({m + 1} : Finset ℕ) := hico ▸ r.property
          exact Finset.mem_singleton.mp hr_mem
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ _))
      rw [hsum_single]
      have hidx1 : (⟨v * a.val + (v - 1 - m), block_offset_lt a.isLt (by omega)⟩ : Fin (ω * v)) =
          ⟨i0.val + 1, by dsimp [i0]; exact block_offset_lt a.isLt (by omega)⟩ := by
        ext
        dsimp [i0]
        omega
      have hk_fin : (⟨k, hk_lt⟩ : Fin v) = ⟨m + 1, by omega⟩ := Fin.ext hm_eq
      rw [hidx1, hk_fin, sub_add_cancel]
    · have hm_lt2 : m + 2 < v := by omega
      have hfn : (fun z ↦ multiFmsToOcfCoord ω v hv B z
          ⟨v * a.val + k, block_offset_lt a.isLt hk_lt⟩) =
          fun z ↦ z ⟨v * a.val + (v - 1 - (m + 1)), block_offset_lt a.isLt (by omega)⟩ -
            ∑ r ∈ (Finset.Ico (m + 2) v).attach,
              iterMultiTotalDeriv ω v (r.val - (m + 2))
                (fun w ↦ B a ⟨r.val, (Finset.mem_Ico.mp r.property).2⟩
                  (multiOutputProj ω v hv w)) z := by
        ext z
        have hk_idx : (⟨v * a.val + k, block_offset_lt a.isLt hk_lt⟩ : Fin (ω * v)) =
            ⟨v * a.val + (m + 1), block_offset_lt a.isLt (by omega)⟩ := by
          ext; dsimp; omega
        rw [hk_idx]
        exact multiFmsToOcfCoord_blockLt hv B z a (m + 1) hm_lt2
      rw [hfn]
      have h1_fd : HasFDerivAt
          (fun z : Fin (ω * v) → ℝ ↦
            z ⟨v * a.val + (v - 1 - (m + 1)), block_offset_lt a.isLt (by omega)⟩)
          (ContinuousLinearMap.proj (R := ℝ) (ι := Fin (ω * v)) (φ := fun _ ↦ ℝ)
            ⟨v * a.val + (v - 1 - (m + 1)), block_offset_lt a.isLt (by omega)⟩) x :=
        hasFDerivAt_apply (𝕜 := ℝ) (ι := Fin (ω * v)) (F' := fun _ ↦ ℝ) _ x
      have h2_fd : HasFDerivAt
          (fun z : Fin (ω * v) → ℝ ↦ ∑ r ∈ (Finset.Ico (m + 2) v).attach,
            iterMultiTotalDeriv ω v (r.val - (m + 2))
              (fun w ↦ B a ⟨r.val, (Finset.mem_Ico.mp r.property).2⟩
                (multiOutputProj ω v hv w)) z)
          (∑ r ∈ (Finset.Ico (m + 2) v).attach,
            fderiv ℝ (iterMultiTotalDeriv ω v (r.val - (m + 2))
              (fun w ↦ B a ⟨r.val, (Finset.mem_Ico.mp r.property).2⟩
                (multiOutputProj ω v hv w))) x) x :=
        hasFDerivAt_sum_real _ _
          (fun r _ ↦ contDiff_iterMultiTotalDeriv ω v _
            ((hB_smooth _ _).comp (contDiff_multiOutputProj ω v hv))) x
      rw [(h1_fd.fun_sub h2_fd).fderiv]
      simp only [sub_apply, ContinuousLinearMap.proj_apply, sum_apply]
      rw [multiObserverVectorField_apply_lt hv p x _ (by
        rw [block_mod_eq a.val (by omega)]
        omega)]
      have hidx_next :
          (⟨v * a.val + (v - 1 - (m + 1)) + 1, by
            have hlt : v * a.val + (v - 1 - (m + 1)) + 1 = v * a.val + (v - 1 - m) := by omega
            rw [hlt]
            exact block_offset_lt a.isLt (by omega)⟩ : Fin (ω * v)) =
          ⟨v * a.val + (v - 1 - m), block_offset_lt a.isLt (by omega)⟩ := by
        ext
        dsimp
        omega
      rw [hidx_next, multiFmsToOcfCoord_blockLt hv B x a m (by omega)]
      have hderiv_sum :
          (∑ r ∈ (Finset.Ico (m + 2) v).attach,
            fderiv ℝ (iterMultiTotalDeriv ω v (r.val - (m + 2))
              (fun w ↦ B a ⟨r.val, (Finset.mem_Ico.mp r.property).2⟩
                (multiOutputProj ω v hv w))) x (multiObserverVectorField ω v hv p x)) =
          ∑ r ∈ Finset.Ico (m + 2) v,
            iterMultiTotalDeriv ω v (r - (m + 1))
              (fun w ↦ if hr : r < v then B a ⟨r, hr⟩ (multiOutputProj ω v hv w) else 0) x := by
        have hrhs := (Finset.sum_attach (Finset.Ico (m + 2) v)
          (fun r ↦ iterMultiTotalDeriv ω v (r - (m + 1))
            (fun w ↦ if hr : r < v then B a ⟨r, hr⟩ (multiOutputProj ω v hv w) else 0) x)).symm
        rw [hrhs]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hr_mem := Finset.mem_Ico.mp r.property
        rw [fderiv_along_multiObserverVectorField_iter hv (by omega) (hB_smooth _ _) p x]
        have hsub : r.val - (m + 2) + 1 = r.val - (m + 1) := by omega
        rw [hsub]
        congr 1
        ext w
        simp [hr_mem.2]
      have hsum_m :
          (∑ r ∈ (Finset.Ico (m + 1) v).attach,
            iterMultiTotalDeriv ω v (r.val - (m + 1))
              (fun w ↦ B a ⟨r.val, (Finset.mem_Ico.mp r.property).2⟩
                (multiOutputProj ω v hv w)) x) =
          B a ⟨m + 1, by omega⟩ (multiOutputProj ω v hv x) +
          ∑ r ∈ Finset.Ico (m + 2) v,
            iterMultiTotalDeriv ω v (r - (m + 1))
              (fun w ↦ if hr : r < v then B a ⟨r, hr⟩ (multiOutputProj ω v hv w) else 0) x := by
        have hleft_eq :
            (∑ r ∈ (Finset.Ico (m + 1) v).attach,
              iterMultiTotalDeriv ω v (r.val - (m + 1))
                (fun w ↦ B a ⟨r.val, (Finset.mem_Ico.mp r.property).2⟩
                  (multiOutputProj ω v hv w)) x) =
            ∑ r ∈ Finset.Ico (m + 1) v,
              iterMultiTotalDeriv ω v (r - (m + 1))
                (fun w ↦ if hr : r < v then B a ⟨r, hr⟩ (multiOutputProj ω v hv w) else 0) x := by
          rw [← Finset.sum_attach (Finset.Ico (m + 1) v) (fun r ↦
            iterMultiTotalDeriv ω v (r - (m + 1))
              (fun w ↦ if hr : r < v then B a ⟨r, hr⟩ (multiOutputProj ω v hv w) else 0) x)]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          have hr_lt := (Finset.mem_Ico.mp r.property).2
          congr 1
          ext w
          simp [hr_lt]
        rw [hleft_eq, Finset.sum_eq_sum_Ico_succ_bot (by omega : m + 1 < v)]
        simp [iterMultiTotalDeriv_zero, (by omega : m + 1 < v)]
      have hk_fin : (⟨k, hk_lt⟩ : Fin v) = ⟨m + 1, by omega⟩ := Fin.ext hm_eq
      rw [hderiv_sum, hsum_m, hk_fin]
      ring

private lemma multiFmsToOcfCoord_depends_on_nhds {ω v : ℕ} (hv : 0 < v)
    {B₁ B₂ : Fin ω → Fin v → (Fin ω → ℝ) → ℝ} {x : Fin (ω * v) → ℝ}
    (hB_nhds : ∀ (a : Fin ω) (r : Fin v),
      ∀ᶠ y in nhds (multiOutputProj ω v hv x), B₁ a r y = B₂ a r y) :
    multiFmsToOcfCoord ω v hv B₁ x = multiFmsToOcfCoord ω v hv B₂ x := by
  ext i
  let a : Fin ω := ⟨i.val / v, (Nat.div_lt_iff_lt_mul hv).mpr i.isLt⟩
  let k := i.val % v
  have hk_lt : k < v := Nat.mod_lt _ hv
  have hi_eq : i = ⟨v * a.val + k, block_offset_lt a.isLt hk_lt⟩ := by
    ext
    exact (Nat.div_add_mod i.val v).symm
  rw [hi_eq]
  by_cases hk1 : k + 1 = v
  · have hi_last : (⟨v * a.val + k, block_offset_lt a.isLt hk_lt⟩ : Fin (ω * v)) =
        ⟨v * a.val + (v - 1), block_offset_lt a.isLt (Nat.sub_lt hv Nat.one_pos)⟩ := by
      ext; dsimp; omega
    rw [hi_last, multiFmsToOcfCoord_blockLast, multiFmsToOcfCoord_blockLast]
  · rw [multiFmsToOcfCoord_blockLt hv B₁ x a k (by omega),
      multiFmsToOcfCoord_blockLt hv B₂ x a k (by omega)]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hpre : (fun w : Fin (ω * v) → ℝ ↦
        B₁ a ⟨r.val, (Finset.mem_Ico.mp r.property).2⟩ (multiOutputProj ω v hv w)) =ᶠ[nhds x]
        fun w ↦ B₂ a ⟨r.val, (Finset.mem_Ico.mp r.property).2⟩ (multiOutputProj ω v hv w) :=
      (contDiff_multiOutputProj ω v hv).continuous.continuousAt.preimage_mem_nhds
        (hB_nhds a ⟨r.val, (Finset.mem_Ico.mp r.property).2⟩)
    exact (iterMultiTotalDeriv_congr_eventuallyEq (r.val - (k + 1)) hpre).self_of_nhds

/-- **Local Multi-Output FMS-to-OCF Diffeomorphism and Pushforward on Open Regions**: when `B`
is smooth on an open output set `U_y ⊆ ℝ^ω` containing `multiOutputProj ω v hv x₀` and
`p_a(x) = ∑_{r=0}^{v-1} D^r B_{a, r}(y)` on an open neighborhood `Ω` of `x₀`, restricting
`multiFmsToOcfCoord ω v hv B` around `x₀` yields a smooth `OpenPartialHomeomorph` pushing
`multiObserverVectorField ω v hv p` forward into the Kronecker-structured multi-output OCF
`ż = (I_ω ⊗ A_0) z + α((I_ω ⊗ C_0) z)`, `y = (I_ω ⊗ C_0) z` (`app3`). -/
theorem exists_multiFmsToOcfLocalHomeomorph (ω v : ℕ) (hv : 0 < v)
    {Ω : Set (Fin (ω * v) → ℝ)} (hΩ_open : IsOpen Ω)
    {U_y : Set (Fin ω → ℝ)} (hUy_open : IsOpen U_y)
    {B : Fin ω → Fin v → (Fin ω → ℝ) → ℝ}
    (hB : ∀ a r, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (B a r) U_y)
    {p : Fin ω → (Fin (ω * v) → ℝ) → ℝ}
    (hp_eq : ∀ a, ∀ x ∈ Ω, p a x = ∑ r : Fin v,
      iterMultiTotalDeriv ω v r.val (fun w ↦ B a r (multiOutputProj ω v hv w)) x)
    {x₀ : Fin (ω * v) → ℝ} (hx₀ : x₀ ∈ Ω) (hx₀_Uy : multiOutputProj ω v hv x₀ ∈ U_y) :
    ∃ Φ : OpenPartialHomeomorph (Fin (ω * v) → ℝ) (Fin (ω * v) → ℝ),
      x₀ ∈ Φ.source ∧
      Φ.source ⊆ Ω ∧
      (∀ x ∈ Φ.source, multiOutputProj ω v hv x ∈ U_y) ∧
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ Φ.source ∧
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ.symm Φ.target ∧
      (∀ x ∈ Φ.source, Φ x = multiFmsToOcfCoord ω v hv B x) ∧
      (∀ x ∈ Φ.source,
        fderiv ℝ Φ x (multiObserverVectorField ω v hv p x) =
          multiOcfMatrixA ω v *ᵥ Φ x +
            fun i ↦ B ⟨i.val / v, (Nat.div_lt_iff_lt_mul hv).mpr i.isLt⟩
              ⟨i.val % v, Nat.mod_lt _ hv⟩ (multiOcfMatrixC ω v *ᵥ Φ x)) ∧
      (∀ x ∈ Φ.source, multiOutputProj ω v hv x = multiOcfMatrixC ω v *ᵥ Φ x) := by
  let y₀ : Fin ω → ℝ := multiOutputProj ω v hv x₀
  obtain ⟨ρ, hρ, hball_Uy⟩ := Metric.nhds_basis_ball.mem_iff.mp (hUy_open.mem_nhds hx₀_Uy)
  choose B_ext hB_ext_smooth hB_ext_eq using fun (ar : Fin ω × Fin v) ↦
    exists_smooth_extension_from_ball y₀ hρ ((hB ar.1 ar.2).mono hball_Uy)
  let φ_glob := multiFmsToOcfHomeomorph ω v hv (fun a r ↦ B_ext (a, r))
    (fun a r ↦ hB_ext_smooth (a, r))
  let V : Set (Fin (ω * v) → ℝ) := Ω ∩ multiOutputProj ω v hv ⁻¹' Metric.ball y₀ (ρ / 4)
  have hV_open : IsOpen V :=
    hΩ_open.inter (Metric.isOpen_ball.preimage (contDiff_multiOutputProj ω v hv).continuous)
  have hx₀_V : x₀ ∈ V := ⟨hx₀, Metric.mem_ball_self (by positivity)⟩
  let Φ : OpenPartialHomeomorph (Fin (ω * v) → ℝ) (Fin (ω * v) → ℝ) := φ_glob.restrOpen V hV_open
  have hΦ_src : Φ.source = V := by
    simp only [Φ, OpenPartialHomeomorph.restrOpen_source, Set.inter_eq_right]
    rw [multiFmsToOcfHomeomorph_source]
    exact Set.subset_univ _
  have hΦ_eq_B : ∀ x ∈ Φ.source, Φ x = multiFmsToOcfCoord ω v hv B x := by
    intro x hx
    rw [hΦ_src] at hx
    have hΦx : Φ x = φ_glob x := rfl
    rw [hΦx, multiFmsToOcfHomeomorph_apply]
    refine multiFmsToOcfCoord_depends_on_nhds hv fun a r ↦ ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds hx.2] with y hy
    exact hB_ext_eq (a, r) y hy
  have hp_ext_eq : ∀ a, ∀ x ∈ Φ.source, p a x = ∑ r : Fin v,
      iterMultiTotalDeriv ω v r.val
        (fun w ↦ B_ext (a, r) (multiOutputProj ω v hv w)) x := by
    intro a x hx
    rw [hΦ_src] at hx
    rw [hp_eq a x hx.1]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hB_nhds : (fun w ↦ B a r (multiOutputProj ω v hv w)) =ᶠ[nhds x]
        fun w ↦ B_ext (a, r) (multiOutputProj ω v hv w) := by
      have hpre : multiOutputProj ω v hv ⁻¹' Metric.ball y₀ (ρ / 4) ∈ nhds x :=
        (contDiff_multiOutputProj ω v hv).continuous.continuousAt.preimage_mem_nhds
          (Metric.isOpen_ball.mem_nhds hx.2)
      filter_upwards [hpre] with w hw
      exact (hB_ext_eq (a, r) (multiOutputProj ω v hv w) hw).symm
    exact (iterMultiTotalDeriv_congr_eventuallyEq r.val hB_nhds).self_of_nhds
  refine ⟨Φ, ?_, ?_, ?_, ?_, ?_, hΦ_eq_B, ?_, ?_⟩
  · rw [hΦ_src]; exact hx₀_V
  · intro x hx; rw [hΦ_src] at hx; exact hx.1
  · intro x hx; rw [hΦ_src] at hx
    exact hball_Uy (Metric.mem_ball.mpr (by have := Metric.mem_ball.mp hx.2; linarith))
  · exact (contDiffOn_multiFmsToOcfHomeomorph ω v hv (fun a r ↦ B_ext (a, r))
      (fun a r ↦ hB_ext_smooth (a, r))).mono (by simp [Φ])
  · intro z hz
    have hz_tgt : z ∈ φ_glob.target := by simp [φ_glob]
    exact (contDiffOn_multiFmsToOcfHomeomorph_symm ω v hv (fun a r ↦ B_ext (a, r))
      (fun a r ↦ hB_ext_smooth (a, r)) z hz_tgt).mono
      (by intro w _; simp)
  · intro x hx
    have hev : (Φ : (Fin (ω * v) → ℝ) → (Fin (ω * v) → ℝ)) =ᶠ[nhds x]
        multiFmsToOcfCoord ω v hv (fun a r ↦ B_ext (a, r)) := by
      filter_upwards [Φ.open_source.mem_nhds hx] with y _
      exact multiFmsToOcfHomeomorph_apply ω v hv (fun a r ↦ B_ext (a, r))
        (fun a r ↦ hB_ext_smooth (a, r)) y
    rw [hev.fderiv_eq]
    have hpush := multiFmsToOcf_transform ω v hv (fun a r ↦ hB_ext_smooth (a, r))
      (fun a _ _ ↦ rfl) (Set.mem_univ x)
    have hφ_x : Φ x = multiFmsToOcfCoord ω v hv (fun a r ↦ B_ext (a, r)) x :=
      multiFmsToOcfHomeomorph_apply ω v hv (fun a r ↦ B_ext (a, r))
        (fun a r ↦ hB_ext_smooth (a, r)) x
    have hx_V : x ∈ V := hΦ_src ▸ hx
    have hobs_eq : multiObserverVectorField ω v hv p x =
        multiObserverVectorField ω v hv (fun a w ↦ ∑ r : Fin v,
          iterMultiTotalDeriv ω v r.val
            (fun u ↦ B_ext (a, r) (multiOutputProj ω v hv u)) w) x := by
      ext i
      by_cases hi : i.val % v + 1 < v
      · rw [multiObserverVectorField_apply_lt hv p x i hi,
          multiObserverVectorField_apply_lt hv _ x i hi]
      · have hmod_last : i.val % v = v - 1 := by have := Nat.mod_lt i.val hv; omega
        let a : Fin ω := ⟨i.val / v, (Nat.div_lt_iff_lt_mul hv).mpr i.isLt⟩
        have hi_eq : i =
            ⟨v * a.val + (v - 1),
              block_offset_lt a.isLt (Nat.sub_lt hv Nat.one_pos)⟩ := by
          ext
          have hdm := Nat.div_add_mod i.val v
          dsimp [a]
          omega
        rw [hi_eq, multiObserverVectorField_apply_last hv p x a,
          multiObserverVectorField_apply_last hv _ x a, hp_ext_eq a x hx]
    rw [hobs_eq, hpush, ← hφ_x]
    congr 1
    ext i
    rw [hφ_x, multiOcfMatrixC_mulVec_multiFmsToOcfCoord hv]
    exact hB_ext_eq _ (multiOutputProj ω v hv x) hx_V.2
  · intro x hx
    have hΦx : Φ x = φ_glob x := rfl
    rw [hΦx, multiFmsToOcfHomeomorph_apply]
    exact (multiOcfMatrixC_mulVec_multiFmsToOcfCoord hv _ x).symm

/-- **Combined Theorem 3 and Appendix C (`thm:PHm` + `app3`)**: on an open region `Ω ⊆ ℝ^{ω v}`
closed under fiberwise segments to `Σ` and section path-integral segments, if `p` satisfies
`SatisfiesMultiPascalHessian ω v hv p Ω`, then around every `x₀ ∈ Ω` the explicit path-integral
generators `B_{k, r} = multiPascalHessianB ω v hv p k r` define a smooth local diffeomorphism
`Φ` transforming the multi-output observer system into Kronecker-structured multi-output OCF. -/
theorem thm_multiPascalHessian_ocf_transform (ω v : ℕ) (hv : 0 < v)
    {p : Fin ω → (Fin (ω * v) → ℝ) → ℝ}
    {Ω : Set (Fin (ω * v) → ℝ)} (hΩ_open : IsOpen Ω)
    (hp : ∀ k, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (p k) Ω)
    (hΩ_fiber : ∀ x ∈ Ω, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      multiSectionEmbed ω v hv (multiOutputProj ω v hv x) +
        t • (x - multiSectionEmbed ω v hv (multiOutputProj ω v hv x)) ∈ Ω)
    (hΩ_sec : ∀ x ∈ Ω, ∀ j : Fin ω, ∀ s ∈ Set.uIcc (0 : ℝ) (multiOutputProj ω v hv x j),
      multiSectionEmbed ω v hv (prefixOutputVec j (multiOutputProj ω v hv x) s) ∈ Ω)
    (hph : SatisfiesMultiPascalHessian ω v hv p Ω)
    {x₀ : Fin (ω * v) → ℝ} (hx₀ : x₀ ∈ Ω) :
    ∃ Φ : OpenPartialHomeomorph (Fin (ω * v) → ℝ) (Fin (ω * v) → ℝ),
      x₀ ∈ Φ.source ∧
      Φ.source ⊆ Ω ∧
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ Φ.source ∧
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ.symm Φ.target ∧
      (∀ x ∈ Φ.source,
        Φ x = multiFmsToOcfCoord ω v hv (multiPascalHessianB ω v hv p) x) ∧
      (∀ x ∈ Φ.source,
        fderiv ℝ Φ x (multiObserverVectorField ω v hv p x) =
          multiOcfMatrixA ω v *ᵥ Φ x +
            fun i ↦ multiPascalHessianB ω v hv p
              ⟨i.val / v, (Nat.div_lt_iff_lt_mul hv).mpr i.isLt⟩
              ⟨i.val % v, Nat.mod_lt _ hv⟩ (multiOcfMatrixC ω v *ᵥ Φ x)) ∧
      (∀ x ∈ Φ.source, multiOutputProj ω v hv x = multiOcfMatrixC ω v *ᵥ Φ x) := by
  have hopen_img : IsOpen (multiOutputProj ω v hv '' Ω) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨z, hz, rfl⟩
    have hz_sec : multiSectionEmbed ω v hv (multiOutputProj ω v hv z) ∈ Ω := by
      simpa using hΩ_fiber z hz 0 (Set.left_mem_Icc.mpr zero_le_one)
    obtain ⟨ρz, hρz, hballz⟩ := Metric.nhds_basis_ball.mem_iff.mp (hΩ_open.mem_nhds hz_sec)
    refine Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρz)) ?_
    intro w hw
    refine ⟨multiSectionEmbed ω v hv w, hballz ?_, multiOutputProj_multiSectionEmbed hv w⟩
    rw [Metric.mem_ball, dist_pi_lt_iff hρz] at hw ⊢
    intro q
    rw [multiSectionEmbed_apply, multiSectionEmbed_apply]
    split_ifs with hmod
    · simpa using hw _
    · rw [Real.dist_eq, sub_self, abs_zero]
      exact hρz
  obtain ⟨hB_on, hdecomp⟩ :=
    multiPascalHessian_decomposition_eq ω v hv hΩ_open hp hΩ_fiber hΩ_sec hph
  exact exists_multiFmsToOcfLocalHomeomorph ω v hv hΩ_open hopen_img
    hB_on hdecomp hx₀ ⟨x₀, hx₀, rfl⟩ |>.imp fun Φ ⟨hx₀_src, hsrc_sub, _, hΦ_smooth, hΦ_symm,
      hΦ_eq, hpush, hout⟩ ↦ ⟨hx₀_src, hsrc_sub, hΦ_smooth, hΦ_symm, hΦ_eq, hpush, hout⟩

end Papers.arxiv_2608_18804
