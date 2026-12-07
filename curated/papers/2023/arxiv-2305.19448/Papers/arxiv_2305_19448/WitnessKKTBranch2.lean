module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zawadi Mdoe, Dinesh Krishnamoorthy,
   Johannes Jäschke, "Stability Properties of the Adaptive Horizon Multi-Stage MPC",
   arXiv:2305.19448, https://arxiv.org/abs/2305.19448, DOI:
   https://doi.org/10.1016/j.jprocont.2023.103002. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Papers.arxiv_2305_19448.WitnessKKTBranch
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Hull
/-!
# Parametric KKT Branch for `N = 2` on the Witness Problem
Constructs `witHorizonNLPBranch2 : HorizonNLPBranch witProb witPlant 0 2` (`nw = 26, np = 18,
ne = 16, ni = 17`) on the concrete 2D nonlinear witness problem `witProb`, verifying Assumption 4C
(LICQ, strict complementarity, and SSOSC) and `HorizonNLPBranch` correspondence at `N = 2`.
-/
public section
open Filter Metric Set Dynamics Optimization ODE Matrix
open scoped Topology BigOperators Matrix InnerProductSpace
namespace Papers.arxiv_2305_19448
local notation "Euc " n:arg => EuclideanSpace ℝ (Fin n)
section Horizon2Helpers
private lemma norm_sq_euc2 (v : Euc 2) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]; simp
private lemma norm_sq_euc_eq {n : ℕ} (v : Euc n) : ‖v‖ ^ 2 = ∑ k : Fin n, v k ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
private lemma cd2_sum_univ {α : Type*} [Fintype α] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : α → E → ℝ} (hf : ∀ a, ContDiff ℝ 2 (f a)) :
    ContDiff ℝ 2 (fun x ↦ ∑ a : α, f a x) := ContDiff.sum fun a _ ↦ hf a
private lemma hasDerivAt_mul_zero {φ ψ : ℝ → ℝ} (hφ : DifferentiableAt ℝ φ 0)
    (hψ : DifferentiableAt ℝ ψ 0) (hφ0 : φ 0 = 0) (hψ0 : ψ 0 = 0) :
    HasDerivAt (fun t ↦ φ t * ψ t) 0 0 := by
  have h := hφ.hasDerivAt.mul hψ.hasDerivAt
  rw [hφ0, hψ0, mul_zero, zero_mul, add_zero] at h; exact h
private lemma hasDerivAt_euc2_inner_zero {nw : ℕ} {F H : Euc nw → Euc 2} {w q : Euc nw}
    (hF : ContDiff ℝ 2 F) (hH : ContDiff ℝ 2 H) (hFw : F w = 0) (hHw : H w = 0) :
    HasDerivAt (fun t : ℝ ↦ ⟪F (w + t • q), H (w + t • q)⟫_ℝ) 0 0 := by
  have hlin : DifferentiableAt ℝ (fun t : ℝ ↦ w + t • q) 0 :=
    ((hasDerivAt_id (0 : ℝ)).smul_const q).const_add w |>.differentiableAt
  have hFw' := (hF.differentiable (by norm_num) (w + (0 : ℝ) • q)).comp (0 : ℝ) hlin
  have hHw' := (hH.differentiable (by norm_num) (w + (0 : ℝ) • q)).comp (0 : ℝ) hlin
  have h0 := hasDerivAt_mul_zero ((pEuc 0).differentiableAt.comp (0 : ℝ) hFw')
    ((pEuc 0).differentiableAt.comp (0 : ℝ) hHw') (by simp [hFw]) (by simp [hHw])
  have h1 := hasDerivAt_mul_zero ((pEuc 1).differentiableAt.comp (0 : ℝ) hFw')
    ((pEuc 1).differentiableAt.comp (0 : ℝ) hHw') (by simp [hFw]) (by simp [hHw])
  have hadd := h0.add h1; rw [add_zero] at hadd
  refine hadd.congr_of_eventuallyEq (Eventually.of_forall fun t : ℝ ↦ ?_)
  simp [PiLp.inner_apply, Fin.sum_univ_two]; ring
private lemma hasDerivAt_mul_right_zero {φ ψ : ℝ → ℝ} (hφ : DifferentiableAt ℝ φ 0)
    (hψ0 : ψ 0 = 0) (hψd : HasDerivAt ψ 0 0) : HasDerivAt (fun t ↦ φ t * ψ t) 0 0 := by
  have h := hφ.hasDerivAt.mul hψd
  rw [hψ0, mul_zero, mul_zero, add_zero] at h; exact h
private lemma fderiv_mul_deriv2_zero {nw : ℕ} {f h : Euc nw → ℝ} {w q : Euc nw}
    (hf : ContDiff ℝ 2 f) (hh : ContDiff ℝ 2 h) (hfw : f w = 0) (hhw : h w = 0)
    (hdh : fderiv ℝ h w q = 0) : fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ f z * h z) y) w q q = 0 := by
  let g : Euc nw → ℝ := fun z ↦ f z * h z; have hg : ContDiff ℝ 2 g := hf.mul hh
  let φ : ℝ → ℝ := fun t ↦ f (w + t • q); let ψ : ℝ → ℝ := fun t ↦ h (w + t • q)
  let φ' : ℝ → ℝ := fun t ↦ fderiv ℝ f (w + t • q) q
  let ψ' : ℝ → ℝ := fun t ↦ fderiv ℝ h (w + t • q) q
  have hlin_cd : ContDiff ℝ 2 (fun t : ℝ ↦ w + t • q) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hder : ∀ t : ℝ, fderiv ℝ g (w + t • q) q = φ' t * ψ t + φ t * ψ' t := fun t ↦ by
    have hfd := (hf.differentiable (by norm_num) (w + t • q)).hasFDerivAt
    have hhd := (hh.differentiable (by norm_num) (w + t • q)).hasFDerivAt
    have hq := congrArg (fun L : StrongDual ℝ (Euc nw) ↦ L q) (hfd.fun_mul hhd).fderiv
    change fderiv ℝ g (w + t • q) q = f (w + t • q) * ψ' t + h (w + t • q) * φ' t at hq
    rw [hq]; ring
  have hf1 : DifferentiableAt ℝ (fderiv ℝ g) w :=
    (hg.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hlin0 : HasDerivAt (fun t : ℝ ↦ w + t • q) q 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const q).const_add w
  have ha : HasDerivAt (fun t : ℝ ↦ fderiv ℝ g (w + t • q) q)
      (fderiv ℝ (fun y ↦ fderiv ℝ g y) w q q) 0 := by
    have hf1' : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) w) (w + (0 : ℝ) • q) := by
      simpa using hf1.hasFDerivAt
    exact (ContinuousLinearMap.apply ℝ ℝ q).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (hf1'.comp_hasDerivAt (0 : ℝ) hlin0)
  have hφd : DifferentiableAt ℝ φ 0 := (hf.comp hlin_cd).differentiable (by norm_num) 0
  have hψ0d : HasDerivAt ψ 0 0 := by
    have hhd : HasFDerivAt h (fderiv ℝ h w) (w + (0 : ℝ) • q) := by
      simpa using (hh.differentiable (by norm_num) w).hasFDerivAt
    have hcomp := hhd.comp_hasDerivAt (0 : ℝ) hlin0; rw [hdh] at hcomp; exact hcomp
  have hφ'd : DifferentiableAt ℝ φ' 0 := (ContinuousLinearMap.apply ℝ ℝ q).differentiableAt.comp 0
    (((hf.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).comp 0
      (hlin_cd.differentiable (by norm_num) 0))
  have hψ'd : DifferentiableAt ℝ ψ' 0 := (ContinuousLinearMap.apply ℝ ℝ q).differentiableAt.comp 0
    (((hh.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).comp 0
      (hlin_cd.differentiable (by norm_num) 0))
  have hb := (hasDerivAt_mul_right_zero hφ'd (by simp [ψ, hhw]) hψ0d).add
    (hasDerivAt_mul_zero hφd hψ'd (by simp [φ, hfw]) (by simp [ψ', hdh]))
  rw [add_zero] at hb
  refine ha.unique (hb.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_))
  change (fderiv ℝ g (w + t • q)) q = φ' t * ψ t + φ t * ψ' t
  exact hder t
private lemma fderiv_euc2_inner_deriv2_zero {nw : ℕ} {F H : Euc nw → Euc 2} {w q : Euc nw}
    (hF : ContDiff ℝ 2 F) (hH : ContDiff ℝ 2 H) (hFw : F w = 0) (hHw : H w = 0)
    (hdH : fderiv ℝ H w q = 0) :
    fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ ⟪F z, H z⟫_ℝ) y) w q q = 0 := by
  have hFc : ∀ a : Fin 2, ContDiff ℝ 2 (fun z ↦ F z a) := fun a ↦ (pEuc a).contDiff.comp hF
  have hHc : ∀ a : Fin 2, ContDiff ℝ 2 (fun z ↦ H z a) := fun a ↦ (pEuc a).contDiff.comp hH
  have hdHc : ∀ a : Fin 2, fderiv ℝ (fun z ↦ H z a) w q = 0 := fun a ↦ by
    have h1 := ((pEuc a).hasFDerivAt.comp w (hH.differentiable (by norm_num) w).hasFDerivAt).fderiv
    rw [show (fun z ↦ (H z).ofLp a) = (⇑(pEuc a) ∘ H) from rfl, h1]; simp [hdH]
  have heq : (fun z : Euc nw ↦ ⟪F z, H z⟫_ℝ) = fun z ↦ F z 0 * H z 0 + F z 1 * H z 1 :=
    funext fun z ↦ by simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  have h0 := (hFc 0).mul (hHc 0); have h1 := (hFc 1).mul (hHc 1)
  have hsum : (fun y ↦ fderiv ℝ (fun z ↦ F z 0 * H z 0 + F z 1 * H z 1) y) =
      fun y ↦ fderiv ℝ (fun z ↦ F z 0 * H z 0) y + fderiv ℝ (fun z ↦ F z 1 * H z 1) y :=
    funext fun y ↦ fderiv_fun_add (h0.differentiable (by norm_num) y)
      (h1.differentiable (by norm_num) y)
  rw [heq, hsum, fderiv_fun_add
    ((h0.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
    ((h1.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)]
  simp only [add_apply]
  rw [fderiv_mul_deriv2_zero (hFc 0) (hHc 0) (by simp [hFw]) (by simp [hHw]) (hdHc 0),
    fderiv_mul_deriv2_zero (hFc 1) (hHc 1) (by simp [hFw]) (by simp [hHw]) (hdHc 1), add_zero]
private lemma fderiv_fderiv_add_apply {nw : ℕ} {A B : Euc nw → ℝ} {w q : Euc nw}
    (hA : ContDiff ℝ 2 A) (hB : ContDiff ℝ 2 B) :
    fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ A z + B z) y) w q q =
      fderiv ℝ (fun y ↦ fderiv ℝ A y) w q q + fderiv ℝ (fun y ↦ fderiv ℝ B y) w q q := by
  have heq : (fun y ↦ fderiv ℝ (fun z ↦ A z + B z) y) = fun y ↦ fderiv ℝ A y + fderiv ℝ B y :=
    funext fun y ↦ fderiv_fun_add (hA.differentiable (by norm_num) y)
      (hB.differentiable (by norm_num) y)
  rw [heq, fderiv_fun_add
    ((hA.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
    ((hB.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)]
  simp
private lemma fderiv_fderiv_sum_apply {α : Type*} [Fintype α] {nw : ℕ} {f : α → Euc nw → ℝ}
    {w q : Euc nw} (hf : ∀ a, ContDiff ℝ 2 (f a)) :
    fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ ∑ a : α, f a z) y) w q q =
      ∑ a : α, fderiv ℝ (fun y ↦ fderiv ℝ (f a) y) w q q := by
  have heq : (fun y ↦ fderiv ℝ (fun z ↦ ∑ a : α, f a z) y) = fun y ↦ ∑ a : α, fderiv ℝ (f a) y :=
    funext fun y ↦ fderiv_fun_sum (fun a _ ↦ (hf a).differentiable (by norm_num) y)
  rw [heq, fderiv_fun_sum fun a _ ↦
    ((hf a).contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero]
  simp
private lemma sum_fin16_eq (f : Fin 16 → ℝ) : ∑ i : Fin 16, f i =
    (∑ c : Fin 2 → Fin 2, ∑ a : Fin 2, f ⟨(cTo4 c).1 * 2 + a.1, by have := (cTo4 c).isLt; omega⟩)
    + ∑ c : Fin 2 → Fin 2, ∑ a : Fin 2,
      f ⟨8 + ((cTo4 c).1 * 2 + a.1), by have := (cTo4 c).isLt; omega⟩ := by
  have hs1 := sum_fin8_eq fun i : Fin 8 ↦ f ⟨i.1, by omega⟩
  have hs2 := sum_fin8_eq fun i : Fin 8 ↦ f ⟨8 + i.1, by omega⟩
  rw [← hs1, ← hs2]; simp only [Fin.sum_univ_eight]
  rw [show (∑ i : Fin 16, f i) = ∑ i : Fin (8 + 8), f i from rfl, Fin.sum_univ_add]
  simp [Fin.sum_univ_eight]
end Horizon2Helpers
section Horizon2Branch
private noncomputable def b2X (p : Euc 18) : Euc 2 := mk2 (p 0) (p 1)
private noncomputable def b2D0 (p : Euc 18) (c : Fin 2 → Fin 2) : Euc 2 :=
  mk2 (p ⟨2 + 2 * (cTo4 c).1, by omega⟩) (p ⟨3 + 2 * (cTo4 c).1, by omega⟩)
private noncomputable def b2D1 (p : Euc 18) (c : Fin 2 → Fin 2) : Euc 2 :=
  mk2 (p ⟨10 + 2 * (cTo4 c).1, by omega⟩) (p ⟨11 + 2 * (cTo4 c).1, by omega⟩)
private noncomputable def b2U0 (w : Euc 26) : Euc 2 := mk2 (w 0) (w 1)
private noncomputable def b2U1 (w : Euc 26) (c : Fin 2 → Fin 2) : Euc 2 :=
  mk2 (w ⟨2 + 2 * (cTo4 c).1, by omega⟩) (w ⟨3 + 2 * (cTo4 c).1, by omega⟩)
private noncomputable def b2Z1 (w : Euc 26) (c : Fin 2 → Fin 2) : Euc 2 :=
  mk2 (w ⟨10 + 2 * (cTo4 c).1, by omega⟩) (w ⟨11 + 2 * (cTo4 c).1, by omega⟩)
private noncomputable def b2Z2 (w : Euc 26) (c : Fin 2 → Fin 2) : Euc 2 :=
  mk2 (w ⟨18 + 2 * (cTo4 c).1, by omega⟩) (w ⟨19 + 2 * (cTo4 c).1, by omega⟩)
@[simp] private lemma b2U0_add (a b : Euc 26) : b2U0 (a + b) = b2U0 a + b2U0 b := by
  ext i; fin_cases i <;> rfl
@[simp] private lemma b2U0_smul (t : ℝ) (a : Euc 26) : b2U0 (t • a) = t • b2U0 a := by
  ext i; fin_cases i <;> rfl
@[simp] private lemma b2U1_add (a b : Euc 26) (c : Fin 2 → Fin 2) :
    b2U1 (a + b) c = b2U1 a c + b2U1 b c := by ext i; fin_cases i <;> rfl
@[simp] private lemma b2U1_smul (t : ℝ) (a : Euc 26) (c : Fin 2 → Fin 2) :
    b2U1 (t • a) c = t • b2U1 a c := by ext i; fin_cases i <;> rfl
@[simp] private lemma b2Z1_add (a b : Euc 26) (c : Fin 2 → Fin 2) :
    b2Z1 (a + b) c = b2Z1 a c + b2Z1 b c := by ext i; fin_cases i <;> rfl
@[simp] private lemma b2Z1_smul (t : ℝ) (a : Euc 26) (c : Fin 2 → Fin 2) :
    b2Z1 (t • a) c = t • b2Z1 a c := by ext i; fin_cases i <;> rfl
@[simp] private lemma b2Z2_add (a b : Euc 26) (c : Fin 2 → Fin 2) :
    b2Z2 (a + b) c = b2Z2 a c + b2Z2 b c := by ext i; fin_cases i <;> rfl
@[simp] private lemma b2Z2_smul (t : ℝ) (a : Euc 26) (c : Fin 2 → Fin 2) :
    b2Z2 (t • a) c = t • b2Z2 a c := by ext i; fin_cases i <;> rfl
private noncomputable def b2Encode (x : Euc 2) (d : (Fin 2 → Fin 2) → ℕ → Euc 2) : Euc 18 :=
  mkEuc fun k : Fin 18 ↦
    if h : k.1 < 2 then x ⟨k.1, h⟩
    else if k.1 < 10 then d (cFromNat ((k.1 - 2) / 2)) 0 ⟨(k.1 - 2) % 2, by omega⟩
    else d (cFromNat ((k.1 - 10) / 2)) 1 ⟨(k.1 - 10) % 2, by omega⟩
@[simp] private lemma b2X_encode (x : Euc 2) (d : (Fin 2 → Fin 2) → ℕ → Euc 2) :
    b2X (b2Encode x d) = x := by ext i; fin_cases i <;> rfl
@[simp] private lemma b2D0_encode (x : Euc 2) (d : (Fin 2 → Fin 2) → ℕ → Euc 2)
    (c : Fin 2 → Fin 2) : b2D0 (b2Encode x d) c = d c 0 := by
  ext a; have hlt := (cTo4 c).isLt; fin_cases a
  · dsimp only [b2D0, b2Encode, mkEuc_apply]
    have h1 : ¬ 2 + 2 * (cTo4 c).1 < 2 := by omega
    have h2 : 2 + 2 * (cTo4 c).1 < 10 := by omega
    simp [h1, h2]
  · dsimp only [b2D0, b2Encode, mkEuc_apply]
    have h1 : ¬ 3 + 2 * (cTo4 c).1 < 2 := by omega
    have h2 : 3 + 2 * (cTo4 c).1 < 10 := by omega
    simp [h1, h2, show (3 + 2 * (cTo4 c).1 - 2) / 2 = (cTo4 c).1 by omega,
      show (3 + 2 * (cTo4 c).1 - 2) % 2 = 1 by omega]
@[simp] private lemma b2D1_encode (x : Euc 2) (d : (Fin 2 → Fin 2) → ℕ → Euc 2)
    (c : Fin 2 → Fin 2) : b2D1 (b2Encode x d) c = d c 1 := by
  ext a; have hlt := (cTo4 c).isLt; fin_cases a
  · dsimp only [b2D1, b2Encode, mkEuc_apply]
    have h1 : ¬ 10 + 2 * (cTo4 c).1 < 2 := by omega
    have h2 : ¬ 10 + 2 * (cTo4 c).1 < 10 := by omega
    simp [h1, h2]
  · dsimp only [b2D1, b2Encode, mkEuc_apply]
    have h1 : ¬ 11 + 2 * (cTo4 c).1 < 2 := by omega
    have h2 : ¬ 11 + 2 * (cTo4 c).1 < 10 := by omega
    simp [h1, h2, show (11 + 2 * (cTo4 c).1 - 10) / 2 = (cTo4 c).1 by omega,
      show (11 + 2 * (cTo4 c).1 - 10) % 2 = 1 by omega]
private noncomputable def b2J (wp : Euc 26 × Euc 18) : ℝ :=
  ∑ c : Fin 2 → Fin 2, (1 / 4 : ℝ) * (witTerm (b2Z2 wp.1 c) (b2D1 wp.2 c) +
    witStage (b2X wp.2) (b2U0 wp.1) (b2D0 wp.2 c) +
    witStage (b2Z1 wp.1 c) (b2U1 wp.1 c) (b2D1 wp.2 c))
private noncomputable def b2H (i : Fin 16) (wp : Euc 26 × Euc 18) : ℝ :=
  if i.1 < 8 then
    let c := cFromNat (i.1 / 2); let a : Fin 2 := ⟨i.1 % 2, by omega⟩
    (b2Z1 wp.1 c - witDyn (b2X wp.2) (b2U0 wp.1) (b2D0 wp.2 c)) a
  else
    let c := cFromNat ((i.1 - 8) / 2); let a : Fin 2 := ⟨i.1 % 2, by omega⟩
    (b2Z2 wp.1 c - witDyn (b2Z1 wp.1 c) (b2U1 wp.1 c) (b2D1 wp.2 c)) a
private noncomputable def b2G (j : Fin 17) (wp : Euc 26 × Euc 18) : ℝ :=
  if j.1 = 0 then ‖b2U0 wp.1‖ ^ 2 - 4
  else if j.1 < 5 then ‖b2U1 wp.1 (cFromNat (j.1 - 1))‖ ^ 2 - 4
  else if j.1 < 9 then ‖b2Z1 wp.1 (cFromNat (j.1 - 5))‖ ^ 2 - 1
  else if j.1 < 13 then ‖b2Z2 wp.1 (cFromNat (j.1 - 9))‖ ^ 2 - 1
  else ‖b2Z2 wp.1 (cFromNat (j.1 - 13))‖ ^ 2 - 1 / 4
private noncomputable def b2WStar (p : Euc 18) : Euc 26 :=
  mkEuc fun k : Fin 26 ↦
    if h : k.1 < 2 then witKf (b2X p) ⟨k.1, h⟩
    else if k.1 < 10 then
      let c := cFromNat ((k.1 - 2) / 2)
      witKf (witDyn (b2X p) (witKf (b2X p)) (b2D0 p c)) ⟨(k.1 - 2) % 2, by omega⟩
    else if k.1 < 18 then
      let c := cFromNat ((k.1 - 10) / 2)
      witDyn (b2X p) (witKf (b2X p)) (b2D0 p c) ⟨(k.1 - 10) % 2, by omega⟩
    else
      let c := cFromNat ((k.1 - 18) / 2)
      let z1 := witDyn (b2X p) (witKf (b2X p)) (b2D0 p c)
      witDyn z1 (witKf z1) (b2D1 p c) ⟨(k.1 - 18) % 2, by omega⟩
private noncomputable def b2LamStar (p : Euc 18) (i : Fin 16) : ℝ :=
  if i.1 < 8 then -b2Z1 (b2WStar p) (cFromNat (i.1 / 2)) ⟨i.1 % 2, by omega⟩
  else -b2Z2 (b2WStar p) (cFromNat ((i.1 - 8) / 2)) ⟨i.1 % 2, by omega⟩
@[simp] private lemma b2U0_wStar (p : Euc 18) : b2U0 (b2WStar p) = witKf (b2X p) := by
  ext a; fin_cases a <;> rfl
@[simp] private lemma b2Z1_wStar (p : Euc 18) (c : Fin 2 → Fin 2) :
    b2Z1 (b2WStar p) c = witDyn (b2X p) (witKf (b2X p)) (b2D0 p c) := by
  ext a; have hlt := (cTo4 c).isLt; fin_cases a
  · dsimp only [b2Z1, b2WStar, mkEuc_apply]
    have h1 : ¬ 10 + 2 * (cTo4 c).1 < 2 := by omega
    have h2 : ¬ 10 + 2 * (cTo4 c).1 < 10 := by omega
    have h3 : 10 + 2 * (cTo4 c).1 < 18 := by omega
    simp [h1, h2, h3]
  · dsimp only [b2Z1, b2WStar, mkEuc_apply]
    have h1 : ¬ 11 + 2 * (cTo4 c).1 < 2 := by omega
    have h2 : ¬ 11 + 2 * (cTo4 c).1 < 10 := by omega
    have h3 : 11 + 2 * (cTo4 c).1 < 18 := by omega
    simp [h1, h2, h3, show (11 + 2 * (cTo4 c).1 - 10) / 2 = (cTo4 c).1 by omega,
      show (11 + 2 * (cTo4 c).1 - 10) % 2 = 1 by omega]
@[simp] private lemma b2U1_wStar (p : Euc 18) (c : Fin 2 → Fin 2) :
    b2U1 (b2WStar p) c = witKf (b2Z1 (b2WStar p) c) := by
  ext a; have hlt := (cTo4 c).isLt; rw [b2Z1_wStar]; fin_cases a
  · dsimp only [b2U1, b2WStar, mkEuc_apply]
    have h1 : ¬ 2 + 2 * (cTo4 c).1 < 2 := by omega
    have h2 : 2 + 2 * (cTo4 c).1 < 10 := by omega
    simp [h1, h2]
  · dsimp only [b2U1, b2WStar, mkEuc_apply]
    have h1 : ¬ 3 + 2 * (cTo4 c).1 < 2 := by omega
    have h2 : 3 + 2 * (cTo4 c).1 < 10 := by omega
    simp [h1, h2, show (3 + 2 * (cTo4 c).1 - 2) / 2 = (cTo4 c).1 by omega,
      show (3 + 2 * (cTo4 c).1 - 2) % 2 = 1 by omega]
@[simp] private lemma b2Z2_wStar (p : Euc 18) (c : Fin 2 → Fin 2) :
    b2Z2 (b2WStar p) c = witDyn (b2Z1 (b2WStar p) c) (witKf (b2Z1 (b2WStar p) c)) (b2D1 p c) := by
  ext a; have hlt := (cTo4 c).isLt; rw [b2Z1_wStar]; fin_cases a
  · dsimp only [b2Z2, b2WStar, mkEuc_apply]
    have h1 : ¬ 18 + 2 * (cTo4 c).1 < 2 := by omega
    have h2 : ¬ 18 + 2 * (cTo4 c).1 < 10 := by omega
    have h3 : ¬ 18 + 2 * (cTo4 c).1 < 18 := by omega
    simp [h1, h2, h3]
  · dsimp only [b2Z2, b2WStar, mkEuc_apply]
    have h1 : ¬ 19 + 2 * (cTo4 c).1 < 2 := by omega
    have h2 : ¬ 19 + 2 * (cTo4 c).1 < 10 := by omega
    have h3 : ¬ 19 + 2 * (cTo4 c).1 < 18 := by omega
    simp [h1, h2, h3, show (19 + 2 * (cTo4 c).1 - 18) / 2 = (cTo4 c).1 by omega,
      show (19 + 2 * (cTo4 c).1 - 18) % 2 = 1 by omega]
private lemma b2_g_lt_zero {p : Euc 18} (hp : p ∈ boxK 18) (j : Fin 17) :
    b2G j (b2WStar p, p) < 0 := by
  have hpb := mem_boxK_iff.mp hp
  have hx0 : |b2X p 0| ≤ 1 := hpb 0; have hx1 : |b2X p 1| ≤ 1 := hpb 1
  have hz1_bd : ∀ c, |b2Z1 (b2WStar p) c 0| ≤ 7 / 16 ∧ b2Z1 (b2WStar p) c 1 = 0 ∧
      ‖b2Z1 (b2WStar p) c‖ ^ 2 < 1 / 4 := fun c ↦ by
    have hlt := (cTo4 c).isLt
    have hd0 : |b2D0 p c 0| ≤ 1 := hpb ⟨2 + 2 * (cTo4 c).1, by omega⟩
    have hg : |witG0 (b2X p) (b2D0 p c)| ≤ 7 / 16 :=
      (witG0_abs_le_of_coord hx0 hd0).trans (by linarith [abs_nonneg (b2X p 0)])
    rw [b2Z1_wStar]; refine ⟨hg, by simp [witDyn_def, witKf_def], ?_⟩
    rw [norm_sq_euc2]
    simp only [witDyn_def, witKf_def, mk2_zero, mk2_one, add_neg_cancel, mul_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    nlinarith [sq_abs (witG0 (b2X p) (b2D0 p c)), abs_nonneg (witG0 (b2X p) (b2D0 p c))]
  have hz2_lt : ∀ c, ‖b2Z2 (b2WStar p) c‖ ^ 2 < 1 / 4 := fun c ↦ by
    have hlt := (cTo4 c).isLt
    have hd1 : |b2D1 p c 0| ≤ 1 := hpb ⟨10 + 2 * (cTo4 c).1, by omega⟩
    have hg : |witG0 (b2Z1 (b2WStar p) c) (b2D1 p c)| < 1 / 2 :=
      (witG0_abs_le_of_coord ((hz1_bd c).1.trans (by norm_num)) hd1).trans_lt
        (by linarith [(hz1_bd c).1])
    rw [b2Z2_wStar, norm_sq_euc2]
    simp only [witDyn_def, witKf_def, mk2_zero, mk2_one, add_neg_cancel, mul_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    have h2 : |witG0 (b2Z1 (b2WStar p) c) (b2D1 p c)| ^ 2 < (1 / 2 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hg (abs_nonneg _) two_ne_zero
    rw [sq_abs] at h2; linarith
  dsimp only [b2G]; split_ifs with h0 h1 h2 h3
  · rw [b2U0_wStar, norm_sq_euc2]; simp only [witKf_def, mk2_zero, mk2_one, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, even_two, Even.neg_pow, zero_add]
    nlinarith [sq_abs (b2X p 1), abs_nonneg (b2X p 1), hx1]
  · rw [b2U1_wStar, norm_sq_euc2]; simp [witDyn_def, witKf_def]
  · linarith [(hz1_bd (cFromNat (j.1 - 5))).2.2]
  · linarith [hz2_lt (cFromNat (j.1 - 9))]
  · exact sub_neg.mpr (hz2_lt (cFromNat (j.1 - 13)))
private noncomputable def b2F1 (p : Euc 18) (c : Fin 2 → Fin 2) (y : Euc 26) : Euc 2 :=
  witDyn (b2X p) (b2U0 y) (b2D0 p c) - b2Z1 (b2WStar p) c
private noncomputable def b2H1 (p : Euc 18) (c : Fin 2 → Fin 2) (y : Euc 26) : Euc 2 :=
  b2Z1 y c - witDyn (b2X p) (b2U0 y) (b2D0 p c)
private noncomputable def b2F2 (p : Euc 18) (c : Fin 2 → Fin 2) (y : Euc 26) : Euc 2 :=
  witDyn (b2Z1 y c) (b2U1 y c) (b2D1 p c) - b2Z2 (b2WStar p) c
private noncomputable def b2H2 (p : Euc 18) (c : Fin 2 → Fin 2) (y : Euc 26) : Euc 2 :=
  b2Z2 y c - witDyn (b2Z1 y c) (b2U1 y c) (b2D1 p c)
private noncomputable def b2L0 (p : Euc 18) (y : Euc 26) : ℝ :=
  2 * ‖b2X p‖ ^ 2 + ∑ c : Fin 2 → Fin 2, (1 / 4 : ℝ) * (b2U0 y 0 ^ 2 +
    (9 / 8 : ℝ) * (b2U0 y 1 + b2X p 1) ^ 2 + b2U1 y c 0 ^ 2 +
    (9 / 8 : ℝ) * (b2U1 y c 1 + b2Z1 y c 1) ^ 2)
private lemma b2_lag_decomp (p : Euc 18) (y : Euc 26) :
    leConLagrangian b2J b2H b2G y (b2LamStar p) 0 p = b2L0 p y + ∑ c : Fin 2 → Fin 2,
      (⟪b2F1 p c y, b2H1 p c y⟫_ℝ + (1 / 2 : ℝ) * ⟪b2H1 p c y, b2H1 p c y⟫_ℝ +
        ⟪b2F2 p c y, b2H2 p c y⟫_ℝ + (1 / 2 : ℝ) * ⟪b2H2 p c y, b2H2 p c y⟫_ℝ) := by
  have hterm : ∀ c : Fin 2 → Fin 2,
      (1 / 4 : ℝ) * (witTerm (b2Z2 y c) (b2D1 p c) +
        witStage (b2X p) (b2U0 y) (b2D0 p c) + witStage (b2Z1 y c) (b2U1 y c) (b2D1 p c)) +
      (∑ a : Fin 2, b2LamStar p ⟨(cTo4 c).1 * 2 + a.1, by have := (cTo4 c).isLt; omega⟩ *
        b2H ⟨(cTo4 c).1 * 2 + a.1, by have := (cTo4 c).isLt; omega⟩ (y, p)) +
      (∑ a : Fin 2, b2LamStar p ⟨8 + ((cTo4 c).1 * 2 + a.1), by have := (cTo4 c).isLt; omega⟩ *
        b2H ⟨8 + ((cTo4 c).1 * 2 + a.1), by have := (cTo4 c).isLt; omega⟩ (y, p)) =
      (1 / 4 : ℝ) * (2 * ‖b2X p‖ ^ 2 + b2U0 y 0 ^ 2 + (9 / 8 : ℝ) * (b2U0 y 1 + b2X p 1) ^ 2 +
        b2U1 y c 0 ^ 2 + (9 / 8 : ℝ) * (b2U1 y c 1 + b2Z1 y c 1) ^ 2) +
      (⟪b2F1 p c y, b2H1 p c y⟫_ℝ + (1 / 2 : ℝ) * ⟪b2H1 p c y, b2H1 p c y⟫_ℝ +
        ⟪b2F2 p c y, b2H2 p c y⟫_ℝ + (1 / 2 : ℝ) * ⟪b2H2 p c y, b2H2 p c y⟫_ℝ) := fun c ↦ by
    have hlt := (cTo4 c).isLt
    have hlo0 : (cTo4 c).1 * 2 + 0 < 8 := by omega
    have hlo1 : (cTo4 c).1 * 2 + 1 < 8 := by omega
    have hhi0 : ¬ 8 + ((cTo4 c).1 * 2 + 0) < 8 := by omega
    have hhi1 : ¬ 8 + ((cTo4 c).1 * 2 + 1) < 8 := by omega
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [b2LamStar, b2H, Fin.val_zero, Fin.val_one,
      ite_eq_left_iff.mpr (fun h ↦ absurd hlo0 h), ite_eq_left_iff.mpr (fun h ↦ absurd hlo1 h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hhi0), ite_eq_right_iff.mpr (fun h ↦ absurd h hhi1)]
    simp only [Nat.add_zero, show ((cTo4 c).1 * 2) / 2 = (cTo4 c).1 by omega,
      show ((cTo4 c).1 * 2 + 1) / 2 = (cTo4 c).1 by omega,
      show (8 + (cTo4 c).1 * 2 - 8) / 2 = (cTo4 c).1 by omega,
      show (8 + ((cTo4 c).1 * 2 + 1) - 8) / 2 = (cTo4 c).1 by omega,
      show ((cTo4 c).1 * 2) % 2 = 0 by omega, show ((cTo4 c).1 * 2 + 1) % 2 = 1 by omega,
      show (8 + (cTo4 c).1 * 2) % 2 = 0 by omega,
      show (8 + ((cTo4 c).1 * 2 + 1)) % 2 = 1 by omega, cFromNat_cTo4]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, b2F1, b2H1,
      b2F2, b2H2, PiLp.sub_apply, witTerm_def, witStage_def, witDyn_def, witKf_def, norm_sq_euc2,
      mk2_apply]
    norm_num; ring
  simp only [leConLagrangian_apply, b2J, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  rw [sum_fin16_eq, ← add_assoc (a := ∑ c, _), ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hsc : ∑ c : Fin 2 → Fin 2, (((1 / 4 : ℝ) * (witTerm (b2Z2 y c) (b2D1 p c) +
      witStage (b2X p) (b2U0 y) (b2D0 p c) + witStage (b2Z1 y c) (b2U1 y c) (b2D1 p c)) +
      ∑ a : Fin 2, b2LamStar p ⟨(cTo4 c).1 * 2 + a.1, by have := (cTo4 c).isLt; omega⟩ *
        b2H ⟨(cTo4 c).1 * 2 + a.1, by have := (cTo4 c).isLt; omega⟩ (y, p)) +
      ∑ a : Fin 2, b2LamStar p ⟨8 + ((cTo4 c).1 * 2 + a.1), by have := (cTo4 c).isLt; omega⟩ *
        b2H ⟨8 + ((cTo4 c).1 * 2 + a.1), by have := (cTo4 c).isLt; omega⟩ (y, p)) =
      ∑ c : Fin 2 → Fin 2, ((1 / 4 : ℝ) * (2 * ‖b2X p‖ ^ 2 + b2U0 y 0 ^ 2 +
        (9 / 8 : ℝ) * (b2U0 y 1 + b2X p 1) ^ 2 + b2U1 y c 0 ^ 2 +
        (9 / 8 : ℝ) * (b2U1 y c 1 + b2Z1 y c 1) ^ 2) +
        (⟪b2F1 p c y, b2H1 p c y⟫_ℝ + (1 / 2 : ℝ) * ⟪b2H1 p c y, b2H1 p c y⟫_ℝ +
          ⟪b2F2 p c y, b2H2 p c y⟫_ℝ + (1 / 2 : ℝ) * ⟪b2H2 p c y, b2H2 p c y⟫_ℝ)) :=
    Finset.sum_congr rfl fun c _ ↦ hterm c
  rw [hsc]; simp only [Finset.sum_add_distrib, b2L0, mul_add, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
  ring
private lemma b2F1_cd (p : Euc 18) (c : Fin 2 → Fin 2) : ContDiff ℝ 2 (b2F1 p c) := by
  have h1 : b2F1 p c = fun y ↦ (witG0 (b2X p) (b2D0 p c) - b2Z1 (b2WStar p) c 0) • eUnit 0 +
      ((1 / 4 : ℝ) * (b2X p 1 + y 1) - b2Z1 (b2WStar p) c 1) • eUnit 1 := funext fun y ↦ by
    ext a; fin_cases a <;> simp [b2F1, witDyn_def, b2U0]
  rw [h1]
  exact contDiff_const.add (((contDiff_const.mul (contDiff_const.add (pEuc 1).contDiff)).sub
    contDiff_const).smul contDiff_const)
private lemma b2H1_cd (p : Euc 18) (c : Fin 2 → Fin 2) : ContDiff ℝ 2 (b2H1 p c) := by
  have h1 : b2H1 p c = fun y ↦ (y ⟨10 + 2 * (cTo4 c).1, by omega⟩ -
      witG0 (b2X p) (b2D0 p c)) • eUnit 0 + (y ⟨11 + 2 * (cTo4 c).1, by omega⟩ -
        (1 / 4 : ℝ) * (b2X p 1 + y 1)) • eUnit 1 := funext fun y ↦ by
    ext a; fin_cases a <;> simp [b2H1, b2Z1, witDyn_def, b2U0]
  rw [h1]
  exact (((pEuc _).contDiff.sub contDiff_const).smul contDiff_const).add
    (((pEuc _).contDiff.sub (contDiff_const.mul (contDiff_const.add (pEuc 1).contDiff))).smul
      contDiff_const)
private lemma b2F2_cd (p : Euc 18) (c : Fin 2 → Fin 2) : ContDiff ℝ 2 (b2F2 p c) := by
  have h1 : b2F2 p c = fun y ↦ (witG0 (b2Z1 y c) (b2D1 p c) - b2Z2 (b2WStar p) c 0) • eUnit 0 +
      ((1 / 4 : ℝ) * (y ⟨11 + 2 * (cTo4 c).1, by omega⟩ +
        y ⟨3 + 2 * (cTo4 c).1, by omega⟩) - b2Z2 (b2WStar p) c 1) • eUnit 1 := funext fun y ↦ by
    ext a; fin_cases a <;> simp [b2F2, witDyn_def, b2Z1, b2U1]
  rw [h1]
  exact (((witG0_cd (pEuc _).contDiff contDiff_const).sub contDiff_const).smul contDiff_const).add
    (((contDiff_const.mul ((pEuc _).contDiff.add (pEuc _).contDiff)).sub contDiff_const).smul
      contDiff_const)
private lemma b2H2_cd (p : Euc 18) (c : Fin 2 → Fin 2) : ContDiff ℝ 2 (b2H2 p c) := by
  have h1 : b2H2 p c = fun y ↦ (y ⟨18 + 2 * (cTo4 c).1, by omega⟩ -
      witG0 (b2Z1 y c) (b2D1 p c)) • eUnit 0 + (y ⟨19 + 2 * (cTo4 c).1, by omega⟩ -
        (1 / 4 : ℝ) * (y ⟨11 + 2 * (cTo4 c).1, by omega⟩ +
          y ⟨3 + 2 * (cTo4 c).1, by omega⟩)) • eUnit 1 := funext fun y ↦ by
    ext a; fin_cases a <;> simp [b2H2, witDyn_def, b2Z1, b2U1, b2Z2]
  rw [h1]
  exact (((pEuc _).contDiff.sub (witG0_cd (pEuc _).contDiff contDiff_const)).smul
    contDiff_const).add (((pEuc _).contDiff.sub (contDiff_const.mul
      ((pEuc _).contDiff.add (pEuc _).contDiff))).smul contDiff_const)
private lemma b2L0_cd (p : Euc 18) : ContDiff ℝ 2 (b2L0 p) :=
  contDiff_const.add (cd2_sum_univ fun c ↦ contDiff_const.mul
    ((((((pEuc 0).contDiff.pow 2).add (contDiff_const.mul
      (((pEuc 1).contDiff.add contDiff_const).pow 2))).add
      ((pEuc ⟨2 + 2 * (cTo4 c).1, by omega⟩).contDiff.pow 2)).add
      (contDiff_const.mul (((pEuc ⟨3 + 2 * (cTo4 c).1, by omega⟩).contDiff.add
        (pEuc ⟨11 + 2 * (cTo4 c).1, by omega⟩).contDiff).pow 2)))))
private lemma b2L0_line (p : Euc 18) (q : Euc 26) (t : ℝ) :
    b2L0 p (b2WStar p + t • q) = 2 * ‖b2X p‖ ^ 2 + (∑ c : Fin 2 → Fin 2, (1 / 4 : ℝ) *
      (b2U0 q 0 ^ 2 + (9 / 8 : ℝ) * b2U0 q 1 ^ 2 + b2U1 q c 0 ^ 2 +
        (9 / 8 : ℝ) * (b2U1 q c 1 + b2Z1 q c 1) ^ 2)) * t ^ 2 := by
  have h1 : ∀ c : Fin 2 → Fin 2, b2U0 (b2WStar p + t • q) 0 ^ 2 +
      (9 / 8 : ℝ) * (b2U0 (b2WStar p + t • q) 1 + b2X p 1) ^ 2 +
      b2U1 (b2WStar p + t • q) c 0 ^ 2 +
      (9 / 8 : ℝ) * (b2U1 (b2WStar p + t • q) c 1 + b2Z1 (b2WStar p + t • q) c 1) ^ 2 =
      (b2U0 q 0 ^ 2 + (9 / 8 : ℝ) * b2U0 q 1 ^ 2 + b2U1 q c 0 ^ 2 +
        (9 / 8 : ℝ) * (b2U1 q c 1 + b2Z1 q c 1) ^ 2) * t ^ 2 := fun c ↦ by
    simp only [b2U0_add, b2U0_smul, b2U1_add, b2U1_smul, b2Z1_add, b2Z1_smul,
      b2U0_wStar, b2U1_wStar, b2Z1_wStar, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      witKf_def, witDyn_def, mk2_zero, mk2_one]
    ring
  simp only [b2L0, h1]; simp_rw [← mul_assoc]; rw [← Finset.sum_mul]
private lemma b2J_cd : ContDiff ℝ 2 b2J := by
  have heq : b2J = fun wp : Euc 26 × Euc 18 ↦ ∑ c : Fin 2 → Fin 2, (1 / 4 : ℝ) *
      (2 * (wp.1 ⟨18 + 2 * (cTo4 c).1, by omega⟩ ^ 2 +
          wp.1 ⟨19 + 2 * (cTo4 c).1, by omega⟩ ^ 2) +
        (2 * (wp.2 0 ^ 2 + wp.2 1 ^ 2) - 2 * witG0 (b2X wp.2) (b2D0 wp.2 c) ^ 2 +
          (wp.1 0 ^ 2 + (wp.1 1 + wp.2 1) ^ 2)) +
        (2 * (wp.1 ⟨10 + 2 * (cTo4 c).1, by omega⟩ ^ 2 +
            wp.1 ⟨11 + 2 * (cTo4 c).1, by omega⟩ ^ 2) -
          2 * witG0 (b2Z1 wp.1 c) (b2D1 wp.2 c) ^ 2 +
          (wp.1 ⟨2 + 2 * (cTo4 c).1, by omega⟩ ^ 2 +
            (wp.1 ⟨3 + 2 * (cTo4 c).1, by omega⟩ +
              wp.1 ⟨11 + 2 * (cTo4 c).1, by omega⟩) ^ 2))) := funext fun wp ↦
    Finset.sum_congr rfl fun c _ ↦ by
      simp only [witTerm_def, witStage_def, witKf_def, norm_sq_euc2, PiLp.sub_apply,
        sub_neg_eq_add, sub_zero, b2Z2, b2Z1, b2X, b2U0, b2U1, mk2_zero, mk2_one]
  rw [heq]; refine cd2_sum_univ fun c ↦ contDiff_const.mul <|
    (((contDiff_const.mul (((pEuc_fst_cd ⟨18 + 2 * (cTo4 c).1, by omega⟩).pow 2).add
      ((pEuc_fst_cd ⟨19 + 2 * (cTo4 c).1, by omega⟩).pow 2))).add <|
    ((contDiff_const.mul (((pEuc_snd_cd 0).pow 2).add ((pEuc_snd_cd 1).pow 2))).sub
      (contDiff_const.mul ((witG0_cd (pEuc_snd_cd 0)
        (pEuc_snd_cd ⟨2 + 2 * (cTo4 c).1, by omega⟩)).pow 2))).add
      (((pEuc_fst_cd 0).pow 2).add (((pEuc_fst_cd 1).add (pEuc_snd_cd 1)).pow 2))).add <|
    ((contDiff_const.mul (((pEuc_fst_cd ⟨10 + 2 * (cTo4 c).1, by omega⟩).pow 2).add
      ((pEuc_fst_cd ⟨11 + 2 * (cTo4 c).1, by omega⟩).pow 2))).sub
      (contDiff_const.mul ((witG0_cd (pEuc_fst_cd ⟨10 + 2 * (cTo4 c).1, by omega⟩)
        (pEuc_snd_cd ⟨10 + 2 * (cTo4 c).1, by omega⟩)).pow 2))).add
      (((pEuc_fst_cd ⟨2 + 2 * (cTo4 c).1, by omega⟩).pow 2).add
        (((pEuc_fst_cd ⟨3 + 2 * (cTo4 c).1, by omega⟩).add
          (pEuc_fst_cd ⟨11 + 2 * (cTo4 c).1, by omega⟩)).pow 2)))
private lemma b2H_cd (i : Fin 16) : ContDiff ℝ 2 (b2H i) := by
  by_cases hi : i.1 < 8
  · rcases Nat.mod_two_eq_zero_or_one i.1 with hm | hm
    · rw [show b2H i = fun wp ↦ wp.1 ⟨10 + 2 * (cTo4 (cFromNat (i.1 / 2))).1, by omega⟩ -
          witG0 (b2X wp.2) (b2D0 wp.2 (cFromNat (i.1 / 2))) from funext fun wp ↦ by
        dsimp only [b2H]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h),
          show (⟨i.1 % 2, by omega⟩ : Fin 2) = 0 from Fin.ext hm]
        simp [b2Z1, witDyn_def]]
      exact (pEuc_fst_cd _).sub (witG0_cd (pEuc_snd_cd 0) (pEuc_snd_cd _))
    · rw [show b2H i = fun wp ↦ wp.1 ⟨11 + 2 * (cTo4 (cFromNat (i.1 / 2))).1, by omega⟩ -
          (1 / 4 : ℝ) * (wp.2 1 + wp.1 1) from funext fun wp ↦ by
        dsimp only [b2H]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h),
          show (⟨i.1 % 2, by omega⟩ : Fin 2) = 1 from Fin.ext hm]
        simp [b2Z1, b2X, b2U0, witDyn_def]]
      exact (pEuc_fst_cd _).sub (contDiff_const.mul ((pEuc_snd_cd 1).add (pEuc_fst_cd 1)))
  · rcases Nat.mod_two_eq_zero_or_one i.1 with hm | hm
    · rw [show b2H i = fun wp ↦ wp.1 ⟨18 + 2 * (cTo4 (cFromNat ((i.1 - 8) / 2))).1, by omega⟩ -
          witG0 (b2Z1 wp.1 (cFromNat ((i.1 - 8) / 2)))
            (b2D1 wp.2 (cFromNat ((i.1 - 8) / 2))) from funext fun wp ↦ by
        dsimp only [b2H]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi),
          show (⟨i.1 % 2, by omega⟩ : Fin 2) = 0 from Fin.ext hm]
        simp [b2Z2, witDyn_def]]
      exact (pEuc_fst_cd _).sub (witG0_cd (pEuc_fst_cd _) (pEuc_snd_cd _))
    · rw [show b2H i = fun wp ↦ wp.1 ⟨19 + 2 * (cTo4 (cFromNat ((i.1 - 8) / 2))).1, by omega⟩ -
          (1 / 4 : ℝ) * (wp.1 ⟨11 + 2 * (cTo4 (cFromNat ((i.1 - 8) / 2))).1, by omega⟩ +
            wp.1 ⟨3 + 2 * (cTo4 (cFromNat ((i.1 - 8) / 2))).1, by omega⟩) from funext fun wp ↦ by
        dsimp only [b2H]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi),
          show (⟨i.1 % 2, by omega⟩ : Fin 2) = 1 from Fin.ext hm]
        simp [b2Z2, b2Z1, b2U1, witDyn_def]]
      exact (pEuc_fst_cd _).sub (contDiff_const.mul ((pEuc_fst_cd _).add (pEuc_fst_cd _)))
private lemma b2G_cd (j : Fin 17) : ContDiff ℝ 2 (b2G j) := by
  rw [show b2G j = if j.1 = 0 then fun wp ↦ (wp.1 0 ^ 2 + wp.1 1 ^ 2) - 4
      else if j.1 < 5 then fun wp ↦ (wp.1 ⟨2 + 2 * (cTo4 (cFromNat (j.1 - 1))).1, by omega⟩ ^ 2 +
        wp.1 ⟨3 + 2 * (cTo4 (cFromNat (j.1 - 1))).1, by omega⟩ ^ 2) - 4
      else if j.1 < 9 then fun wp ↦ (wp.1 ⟨10 + 2 * (cTo4 (cFromNat (j.1 - 5))).1, by omega⟩ ^ 2 +
        wp.1 ⟨11 + 2 * (cTo4 (cFromNat (j.1 - 5))).1, by omega⟩ ^ 2) - 1
      else if j.1 < 13 then fun wp ↦
        (wp.1 ⟨18 + 2 * (cTo4 (cFromNat (j.1 - 9))).1, by omega⟩ ^ 2 +
          wp.1 ⟨19 + 2 * (cTo4 (cFromNat (j.1 - 9))).1, by omega⟩ ^ 2) - 1
      else fun wp ↦ (wp.1 ⟨18 + 2 * (cTo4 (cFromNat (j.1 - 13))).1, by omega⟩ ^ 2 +
        wp.1 ⟨19 + 2 * (cTo4 (cFromNat (j.1 - 13))).1, by omega⟩ ^ 2) - 1 / 4 from funext fun wp ↦
    by dsimp only [b2G]; split_ifs <;> simp [norm_sq_euc2, b2U0, b2U1, b2Z1, b2Z2]]
  split_ifs <;> exact (((pEuc_fst_cd _).pow 2).add ((pEuc_fst_cd _).pow 2)).sub contDiff_const
private lemma b2_dw_zero_of_ker {p : Euc 18} {dw : Euc 26}
    (hk : ∀ i : Fin 16, fderiv ℝ (fun y ↦ b2H i (y, p)) (b2WStar p) dw = 0)
    (hle : ∑ c : Fin 2 → Fin 2, (1 / 4 : ℝ) * (b2U0 dw 0 ^ 2 + (9 / 8 : ℝ) * b2U0 dw 1 ^ 2 +
      b2U1 dw c 0 ^ 2 + (9 / 8 : ℝ) * (b2U1 dw c 1 + b2Z1 dw c 1) ^ 2) ≤ 0) : dw = 0 := by
  have hnn : ∀ c : Fin 2 → Fin 2, 0 ≤ (1 / 4 : ℝ) * (b2U0 dw 0 ^ 2 + (9 / 8 : ℝ) * b2U0 dw 1 ^ 2 +
      b2U1 dw c 0 ^ 2 + (9 / 8 : ℝ) * (b2U1 dw c 1 + b2Z1 dw c 1) ^ 2) := fun _ ↦ by positivity
  have hcz := (Finset.sum_eq_zero_iff_of_nonneg fun c _ ↦ hnn c).mp
    (le_antisymm hle (Finset.sum_nonneg fun c _ ↦ hnn c))
  have hc0 := hcz (fun _ ↦ 0) (Finset.mem_univ _)
  have hu00 : b2U0 dw 0 = 0 := sq_eq_zero_iff.mp <| by
    nlinarith [sq_nonneg (b2U0 dw 0), sq_nonneg (b2U0 dw 1),
      sq_nonneg (b2U1 dw (fun _ ↦ 0) 0), sq_nonneg (b2U1 dw (fun _ ↦ 0) 1 + b2Z1 dw (fun _ ↦ 0) 1)]
  have hu01 : b2U0 dw 1 = 0 := sq_eq_zero_iff.mp <| by
    nlinarith [sq_nonneg (b2U0 dw 0), sq_nonneg (b2U0 dw 1),
      sq_nonneg (b2U1 dw (fun _ ↦ 0) 0), sq_nonneg (b2U1 dw (fun _ ↦ 0) 1 + b2Z1 dw (fun _ ↦ 0) 1)]
  have hz1 : ∀ c : Fin 2 → Fin 2, b2Z1 dw c = 0 := fun c ↦ by
    have hlt := (cTo4 c).isLt
    have h0 := hk ⟨(cTo4 c).1 * 2, by omega⟩; have h1 := hk ⟨(cTo4 c).1 * 2 + 1, by omega⟩
    have ha0 : (fun y : Euc 26 ↦ b2H ⟨(cTo4 c).1 * 2, by omega⟩ (y, p)) =
        fun y ↦ y ⟨10 + 2 * (cTo4 c).1, by omega⟩ - witG0 (b2X p) (b2D0 p c) := funext fun y ↦ by
      dsimp only [b2H]; have hb : (cTo4 c).1 * 2 < 8 := by omega
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hb h),
        show (⟨((cTo4 c).1 * 2) % 2, by omega⟩ : Fin 2) = 0 from Fin.ext (by dsimp; omega)]
      simp [b2Z1, witDyn_def, show ((cTo4 c).1 * 2) / 2 = (cTo4 c).1 by omega]
    have ha1 : (fun y : Euc 26 ↦ b2H ⟨(cTo4 c).1 * 2 + 1, by omega⟩ (y, p)) =
        fun y ↦ y ⟨11 + 2 * (cTo4 c).1, by omega⟩ - (1 / 4 : ℝ) * (b2X p 1 + y 1) :=
      funext fun y ↦ by
        dsimp only [b2H]; have hb : (cTo4 c).1 * 2 + 1 < 8 := by omega
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hb h),
          show (⟨((cTo4 c).1 * 2 + 1) % 2, by omega⟩ : Fin 2) = 1 from Fin.ext (by dsimp; omega)]
        simp [b2Z1, b2U0, witDyn_def, show ((cTo4 c).1 * 2 + 1) / 2 = (cTo4 c).1 by omega]
    rw [ha0] at h0; rw [ha1] at h1
    have dz0 : dw ⟨10 + 2 * (cTo4 c).1, by omega⟩ = 0 := by
      have hf := fderiv_coord_sub_const_along ⟨10 + 2 * (cTo4 c).1, by omega⟩
        (fun _ ↦ witG0 (b2X p) (b2D0 p c)) (b2WStar p) dw (differentiableAt_const _) (fun _ ↦ rfl)
      linarith
    have dz1 : dw ⟨11 + 2 * (cTo4 c).1, by omega⟩ = 0 := by
      have hf := fderiv_coord_sub_const_along ⟨11 + 2 * (cTo4 c).1, by omega⟩
        (fun y ↦ (1 / 4 : ℝ) * (b2X p 1 + y 1)) (b2WStar p) dw
        (((pEuc 1).differentiableAt.const_add _).const_mul _) (fun t ↦ by
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, show dw 1 = b2U0 dw 1 from rfl,
            hu01, mul_zero, add_zero])
      linarith
    ext a; fin_cases a <;> simp [b2Z1, dz0, dz1]
  have hu1 : ∀ c : Fin 2 → Fin 2, b2U1 dw c = 0 := fun c ↦ by
    have hc := hcz c (Finset.mem_univ c)
    have h0 : b2U1 dw c 0 = 0 := sq_eq_zero_iff.mp <| by
      nlinarith [sq_nonneg (b2U0 dw 0), sq_nonneg (b2U0 dw 1),
        sq_nonneg (b2U1 dw c 0), sq_nonneg (b2U1 dw c 1 + b2Z1 dw c 1)]
    have h1 : b2U1 dw c 1 + b2Z1 dw c 1 = 0 := sq_eq_zero_iff.mp <| by
      nlinarith [sq_nonneg (b2U0 dw 0), sq_nonneg (b2U0 dw 1),
        sq_nonneg (b2U1 dw c 0), sq_nonneg (b2U1 dw c 1 + b2Z1 dw c 1)]
    have hz11 : b2Z1 dw c 1 = 0 := by rw [hz1 c]; rfl
    ext a; fin_cases a
    · exact h0
    · change (b2U1 dw c).ofLp 1 = 0; linarith
  have hz2 : ∀ c : Fin 2 → Fin 2, b2Z2 dw c = 0 := fun c ↦ by
    have hlt := (cTo4 c).isLt
    have h0 := hk ⟨8 + (cTo4 c).1 * 2, by omega⟩; have h1 := hk ⟨8 + ((cTo4 c).1 * 2 + 1), by omega⟩
    have ha0 : (fun y : Euc 26 ↦ b2H ⟨8 + (cTo4 c).1 * 2, by omega⟩ (y, p)) =
        fun y ↦ y ⟨18 + 2 * (cTo4 c).1, by omega⟩ - witG0 (b2Z1 y c) (b2D1 p c) :=
      funext fun y ↦ by
        dsimp only [b2H]; have hb : ¬ 8 + (cTo4 c).1 * 2 < 8 := by omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hb),
          show (⟨(8 + (cTo4 c).1 * 2) % 2, by omega⟩ : Fin 2) = 0 from Fin.ext (by dsimp; omega)]
        simp [b2Z2, witDyn_def, show ((cTo4 c).1 * 2) / 2 = (cTo4 c).1 by omega]
    have ha1 : (fun y : Euc 26 ↦ b2H ⟨8 + ((cTo4 c).1 * 2 + 1), by omega⟩ (y, p)) =
        fun y ↦ y ⟨19 + 2 * (cTo4 c).1, by omega⟩ - (1 / 4 : ℝ) *
          (y ⟨11 + 2 * (cTo4 c).1, by omega⟩ + y ⟨3 + 2 * (cTo4 c).1, by omega⟩) :=
      funext fun y ↦ by
        dsimp only [b2H]; have hb : ¬ 8 + ((cTo4 c).1 * 2 + 1) < 8 := by omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hb), show (⟨(8 + ((cTo4 c).1 * 2 + 1)) % 2,
          by omega⟩ : Fin 2) = 1 from Fin.ext (by dsimp; omega)]
        simp [b2Z2, b2Z1, b2U1, witDyn_def,
          show ((cTo4 c).1 * 2 + 1) / 2 = (cTo4 c).1 by omega]
    rw [ha0] at h0; rw [ha1] at h1
    have hzc0 : dw ⟨10 + 2 * (cTo4 c).1, by omega⟩ = 0 :=
      congrFun (congrArg WithLp.ofLp (hz1 c)) 0
    have hzc1 : dw ⟨11 + 2 * (cTo4 c).1, by omega⟩ = 0 :=
      congrFun (congrArg WithLp.ofLp (hz1 c)) 1
    have huc1 : dw ⟨3 + 2 * (cTo4 c).1, by omega⟩ = 0 :=
      congrFun (congrArg WithLp.ofLp (hu1 c)) 1
    have dz0 : dw ⟨18 + 2 * (cTo4 c).1, by omega⟩ = 0 := by
      have hf := fderiv_coord_sub_const_along ⟨18 + 2 * (cTo4 c).1, by omega⟩
        (fun y ↦ witG0 (b2Z1 y c) (b2D1 p c)) (b2WStar p) dw
        ((witG0_cd (pEuc _).contDiff contDiff_const).differentiable (by norm_num) _)
        (fun t ↦ by simp [b2Z1, hzc0, hzc1])
      linarith
    have dz1 : dw ⟨19 + 2 * (cTo4 c).1, by omega⟩ = 0 := by
      have hf := fderiv_coord_sub_const_along ⟨19 + 2 * (cTo4 c).1, by omega⟩
        (fun y ↦ (1 / 4 : ℝ) * (y ⟨11 + 2 * (cTo4 c).1, by omega⟩ +
          y ⟨3 + 2 * (cTo4 c).1, by omega⟩)) (b2WStar p) dw
        (((pEuc _).differentiableAt.add (pEuc _).differentiableAt).const_mul _)
        (fun t ↦ by simp [hzc1, huc1])
      linarith
    ext a; fin_cases a <;> simp [b2Z2, dz0, dz1]
  ext k
  by_cases h2 : k.1 < 2
  · rcases (by omega : k.1 = 0 ∨ k.1 = 1) with hk0 | hk1
    · rw [show k = 0 from Fin.ext hk0]; exact hu00
    · rw [show k = 1 from Fin.ext hk1]; exact hu01
  · by_cases h10 : k.1 < 10
    · let c := cFromNat ((k.1 - 2) / 2); have hc := (cTo4 c).isLt
      have hct := cTo4_cFromNat (by omega : (k.1 - 2) / 2 < 4)
      rcases (by omega : (k.1 - 2) % 2 = 0 ∨ (k.1 - 2) % 2 = 1) with hm | hm
      · have hk_eq : k = ⟨2 + 2 * (cTo4 c).1, by omega⟩ := Fin.ext (by simp [c, hct]; omega)
        rw [hk_eq]; exact congrFun (congrArg WithLp.ofLp (hu1 c)) 0
      · have hk_eq : k = ⟨3 + 2 * (cTo4 c).1, by omega⟩ := Fin.ext (by simp [c, hct]; omega)
        rw [hk_eq]; exact congrFun (congrArg WithLp.ofLp (hu1 c)) 1
    · by_cases h18 : k.1 < 18
      · let c := cFromNat ((k.1 - 10) / 2); have hc := (cTo4 c).isLt
        have hct := cTo4_cFromNat (by omega : (k.1 - 10) / 2 < 4)
        rcases (by omega : (k.1 - 10) % 2 = 0 ∨ (k.1 - 10) % 2 = 1) with hm | hm
        · have hk_eq : k = ⟨10 + 2 * (cTo4 c).1, by omega⟩ := Fin.ext (by simp [c, hct]; omega)
          rw [hk_eq]; exact congrFun (congrArg WithLp.ofLp (hz1 c)) 0
        · have hk_eq : k = ⟨11 + 2 * (cTo4 c).1, by omega⟩ := Fin.ext (by simp [c, hct]; omega)
          rw [hk_eq]; exact congrFun (congrArg WithLp.ofLp (hz1 c)) 1
      · let c := cFromNat ((k.1 - 18) / 2); have hc := (cTo4 c).isLt
        have hct := cTo4_cFromNat (by omega : (k.1 - 18) / 2 < 4)
        rcases (by omega : (k.1 - 18) % 2 = 0 ∨ (k.1 - 18) % 2 = 1) with hm | hm
        · have hk_eq : k = ⟨18 + 2 * (cTo4 c).1, by omega⟩ := Fin.ext (by simp [c, hct]; omega)
          rw [hk_eq]; exact congrFun (congrArg WithLp.ofLp (hz2 c)) 0
        · have hk_eq : k = ⟨19 + 2 * (cTo4 c).1, by omega⟩ := Fin.ext (by simp [c, hct]; omega)
          rw [hk_eq]; exact congrFun (congrArg WithLp.ofLp (hz2 c)) 1
private lemma b2_corr_common (P₀ : MultiStageMPCProblem (Fin 2 → Fin 2) (Fin 2) 2 2 2)
    (dArg : (Fin 2 → Fin 2) → ℕ → Euc 2)
    (hpl : ∀ c, P₀.plant c = witPlant) (hst : ∀ c, P₀.stageCost c = witStage)
    (htm : ∀ c, P₀.terminalCost c = witTerm) (hxf : ∀ c, P₀.terminalSet c = closedBall 0 (1 / 2))
    (hwt : P₀.tree.weight = witTree.weight) (hdp : P₀.tree.disturbanceParam = witDParam)
    (hd0 : ∀ c, P₀.tree.scenarioDisturbance c 0 = dArg c 0)
    (hd1 : ∀ c, P₀.tree.scenarioDisturbance c 1 = dArg c 1)
    (hdist : ∀ c i, i < 2 → P₀.tree.scenarioDisturbance c i ∈ range witDParam ∧
      P₀.tree.scenarioDisturbance c i ∈ closedBall (0 : Euc 2) 1)
    {x : Euc 2} (hx : x ∈ witPlant.stateSet) :
    let p := b2Encode x dArg
    let dec : ((Fin 2 → Fin 2) → ℕ → Euc 2) × ((Fin 2 → Fin 2) → ℕ → Euc 2) :=
      (fun c i ↦ if i = 0 then b2X p else if i = 1 then b2Z1 (b2WStar p) c else b2Z2 (b2WStar p) c,
        fun c i ↦ if i = 0 then b2U0 (b2WStar p) else b2U1 (b2WStar p) c)
    IsMultiStageFeasible (P₀.withHorizon 2) x dec.1 dec.2 ∧
      multiStageObjective (P₀.withHorizon 2) dec.1 dec.2 = b2J (b2WStar p, p) ∧
      (∀ z ν, IsMultiStageFeasible (P₀.withHorizon 2) x z ν →
        b2J (b2WStar p, p) ≤ multiStageObjective (P₀.withHorizon 2) z ν) ∧
      (∀ z ν, IsMultiStageOptimal (P₀.withHorizon 2) x z ν →
        ν (Classical.arbitrary _) 0 = b2U0 (b2WStar p)) := by
  intro p dec; have hpX : b2X p = x := b2X_encode x dArg
  have hpD0 : ∀ c, b2D0 p c = dArg c 0 := b2D0_encode x dArg
  have hpD1 : ∀ c, b2D1 p c = dArg c 1 := b2D1_encode x dArg
  let z' : (Fin 2 → Fin 2) → ℕ → Euc 2 := fun c i ↦
    if i = 0 then x
    else if i = 1 then witDyn x (witKf x) (P₀.tree.scenarioDisturbance c 0)
    else witDyn (witDyn x (witKf x) (P₀.tree.scenarioDisturbance c 0))
      (witKf (witDyn x (witKf x) (P₀.tree.scenarioDisturbance c 0)))
      (P₀.tree.scenarioDisturbance c 1)
  let ν' : (Fin 2 → Fin 2) → ℕ → Euc 2 := fun c i ↦
    if i = 0 then witKf x else witKf (witDyn x (witKf x) (P₀.tree.scenarioDisturbance c 0))
  have hdec : dec = (z', ν') := Prod.ext
    (funext fun c ↦ funext fun i ↦ by
      simp only [dec, z', b2Z1_wStar, b2Z2_wStar, hpX, hpD0, hpD1, hd0 c, hd1 c])
    (funext fun c ↦ funext fun i ↦ by
      simp only [dec, ν', b2U0_wStar, b2U1_wStar, b2Z1_wStar, hpX, hpD0, hd0 c])
  have hx1 : ‖x‖ ≤ 1 := by simpa [witPlant_def, mem_closedBall, dist_zero_right] using hx
  have hJe : b2J (b2WStar p, p) = multiStageObjective (P₀.withHorizon 2) z' ν' := by
    rw [multiStageObjective_of_pos (by simp)]; dsimp only [b2J]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hw : P₀.tree.weight c = 1 / 4 := by simp [hwt, witTree_def]; norm_num
    simp only [b2U0_wStar, b2U1_wStar, b2Z1_wStar, b2Z2_wStar, hpX, hpD0, hpD1, z', ν',
      MultiStageMPCProblem.withHorizon_horizon, MultiStageMPCProblem.withHorizon_tree,
      MultiStageMPCProblem.withHorizon_terminalCost, MultiStageMPCProblem.withHorizon_stageCost,
      hw, htm c, hst c, hd0 c, hd1 c, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num; ring
  have hd0b : ∀ c, ‖P₀.tree.scenarioDisturbance c 0‖ ≤ 1 := fun c ↦ by
    simpa [mem_closedBall, dist_zero_right] using (hdist c 0 (by norm_num)).2
  have hd1b : ∀ c, ‖P₀.tree.scenarioDisturbance c 1‖ ≤ 1 := fun c ↦ by
    simpa [mem_closedBall, dist_zero_right] using (hdist c 1 (by norm_num)).2
  have hz1_b : ∀ c, ‖z' c 1‖ ≤ 1 / 2 := fun c ↦ by
    simpa [z'] using (wit_step_contract hx1 (hd0b c)).trans (by linarith [norm_nonneg x])
  have hz2_b : ∀ c, ‖z' c 2‖ ≤ 1 / 2 := fun c ↦ by
    have h1 := hz1_b c
    exact (wit_step_contract (h1.trans (by norm_num)) (hd1b c)).trans (by linarith)
  have hcore := wit_correspondence_helper P₀ 2 hpl hst htm hxf hwt hdp (by norm_num) hdist hx z' ν'
    (b2J (b2WStar p, p)) (fun _ ↦ rfl)
    (fun c i hi ↦ by rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [z', ν'])
    (fun c i hi ↦ by rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [z', ν'])
    (fun c c' i hi hz ↦ by
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · rfl
      · simpa [z', ν'] using congrArg witKf hz)
    (fun c i hi ↦ by
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      · exact hx
      · simpa [witPlant_def, mem_closedBall, dist_zero_right] using
          (hz1_b c).trans (by norm_num)
      · simpa [witPlant_def, mem_closedBall, dist_zero_right] using
          (hz2_b c).trans (by norm_num))
    (fun c i hi ↦ by
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · exact wit_kf_mem_U hx1
      · exact wit_kf_mem_U ((hz1_b c).trans (by norm_num)))
    (fun c ↦ by simpa [mem_closedBall, dist_zero_right] using hz2_b c) hJe
  rw [hdec]; refine ⟨hcore.1, hcore.2.1, hcore.2.2.1, fun z ν ho ↦ ?_⟩
  exact (hcore.2.2.2 z ν ho).trans (by simp only [b2U0_wStar, hpX])
private lemma b2H_lo_fderiv_eUnit (p : Euc 18) (i' i : Fin 16) (hi' : i'.1 < 8) :
    fderiv ℝ (fun y ↦ b2H i' (y, p)) (b2WStar p) (eUnit ⟨10 + i.1, by omega⟩) =
      if i' = i then 1 else 0 := by
  let c' := cFromNat (i'.1 / 2)
  have hct : (cTo4 c').1 = i'.1 / 2 := cTo4_cFromNat (show i'.1 / 2 < 4 by omega)
  let k' : Fin 26 := ⟨10 + 2 * (cTo4 c').1 + i'.1 % 2, by have := (cTo4 c').isLt; omega⟩
  have hk'_eq : k'.1 = 10 + i'.1 := by dsimp [k']; rw [hct]; omega
  have heq : (fun y : Euc 26 ↦ b2H i' (y, p)) = fun y ↦ y k' -
      witDyn (b2X p) (b2U0 y) (b2D0 p c') ⟨i'.1 % 2, by omega⟩ := funext fun y ↦ by
    dsimp only [b2H]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi' h)]
    rcases Nat.mod_two_eq_zero_or_one i'.1 with hm | hm
    · rw [show (⟨i'.1 % 2, by omega⟩ : Fin 2) = 0 from Fin.ext hm,
        show k' = ⟨10 + 2 * (cTo4 c').1, by have := (cTo4 c').isLt; omega⟩ from
          Fin.ext (by simp [k', hm])]
      rfl
    · rw [show (⟨i'.1 % 2, by omega⟩ : Fin 2) = 1 from Fin.ext hm,
        show k' = ⟨11 + 2 * (cTo4 c').1, by have := (cTo4 c').isLt; omega⟩ from
          Fin.ext (by simp [k', hm]; omega)]
      rfl
  rw [heq, fderiv_coord_sub_const_along k'
    (fun y ↦ witDyn (b2X p) (b2U0 y) (b2D0 p c') ⟨i'.1 % 2, by omega⟩)
    (b2WStar p) (eUnit ⟨10 + i.1, by omega⟩)
    (by rcases Nat.mod_two_eq_zero_or_one i'.1 with hm | hm
        · rw [show (⟨i'.1 % 2, by omega⟩ : Fin 2) = 0 from Fin.ext hm]
          simp only [witDyn_def, mk2_zero]; exact differentiableAt_const _
        · rw [show (⟨i'.1 % 2, by omega⟩ : Fin 2) = 1 from Fin.ext hm]
          simp only [witDyn_def, mk2_one, b2U0]
          exact ((pEuc 1).differentiableAt.const_add _).const_mul _)
    (fun t ↦ by simp [b2U0,
      Fin.ne_of_val_ne (show (0 : Fin 26).1 ≠ (⟨10 + i.1, by omega⟩ : Fin 26).1 by simp; omega),
      Fin.ne_of_val_ne (show (1 : Fin 26).1 ≠ (⟨10 + i.1, by omega⟩ : Fin 26).1 by simp; omega)])]
  simp only [eUnit_apply, Fin.ext_iff, hk'_eq]; split_ifs with h1 h2 <;> simp_all
private lemma b2H_hi_fderiv_eUnit (p : Euc 18) (i' i : Fin 16) (hi' : ¬ i'.1 < 8) (hi : 8 ≤ i.1) :
    fderiv ℝ (fun y ↦ b2H i' (y, p)) (b2WStar p) (eUnit ⟨10 + i.1, by omega⟩) =
      if i' = i then 1 else 0 := by
  let c' := cFromNat ((i'.1 - 8) / 2)
  have hct : (cTo4 c').1 = (i'.1 - 8) / 2 := cTo4_cFromNat (show (i'.1 - 8) / 2 < 4 by omega)
  let k' : Fin 26 := ⟨18 + 2 * (cTo4 c').1 + i'.1 % 2, by have := (cTo4 c').isLt; omega⟩
  have hk'_eq : k'.1 = 10 + i'.1 := by dsimp [k']; rw [hct]; omega
  have heq : (fun y : Euc 26 ↦ b2H i' (y, p)) = fun y ↦ y k' -
      witDyn (b2Z1 y c') (b2U1 y c') (b2D1 p c') ⟨i'.1 % 2, by omega⟩ := funext fun y ↦ by
    dsimp only [b2H]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi')]
    rcases Nat.mod_two_eq_zero_or_one i'.1 with hm | hm
    · rw [show (⟨i'.1 % 2, by omega⟩ : Fin 2) = 0 from Fin.ext hm,
        show k' = ⟨18 + 2 * (cTo4 c').1, by have := (cTo4 c').isLt; omega⟩ from
          Fin.ext (by simp [k', hm])]
      rfl
    · rw [show (⟨i'.1 % 2, by omega⟩ : Fin 2) = 1 from Fin.ext hm,
        show k' = ⟨19 + 2 * (cTo4 c').1, by have := (cTo4 c').isLt; omega⟩ from
          Fin.ext (by simp [k', hm]; omega)]
      rfl
  rw [heq, fderiv_coord_sub_const_along k' (fun y ↦ witDyn (b2Z1 y c') (b2U1 y c')
    (b2D1 p c') ⟨i'.1 % 2, by omega⟩) (b2WStar p) (eUnit ⟨10 + i.1, by omega⟩)
    (by rcases Nat.mod_two_eq_zero_or_one i'.1 with hm | hm
        · rw [show (⟨i'.1 % 2, by omega⟩ : Fin 2) = 0 from Fin.ext hm]
          simp only [witDyn_def, mk2_zero]
          exact (witG0_cd (pEuc _).contDiff contDiff_const).differentiable (by norm_num) _
        · rw [show (⟨i'.1 % 2, by omega⟩ : Fin 2) = 1 from Fin.ext hm]
          simp only [witDyn_def, mk2_one, b2Z1, b2U1]
          exact (((pEuc _).differentiableAt).add (pEuc _).differentiableAt).const_mul _)
    (fun t ↦ by
      have hlt' := (cTo4 c').isLt
      simp [b2Z1, b2U1,
        Fin.ne_of_val_ne (show (⟨10 + 2 * (cTo4 c').1, by omega⟩ : Fin 26).1 ≠
          (⟨10 + i.1, by omega⟩ : Fin 26).1 by simp; omega),
        Fin.ne_of_val_ne (show (⟨11 + 2 * (cTo4 c').1, by omega⟩ : Fin 26).1 ≠
          (⟨10 + i.1, by omega⟩ : Fin 26).1 by simp; omega),
        Fin.ne_of_val_ne (show (⟨2 + 2 * (cTo4 c').1, by omega⟩ : Fin 26).1 ≠
          (⟨10 + i.1, by omega⟩ : Fin 26).1 by simp; omega),
        Fin.ne_of_val_ne (show (⟨3 + 2 * (cTo4 c').1, by omega⟩ : Fin 26).1 ≠
          (⟨10 + i.1, by omega⟩ : Fin 26).1 by simp; omega)])]
  simp only [eUnit_apply, Fin.ext_iff, hk'_eq]; split_ifs with h1 h2 <;> simp_all
/-- Concrete `HorizonNLPBranch` for `witProb` at `N = 2` (`nw = 26, np = 18, ne = 16, ni = 17`). -/
noncomputable def witHorizonNLPBranch2 : HorizonNLPBranch witProb witPlant 0 2 where
  nw := 26; np := 18; ne := 16; ni := 17
  J := b2J; h := b2H; g := b2G; encode := b2Encode
  decode p w := (fun c i ↦ if i = 0 then b2X p else if i = 1 then b2Z1 w c else b2Z2 w c,
    fun c i ↦ if i = 0 then b2U0 w else b2U1 w c)
  extractControl := b2U0; K := boxK 18
  wStar := b2WStar; lamStar := b2LamStar; muStar := fun _ _ ↦ 0
  Lpx := 1; Lpd := 3; Lu := 1
  Lpx_nonneg := zero_le_one
  Lpd_nonneg := by norm_num
  Lu_nonneg := zero_le_one
  encode_lip x₁ x₂ d₁ d₂ δ hδ hd := by
    have hsq : ‖b2Encode x₁ d₁ - b2Encode x₂ d₂‖ ^ 2 ≤ (1 * ‖x₁ - x₂‖ + 3 * δ) ^ 2 := by
      rw [norm_sq_euc_eq]
      have hs : ∑ k : Fin 18, (b2Encode x₁ d₁ - b2Encode x₂ d₂) k ^ 2 =
          ‖x₁ - x₂‖ ^ 2 + (∑ j : Fin 4, ‖d₁ (cFromNat j.1) 0 - d₂ (cFromNat j.1) 0‖ ^ 2) +
            ∑ j : Fin 4, ‖d₁ (cFromNat j.1) 1 - d₂ (cFromNat j.1) 1‖ ^ 2 := by
        simp only [PiLp.sub_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, norm_sq_euc2,
          b2Encode, mkEuc_apply]; norm_num; ring
      have hd04 : ∀ j : Fin 4, ‖d₁ (cFromNat j.1) 0 - d₂ (cFromNat j.1) 0‖ ^ 2 ≤ δ ^ 2 := fun j ↦
        pow_le_pow_left₀ (norm_nonneg _) (hd (cFromNat j.1) 0 (by norm_num)) 2
      have hd14 : ∀ j : Fin 4, ‖d₁ (cFromNat j.1) 1 - d₂ (cFromNat j.1) 1‖ ^ 2 ≤ δ ^ 2 := fun j ↦
        pow_le_pow_left₀ (norm_nonneg _) (hd (cFromNat j.1) 1 (by norm_num)) 2
      rw [hs, Fin.sum_univ_four, Fin.sum_univ_four]
      nlinarith [hd04 0, hd04 1, hd04 2, hd04 3, hd14 0, hd14 1, hd14 2, hd14 3,
        norm_nonneg (x₁ - x₂), hδ]
    nlinarith [norm_nonneg (b2Encode x₁ d₁ - b2Encode x₂ d₂), norm_nonneg (x₁ - x₂), hδ]
  extractControl_lip w₁ w₂ := by
    have hsq : ‖b2U0 w₁ - b2U0 w₂‖ ^ 2 ≤ (1 * ‖w₁ - w₂‖) ^ 2 := by
      rw [norm_sq_euc2, one_mul, norm_sq_euc_eq]
      simp only [b2U0, PiLp.sub_apply, mk2_zero, mk2_one]
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.succ_zero_eq_one]
      linarith [Finset.sum_nonneg fun (j : Fin 24) (_ : j ∈ Finset.univ) ↦
        sq_nonneg (w₁ j.succ.succ - w₂ j.succ.succ)]
    nlinarith [norm_nonneg (b2U0 w₁ - b2U0 w₂), norm_nonneg (w₁ - w₂)]
  isCompact_K := isCompact_boxK 18
  mem_K_ms x hx hfeas := mem_boxK_iff.mpr fun k ↦ by
    obtain ⟨z, ν, hf⟩ := hfeas; have p := (isMultiStageFeasible_iff _ _ _ _).mp hf
    dsimp only [b2Encode, mkEuc_apply]; split_ifs with h1 h2
    · exact boxK_le_one_of_norm hx ⟨k.1, h1⟩
    · have hd := (p.2.2.2.2.2.2.1 (cFromNat ((k.1 - 2) / 2)) 0 (by norm_num)).2
      simp only [MultiStageMPCProblem.withHorizon_plant, witProb_plant, witPlant_def,
        MultiStageMPCProblem.withHorizon_tree] at hd
      exact boxK_le_one_of_norm hd ⟨(k.1 - 2) % 2, by omega⟩
    · have hd := (p.2.2.2.2.2.2.1 (cFromNat ((k.1 - 10) / 2)) 1 (by norm_num)).2
      simp only [MultiStageMPCProblem.withHorizon_plant, witProb_plant, witPlant_def,
        MultiStageMPCProblem.withHorizon_tree] at hd
      exact boxK_le_one_of_norm hd ⟨(k.1 - 10) % 2, by omega⟩
  mem_K_nom x hx _ := mem_boxK_iff.mpr fun k ↦ by
    dsimp only [b2Encode, mkEuc_apply]; split_ifs with h1 h2
    · exact boxK_le_one_of_norm hx ⟨k.1, h1⟩
    · simp
    · simp
  wStar_continuousOn := by
    have hb2X : Continuous b2X := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a ↦ by
      fin_cases a <;> exact (pEuc _).continuous)
    have hKf : Continuous witKf := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a ↦ by
      fin_cases a <;> [exact continuous_const; exact (pEuc 1).continuous.neg])
    have hD0 : ∀ c, Continuous (fun p : Euc 18 ↦ b2D0 p c) := fun c ↦
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a ↦ by
        fin_cases a <;> exact (pEuc _).continuous)
    have hD1 : ∀ c, Continuous (fun p : Euc 18 ↦ b2D1 p c) := fun c ↦
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a ↦ by
        fin_cases a <;> exact (pEuc _).continuous)
    have hDyn : ∀ {F U D : Euc 18 → Euc 2}, Continuous F → Continuous U → Continuous D →
        Continuous (fun p ↦ witDyn (F p) (U p) (D p)) := fun hF hU hD ↦
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a ↦ by
        fin_cases a
        · have hF0 := (pEuc 0).continuous.comp hF; have hD0' := (pEuc 0).continuous.comp hD
          exact ((continuous_const.mul hF0).add (continuous_const.mul (hF0.pow 2))).add
            ((continuous_const.mul hD0').mul hF0)
        · exact continuous_const.mul
            (((pEuc 1).continuous.comp hF).add ((pEuc 1).continuous.comp hU)))
    refine ((PiLp.continuous_toLp 2 (fun _ : Fin 26 ↦ ℝ)).comp (continuous_pi fun k ↦ ?_))
      |>.continuousOn
    dsimp only [b2WStar, mkEuc_apply]; split_ifs with h1 h2 h3
    · exact (pEuc ⟨k.1, h1⟩).continuous.comp (hKf.comp hb2X)
    · exact (pEuc ⟨(k.1 - 2) % 2, by omega⟩).continuous.comp
        (hKf.comp (hDyn hb2X (hKf.comp hb2X) (hD0 (cFromNat ((k.1 - 2) / 2)))))
    · exact (pEuc ⟨(k.1 - 10) % 2, by omega⟩).continuous.comp
        (hDyn hb2X (hKf.comp hb2X) (hD0 (cFromNat ((k.1 - 10) / 2))))
    · have hz1 := hDyn hb2X (hKf.comp hb2X) (hD0 (cFromNat ((k.1 - 18) / 2)))
      exact (pEuc ⟨(k.1 - 18) % 2, by omega⟩).continuous.comp
        (hDyn hz1 (hKf.comp hz1) (hD1 (cFromNat ((k.1 - 18) / 2))))
  J_contDiff := b2J_cd; h_contDiff := b2H_cd; g_contDiff := b2G_cd
  kkt_on_K p hp := (isLeConKKTPoint_iff _ _ _ _ _ _ _).mpr ⟨(isLeConFeasible_iff _ _ _ _).mpr
    ⟨fun i ↦ by dsimp only [b2H]; split_ifs <;> simp, fun j ↦ (b2_g_lt_zero hp j).le⟩,
    fun _ ↦ le_rfl, fun _ ↦ zero_mul _,
    leConKKT_stationarity_of_lag_deriv_zero b2J b2H b2G b2J_cd b2H_cd (b2WStar p) (b2LamStar p) p
      fun q ↦ by
        have hdL0 : HasDerivAt (fun t : ℝ ↦ b2L0 p (b2WStar p + t • q)) 0 0 := by
          let C := ∑ c : Fin 2 → Fin 2, (1 / 4 : ℝ) * (b2U0 q 0 ^ 2 +
            (9 / 8 : ℝ) * b2U0 q 1 ^ 2 + b2U1 q c 0 ^ 2 +
            (9 / 8 : ℝ) * (b2U1 q c 1 + b2Z1 q c 1) ^ 2)
          have hd := ((hasDerivAt_pow 2 (0 : ℝ)).const_mul C).const_add (2 * ‖b2X p‖ ^ 2)
          have hd0 : C * ((2 : ℕ) * (0 : ℝ) ^ (2 - 1)) = 0 := by simp
          rw [hd0] at hd
          exact hd.congr_of_eventuallyEq (Eventually.of_forall fun t : ℝ ↦ b2L0_line p q t)
        have hdF : ∀ c, HasDerivAt (fun t : ℝ ↦ ⟪b2F1 p c (b2WStar p + t • q),
            b2H1 p c (b2WStar p + t • q)⟫_ℝ + (1 / 2 : ℝ) * ⟪b2H1 p c (b2WStar p + t • q),
              b2H1 p c (b2WStar p + t • q)⟫_ℝ + ⟪b2F2 p c (b2WStar p + t • q),
              b2H2 p c (b2WStar p + t • q)⟫_ℝ + (1 / 2 : ℝ) * ⟪b2H2 p c (b2WStar p + t • q),
              b2H2 p c (b2WStar p + t • q)⟫_ℝ) 0 0 := fun c ↦ by
          have h1 := hasDerivAt_euc2_inner_zero (w := b2WStar p) (q := q)
            (b2F1_cd p c) (b2H1_cd p c) (by simp [b2F1]) (by simp [b2H1])
          have h2 := (hasDerivAt_euc2_inner_zero (w := b2WStar p) (q := q)
            (b2H1_cd p c) (b2H1_cd p c) (by simp [b2H1]) (by simp [b2H1])).const_mul (1 / 2 : ℝ)
          have h3 := hasDerivAt_euc2_inner_zero (w := b2WStar p) (q := q)
            (b2F2_cd p c) (b2H2_cd p c) (by simp [b2F2]) (by simp [b2H2])
          have h4 := (hasDerivAt_euc2_inner_zero (w := b2WStar p) (q := q)
            (b2H2_cd p c) (b2H2_cd p c) (by simp [b2H2]) (by simp [b2H2])).const_mul (1 / 2 : ℝ)
          have hs := ((h1.add h2).add h3).add h4
          simp only [mul_zero, add_zero] at hs; exact hs
        have htot := hdL0.add (HasDerivAt.fun_sum (u := Finset.univ) fun c _ ↦ hdF c)
        rw [Finset.sum_const_zero, add_zero] at htot
        refine htot.congr_of_eventuallyEq (Eventually.of_forall fun t : ℝ ↦ ?_)
        change leConLagrangian b2J b2H b2G (b2WStar p + t • q) (b2LamStar p) 0 p =
          b2L0 p (b2WStar p + t • q) + ∑ c : Fin 2 → Fin 2, _
        exact b2_lag_decomp p _⟩
  licq_on_K p hp := (hasLeConLICQ_iff_forall_sum_eq_zero _ _ _ _).mpr fun dlam dmu hzero hsum ↦ by
    have hdmu : dmu = 0 := funext fun j ↦
      hzero j fun hm ↦ (b2_g_lt_zero hp j).ne ((mem_leConActiveSet_iff _ _ _ _).mp hm)
    simp only [hdmu, Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero] at hsum
    have hhi : ∀ i : Fin 16, 8 ≤ i.1 → dlam i = 0 := fun i hi ↦ by
      have hi_eval := congr_arg (fun L : StrongDual ℝ (Euc 26) ↦
        L (eUnit ⟨10 + i.1, by omega⟩)) hsum
      simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul, zero_apply] at hi_eval
      have hfd : ∀ i' : Fin 16, fderiv ℝ (fun y ↦ b2H i' (y, p)) (b2WStar p)
          (eUnit ⟨10 + i.1, by omega⟩) = if i' = i then 1 else 0 := fun i' ↦ by
        by_cases hi' : i'.1 < 8
        · exact b2H_lo_fderiv_eUnit p i' i hi'
        · exact b2H_hi_fderiv_eUnit p i' i hi' hi
      simpa [hfd] using hi_eval
    have hsum_lo : ∑ i : Fin 16, (if i.1 < 8 then dlam i • fderiv ℝ (fun y ↦ b2H i (y, p))
        (b2WStar p) else 0) = 0 := by
      refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) hsum
      split_ifs with hlt; · rfl
      · rw [hhi i (not_lt.mp hlt), zero_smul]
    refine ⟨funext fun i ↦ ?_, hdmu⟩
    by_cases hi : i.1 < 8
    · have hi_eval := congr_arg (fun L : StrongDual ℝ (Euc 26) ↦
        L (eUnit ⟨10 + i.1, by omega⟩)) hsum_lo
      simp only [FunLike.coe_sum, Finset.sum_apply, zero_apply] at hi_eval
      have hfd : ∀ i' : Fin 16, (if i'.1 < 8 then dlam i' • fderiv ℝ (fun y ↦ b2H i' (y, p))
          (b2WStar p) else 0) (eUnit ⟨10 + i.1, by omega⟩) = if i' = i then dlam i else 0 :=
        fun i' ↦ by
          by_cases hlt : i'.1 < 8
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h), smul_apply, smul_eq_mul,
              b2H_lo_fderiv_eUnit p i' i hlt]
            split_ifs with heq <;> simp [heq]
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlt), zero_apply]
            exact (ite_eq_right_iff.mpr fun heq ↦ absurd (heq ▸ hi) hlt).symm
      simpa [hfd] using hi_eval
    · exact hhi i (not_lt.mp hi)
  sc_on_K p hp := (hasLeConStrictComplementarity_iff _ _ _ _).mpr fun j hj ↦
    absurd ((mem_leConActiveSet_iff _ _ _ _).mp hj) (b2_g_lt_zero hp j).ne
  ssosc_on_K p _ := (hasLeConSSOSC_iff _ _ _ _ _ _ _).mpr fun q hq hne ↦ by
    have hker := (mem_leConStrongActiveKernel_iff _ _ _ _ _ _).mp hq |>.1
    have hH1_fd : ∀ c, fderiv ℝ (b2H1 p c) (b2WStar p) q = 0 := fun c ↦ by
      have hcd := (b2H1_cd p c).differentiable (by norm_num) (b2WStar p)
      ext a; have hlt := (cTo4 c).isLt
      have hpa := ((pEuc a).hasFDerivAt.comp (b2WStar p) hcd.hasFDerivAt).fderiv
      have heq : (fun y ↦ b2H1 p c y a) = fun y ↦ b2H ⟨(cTo4 c).1 * 2 + a.1, by omega⟩ (y, p) :=
        funext fun y ↦ by
          dsimp only [b2H]; have hb : (cTo4 c).1 * 2 + a.1 < 8 := by have := a.isLt; omega
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hb h)]
          simp [b2H1, show ((cTo4 c).1 * 2 + a.1) / 2 = (cTo4 c).1 by have := a.isLt; omega,
            show ((cTo4 c).1 * 2 + a.1) % 2 = a.1 by have := a.isLt; omega]
      have hl : (fderiv ℝ (⇑(pEuc a) ∘ b2H1 p c) (b2WStar p)) q = 0 := by
        change (fderiv ℝ (fun y ↦ b2H1 p c y a) (b2WStar p)) q = 0; rw [heq]; exact hker _
      rw [hpa] at hl; simpa using hl
    have hH2_fd : ∀ c, fderiv ℝ (b2H2 p c) (b2WStar p) q = 0 := fun c ↦ by
      have hcd := (b2H2_cd p c).differentiable (by norm_num) (b2WStar p)
      ext a; have hlt := (cTo4 c).isLt
      have hpa := ((pEuc a).hasFDerivAt.comp (b2WStar p) hcd.hasFDerivAt).fderiv
      have heq : (fun y ↦ b2H2 p c y a) =
          fun y ↦ b2H ⟨8 + ((cTo4 c).1 * 2 + a.1), by omega⟩ (y, p) := funext fun y ↦ by
        dsimp only [b2H]; have hb : ¬ 8 + ((cTo4 c).1 * 2 + a.1) < 8 := by omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hb)]
        simp [b2H2, show (8 + ((cTo4 c).1 * 2 + a.1)) % 2 = a.1 by have := a.isLt; omega]
      have hl : (fderiv ℝ (⇑(pEuc a) ∘ b2H2 p c) (b2WStar p)) q = 0 := by
        change (fderiv ℝ (fun y ↦ b2H2 p c y a) (b2WStar p)) q = 0; rw [heq]; exact hker _
      rw [hpa] at hl; simpa using hl
    have hinner_cd : ∀ {F H : Euc 26 → Euc 2}, ContDiff ℝ 2 F → ContDiff ℝ 2 H →
        ContDiff ℝ 2 (fun y ↦ ⟪F y, H y⟫_ℝ) := fun {F H} hF hH ↦ by
      rw [show (fun y ↦ ⟪F y, H y⟫_ℝ) = fun y ↦ F y 0 * H y 0 + F y 1 * H y 1 from funext fun y ↦
        by simp [PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_two, mul_comm]]
      exact (((pEuc 0).contDiff.comp hF).mul ((pEuc 0).contDiff.comp hH)).add
        (((pEuc 1).contDiff.comp hF).mul ((pEuc 1).contDiff.comp hH))
    have hR_cd : ∀ c, ContDiff ℝ 2 (fun y ↦ ⟪b2F1 p c y, b2H1 p c y⟫_ℝ +
        (1 / 2 : ℝ) * ⟪b2H1 p c y, b2H1 p c y⟫_ℝ + ⟪b2F2 p c y, b2H2 p c y⟫_ℝ +
        (1 / 2 : ℝ) * ⟪b2H2 p c y, b2H2 p c y⟫_ℝ) := fun c ↦
      (((hinner_cd (b2F1_cd p c) (b2H1_cd p c)).add
        (contDiff_const.mul (hinner_cd (b2H1_cd p c) (b2H1_cd p c)))).add
        (hinner_cd (b2F2_cd p c) (b2H2_cd p c))).add
        (contDiff_const.mul (hinner_cd (b2H2_cd p c) (b2H2_cd p c)))
    have hL2 : (fun y : Euc 26 ↦ leConLagrangian b2J b2H b2G y (b2LamStar p) 0 p) = fun y ↦
        b2L0 p y + ∑ c : Fin 2 → Fin 2, (⟪b2F1 p c y, b2H1 p c y⟫_ℝ +
          (1 / 2 : ℝ) * ⟪b2H1 p c y, b2H1 p c y⟫_ℝ + ⟪b2F2 p c y, b2H2 p c y⟫_ℝ +
          (1 / 2 : ℝ) * ⟪b2H2 p c y, b2H2 p c y⟫_ℝ) := funext (b2_lag_decomp p)
    have hμ : (fun _ : Fin 17 ↦ (0 : ℝ)) = 0 := rfl
    rw [hμ, leConLagrangianSecondDeriv_apply, hL2,
      fderiv_fderiv_add_apply (b2L0_cd p) (cd2_sum_univ hR_cd), fderiv_fderiv_sum_apply hR_cd]
    have hsum0 : ∑ c : Fin 2 → Fin 2, fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦
        ⟪b2F1 p c z, b2H1 p c z⟫_ℝ + (1 / 2 : ℝ) * ⟪b2H1 p c z, b2H1 p c z⟫_ℝ +
          ⟪b2F2 p c z, b2H2 p c z⟫_ℝ + (1 / 2 : ℝ) * ⟪b2H2 p c z, b2H2 p c z⟫_ℝ) y)
        (b2WStar p) q q = 0 := Finset.sum_eq_zero fun c _ ↦ by
      have ha := hinner_cd (b2F1_cd p c) (b2H1_cd p c)
      have hb := (contDiff_const (c := (1 / 2 : ℝ))).mul (hinner_cd (b2H1_cd p c) (b2H1_cd p c))
      have hc := hinner_cd (b2F2_cd p c) (b2H2_cd p c)
      have hd := (contDiff_const (c := (1 / 2 : ℝ))).mul (hinner_cd (b2H2_cd p c) (b2H2_cd p c))
      rw [fderiv_fderiv_add_apply ((ha.add hb).add hc) hd, fderiv_fderiv_add_apply (ha.add hb) hc,
        fderiv_fderiv_add_apply ha hb]
      have hz1 := fderiv_euc2_inner_deriv2_zero (b2F1_cd p c) (b2H1_cd p c) (by simp [b2F1])
        (by simp [b2H1]) (hH1_fd c)
      have hz2 := fderiv_euc2_inner_deriv2_zero (b2H1_cd p c) (b2H1_cd p c) (by simp [b2H1])
        (by simp [b2H1]) (hH1_fd c)
      have hz3 := fderiv_euc2_inner_deriv2_zero (b2F2_cd p c) (b2H2_cd p c) (by simp [b2F2])
        (by simp [b2H2]) (hH2_fd c)
      have hz4 := fderiv_euc2_inner_deriv2_zero (b2H2_cd p c) (b2H2_cd p c) (by simp [b2H2])
        (by simp [b2H2]) (hH2_fd c)
      have hsc : ∀ {F : Euc 26 → ℝ}, ContDiff ℝ 2 F →
          fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ (1 / 2 : ℝ) * F z) y) (b2WStar p) q q =
            (1 / 2 : ℝ) * fderiv ℝ (fun y ↦ fderiv ℝ F y) (b2WStar p) q q := fun {F} hF ↦ by
        rw [show (fun y ↦ fderiv ℝ (fun z ↦ (1 / 2 : ℝ) * F z) y) =
            (1 / 2 : ℝ) • fderiv ℝ F from funext fun y ↦
          fderiv_const_mul (hF.differentiable (by norm_num) y) (1 / 2 : ℝ)]
        rw [(((hF.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt
          one_ne_zero).hasFDerivAt.const_smul (1 / 2 : ℝ)).fderiv]
        simp [smul_eq_mul]
      rw [hz1, hsc (hinner_cd (b2H1_cd p c) (b2H1_cd p c)), hz2, hz3,
        hsc (hinner_cd (b2H2_cd p c) (b2H2_cd p c)), hz4]; ring
    rw [hsum0, add_zero, fderiv_fderiv_self_eq_deriv2 (b2L0_cd p) _ _ (b2L0_line p q)]
    by_contra! hle; exact hne (b2_dw_zero_of_ker hker (by linarith))
  ms_correspondence x hx _ := b2_corr_common witProb witProb.tree.scenarioDisturbance
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) rfl witProb_disturbanceParam
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun c i hi ↦ by
      simp only [witProb_scenarioDisturbance, hi, ↓reduceDIte]
      exact ⟨⟨c ⟨i, hi⟩, by simp⟩,
        by simpa [mem_closedBall, dist_zero_right] using wit_dParam_norm _⟩) hx
  nom_correspondence x hx _ := b2_corr_common (witProb.nominalEquivalent 0) (fun _ _ ↦ 0)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) rfl witProb_disturbanceParam
    (fun _ ↦ by simp [MultiStageMPCProblem.nominalEquivalent_tree])
    (fun _ ↦ by simp [MultiStageMPCProblem.nominalEquivalent_tree])
    (fun _ _ _ ↦ ⟨⟨0, by simp [witDParam_def]⟩, by simp⟩) hx
end Horizon2Branch
end Papers.arxiv_2305_19448
