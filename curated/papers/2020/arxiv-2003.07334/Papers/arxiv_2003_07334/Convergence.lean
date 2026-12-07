module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sven Brüggemann and Robert R. Bitmead, "Exponential convergence of recursive least squares with
forgetting factor for multiple-output systems", arXiv:2003.07334,
https://arxiv.org/abs/2003.07334v1. Original paper copyright (c) 2020 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2003_07334.Recursion

/-!
# Exponential Convergence and Bounded-Disturbance Stability (`arXiv:2003.07334`)

Formalization of the main exponential convergence theorem
and bounded-noise remark in `autosam.tex`, including both parts of
the paper's proof:

* **Part I (uniform lower bound on $P_{k-1}^{-1}$)**: congruence inequality
  $A B A^T \ge \lambda_{\min}(B) A A^T$, window sum lower bound under persistence of excitation,
  and the explicit Johnstone geometric-series lower bound
  $$P_{k-1}^{-1} \ge \frac{\lambda_{\min}(T^{-1})\alpha(\lambda^{-1}-1)}{\lambda^{-(S+1)}-1} I
  > 0$$
  for all $k \ge S + 1$.
* **Part II (Lyapunov contraction)**: estimation-error recursion
  $\tilde\theta_{k+1} = (I - P_{k-1}\psi_k D_k^{-1}\psi_k^T)\tilde\theta_k$, Lyapunov function
  $W_k = \tilde\theta_k^T P_{k-1}^{-1}\tilde\theta_k$, algebraic vanishing of the cross-term
  matrix $C_k = 0$, geometric contraction $W_{k+1} \le \lambda W_k$, and exponential decay
  $|\tilde\theta_k|^2 \le \gamma \lambda^k |\tilde\theta_0|^2$.
* **Additive bounded-noise remark**: input-to-state stability identity
  $P_k^{-1}\tilde\theta_{k+1} = \lambda P_{k-1}^{-1}\tilde\theta_k - \psi_k T^{-1} v_{k+1}$ under
  $y_{k+1} = \psi_k^T \theta + v_{k+1}$ with $|v_{k+1}| \le \delta$, implying asymptotic
  convergence of $\tilde\theta_k$ to a ball around $0$ of radius proportional to $\delta$.

## Main declarations

* `congruence_minEigenvalue_smul_le`: $A B A^T \ge \lambda_{\min}(B) A A^T$ for Hermitian $B$.
* `rlsCovInv_window_sum_ge`, `rlsCovInv_ge_johnstone_bound`: Part I persistence-of-excitation
  lower bounds on $P_{k-1}^{-1}$ for $k \ge S + 1$.
* `rlsError_succ_rlsOutput`: error recursion $\tilde\theta_{k+1} =
  (I - P_{k-1}\psi_k D_k^{-1}\psi_k^T)\tilde\theta_k$.
* `rlsLyapunov`, `rlsLyapunovCrossMat`, `rlsLyapunov_succ_sub`,
  `rlsLyapunovCrossMat_eq_zero`, `rlsLyapunov_succ_le`, `rlsLyapunov_le_pow_mul_zero`:
  Part II Lyapunov function and geometric contraction $W_k \le \lambda^k W_0$.
* `rlsError_exp_bound_explicit`, `rlsError_exp_convergence`: explicit and uniform exponential
  convergence bounds $|\tilde\theta_k|^2 \le \gamma \lambda^k |\tilde\theta_0|^2$.
* `rlsError_bounded_noise_ball`: bounded-noise remark showing asymptotic convergence into a ball
  centered at $0$ of radius proportional to the disturbance bound $\delta$.

## Source correspondence

From `autosam.tex` (`arXiv:2003.07334v1`):

*  (lines 230–235): `rlsError_exp_bound_explicit`,
  `rlsError_exp_convergence`.
* Part I & `\eqref{eq:PinvLB}` (lines 239–261): `congruence_minEigenvalue_smul_le`,
  `rlsCovInv_window_sum_ge`, `rlsCovInv_ge_johnstone_bound`.
* Part II & `\eqref{eq:theta tilde recursion}`–`\eqref{eq:Dbar}` (lines 263–331):
  `rlsError_succ_rlsOutput`, `rlsLyapunov`, `rlsLyapunovCrossMat`,
  `rlsLyapunov_succ_sub`, `rlsLyapunovCrossMat_eq_zero`, `rlsLyapunov_succ_le`,
  `rlsLyapunov_le_pow_mul_zero`.
* Remark (lines 332–333): `rlsError_bounded_noise_ball`.

## Formalization Notes

* In `\eqref{eq:PinvLB}` and the proof of  (lines 253–261,
  328), the explicit Johnstone lower bound on $P_{k-1}^{-1}$ and resulting explicit constant
  $\gamma_0$ hold for $k \ge S + 1$ rather than $k \ge S$ (since $P_{k-1}^{-1}$ accumulates $k$
  excitation steps), and line 328 prints $|\tilde\theta_k|^2$ on the right-hand side instead of
  $|\tilde\theta_0|^2$. Adjusting $\gamma$ across the finite prefix $0 \le k \le S$ yields
  `rlsError_exp_convergence` for all $k \ge 0$ (and hence all $k \ge S$).
-/

public section

namespace Papers.arxiv_2003_07334

open Matrix

open scoped MatrixOrder

section SpectralHelpers

private lemma spectral_diag_posSemidef_conv {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℝ} (hB : B.IsHermitian) {f : n → ℝ} (hf : ∀ i, 0 ≤ f i) :
    (Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) hB.eigenvectorUnitary (diagonal f)).PosSemidef := by
  rw [Unitary.conjStarAlgAut_apply]
  exact (Matrix.IsUnit.posSemidef_star_right_conjugate_iff
    (Unitary.isUnit_coe (U := hB.eigenvectorUnitary))).mpr
    (posSemidef_diagonal_iff.mpr hf)

private lemma spectral_smul_one_eq_conv {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℝ} (hB : B.IsHermitian) (c : ℝ) :
    c • (1 : Matrix n n ℝ) =
      (hB.eigenvectorUnitary : Matrix n n ℝ) * diagonal (fun _ ↦ c) *
        star (hB.eigenvectorUnitary : Matrix n n ℝ) := by
  rw [← smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
    ← Unitary.coe_star, Unitary.coe_mul_star_self]

private lemma minEigenvalue_smul_one_le {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {B : Matrix n n ℝ} (hB : B.IsHermitian) :
    (Finset.univ.inf' Finset.univ_nonempty hB.eigenvalues) • (1 : Matrix n n ℝ) ≤ B := by
  let μ : ℝ := Finset.univ.inf' Finset.univ_nonempty hB.eigenvalues
  rw [le_iff]
  have hspec : B - μ • (1 : Matrix n n ℝ) =
      Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) hB.eigenvectorUnitary
        (diagonal (fun i ↦ hB.eigenvalues i - μ)) := by
    rw [Unitary.conjStarAlgAut_apply]
    conv_lhs =>
      rw [hB.spectral_theorem, Unitary.conjStarAlgAut_apply, spectral_smul_one_eq_conv hB μ]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]
    rfl
  rw [hspec]
  exact spectral_diag_posSemidef_conv hB
    (fun i ↦ sub_nonneg.mpr (Finset.inf'_le _ (Finset.mem_univ i)))

private lemma le_maxEigenvalue_smul_one {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {B : Matrix n n ℝ} (hB : B.IsHermitian) :
    B ≤ (Finset.univ.sup' Finset.univ_nonempty hB.eigenvalues) • (1 : Matrix n n ℝ) := by
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty hB.eigenvalues
  rw [le_iff]
  have hspec : M • (1 : Matrix n n ℝ) - B =
      Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) hB.eigenvectorUnitary
        (diagonal (fun i ↦ M - hB.eigenvalues i)) := by
    rw [Unitary.conjStarAlgAut_apply]
    conv_lhs =>
      rw [hB.spectral_theorem, Unitary.conjStarAlgAut_apply, spectral_smul_one_eq_conv hB M]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]
    rfl
  rw [hspec]
  exact spectral_diag_posSemidef_conv hB
    (fun i ↦ sub_nonneg.mpr (Finset.le_sup' _ (Finset.mem_univ i)))

private lemma dotProduct_mulVec_le_maxEigenvalue {m : Type*} [Fintype m] [DecidableEq m]
    [Nonempty m] {B : Matrix m m ℝ} (hB : B.IsHermitian) (x : m → ℝ) :
    x ⬝ᵥ (B *ᵥ x) ≤
      (Finset.univ.sup' Finset.univ_nonempty hB.eigenvalues) * (x ⬝ᵥ x) := by
  have hpsd := (le_iff.mp (le_maxEigenvalue_smul_one hB)).dotProduct_mulVec_nonneg x
  simp only [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec,
    dotProduct_smul, smul_eq_mul, sub_nonneg] at hpsd
  exact hpsd

private lemma smul_dotProduct_le_of_smul_one_le {m : Type*} [Fintype m] [DecidableEq m]
    {B : Matrix m m ℝ} {c : ℝ} (hB : c • (1 : Matrix m m ℝ) ≤ B) (x : m → ℝ) :
    c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (B *ᵥ x) := by
  have hpsd := (le_iff.mp hB).dotProduct_mulVec_nonneg x
  simp only [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec,
    dotProduct_smul, smul_eq_mul, sub_nonneg] at hpsd
  exact hpsd

private lemma posDef_minEigenvalue_pos {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {B : Matrix n n ℝ} (hB : B.PosDef) :
    0 < Finset.univ.inf' Finset.univ_nonempty hB.isHermitian.eigenvalues := by
  obtain ⟨i₀, _, hi₀⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty hB.isHermitian.eigenvalues
  rw [hi₀]
  exact hB.eigenvalues_pos i₀

private lemma geom_sum_inv_eq {lam : ℝ} (hlam1 : lam < 1) (S : ℕ) :
    ∑ s ∈ Finset.range (S + 1), (lam⁻¹) ^ s = (lam⁻¹ ^ (S + 1) - 1) / (lam⁻¹ - 1) := by
  have hne : lam⁻¹ ≠ 1 := by
    intro h
    have h1 : lam = 1 := inv_involutive.injective (h.trans inv_one.symm)
    linarith
  have hgeom := geom_sum_mul lam⁻¹ (S + 1)
  exact eq_div_of_mul_eq (sub_ne_zero.mpr hne) hgeom

end SpectralHelpers

section PartI

variable {m n : Type*} [Fintype n] [DecidableEq n]

/-- **Part I congruence inequality (`autosam.tex:240–251`)**: for any Hermitian matrix $B$ and
matrix $A$, $A B A^T \ge \lambda_{\min}(B) A A^T$ in the Loewner order. -/
theorem congruence_minEigenvalue_smul_le [Finite m] [Nonempty n] {B : Matrix n n ℝ}
    (hB : B.IsHermitian) (A : Matrix m n ℝ) :
    (Finset.univ.inf' Finset.univ_nonempty hB.eigenvalues) • (A * Aᵀ) ≤ A * B * Aᵀ := by
  let μ : ℝ := Finset.univ.inf' Finset.univ_nonempty hB.eigenvalues
  rw [le_iff]
  have hsub : A * B * Aᵀ - μ • (A * Aᵀ) = A * (B - μ • (1 : Matrix n n ℝ)) * Aᴴ := by
    rw [conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  rw [hsub]
  exact (le_iff.mp (minEigenvalue_smul_one_le hB)).mul_mul_conjTranspose_same A

variable [Fintype m] [DecidableEq m]

/-- **Part I window sum lower bound (`autosam.tex:253–256`)**: under persistence of excitation
`IsPersistentlyExcitingWith ψ S α β` and $T > 0$, for every $j \ge 1$ the window sum of
information matrices satisfies $\sum_{r=0}^S P_{j-1+r}^{-1} \ge \lambda_{\min}(T^{-1}) \alpha I$. -/
theorem rlsCovInv_window_sum_ge [Nonempty n] {ψ : ℕ → Matrix m n ℝ} {T : Matrix n n ℝ}
    {lam : ℝ} {P_init : Matrix m m ℝ} {S : ℕ} {α β : ℝ} (hT : T.PosDef) (hP : P_init.PosDef)
    (hlam : 0 < lam) (hPE : IsPersistentlyExcitingWith ψ S α β) {j : ℕ} (hj : 1 ≤ j) :
    ((Finset.univ.inf' Finset.univ_nonempty hT.inv.isHermitian.eigenvalues) * α) •
        (1 : Matrix m m ℝ) ≤
      ∑ r ∈ Finset.range (S + 1), rlsCovInv ψ T lam P_init (j + r) := by
  let μ : ℝ := Finset.univ.inf' Finset.univ_nonempty hT.inv.isHermitian.eigenvalues
  have hμpos : 0 < μ := posDef_minEigenvalue_pos hT.inv
  have hwin : α • (1 : Matrix m m ℝ) ≤
      ∑ i ∈ Finset.Icc (j - 1) (j - 1 + S), ψ i * (ψ i)ᵀ :=
    ((isPersistentlyExcitingWith_iff ψ S α β).mp hPE (j - 1)).1
  have hsum_eq :
      ∑ i ∈ Finset.Icc (j - 1) (j - 1 + S), ψ i * (ψ i)ᵀ =
        ∑ r ∈ Finset.range (S + 1), ψ (j - 1 + r) * (ψ (j - 1 + r))ᵀ := by
    refine Finset.sum_bij (fun i _ ↦ i - (j - 1)) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_Icc] at hi
      simp only [Finset.mem_range]
      omega
    · intro i₁ hi₁ i₂ hi₂ h
      simp only [Finset.mem_Icc] at hi₁ hi₂
      omega
    · intro r hr
      simp only [Finset.mem_range] at hr
      exact ⟨j - 1 + r, by simp only [Finset.mem_Icc]; omega, by omega⟩
    · intro i hi
      simp only [Finset.mem_Icc] at hi
      have hidx : j - 1 + (i - (j - 1)) = i := by omega
      rw [hidx]
  have h1 : (μ * α) • (1 : Matrix m m ℝ) ≤
      ∑ r ∈ Finset.range (S + 1), ψ (j - 1 + r) * T⁻¹ * (ψ (j - 1 + r))ᵀ := by
    calc
      (μ * α) • (1 : Matrix m m ℝ) = μ • (α • (1 : Matrix m m ℝ)) := by rw [smul_smul]
      _ ≤ μ • ∑ r ∈ Finset.range (S + 1), ψ (j - 1 + r) * (ψ (j - 1 + r))ᵀ := by
        rw [← hsum_eq, le_iff, ← smul_sub]
        exact (le_iff.mp hwin).smul hμpos.le
      _ = ∑ r ∈ Finset.range (S + 1), μ • (ψ (j - 1 + r) * (ψ (j - 1 + r))ᵀ) := Finset.smul_sum
      _ ≤ ∑ r ∈ Finset.range (S + 1), ψ (j - 1 + r) * T⁻¹ * (ψ (j - 1 + r))ᵀ := by
        rw [le_iff, ← Finset.sum_sub_distrib]
        exact posSemidef_sum _ fun r _ ↦
          le_iff.mp (congruence_minEigenvalue_smul_le hT.inv.isHermitian (ψ (j - 1 + r)))
  refine h1.trans ?_
  rw [le_iff, ← Finset.sum_sub_distrib]
  refine posSemidef_sum _ fun r _ ↦ ?_
  have hidx : j + r = (j - 1 + r) + 1 := by omega
  rw [hidx, rlsCovInv_succ, add_sub_cancel_right]
  exact (posDef_rlsCovInv hT hP hlam (j - 1 + r)).posSemidef.smul hlam.le

private lemma rlsCovInv_ge_pow_smul {ψ : ℕ → Matrix m n ℝ} {T : Matrix n n ℝ} {lam : ℝ}
    {P_init : Matrix m m ℝ} (hT : T.PosDef) (hlam : 0 < lam)
    (a d : ℕ) :
    lam ^ d • rlsCovInv ψ T lam P_init a ≤ rlsCovInv ψ T lam P_init (a + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, rlsCovInv_succ, pow_succ', mul_smul]
    have hstep : lam • (lam ^ d • rlsCovInv ψ T lam P_init a) ≤
        lam • rlsCovInv ψ T lam P_init (a + d) := by
      rw [le_iff, ← smul_sub]
      exact (le_iff.mp ih).smul hlam.le
    refine hstep.trans ?_
    rw [le_iff, add_sub_cancel_left]
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      hT.inv.posSemidef.mul_mul_conjTranspose_same (ψ (a + d))

/-- **Part I Johnstone lower bound (`\eqref{eq:PinvLB}`, `autosam.tex:257–261`)**: under
persistence of excitation `IsPersistentlyExcitingWith ψ S α β` with $0 < \lambda < 1$,
$T > 0$, $P_{-1} > 0$, for every $k \ge S + 1$,
$$P_{k-1}^{-1} \ge \frac{\lambda_{\min}(T^{-1}) \alpha (\lambda^{-1} - 1)}{\lambda^{-(S+1)} - 1}
I.$$
-/
theorem rlsCovInv_ge_johnstone_bound [Nonempty n] {ψ : ℕ → Matrix m n ℝ} {T : Matrix n n ℝ}
    {lam : ℝ} {P_init : Matrix m m ℝ} {S : ℕ} {α β : ℝ} (hT : T.PosDef) (hP : P_init.PosDef)
    (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hPE : IsPersistentlyExcitingWith ψ S α β) {k : ℕ} (hk : S + 1 ≤ k) :
    (((Finset.univ.inf' Finset.univ_nonempty hT.inv.isHermitian.eigenvalues) *
        α * (lam⁻¹ - 1)) / (lam⁻¹ ^ (S + 1) - 1)) • (1 : Matrix m m ℝ) ≤
      rlsCovInv ψ T lam P_init k := by
  let μ : ℝ := Finset.univ.inf' Finset.univ_nonempty hT.inv.isHermitian.eigenvalues
  have hμpos : 0 < μ := posDef_minEigenvalue_pos hT.inv
  have hlam_inv_gt : 1 < lam⁻¹ := one_lt_inv₀ hlam0 |>.mpr hlam1
  have hden_pos : 0 < lam⁻¹ ^ (S + 1) - 1 := by
    have : 1 < lam⁻¹ ^ (S + 1) := one_lt_pow₀ hlam_inv_gt (Nat.succ_ne_zero S)
    linarith
  have hsum_pos : 0 < ∑ s ∈ Finset.range (S + 1), (lam⁻¹) ^ s :=
    Finset.sum_pos (fun s _ ↦ pow_pos (inv_pos.mpr hlam0) s) Finset.nonempty_range_add_one
  have hterm : ∀ r ∈ Finset.range (S + 1),
      rlsCovInv ψ T lam P_init (k - S + r) ≤ (lam⁻¹ ^ (S - r)) • rlsCovInv ψ T lam P_init k := by
    intro r hr
    rw [Finset.mem_range] at hr
    have hsplit : k - S + r + (S - r) = k := by omega
    have hpow := rlsCovInv_ge_pow_smul (ψ := ψ) (P_init := P_init) hT hlam0 (k - S + r) (S - r)
    rw [hsplit] at hpow
    have hmul : lam⁻¹ ^ (S - r) • (lam ^ (S - r) • rlsCovInv ψ T lam P_init (k - S + r)) ≤
        lam⁻¹ ^ (S - r) • rlsCovInv ψ T lam P_init k := by
      rw [le_iff, ← smul_sub]
      exact (le_iff.mp hpow).smul (pow_nonneg (inv_pos.mpr hlam0).le _)
    have hcancel : lam⁻¹ ^ (S - r) * lam ^ (S - r) = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hlam0.ne', one_pow]
    rwa [smul_smul, hcancel, one_smul] at hmul
  have hwin := rlsCovInv_window_sum_ge (ψ := ψ) hT hP hlam0 hPE (j := k - S) (by omega)
  have hsum_le :
      ∑ r ∈ Finset.range (S + 1), rlsCovInv ψ T lam P_init (k - S + r) ≤
        (∑ s ∈ Finset.range (S + 1), (lam⁻¹) ^ s) • rlsCovInv ψ T lam P_init k := by
    have hrev :
        ∑ r ∈ Finset.range (S + 1), (lam⁻¹ ^ (S - r)) • rlsCovInv ψ T lam P_init k =
          (∑ s ∈ Finset.range (S + 1), (lam⁻¹) ^ s) • rlsCovInv ψ T lam P_init k := by
      rw [Finset.sum_smul]
      refine Finset.sum_bij (fun r _ ↦ S - r) ?_ ?_ ?_ ?_
      · intro r hr
        simp only [Finset.mem_range] at hr ⊢
        omega
      · intro r₁ hr₁ r₂ hr₂ h
        simp only [Finset.mem_range] at hr₁ hr₂
        omega
      · intro s hs
        simp only [Finset.mem_range] at hs
        exact ⟨S - s, by simp only [Finset.mem_range]; omega, by omega⟩
      · intro _ _
        rfl
    rw [← hrev, le_iff, ← Finset.sum_sub_distrib]
    exact posSemidef_sum _ fun r hr ↦ le_iff.mp (hterm r hr)
  have htotal : (μ * α) • (1 : Matrix m m ℝ) ≤
      (∑ s ∈ Finset.range (S + 1), (lam⁻¹) ^ s) • rlsCovInv ψ T lam P_init k :=
    hwin.trans hsum_le
  have hdiv : ((μ * α) / ∑ s ∈ Finset.range (S + 1), (lam⁻¹) ^ s) • (1 : Matrix m m ℝ) ≤
      rlsCovInv ψ T lam P_init k := by
    have hscale : (∑ s ∈ Finset.range (S + 1), (lam⁻¹) ^ s)⁻¹ • ((μ * α) • (1 : Matrix m m ℝ)) ≤
        (∑ s ∈ Finset.range (S + 1), (lam⁻¹) ^ s)⁻¹ •
          ((∑ s ∈ Finset.range (S + 1), (lam⁻¹) ^ s) • rlsCovInv ψ T lam P_init k) := by
      rw [le_iff, ← smul_sub]
      exact (le_iff.mp htotal).smul (inv_pos.mpr hsum_pos).le
    rw [smul_smul, smul_smul, inv_mul_cancel₀ hsum_pos.ne', one_smul] at hscale
    rw [div_eq_inv_mul]
    exact hscale
  have hconst : (μ * α) / ∑ s ∈ Finset.range (S + 1), (lam⁻¹) ^ s =
      (μ * α * (lam⁻¹ - 1)) / (lam⁻¹ ^ (S + 1) - 1) := by
    rw [geom_sum_inv_eq hlam1 S, div_div_eq_mul_div]
  rwa [hconst] at hdiv

end PartI

section PartII

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- **Part II error recursion (`\eqref{eq:theta tilde recursion}`, `autosam.tex:266`)**:
in the noiseless linear model $y_{k+1} = \psi_k^T \theta$,
$\tilde\theta_{k+1} = (I - P_{k-1}\psi_k D_k^{-1}\psi_k^T)\tilde\theta_k$. -/
theorem rlsError_succ_rlsOutput {ψ : ℕ → Matrix m n ℝ} {y : ℕ → (n → ℝ)} {θ : m → ℝ}
    (hy : ∀ k, y (k + 1) = rlsOutput ψ θ k) (T : Matrix n n ℝ) (lam : ℝ)
    (P_init : Matrix m m ℝ) (θ₀ : m → ℝ) (k : ℕ) :
    rlsError ψ y T lam P_init θ θ₀ (k + 1) =
      (1 - rlsCovPrev ψ T lam P_init k * ψ k *
        (rlsGainDenom ψ T lam P_init k)⁻¹ * (ψ k)ᵀ) *ᵥ
        rlsError ψ y T lam P_init θ θ₀ k := by
  rw [rlsError_succ, hy k, rlsOutput_apply, ← mulVec_sub, ← rlsError_apply,
    sub_mulVec, one_mulVec, mulVec_mulVec]

/-- Lyapunov function candidate $W_k = \tilde\theta_k^T P_{k-1}^{-1} \tilde\theta_k$
(`\eqref{eq:Wk}`, `autosam.tex:270`). -/
noncomputable def rlsLyapunov (ψ : ℕ → Matrix m n ℝ) (y : ℕ → (n → ℝ)) (T : Matrix n n ℝ)
    (lam : ℝ) (P_init : Matrix m m ℝ) (θ θ₀ : m → ℝ) (k : ℕ) : ℝ :=
  rlsError ψ y T lam P_init θ θ₀ k ⬝ᵥ
    (rlsCovInv ψ T lam P_init k *ᵥ rlsError ψ y T lam P_init θ θ₀ k)

lemma rlsLyapunov_def (ψ : ℕ → Matrix m n ℝ) (y : ℕ → (n → ℝ)) (T : Matrix n n ℝ) (lam : ℝ)
    (P_init : Matrix m m ℝ) (θ θ₀ : m → ℝ) (k : ℕ) :
    rlsLyapunov ψ y T lam P_init θ θ₀ k =
      rlsError ψ y T lam P_init θ θ₀ k ⬝ᵥ
        (rlsCovInv ψ T lam P_init k *ᵥ rlsError ψ y T lam P_init θ θ₀ k) := by rfl

/-- Initial value $W_0 = \tilde\theta_0^T P_{-1}^{-1} \tilde\theta_0$. -/
@[simp, grind =]
theorem rlsLyapunov_zero (ψ : ℕ → Matrix m n ℝ) (y : ℕ → (n → ℝ)) (T : Matrix n n ℝ) (lam : ℝ)
    (P_init : Matrix m m ℝ) (θ θ₀ : m → ℝ) :
    rlsLyapunov ψ y T lam P_init θ θ₀ 0 = (θ - θ₀) ⬝ᵥ (P_init⁻¹ *ᵥ (θ - θ₀)) := by
  rw [rlsLyapunov_def, rlsError_zero, rlsCovInv_zero]

/-- Nonnegativity $W_k \ge 0$ when $T > 0$, $P_{-1} > 0$, and $\lambda > 0$. -/
theorem rlsLyapunov_nonneg {ψ : ℕ → Matrix m n ℝ} {y : ℕ → (n → ℝ)} {T : Matrix n n ℝ}
    {lam : ℝ} {P_init : Matrix m m ℝ} (hT : T.PosDef) (hP : P_init.PosDef) (hlam : 0 < lam)
    (θ θ₀ : m → ℝ) (k : ℕ) :
    0 ≤ rlsLyapunov ψ y T lam P_init θ θ₀ k := by
  rw [rlsLyapunov_def]
  simpa only [star_trivial] using
    (posDef_rlsCovInv hT hP hlam k).posSemidef.dotProduct_mulVec_nonneg _

/-- Cross-term matrix $C_k$ appearing in the Lyapunov difference expansion
(`\eqref{eq:Wk+1-Wk}`, `autosam.tex:278–281`). -/
noncomputable def rlsLyapunovCrossMat (ψ : ℕ → Matrix m n ℝ) (T : Matrix n n ℝ) (lam : ℝ)
    (P_init : Matrix m m ℝ) (k : ℕ) : Matrix m m ℝ :=
  let P := rlsCovPrev ψ T lam P_init k
  let Dinv := (rlsGainDenom ψ T lam P_init k)⁻¹
  let Ψ := ψ k
  Ψ * (T⁻¹ - Dinv * Ψᵀ * P * Ψ * T⁻¹ - lam • Dinv - T⁻¹ * Ψᵀ * P * Ψ * Dinv +
    lam • (Dinv * Ψᵀ * P * Ψ * Dinv) + Dinv * Ψᵀ * P * Ψ * T⁻¹ * Ψᵀ * P * Ψ * Dinv) * Ψᵀ

/-- **Algebraic vanishing of $C_k$ (`autosam.tex:283–315`)**: the cross-term matrix
`rlsLyapunovCrossMat` is identically zero for every $k \in \mathbb{N}$. -/
theorem rlsLyapunovCrossMat_eq_zero {ψ : ℕ → Matrix m n ℝ} {T : Matrix n n ℝ} {lam : ℝ}
    {P_init : Matrix m m ℝ} (hT : T.PosDef) (hP : P_init.PosDef) (hlam : 0 < lam) (k : ℕ) :
    rlsLyapunovCrossMat ψ T lam P_init k = 0 := by
  dsimp only [rlsLyapunovCrossMat]
  set P := rlsCovPrev ψ T lam P_init k
  set D := rlsGainDenom ψ T lam P_init k
  set Dinv := D⁻¹
  set Ψ := ψ k
  have hDpos : D.PosDef := posDef_rlsGainDenom hT hP hlam k
  have hDdet : IsUnit D.det := isUnit_iff_ne_zero.mpr hDpos.det_pos.ne'
  have hTdet : IsUnit T.det := isUnit_iff_ne_zero.mpr hT.det_pos.ne'
  have hDDinv : D * Dinv = 1 := Matrix.mul_nonsing_inv D hDdet
  have hDinvD : Dinv * D = 1 := Matrix.nonsing_inv_mul D hDdet
  have hTTinv : T * T⁻¹ = 1 := Matrix.mul_nonsing_inv T hTdet
  have hTinvT : T⁻¹ * T = 1 := Matrix.nonsing_inv_mul T hTdet
  have hPsi : Ψᵀ * P * Ψ = D - lam • T := by
    have hD : D = lam • T + Ψᵀ * P * Ψ := by
      dsimp only [D, P, Ψ]
      rw [rlsGainDenom_apply, rlsGainDenomStep_apply]
    rw [hD, add_sub_cancel_left]
  have hinner :
      T⁻¹ - Dinv * Ψᵀ * P * Ψ * T⁻¹ - lam • Dinv - T⁻¹ * Ψᵀ * P * Ψ * Dinv +
        lam • (Dinv * Ψᵀ * P * Ψ * Dinv) + Dinv * Ψᵀ * P * Ψ * T⁻¹ * Ψᵀ * P * Ψ * Dinv = 0 := by
    have h1 : Dinv * Ψᵀ * P * Ψ * T⁻¹ = T⁻¹ - lam • Dinv := by
      calc
        Dinv * Ψᵀ * P * Ψ * T⁻¹ = Dinv * (Ψᵀ * P * Ψ) * T⁻¹ := by simp only [Matrix.mul_assoc]
        _ = Dinv * (D - lam • T) * T⁻¹ := by rw [hPsi]
        _ = (Dinv * D - lam • (Dinv * T)) * T⁻¹ := by
          rw [Matrix.mul_sub, Matrix.mul_smul]
        _ = (1 - lam • (Dinv * T)) * T⁻¹ := by rw [hDinvD]
        _ = T⁻¹ - lam • (Dinv * (T * T⁻¹)) := by
          rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc]
        _ = T⁻¹ - lam • Dinv := by rw [hTTinv, Matrix.mul_one]
    have h2 : T⁻¹ * Ψᵀ * P * Ψ * Dinv = T⁻¹ - lam • Dinv := by
      calc
        T⁻¹ * Ψᵀ * P * Ψ * Dinv = T⁻¹ * (Ψᵀ * P * Ψ) * Dinv := by simp only [Matrix.mul_assoc]
        _ = T⁻¹ * (D - lam • T) * Dinv := by rw [hPsi]
        _ = (T⁻¹ * D - lam • (T⁻¹ * T)) * Dinv := by
          rw [Matrix.mul_sub, Matrix.mul_smul]
        _ = (T⁻¹ * D - lam • 1) * Dinv := by rw [hTinvT]
        _ = T⁻¹ * (D * Dinv) - lam • Dinv := by
          rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.smul_mul, Matrix.one_mul]
        _ = T⁻¹ - lam • Dinv := by rw [hDDinv, Matrix.mul_one]
    have h3 : Dinv * Ψᵀ * P * Ψ * Dinv = Dinv - lam • (Dinv * T * Dinv) := by
      calc
        Dinv * Ψᵀ * P * Ψ * Dinv = Dinv * (Ψᵀ * P * Ψ) * Dinv := by simp only [Matrix.mul_assoc]
        _ = Dinv * (D - lam • T) * Dinv := by rw [hPsi]
        _ = (Dinv * D - lam • (Dinv * T)) * Dinv := by
          rw [Matrix.mul_sub, Matrix.mul_smul]
        _ = (1 - lam • (Dinv * T)) * Dinv := by rw [hDinvD]
        _ = Dinv - lam • (Dinv * T * Dinv) := by
          rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
    have h4 : (T⁻¹ - lam • Dinv) * Ψᵀ * P * Ψ * Dinv =
        T⁻¹ - lam • Dinv - lam • Dinv + lam • (lam • (Dinv * T * Dinv)) := by
      calc
        (T⁻¹ - lam • Dinv) * Ψᵀ * P * Ψ * Dinv
            = (T⁻¹ - lam • Dinv) * (Ψᵀ * P * Ψ) * Dinv := by simp only [Matrix.mul_assoc]
        _ = (T⁻¹ - lam • Dinv) * (D - lam • T) * Dinv := by rw [hPsi]
        _ = ((T⁻¹ - lam • Dinv) * D - lam • ((T⁻¹ - lam • Dinv) * T)) * Dinv := by
          rw [Matrix.mul_sub, Matrix.mul_smul]
        _ = ((T⁻¹ - lam • Dinv) * D) * Dinv - lam • (((T⁻¹ - lam • Dinv) * T) * Dinv) := by
          rw [Matrix.sub_mul, Matrix.smul_mul]
        _ = (T⁻¹ * D - lam • (Dinv * D)) * Dinv - lam • ((T⁻¹ * T - lam • (Dinv * T)) * Dinv) := by
          have hTsub : (T⁻¹ - lam • Dinv) * T = T⁻¹ * T - lam • (Dinv * T) := by
            rw [Matrix.sub_mul, Matrix.smul_mul]
          rw [Matrix.sub_mul, Matrix.smul_mul, hTsub]
        _ = (T⁻¹ * D - lam • 1) * Dinv - lam • ((1 - lam • (Dinv * T)) * Dinv) := by
          rw [hDinvD, hTinvT]
        _ = (T⁻¹ * (D * Dinv) - lam • Dinv) - lam • (Dinv - lam • (Dinv * T * Dinv)) := by
          rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.smul_mul, Matrix.one_mul,
            Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
        _ = T⁻¹ - lam • Dinv - lam • Dinv + lam • (lam • (Dinv * T * Dinv)) := by
          rw [hDDinv, Matrix.mul_one, smul_sub, sub_sub_eq_add_sub, add_sub_right_comm]
    rw [h1, h2, h3, h4, smul_sub]
    abel
  rw [hinner, Matrix.mul_zero, Matrix.zero_mul]

/-- **Lyapunov difference identity (`\eqref{eq:Wk+1-Wk}`, `autosam.tex:273–276`)**:
$W_{k+1} - W_k = \tilde\theta_k^T [(\lambda - 1)P_{k-1}^{-1} - \lambda \psi_k D_k^{-1} \psi_k^T
+ C_k] \tilde\theta_k$. -/
theorem rlsLyapunov_succ_sub {ψ : ℕ → Matrix m n ℝ} {y : ℕ → (n → ℝ)} {θ : m → ℝ}
    (hy : ∀ k, y (k + 1) = rlsOutput ψ θ k) {T : Matrix n n ℝ} {lam : ℝ}
    {P_init : Matrix m m ℝ} (hT : T.PosDef) (hP : P_init.PosDef) (hlam : 0 < lam)
    (θ₀ : m → ℝ) (k : ℕ) :
    rlsLyapunov ψ y T lam P_init θ θ₀ (k + 1) - rlsLyapunov ψ y T lam P_init θ θ₀ k =
      rlsError ψ y T lam P_init θ θ₀ k ⬝ᵥ
        (((lam - 1) • rlsCovInv ψ T lam P_init k -
            lam • (ψ k * (rlsGainDenom ψ T lam P_init k)⁻¹ * (ψ k)ᵀ) +
            rlsLyapunovCrossMat ψ T lam P_init k) *ᵥ
          rlsError ψ y T lam P_init θ θ₀ k) := by
  set e := rlsError ψ y T lam P_init θ θ₀ k
  set Q := rlsCovInv ψ T lam P_init k
  set P := rlsCovPrev ψ T lam P_init k
  set Dinv := (rlsGainDenom ψ T lam P_init k)⁻¹
  set Ψ := ψ k
  have hPpos : P.PosDef := posDef_rlsCovPrev hT hP hlam k
  have hQpos : Q.PosDef := posDef_rlsCovInv hT hP hlam k
  have hDpos : (rlsGainDenom ψ T lam P_init k).PosDef := posDef_rlsGainDenom hT hP hlam k
  have hQP : Q * P = 1 := rlsCovInv_mul_rlsCovPrev hT hP hlam k
  have hPQ : P * Q = 1 := rlsCovPrev_mul_rlsCovInv hT hP hlam k
  have hPsymm : Pᵀ = P := hPpos.isHermitian.isSymm.eq
  have hDsymm : Dinvᵀ = Dinv := hDpos.inv.isHermitian.isSymm.eq
  have he_succ : rlsError ψ y T lam P_init θ θ₀ (k + 1) = (1 - P * Ψ * Dinv * Ψᵀ) *ᵥ e :=
    rlsError_succ_rlsOutput hy T lam P_init θ₀ k
  have hQ_succ : rlsCovInv ψ T lam P_init (k + 1) = lam • Q + Ψ * T⁻¹ * Ψᵀ :=
    rlsCovInv_succ ψ T lam P_init k
  rw [rlsLyapunov_def, rlsLyapunov_def, he_succ, hQ_succ, mulVec_mulVec]
  rw [dotProduct_comm ((1 - P * Ψ * Dinv * Ψᵀ) *ᵥ e), dotProduct_mulVec,
    ← mulVec_transpose, mulVec_mulVec, dotProduct_comm]
  change
    e ⬝ᵥ (((1 - P * Ψ * Dinv * Ψᵀ)ᵀ * ((lam • Q + Ψ * T⁻¹ * Ψᵀ) *
        (1 - P * Ψ * Dinv * Ψᵀ))) *ᵥ e) - e ⬝ᵥ (Q *ᵥ e) =
      e ⬝ᵥ (((lam - 1) • Q - lam • (Ψ * Dinv * Ψᵀ) +
        rlsLyapunovCrossMat ψ T lam P_init k) *ᵥ e)
  rw [← Matrix.mul_assoc]
  have hmat :
      (1 - P * Ψ * Dinv * Ψᵀ)ᵀ * (lam • Q + Ψ * T⁻¹ * Ψᵀ) * (1 - P * Ψ * Dinv * Ψᵀ) - Q =
        (lam - 1) • Q - lam • (Ψ * Dinv * Ψᵀ) + rlsLyapunovCrossMat ψ T lam P_init k := by
    have htr : (1 - P * Ψ * Dinv * Ψᵀ)ᵀ = 1 - Ψ * Dinv * Ψᵀ * P := by
      rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
        Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        hPsymm, hDsymm]
      simp only [Matrix.mul_assoc]
    rw [htr]
    have hleft :
        (1 - Ψ * Dinv * Ψᵀ * P) * (lam • Q + Ψ * T⁻¹ * Ψᵀ) =
          lam • Q + Ψ * T⁻¹ * Ψᵀ - lam • (Ψ * Dinv * Ψᵀ) - Ψ * Dinv * Ψᵀ * P * Ψ * T⁻¹ * Ψᵀ := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_smul]
      have hpq1 : Ψ * Dinv * Ψᵀ * P * Q = Ψ * Dinv * Ψᵀ := by
        calc
          Ψ * Dinv * Ψᵀ * P * Q = Ψ * Dinv * Ψᵀ * (P * Q) := by simp only [Matrix.mul_assoc]
          _ = Ψ * Dinv * Ψᵀ := by rw [hPQ, Matrix.mul_one]
      rw [hpq1]
      simp only [Matrix.mul_assoc]
      abel
    rw [hleft, Matrix.mul_sub, Matrix.mul_one]
    have hright :
        (lam • Q + Ψ * T⁻¹ * Ψᵀ - lam • (Ψ * Dinv * Ψᵀ) - Ψ * Dinv * Ψᵀ * P * Ψ * T⁻¹ * Ψᵀ) *
            (P * Ψ * Dinv * Ψᵀ) =
          lam • (Ψ * Dinv * Ψᵀ) + Ψ * T⁻¹ * Ψᵀ * P * Ψ * Dinv * Ψᵀ -
            lam • (Ψ * Dinv * Ψᵀ * P * Ψ * Dinv * Ψᵀ) -
            Ψ * Dinv * Ψᵀ * P * Ψ * T⁻¹ * Ψᵀ * P * Ψ * Dinv * Ψᵀ := by
      rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul]
      have hqp1 : Q * (P * Ψ * Dinv * Ψᵀ) = Ψ * Dinv * Ψᵀ := by
        calc
          Q * (P * Ψ * Dinv * Ψᵀ) = (Q * P) * (Ψ * Dinv * Ψᵀ) := by simp only [Matrix.mul_assoc]
          _ = Ψ * Dinv * Ψᵀ := by rw [hQP, Matrix.one_mul]
      rw [hqp1]
      simp only [Matrix.mul_assoc]
    rw [hright]
    dsimp only [rlsLyapunovCrossMat]
    change (lam • Q + Ψ * T⁻¹ * Ψᵀ - lam • (Ψ * Dinv * Ψᵀ) -
        Ψ * Dinv * Ψᵀ * P * Ψ * T⁻¹ * Ψᵀ) -
      (lam • (Ψ * Dinv * Ψᵀ) + Ψ * T⁻¹ * Ψᵀ * P * Ψ * Dinv * Ψᵀ -
        lam • (Ψ * Dinv * Ψᵀ * P * Ψ * Dinv * Ψᵀ) -
        Ψ * Dinv * Ψᵀ * P * Ψ * T⁻¹ * Ψᵀ * P * Ψ * Dinv * Ψᵀ) - Q =
      (lam - 1) • Q - lam • (Ψ * Dinv * Ψᵀ) +
        Ψ * (T⁻¹ - Dinv * Ψᵀ * P * Ψ * T⁻¹ - lam • Dinv - T⁻¹ * Ψᵀ * P * Ψ * Dinv +
          lam • (Dinv * Ψᵀ * P * Ψ * Dinv) + Dinv * Ψᵀ * P * Ψ * T⁻¹ * Ψᵀ * P * Ψ * Dinv) * Ψᵀ
    rw [sub_smul, one_smul]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    abel
  rw [← dotProduct_sub, ← sub_mulVec, hmat]

/-- **Lyapunov contraction step (`autosam.tex:316–322`)**: for $0 < \lambda < 1$,
$W_{k+1} - W_k \le (\lambda - 1) W_k$. -/
theorem rlsLyapunov_succ_sub_le {ψ : ℕ → Matrix m n ℝ} {y : ℕ → (n → ℝ)} {θ : m → ℝ}
    (hy : ∀ k, y (k + 1) = rlsOutput ψ θ k) {T : Matrix n n ℝ} {lam : ℝ}
    {P_init : Matrix m m ℝ} (hT : T.PosDef) (hP : P_init.PosDef) (hlam : 0 < lam)
    (θ₀ : m → ℝ) (k : ℕ) :
    rlsLyapunov ψ y T lam P_init θ θ₀ (k + 1) - rlsLyapunov ψ y T lam P_init θ θ₀ k ≤
      (lam - 1) * rlsLyapunov ψ y T lam P_init θ θ₀ k := by
  rw [rlsLyapunov_succ_sub hy hT hP hlam θ₀ k, rlsLyapunovCrossMat_eq_zero hT hP hlam k,
    add_zero, sub_mulVec, smul_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, ← rlsLyapunov_def]
  have hDpos : (rlsGainDenom ψ T lam P_init k).PosDef := posDef_rlsGainDenom hT hP hlam k
  have hpsd : (ψ k * (rlsGainDenom ψ T lam P_init k)⁻¹ * (ψ k)ᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      hDpos.inv.posSemidef.mul_mul_conjTranspose_same (ψ k)
  have hnn : 0 ≤ lam * (rlsError ψ y T lam P_init θ θ₀ k ⬝ᵥ
      ((ψ k * (rlsGainDenom ψ T lam P_init k)⁻¹ * (ψ k)ᵀ) *ᵥ
        rlsError ψ y T lam P_init θ θ₀ k)) :=
    mul_nonneg hlam.le (by simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg _)
  linarith

/-- Geometric one-step decay $W_{k+1} \le \lambda W_k$ (`autosam.tex:324`). -/
theorem rlsLyapunov_succ_le {ψ : ℕ → Matrix m n ℝ} {y : ℕ → (n → ℝ)} {θ : m → ℝ}
    (hy : ∀ k, y (k + 1) = rlsOutput ψ θ k) {T : Matrix n n ℝ} {lam : ℝ}
    {P_init : Matrix m m ℝ} (hT : T.PosDef) (hP : P_init.PosDef) (hlam : 0 < lam)
    (θ₀ : m → ℝ) (k : ℕ) :
    rlsLyapunov ψ y T lam P_init θ θ₀ (k + 1) ≤
      lam * rlsLyapunov ψ y T lam P_init θ θ₀ k := by
  have h := rlsLyapunov_succ_sub_le hy hT hP hlam θ₀ k
  linarith

/-- Inductive Lyapunov bound $W_k \le \lambda^k W_0 = \lambda^k \tilde\theta_0^T P_{-1}^{-1}
\tilde\theta_0$ for all $k \in \mathbb{N}$ (`autosam.tex:324`). -/
theorem rlsLyapunov_le_pow_mul_zero {ψ : ℕ → Matrix m n ℝ} {y : ℕ → (n → ℝ)} {θ : m → ℝ}
    (hy : ∀ k, y (k + 1) = rlsOutput ψ θ k) {T : Matrix n n ℝ} {lam : ℝ}
    {P_init : Matrix m m ℝ} (hT : T.PosDef) (hP : P_init.PosDef) (hlam : 0 < lam)
    (θ₀ : m → ℝ) (k : ℕ) :
    rlsLyapunov ψ y T lam P_init θ θ₀ k ≤
      lam ^ k * ((θ - θ₀) ⬝ᵥ (P_init⁻¹ *ᵥ (θ - θ₀))) := by
  induction k with
  | zero =>
    rw [rlsLyapunov_zero, pow_zero, one_mul]
  | succ k ih =>
    have hstep := rlsLyapunov_succ_le hy hT hP hlam θ₀ k
    have hmul : lam * rlsLyapunov ψ y T lam P_init θ θ₀ k ≤
        lam * (lam ^ k * ((θ - θ₀) ⬝ᵥ (P_init⁻¹ *ᵥ (θ - θ₀)))) :=
      mul_le_mul_of_nonneg_left ih hlam.le
    calc
      rlsLyapunov ψ y T lam P_init θ θ₀ (k + 1)
          ≤ lam * rlsLyapunov ψ y T lam P_init θ θ₀ k := hstep
      _ ≤ lam * (lam ^ k * ((θ - θ₀) ⬝ᵥ (P_init⁻¹ *ᵥ (θ - θ₀)))) := hmul
      _ = lam ^ (k + 1) * ((θ - θ₀) ⬝ᵥ (P_init⁻¹ *ᵥ (θ - θ₀))) := by
        rw [pow_succ', mul_assoc]

/-- **Explicit exponential error bound (`autosam.tex:326–330`)**: for all $k \ge S + 1$,
$$|\tilde\theta_k|^2 \le \frac{\lambda^{-(S+1)} - 1}{\lambda_{\min}(T^{-1})\alpha(\lambda^{-1}-1)}
\lambda_{\max}(P_{-1}^{-1}) \lambda^k |\tilde\theta_0|^2.$$ -/
theorem rlsError_exp_bound_explicit [Nonempty m] [Nonempty n] {ψ : ℕ → Matrix m n ℝ}
    {y : ℕ → (n → ℝ)} {θ : m → ℝ} (hy : ∀ k, y (k + 1) = rlsOutput ψ θ k)
    {T : Matrix n n ℝ} {lam : ℝ} {P_init : Matrix m m ℝ} {S : ℕ} {α β : ℝ}
    (hT : T.PosDef) (hP : P_init.PosDef) (hlam0 : 0 < lam) (hlam1 : lam < 1) (hα : 0 < α)
    (hPE : IsPersistentlyExcitingWith ψ S α β) (θ₀ : m → ℝ) {k : ℕ} (hk : S + 1 ≤ k) :
    let c := ((Finset.univ.inf' Finset.univ_nonempty hT.inv.isHermitian.eigenvalues) *
        α * (lam⁻¹ - 1)) / (lam⁻¹ ^ (S + 1) - 1)
    let γ := c⁻¹ * Finset.univ.sup' Finset.univ_nonempty hP.inv.isHermitian.eigenvalues
    rlsError ψ y T lam P_init θ θ₀ k ⬝ᵥ rlsError ψ y T lam P_init θ θ₀ k ≤
      γ * lam ^ k * ((θ - θ₀) ⬝ᵥ (θ - θ₀)) := by
  dsimp only
  let μ : ℝ := Finset.univ.inf' Finset.univ_nonempty hT.inv.isHermitian.eigenvalues
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty hP.inv.isHermitian.eigenvalues
  let c : ℝ := (μ * α * (lam⁻¹ - 1)) / (lam⁻¹ ^ (S + 1) - 1)
  have hμpos : 0 < μ := posDef_minEigenvalue_pos hT.inv
  have hlam_inv_gt : 1 < lam⁻¹ := one_lt_inv₀ hlam0 |>.mpr hlam1
  have hc_pos : 0 < c := by
    have hnum : 0 < μ * α * (lam⁻¹ - 1) := mul_pos (mul_pos hμpos hα) (by linarith)
    have hden : 0 < lam⁻¹ ^ (S + 1) - 1 := by
      have : 1 < lam⁻¹ ^ (S + 1) := one_lt_pow₀ hlam_inv_gt (Nat.succ_ne_zero S)
      linarith
    exact div_pos hnum hden
  have hQlb := rlsCovInv_ge_johnstone_bound (ψ := ψ) hT hP hlam0 hlam1 hPE hk
  have hW_lo : c * (rlsError ψ y T lam P_init θ θ₀ k ⬝ᵥ rlsError ψ y T lam P_init θ θ₀ k) ≤
      rlsLyapunov ψ y T lam P_init θ θ₀ k :=
    smul_dotProduct_le_of_smul_one_le hQlb _
  have hW_hi := rlsLyapunov_le_pow_mul_zero hy hT hP hlam0 θ₀ k
  have hW0_hi : (θ - θ₀) ⬝ᵥ (P_init⁻¹ *ᵥ (θ - θ₀)) ≤ M * ((θ - θ₀) ⬝ᵥ (θ - θ₀)) :=
    dotProduct_mulVec_le_maxEigenvalue hP.inv.isHermitian (θ - θ₀)
  have hchain : c * (rlsError ψ y T lam P_init θ θ₀ k ⬝ᵥ rlsError ψ y T lam P_init θ θ₀ k) ≤
      lam ^ k * (M * ((θ - θ₀) ⬝ᵥ (θ - θ₀))) :=
    hW_lo.trans (hW_hi.trans (mul_le_mul_of_nonneg_left hW0_hi (pow_nonneg hlam0.le k)))
  calc
    rlsError ψ y T lam P_init θ θ₀ k ⬝ᵥ rlsError ψ y T lam P_init θ θ₀ k
        ≤ (lam ^ k * (M * ((θ - θ₀) ⬝ᵥ (θ - θ₀)))) / c :=
          (le_div_iff₀ hc_pos).mpr (by linarith [hchain])
    _ = c⁻¹ * M * lam ^ k * ((θ - θ₀) ⬝ᵥ (θ - θ₀)) := by
      rw [div_eq_inv_mul]
      ring

/-- **Main Theorem (, `autosam.tex:230–235`)**:
suppose $\{\psi_k\}$ is persistently exciting (`IsPersistentlyExciting ψ`). Then for any initial
condition $\tilde\theta_0 = \theta - \theta_0$, there exists $\gamma > 0$ such that for all
$k \ge S$ (and indeed for all $k \in \mathbb{N}$),
$$|\tilde\theta_k|^2 \le \gamma \lambda^k |\tilde\theta_0|^2.$$ -/
theorem rlsError_exp_convergence {ψ : ℕ → Matrix m n ℝ} {y : ℕ → (n → ℝ)} {θ : m → ℝ}
    (hy : ∀ k, y (k + 1) = rlsOutput ψ θ k) {T : Matrix n n ℝ} {lam : ℝ}
    {P_init : Matrix m m ℝ} (hT : T.PosDef) (hP : P_init.PosDef) (hlam0 : 0 < lam)
    (hlam1 : lam < 1) (hPE : IsPersistentlyExciting ψ) (θ₀ : m → ℝ) :
    ∃ _S : ℕ, ∃ γ > (0 : ℝ), ∀ k : ℕ,
      rlsError ψ y T lam P_init θ θ₀ k ⬝ᵥ rlsError ψ y T lam P_init θ θ₀ k ≤
        γ * lam ^ k * ((θ - θ₀) ⬝ᵥ (θ - θ₀)) := by
  rcases isEmpty_or_nonempty m with hm | hm
  · refine ⟨0, 1, zero_lt_one, fun k ↦ ?_⟩
    simp [dotProduct]
  · rcases (isPersistentlyExciting_iff ψ).mp hPE with ⟨S, α, hα, β, _, hPEwith⟩
    rcases isEmpty_or_nonempty n with hn | hn
    · exfalso
      have h0 := ((isPersistentlyExcitingWith_iff ψ S α β).mp hPEwith 0).1
      have hmat0 : ∑ i ∈ Finset.Icc 0 (0 + S), ψ i * (ψ i)ᵀ = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        ext a b
        simp [Matrix.mul_apply]
      rw [hmat0, le_iff, zero_sub] at h0
      have hpos := h0.dotProduct_mulVec_nonneg (fun _ : m ↦ (1 : ℝ))
      have hdot : (fun _ : m ↦ (1 : ℝ)) ⬝ᵥ (fun _ : m ↦ (1 : ℝ)) = (Fintype.card m : ℝ) := by
        simp [dotProduct]
      simp only [star_trivial, neg_mulVec, smul_mulVec, one_mulVec, dotProduct_neg, dotProduct_smul,
        smul_eq_mul, hdot] at hpos
      have hcard : (0 : ℝ) < Fintype.card m := Nat.cast_pos.mpr Fintype.card_pos
      nlinarith
    · let μT : ℝ := Finset.univ.inf' Finset.univ_nonempty hT.inv.isHermitian.eigenvalues
      let c_hi : ℝ := (μT * α * (lam⁻¹ - 1)) / (lam⁻¹ ^ (S + 1) - 1)
      let μP : ℝ := Finset.univ.inf' Finset.univ_nonempty hP.inv.isHermitian.eigenvalues
      let MP : ℝ := Finset.univ.sup' Finset.univ_nonempty hP.inv.isHermitian.eigenvalues
      have hμP_pos : 0 < μP := posDef_minEigenvalue_pos hP.inv
      have hμT_pos : 0 < μT := posDef_minEigenvalue_pos hT.inv
      have hlam_inv_gt : 1 < lam⁻¹ := one_lt_inv₀ hlam0 |>.mpr hlam1
      have hc_hi_pos : 0 < c_hi := by
        have hnum : 0 < μT * α * (lam⁻¹ - 1) := mul_pos (mul_pos hμT_pos hα) (by linarith)
        have hden : 0 < lam⁻¹ ^ (S + 1) - 1 := by
          have : 1 < lam⁻¹ ^ (S + 1) := one_lt_pow₀ hlam_inv_gt (Nat.succ_ne_zero S)
          linarith
        exact div_pos hnum hden
      have hMP_pos : 0 < MP :=
        lt_of_lt_of_le (hP.inv.eigenvalues_pos (Classical.arbitrary m))
          (Finset.le_sup' hP.inv.isHermitian.eigenvalues (Finset.mem_univ _))
      let γ_hi : ℝ := c_hi⁻¹ * MP
      let γ_lo : ℝ := (lam ^ S * μP)⁻¹ * MP
      let γ : ℝ := max γ_hi γ_lo
      have hγ_pos : 0 < γ :=
        lt_of_lt_of_le (mul_pos (inv_pos.mpr hc_hi_pos) hMP_pos) (le_max_left _ _)
      refine ⟨S, γ, hγ_pos, fun k ↦ ?_⟩
      by_cases hk : S + 1 ≤ k
      · have hexp := rlsError_exp_bound_explicit hy hT hP hlam0 hlam1 hα hPEwith θ₀ hk
        have hle : γ_hi * lam ^ k * ((θ - θ₀) ⬝ᵥ (θ - θ₀)) ≤
            γ * lam ^ k * ((θ - θ₀) ⬝ᵥ (θ - θ₀)) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hlam0.le k)) ?_
          simpa only [star_trivial] using dotProduct_star_self_nonneg (θ - θ₀)
        exact hexp.trans hle
      · have hk_le : k ≤ S := by omega
        have hQ_pow : lam ^ k • P_init⁻¹ ≤ rlsCovInv ψ T lam P_init k := by
          simpa using rlsCovInv_ge_pow_smul (ψ := ψ) (P_init := P_init) hT hlam0 0 k
        have hQ_lo : (lam ^ S * μP) • (1 : Matrix m m ℝ) ≤ rlsCovInv ψ T lam P_init k := by
          have h1 : (lam ^ S * μP) • (1 : Matrix m m ℝ) ≤ lam ^ k • P_init⁻¹ := by
            have hlam_pow : lam ^ S ≤ lam ^ k :=
              pow_le_pow_of_le_one hlam0.le hlam1.le hk_le
            calc
              (lam ^ S * μP) • (1 : Matrix m m ℝ) = lam ^ S • (μP • (1 : Matrix m m ℝ)) := by
                rw [smul_smul]
              _ ≤ lam ^ S • P_init⁻¹ := by
                rw [le_iff, ← smul_sub]
                exact (le_iff.mp (minEigenvalue_smul_one_le hP.inv.isHermitian)).smul
                  (pow_nonneg hlam0.le S)
              _ ≤ lam ^ k • P_init⁻¹ := by
                rw [le_iff, ← sub_smul]
                exact hP.inv.posSemidef.smul (sub_nonneg.mpr hlam_pow)
          exact h1.trans hQ_pow
        have hc_lo_pos : 0 < lam ^ S * μP := mul_pos (pow_pos hlam0 S) hμP_pos
        have hW_lo : (lam ^ S * μP) *
            (rlsError ψ y T lam P_init θ θ₀ k ⬝ᵥ rlsError ψ y T lam P_init θ θ₀ k) ≤
            rlsLyapunov ψ y T lam P_init θ θ₀ k :=
          smul_dotProduct_le_of_smul_one_le hQ_lo _
        have hW_hi := rlsLyapunov_le_pow_mul_zero hy hT hP hlam0 θ₀ k
        have hW0_hi : (θ - θ₀) ⬝ᵥ (P_init⁻¹ *ᵥ (θ - θ₀)) ≤ MP * ((θ - θ₀) ⬝ᵥ (θ - θ₀)) :=
          dotProduct_mulVec_le_maxEigenvalue hP.inv.isHermitian (θ - θ₀)
        have hchain : (lam ^ S * μP) *
            (rlsError ψ y T lam P_init θ θ₀ k ⬝ᵥ rlsError ψ y T lam P_init θ θ₀ k) ≤
            lam ^ k * (MP * ((θ - θ₀) ⬝ᵥ (θ - θ₀))) :=
          hW_lo.trans (hW_hi.trans (mul_le_mul_of_nonneg_left hW0_hi (pow_nonneg hlam0.le k)))
        have hbound_lo :
            rlsError ψ y T lam P_init θ θ₀ k ⬝ᵥ rlsError ψ y T lam P_init θ θ₀ k ≤
              γ_lo * lam ^ k * ((θ - θ₀) ⬝ᵥ (θ - θ₀)) := by
          calc
            rlsError ψ y T lam P_init θ θ₀ k ⬝ᵥ rlsError ψ y T lam P_init θ θ₀ k
                ≤ (lam ^ k * (MP * ((θ - θ₀) ⬝ᵥ (θ - θ₀)))) / (lam ^ S * μP) :=
                  (le_div_iff₀ hc_lo_pos).mpr (by linarith [hchain])
            _ = γ_lo * lam ^ k * ((θ - θ₀) ⬝ᵥ (θ - θ₀)) := by
              dsimp only [γ_lo]
              rw [div_eq_inv_mul]
              ring
        have hle : γ_lo * lam ^ k * ((θ - θ₀) ⬝ᵥ (θ - θ₀)) ≤
            γ * lam ^ k * ((θ - θ₀) ⬝ᵥ (θ - θ₀)) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hlam0.le k)) ?_
          simpa only [star_trivial] using dotProduct_star_self_nonneg (θ - θ₀)
        exact hbound_lo.trans hle

end PartII

section BoundedNoiseRemark

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- **Information-space disturbance recursion (`autosam.tex:332–333`)**: under additive
disturbance $y_{k+1} = \psi_k^T \theta + v_{k+1}$, the information-weighted error
$z_k = P_{k-1}^{-1} \tilde\theta_k$ obeys the exact linear contraction
$z_{k+1} = \lambda z_k - \psi_k T^{-1} v_{k+1}$. -/
theorem rlsCovInv_mulVec_rlsError_noisy_succ {ψ : ℕ → Matrix m n ℝ} {y v : ℕ → (n → ℝ)}
    {θ : m → ℝ} (hy : ∀ k, y (k + 1) = rlsOutput ψ θ k + v (k + 1)) {T : Matrix n n ℝ}
    {lam : ℝ} {P_init : Matrix m m ℝ} (hT : T.PosDef) (hP : P_init.PosDef) (hlam : 0 < lam)
    (θ₀ : m → ℝ) (k : ℕ) :
    rlsCovInv ψ T lam P_init (k + 1) *ᵥ rlsError ψ y T lam P_init θ θ₀ (k + 1) =
      lam • (rlsCovInv ψ T lam P_init k *ᵥ rlsError ψ y T lam P_init θ θ₀ k) -
        (ψ k * T⁻¹) *ᵥ v (k + 1) := by
  set P := rlsCovPrev ψ T lam P_init k
  set Q := rlsCovInv ψ T lam P_init k
  have hPpos : P.PosDef := posDef_rlsCovPrev hT hP hlam k
  have hQeq : Q = P⁻¹ := rlsCovInv_eq_inv_rlsCovPrev hT hP hlam k
  have hgain : rlsCovInv ψ T lam P_init (k + 1) *
      (P * ψ k * (rlsGainDenom ψ T lam P_init k)⁻¹) = ψ k * T⁻¹ := by
    rw [rlsCovInv_succ, rlsGainDenom_apply]
    change (lam • Q + ψ k * T⁻¹ * (ψ k)ᵀ) *
      (P * ψ k * (rlsGainDenomStep ψ T lam P k)⁻¹) = ψ k * T⁻¹
    rw [hQeq]
    exact smul_inv_add_mul_inv_transpose_mul_gain hT hPpos hlam k
  have herr_step : rlsError ψ y T lam P_init θ θ₀ (k + 1) =
      rlsError ψ y T lam P_init θ θ₀ k -
        (P * ψ k * (rlsGainDenom ψ T lam P_init k)⁻¹) *ᵥ
          ((ψ k)ᵀ *ᵥ rlsError ψ y T lam P_init θ θ₀ k + v (k + 1)) := by
    rw [rlsError_succ, hy k, rlsOutput_apply, rlsError_apply]
    congr 2
    rw [mulVec_sub]
    abel
  rw [herr_step, mulVec_sub, mulVec_mulVec, hgain]
  have hfirst : rlsCovInv ψ T lam P_init (k + 1) *ᵥ rlsError ψ y T lam P_init θ θ₀ k =
      lam • (Q *ᵥ rlsError ψ y T lam P_init θ θ₀ k) +
        (ψ k * T⁻¹) *ᵥ ((ψ k)ᵀ *ᵥ rlsError ψ y T lam P_init θ θ₀ k) := by
    rw [rlsCovInv_succ, add_mulVec, smul_mulVec, mulVec_mulVec]
  rw [hfirst, mulVec_add, sub_add_eq_sub_sub, add_sub_cancel_right]

private lemma norm_mulVec_noise_le [Nonempty n] {ψ : ℕ → Matrix m n ℝ}
    {T : Matrix n n ℝ} {S : ℕ} {α β : ℝ} (hT : T.PosDef) (hβ : 0 < β)
    (hPE : IsPersistentlyExcitingWith ψ S α β) :
    ∃ M_u > (0 : ℝ), ∀ (k : ℕ) (w : n → ℝ),
      ‖(ψ k * T⁻¹) *ᵥ w‖ ≤ M_u * ‖w‖ := by
  let MT : ℝ := Finset.univ.sup' Finset.univ_nonempty hT.inv.isHermitian.eigenvalues
  have hMT_pos : 0 < MT :=
    lt_of_lt_of_le (hT.inv.eigenvalues_pos (Classical.arbitrary n))
      (Finset.le_sup' hT.inv.isHermitian.eigenvalues (Finset.mem_univ _))
  refine ⟨Real.sqrt β * MT * Real.sqrt (Fintype.card n),
    mul_pos (mul_pos (Real.sqrt_pos.mpr hβ) hMT_pos)
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)), fun k w ↦ ?_⟩
  set u : n → ℝ := T⁻¹ *ᵥ w
  have hu_dot : u ⬝ᵥ u ≤ MT ^ 2 * (w ⬝ᵥ w) := by
    have hle_mat : T⁻¹ * T⁻¹ ≤ MT ^ 2 • (1 : Matrix n n ℝ) := by
      rw [le_iff]
      have hTinv_spec := hT.inv.isHermitian.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at hTinv_spec
      have hspec : MT ^ 2 • (1 : Matrix n n ℝ) - T⁻¹ * T⁻¹ =
          Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) hT.inv.isHermitian.eigenvectorUnitary
            (diagonal (fun i ↦ MT ^ 2 - hT.inv.isHermitian.eigenvalues i ^ 2)) := by
        rw [Unitary.conjStarAlgAut_apply]
        calc
          MT ^ 2 • (1 : Matrix n n ℝ) - T⁻¹ * T⁻¹
              = ((hT.inv.isHermitian.eigenvectorUnitary : Matrix n n ℝ) *
                    diagonal (fun _ ↦ MT ^ 2) *
                    star (hT.inv.isHermitian.eigenvectorUnitary : Matrix n n ℝ)) -
                  ((hT.inv.isHermitian.eigenvectorUnitary : Matrix n n ℝ) *
                    diagonal (hT.inv.isHermitian.eigenvalues) *
                    star (hT.inv.isHermitian.eigenvectorUnitary : Matrix n n ℝ)) *
                  ((hT.inv.isHermitian.eigenvectorUnitary : Matrix n n ℝ) *
                    diagonal (hT.inv.isHermitian.eigenvalues) *
                    star (hT.inv.isHermitian.eigenvectorUnitary : Matrix n n ℝ)) := by
                rw [spectral_smul_one_eq_conv hT.inv.isHermitian (MT ^ 2)]
                conv_lhs =>
                  rhs
                  rw [hTinv_spec]
                rfl
          _ = ((hT.inv.isHermitian.eigenvectorUnitary : Matrix n n ℝ) *
                    diagonal (fun _ ↦ MT ^ 2) *
                    star (hT.inv.isHermitian.eigenvectorUnitary : Matrix n n ℝ)) -
                  (hT.inv.isHermitian.eigenvectorUnitary : Matrix n n ℝ) *
                    (diagonal (hT.inv.isHermitian.eigenvalues) *
                      (star (hT.inv.isHermitian.eigenvectorUnitary : Matrix n n ℝ) *
                        (hT.inv.isHermitian.eigenvectorUnitary : Matrix n n ℝ)) *
                      diagonal (hT.inv.isHermitian.eigenvalues)) *
                    star (hT.inv.isHermitian.eigenvectorUnitary : Matrix n n ℝ) := by
                simp only [Matrix.mul_assoc]
          _ = ((hT.inv.isHermitian.eigenvectorUnitary : Matrix n n ℝ) *
                    diagonal (fun _ ↦ MT ^ 2) *
                    star (hT.inv.isHermitian.eigenvectorUnitary : Matrix n n ℝ)) -
                  (hT.inv.isHermitian.eigenvectorUnitary : Matrix n n ℝ) *
                    diagonal (fun i ↦ hT.inv.isHermitian.eigenvalues i ^ 2) *
                    star (hT.inv.isHermitian.eigenvectorUnitary : Matrix n n ℝ) := by
                rw [Unitary.coe_star_mul_self, Matrix.mul_one, diagonal_mul_diagonal]
                simp only [sq, Matrix.mul_assoc]
          _ = (hT.inv.isHermitian.eigenvectorUnitary : Matrix n n ℝ) *
                diagonal (fun i ↦ MT ^ 2 - hT.inv.isHermitian.eigenvalues i ^ 2) *
                star (hT.inv.isHermitian.eigenvectorUnitary : Matrix n n ℝ) := by
                rw [← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]
      rw [hspec]
      refine spectral_diag_posSemidef_conv hT.inv.isHermitian fun i ↦ ?_
      have hnn : 0 ≤ hT.inv.isHermitian.eigenvalues i := (hT.inv.eigenvalues_pos i).le
      have hle_i : hT.inv.isHermitian.eigenvalues i ≤ MT :=
        Finset.le_sup' _ (Finset.mem_univ i)
      nlinarith
    have hpsd := (le_iff.mp hle_mat).dotProduct_mulVec_nonneg w
    simp only [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec,
      dotProduct_smul, smul_eq_mul, sub_nonneg] at hpsd
    have hsym : u ⬝ᵥ u = w ⬝ᵥ ((T⁻¹ * T⁻¹) *ᵥ w) := by
      dsimp only [u]
      nth_rw 1 [← hT.inv.isHermitian.isSymm.eq]
      rw [mulVec_transpose, ← dotProduct_mulVec, mulVec_mulVec]
    exact hsym.le.trans hpsd
  have hpsi_dot : ((ψ k) *ᵥ u) ⬝ᵥ ((ψ k) *ᵥ u) ≤ β * (u ⬝ᵥ u) := by
    set vm : m → ℝ := (ψ k) *ᵥ u
    have hvm_nn : 0 ≤ vm ⬝ᵥ vm := by
      simpa only [star_trivial] using dotProduct_star_self_nonneg vm
    have hu_nn : 0 ≤ u ⬝ᵥ u := by
      simpa only [star_trivial] using dotProduct_star_self_nonneg u
    rcases eq_or_lt_of_le hvm_nn with hvm0 | hvm_pos
    · rw [← hvm0]
      exact mul_nonneg hβ.le hu_nn
    · set w_m : n → ℝ := (ψ k)ᵀ *ᵥ vm
      have hvm_eq : vm ⬝ᵥ vm = u ⬝ᵥ w_m := by
        dsimp only [vm, w_m]
        rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
      have hcs : (u ⬝ᵥ w_m) ^ 2 ≤ (u ⬝ᵥ u) * (w_m ⬝ᵥ w_m) := by
        simpa only [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u w_m
      have hwm_le : w_m ⬝ᵥ w_m ≤ β * (vm ⬝ᵥ vm) := by
        have hle := hPE.mul_transpose_le k
        have hpsd := (le_iff.mp hle).dotProduct_mulVec_nonneg vm
        simp only [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec,
          dotProduct_smul, smul_eq_mul, sub_nonneg] at hpsd
        have hsym : w_m ⬝ᵥ w_m = vm ⬝ᵥ ((ψ k * (ψ k)ᵀ) *ᵥ vm) := by
          dsimp only [w_m]
          nth_rw 1 [mulVec_transpose]
          rw [← dotProduct_mulVec, mulVec_mulVec]
        exact hsym.le.trans hpsd
      have hsq_le : (vm ⬝ᵥ vm) ^ 2 ≤ (β * (u ⬝ᵥ u)) * (vm ⬝ᵥ vm) := by
        calc
          (vm ⬝ᵥ vm) ^ 2 = (u ⬝ᵥ w_m) ^ 2 := by rw [hvm_eq]
          _ ≤ (u ⬝ᵥ u) * (w_m ⬝ᵥ w_m) := hcs
          _ ≤ (u ⬝ᵥ u) * (β * (vm ⬝ᵥ vm)) := mul_le_mul_of_nonneg_left hwm_le hu_nn
          _ = (β * (u ⬝ᵥ u)) * (vm ⬝ᵥ vm) := by ring
      nlinarith
  have hw_dot : w ⬝ᵥ w ≤ (Fintype.card n : ℝ) * ‖w‖ ^ 2 := by
    rw [dotProduct]
    calc
      ∑ i : n, w i * w i ≤ ∑ _i : n, ‖w‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hi : |w i| ≤ ‖w‖ := by
          simpa only [Real.norm_eq_abs] using norm_le_pi_norm w i
        calc
          w i * w i = |w i| ^ 2 := by rw [sq_abs, sq]
          _ ≤ ‖w‖ ^ 2 := sq_le_sq.mpr (by simpa [abs_of_nonneg (norm_nonneg w)] using hi)
      _ = (Fintype.card n : ℝ) * ‖w‖ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hvec_eq : (ψ k * T⁻¹) *ᵥ w = ψ k *ᵥ u := by
    dsimp only [u]
    rw [mulVec_mulVec]
  rw [hvec_eq, pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have hcomp_sq : ((ψ k *ᵥ u) i) ^ 2 ≤ ((ψ k *ᵥ u) ⬝ᵥ (ψ k *ᵥ u)) := by
    rw [dotProduct, sq]
    exact Finset.single_le_sum (fun j _ ↦ mul_self_nonneg _) (Finset.mem_univ i)
  have hcomp_bound : ((ψ k *ᵥ u) i) ^ 2 ≤
      (Real.sqrt β * MT * Real.sqrt (Fintype.card n) * ‖w‖) ^ 2 := by
    have h1 : ((ψ k *ᵥ u) i) ^ 2 ≤ β * (MT ^ 2 * ((Fintype.card n : ℝ) * ‖w‖ ^ 2)) :=
      hcomp_sq.trans (hpsi_dot.trans
        (mul_le_mul_of_nonneg_left (hu_dot.trans (mul_le_mul_of_nonneg_left hw_dot (sq_nonneg MT)))
          hβ.le))
    have h2 : β * (MT ^ 2 * ((Fintype.card n : ℝ) * ‖w‖ ^ 2)) =
        (Real.sqrt β * MT * Real.sqrt (Fintype.card n) * ‖w‖) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hβ.le,
        Real.sq_sqrt (Nat.cast_nonneg _)]
      ring
    linarith
  have habs : |((ψ k *ᵥ u) i)| ≤ Real.sqrt β * MT * Real.sqrt (Fintype.card n) * ‖w‖ := by
    have := Real.sqrt_le_sqrt hcomp_bound
    rwa [Real.sqrt_sq_eq_abs,
      Real.sqrt_sq (by positivity)] at this
  simpa only [Real.norm_eq_abs] using habs

/-- **Bounded-noise remark (`autosam.tex:332–333`)**: under persistence of excitation and
additive bounded disturbance $y_{k+1} = \psi_k^T \theta + v_{k+1}$ with $\|v_{k+1}\| \le \delta$,
there exists a constant $C_{\mathrm{noise}} > 0$ (independent of $\delta$ and $\theta_0$) such
that for every $\varepsilon > 0$, eventually $\|\tilde\theta_k\| \le C_{\mathrm{noise}} \delta +
\varepsilon$: the estimation error converges into a ball around the true parameter $\theta$ of
radius proportional to the disturbance bound $\delta$. -/
theorem rlsError_bounded_noise_ball [Nonempty m] [Nonempty n] {ψ : ℕ → Matrix m n ℝ}
    {T : Matrix n n ℝ} {lam : ℝ} {P_init : Matrix m m ℝ} (hT : T.PosDef) (hP : P_init.PosDef)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hPE : IsPersistentlyExciting ψ) :
    ∃ C_noise > (0 : ℝ), ∀ {y v : ℕ → (n → ℝ)} {θ : m → ℝ} {δ : ℝ},
      0 ≤ δ →
      (∀ k, y (k + 1) = rlsOutput ψ θ k + v (k + 1)) →
      (∀ k, ‖v (k + 1)‖ ≤ δ) →
      ∀ (θ₀ : m → ℝ) {ε : ℝ}, 0 < ε →
        ∀ᶠ k in Filter.atTop, ‖rlsError ψ y T lam P_init θ θ₀ k‖ ≤ C_noise * δ + ε := by
  rcases (isPersistentlyExciting_iff ψ).mp hPE with ⟨S, α, hα, β, hβ, hPEwith⟩
  obtain ⟨M_u, hMu_pos, hMu⟩ := norm_mulVec_noise_le (ψ := ψ) hT hβ hPEwith
  let μT : ℝ := Finset.univ.inf' Finset.univ_nonempty hT.inv.isHermitian.eigenvalues
  let c : ℝ := (μT * α * (lam⁻¹ - 1)) / (lam⁻¹ ^ (S + 1) - 1)
  have hμT_pos : 0 < μT := posDef_minEigenvalue_pos hT.inv
  have hlam_inv_gt : 1 < lam⁻¹ := one_lt_inv₀ hlam0 |>.mpr hlam1
  have hc_pos : 0 < c := by
    have hnum : 0 < μT * α * (lam⁻¹ - 1) := mul_pos (mul_pos hμT_pos hα) (by linarith)
    have hden : 0 < lam⁻¹ ^ (S + 1) - 1 := by
      have : 1 < lam⁻¹ ^ (S + 1) := one_lt_pow₀ hlam_inv_gt (Nat.succ_ne_zero S)
      linarith
    exact div_pos hnum hden
  let C_noise : ℝ := (M_u * Real.sqrt (Fintype.card m)) / (c * (1 - lam))
  have hC_pos : 0 < C_noise :=
    div_pos (mul_pos hMu_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)))
      (mul_pos hc_pos (by linarith))
  refine ⟨C_noise, hC_pos, fun {y v θ δ} hδ hy hv θ₀ {ε} hε ↦ ?_⟩
  let z : ℕ → (m → ℝ) :=
    fun k ↦ rlsCovInv ψ T lam P_init k *ᵥ rlsError ψ y T lam P_init θ θ₀ k
  have hz_step : ∀ k : ℕ, ‖z (k + 1)‖ ≤ lam * ‖z k‖ + M_u * δ := by
    intro k
    have hrec := rlsCovInv_mulVec_rlsError_noisy_succ hy hT hP hlam0 θ₀ k
    calc
      ‖z (k + 1)‖ = ‖lam • z k - (ψ k * T⁻¹) *ᵥ v (k + 1)‖ := by
        dsimp only [z]
        rw [hrec]
      _ ≤ ‖lam • z k‖ + ‖(ψ k * T⁻¹) *ᵥ v (k + 1)‖ := norm_sub_le _ _
      _ = lam * ‖z k‖ + ‖(ψ k * T⁻¹) *ᵥ v (k + 1)‖ := by
        rw [norm_smul, Real.norm_of_nonneg hlam0.le]
      _ ≤ lam * ‖z k‖ + M_u * δ := by
        have h1 := (hMu k (v (k + 1))).trans
          (mul_le_mul_of_nonneg_left (hv k) hMu_pos.le)
        linarith
  have hz_bound : ∀ k : ℕ, ‖z k‖ ≤ lam ^ k * ‖z 0‖ + (M_u * δ) / (1 - lam) := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero, one_mul]
      have hnn : 0 ≤ (M_u * δ) / (1 - lam) := div_nonneg (mul_nonneg hMu_pos.le hδ) (by linarith)
      linarith
    | succ k ih =>
      have h1 := hz_step k
      have h2 : lam * ‖z k‖ + M_u * δ ≤
          lam * (lam ^ k * ‖z 0‖ + (M_u * δ) / (1 - lam)) + M_u * δ := by
        linarith [mul_le_mul_of_nonneg_left ih hlam0.le]
      have hgeom : lam * ((M_u * δ) / (1 - lam)) + M_u * δ = (M_u * δ) / (1 - lam) := by
        have h1m : 1 - lam ≠ 0 := by linarith
        field_simp
        ring
      calc
        ‖z (k + 1)‖ ≤ lam * (lam ^ k * ‖z 0‖ + (M_u * δ) / (1 - lam)) + M_u * δ := h1.trans h2
        _ = lam ^ (k + 1) * ‖z 0‖ + (M_u * δ) / (1 - lam) := by
          rw [pow_succ', mul_assoc]
          linarith [hgeom]
  have herr_bound : ∀ k : ℕ, S + 1 ≤ k →
      ‖rlsError ψ y T lam P_init θ θ₀ k‖ ≤
        (Real.sqrt (Fintype.card m) / c) * (lam ^ k * ‖z 0‖) + C_noise * δ := by
    intro k hk
    set e := rlsError ψ y T lam P_init θ θ₀ k
    have hQlb := rlsCovInv_ge_johnstone_bound (ψ := ψ) hT hP hlam0 hlam1 hPEwith hk
    have hdot_le : c ^ 2 * (e ⬝ᵥ e) ≤ z k ⬝ᵥ z k := by
      have hpsd := (le_iff.mp hQlb).dotProduct_mulVec_nonneg e
      simp only [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec,
        dotProduct_smul, smul_eq_mul, sub_nonneg] at hpsd
      have hcs : 0 ≤ (c • e - z k) ⬝ᵥ (c • e - z k) := by
        simpa only [star_trivial] using dotProduct_star_self_nonneg (c • e - z k)
      have hexp : (c • e - z k) ⬝ᵥ (c • e - z k) =
          c ^ 2 * (e ⬝ᵥ e) - 2 * c * (e ⬝ᵥ z k) + (z k ⬝ᵥ z k) := by
        simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
          smul_eq_mul, dotProduct_comm (z k) e]
        ring
      rw [hexp] at hcs
      nlinarith
    have hzk_dot : z k ⬝ᵥ z k ≤ (Fintype.card m : ℝ) * ‖z k‖ ^ 2 := by
      rw [dotProduct]
      calc
        ∑ i : m, z k i * z k i ≤ ∑ _i : m, ‖z k‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hi : |z k i| ≤ ‖z k‖ := by
            simpa only [Real.norm_eq_abs] using norm_le_pi_norm (z k) i
          calc
            z k i * z k i = |z k i| ^ 2 := by rw [sq_abs, sq]
            _ ≤ ‖z k‖ ^ 2 := sq_le_sq.mpr (by simpa [abs_of_nonneg (norm_nonneg (z k))] using hi)
        _ = (Fintype.card m : ℝ) * ‖z k‖ ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    have hi_sq : (e i) ^ 2 ≤ e ⬝ᵥ e := by
      rw [dotProduct, sq]
      exact Finset.single_le_sum (fun j _ ↦ mul_self_nonneg _) (Finset.mem_univ i)
    have hcomp_sq : (c * |e i|) ^ 2 ≤ (Real.sqrt (Fintype.card m) * ‖z k‖) ^ 2 := by
      have h1 : (c * |e i|) ^ 2 = c ^ 2 * (e i) ^ 2 := by
        rw [mul_pow, sq_abs]
      have h2 : (Real.sqrt (Fintype.card m) * ‖z k‖) ^ 2 = (Fintype.card m : ℝ) * ‖z k‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      rw [h1, h2]
      exact (mul_le_mul_of_nonneg_left hi_sq (sq_nonneg c)).trans (hdot_le.trans hzk_dot)
    have habs : c * |e i| ≤ Real.sqrt (Fintype.card m) * ‖z k‖ := by
      have := Real.sqrt_le_sqrt hcomp_sq
      rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at this
    have he_le : |e i| ≤ (Real.sqrt (Fintype.card m) / c) * ‖z k‖ := by
      calc
        |e i| ≤ (Real.sqrt (Fintype.card m) * ‖z k‖) / c :=
          (le_div_iff₀ hc_pos).mpr (by linarith [habs])
        _ = (Real.sqrt (Fintype.card m) / c) * ‖z k‖ := by ring
    have hstep_z := (he_le.trans
      (mul_le_mul_of_nonneg_left (hz_bound k) (by positivity)))
    have hident :
        (Real.sqrt (Fintype.card m) / c) * (lam ^ k * ‖z 0‖ + (M_u * δ) / (1 - lam)) =
          (Real.sqrt (Fintype.card m) / c) * (lam ^ k * ‖z 0‖) + C_noise * δ := by
      dsimp only [C_noise]
      have hc0 : c ≠ 0 := hc_pos.ne'
      have h1m0 : 1 - lam ≠ 0 := by linarith
      field_simp
    simpa only [Real.norm_eq_abs, hident] using hstep_z
  have htend : Filter.Tendsto
      (fun k : ℕ ↦ (Real.sqrt (Fintype.card m) / c) * (lam ^ k * ‖z 0‖))
      Filter.atTop (nhds 0) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hlam0.le hlam1
    simpa only [mul_zero, zero_mul] using
      tendsto_const_nhds.mul (hpow.mul tendsto_const_nhds)
  have hev_eps : ∀ᶠ k in Filter.atTop,
      (Real.sqrt (Fintype.card m) / c) * (lam ^ k * ‖z 0‖) ≤ ε :=
    (tendsto_order.mp htend).2 ε hε |>.mono fun _ h ↦ h.le
  filter_upwards [Filter.eventually_ge_atTop (S + 1), hev_eps] with k hk hkeps
  linarith [herr_bound k hk]

end BoundedNoiseRemark

end Papers.arxiv_2003_07334
