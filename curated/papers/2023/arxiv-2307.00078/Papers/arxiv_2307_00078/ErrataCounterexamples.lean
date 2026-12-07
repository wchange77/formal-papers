module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Don-Roberts Emenonye, Harpreet S. Dhillon,
   R. Michael Buehrer, "On the Limits of Single Anchor Localization: Near-Field vs Far-Field",
   arXiv:2307.00078 (v1), https://arxiv.org/abs/2307.00078. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_00078.EffectiveFIM
public import Papers.arxiv_2307_00078.FarFieldDerivatives
public import Papers.arxiv_2307_00078.FarFieldRankLimits
public import Papers.arxiv_2307_00078.GeometryDerivatives

/-!
# Compiled-Source Discrepancy Counterexamples

Formalizes explicit mathematical counterexamples and discrepancy checks for the mathematical
discrepancies verified in `main.tex` (`arXiv:2307.00078v1`):

1. **Omitted $\mathbf{I}_3$, omitted transpose, and wrong subscript/sign in Eqs. `(7)`–`(8)`
   (`main.tex` lines 570, 572)**: `erratum_unitLOS_jacobian_missing_identity`
   and `erratum_unitLOS_source_jacobian_sign`.
2. **Swapped `"respectively"` assignment of $\tilde{\mathbf{P}}_\nu$ and $\mathbf{P}_\nu$
   (`main.tex` lines 575–589)**: `erratum_farField_orientation_respectively_swap`.
3. **Missing parentheses in Appendix A EFIM expansion (`main.tex` Eq. `(11)`, line 732)**:
   `erratum_appendixA_missing_parentheses`.
4. **Missing transpose on $\mathbf{J}_{[\mathbf{\Phi}_B, \beta_{\mathrm{I}}]}$ in Appendix A
   (`main.tex` line 737)**: `erratum_appendixA_missing_transpose`.
5. **Omitted matrix inverse `⁻¹` in PEB/OEB definitions (`main.tex` line 669)**:
   `erratum_peb_oeb_missing_inverse`.
6. **Omitted non-null array-response condition $\mathbf{a}_{BU}^H \mathbf{w} \neq 0$ in
   Appendix A (`main.tex` lines 714–737, Eq. `(11)`)**:
   `erratum_appendixA_null_beam_efim_ne_zero`.

## Main declarations

- `Papers.arxiv_2307_00078.erratum_unitLOS_jacobian_missing_identity`,
  `Papers.arxiv_2307_00078.erratum_unitLOS_source_jacobian_sign`
- `Papers.arxiv_2307_00078.erratum_farField_orientation_respectively_swap`
- `Papers.arxiv_2307_00078.erratum_appendixA_missing_parentheses`
- `Papers.arxiv_2307_00078.erratum_appendixA_missing_transpose`
- `Papers.arxiv_2307_00078.erratum_peb_oeb_missing_inverse`
- `Papers.arxiv_2307_00078.erratum_appendixA_null_beam_efim_ne_zero`

## Source correspondence

- `main.tex` Section III (`line 669`), Section III-A
  (`Eqs. (7)–(8)`, `lines 570, 572, 575–589`), and Appendix A (`Eq. (11)`, `lines 714–737`).

See `Papers/arxiv_2307_00078/README.md#formalization-notes` (`## Formalization Notes`) for full
prose explanations and repaired formulas.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_00078

open Complex Real Matrix

/-- **Source Discrepancy 1a (`main.tex` Eqs. `(7)`–`(8)`, lines 570 and 572)**:
In `main.tex` line 572 (Eq. `(8)`), the numerator of $\nabla_{\mathbf{p}_U} \mathbf{\Delta}_{BU}$
is written $d_{BU} - (\mathbf{p}_U - \mathbf{p}_B) \nabla_{\mathbf{p}_U} d_{BU}$ without the
$3 \times 3$ identity matrix $\mathbf{I}_3$ multiplying $d_{BU}$ (and without the transpose).
Evaluating at $\mathbf{p}_B = \mathbf{0}$, $\mathbf{p}_U = [1, 0, 0]^T$ along the transverse
direction $\mathbf{v} = [0, 1, 0]^T$ gives the true directional derivative $[0, 1, 0]^T \neq
\mathbf{0}$, whereas replacing $\mathbf{I}_3$ by the all-ones matrix $\mathbf{1}_{3\times 3}$
yields $[1, 1, 0]^T \neq [0, 1, 0]^T$. -/
theorem erratum_unitLOS_jacobian_missing_identity :
    let pB : Fin 3 → ℝ := 0
    let pU : Fin 3 → ℝ := ![1, 0, 0]
    let v : Fin 3 → ℝ := ![0, 1, 0]
    let dBU := centroidDist pB pU
    let ΔBU := unitLOS pB pU
    let trueDeriv := (dBU ^ 2)⁻¹ • (dBU • v - (ΔBU ⬝ᵥ v) • (pU - pB))
    let unscaledAllOnesDeriv :=
      (dBU ^ 2)⁻¹ • (dBU • ((Matrix.of fun _ _ : Fin 3 ↦ (1 : ℝ)) *ᵥ v) -
        (ΔBU ⬝ᵥ v) • (pU - pB))
    trueDeriv ≠ unscaledAllOnesDeriv := by
  dsimp only
  have hd : centroidDist (0 : Fin 3 → ℝ) ![1, 0, 0] = 1 := by
    simp [centroidDist_def, dotProduct, Fin.sum_univ_three]
  intro h
  have h0 := congr_fun h 0
  simp [hd, unitLOS_def, dotProduct, Fin.sum_univ_three, Matrix.vecHead, Matrix.vecTail] at h0

/-- **Source Discrepancy 1b (`main.tex` Eq. `(7)`, line 570)**:
In `main.tex` line 570 (Eq. `(7)`), the source-centroid unit-LOS Jacobian writes
$(-d_{BU} - (\mathbf{p}_U - \mathbf{p}_B)\nabla_{\mathbf{p}_U} d_{BU})/d_{BU}^2$, using
$\nabla_{\mathbf{p}_U} d_{BU} = \mathbf{\Delta}_{BU}$ instead of $\nabla_{\mathbf{p}_B} d_{BU}
= -\mathbf{\Delta}_{BU}$. Even with $\mathbf{I}_3$ and the transpose restored, at
$\mathbf{p}_B = \mathbf{0}$, $\mathbf{p}_U = [1, 0, 0]^T$, along $\mathbf{v} = [1, 0, 0]^T$
the true `HasFDerivAt` derivative from `hasFDerivAt_unitLOS_source` evaluates to $\mathbf{0}$,
whereas the negated outer-product formula evaluates to $[-2, 0, 0]^T \neq \mathbf{0}$. -/
theorem erratum_unitLOS_source_jacobian_sign :
    let pB : Fin 3 → ℝ := 0
    let pU : Fin 3 → ℝ := ![1, 0, 0]
    let v : Fin 3 → ℝ := ![1, 0, 0]
    let dBU := centroidDist pB pU
    let ΔBU := unitLOS pB pU
    let sourceFormulaDir :=
      (dBU ^ 2)⁻¹ • (-(dBU • v) - (ΔBU ⬝ᵥ v) • (pU - pB))
    ∃ L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ),
      HasFDerivAt (fun p ↦ unitLOS p pU) L pB ∧
        L v = 0 ∧ sourceFormulaDir = ![-2, 0, 0] ∧ L v ≠ sourceFormulaDir := by
  dsimp only
  have hne : (![1, 0, 0] : Fin 3 → ℝ) ≠ 0 := by
    intro h
    have h0 := congr_fun h 0
    simp at h0
  have hd : centroidDist (0 : Fin 3 → ℝ) ![1, 0, 0] = 1 := by
    simp [centroidDist_def, dotProduct, Fin.sum_univ_three]
  have hlos : unitLOS (0 : Fin 3 → ℝ) ![1, 0, 0] = ![1, 0, 0] := by
    ext i
    fin_cases i <;> simp [unitLOS_def, hd]
  have hdot : unitLOS (0 : Fin 3 → ℝ) ![1, 0, 0] ⬝ᵥ ![1, 0, 0] = 1 := by
    simp [hlos, dotProduct, Fin.sum_univ_three]
  let L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun w ↦
          (centroidDist (0 : Fin 3 → ℝ) ![1, 0, 0] ^ 2)⁻¹ •
            (-(centroidDist (0 : Fin 3 → ℝ) ![1, 0, 0] • w) -
              (-(unitLOS (0 : Fin 3 → ℝ) ![1, 0, 0] ⬝ᵥ w)) • (![1, 0, 0] - 0))
        map_add' := fun u w ↦ by
          rw [dotProduct_add]
          ext i
          simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
          ring
        map_smul' := fun (r : ℝ) w ↦ by
          simp only [dotProduct_smul, smul_eq_mul, RingHom.id_apply]
          ext i
          simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
          ring }
  have hL : L ![1, 0, 0] = 0 := by
    ext i
    fin_cases i <;> simp [L, hd, hdot]
  have hsrc :
      ((centroidDist (0 : Fin 3 → ℝ) (![1, 0, 0] : Fin 3 → ℝ) ^ 2)⁻¹ •
        (-(centroidDist (0 : Fin 3 → ℝ) (![1, 0, 0] : Fin 3 → ℝ) • (![1, 0, 0] : Fin 3 → ℝ)) -
          (unitLOS (0 : Fin 3 → ℝ) (![1, 0, 0] : Fin 3 → ℝ) ⬝ᵥ (![1, 0, 0] : Fin 3 → ℝ)) •
            ((![1, 0, 0] : Fin 3 → ℝ) - 0))) = (![-2, 0, 0] : Fin 3 → ℝ) := by
    ext i
    fin_cases i <;> simp [hd, hdot]
    norm_num
  refine ⟨L, hasFDerivAt_unitLOS_source hne, hL, hsrc, fun heq ↦ ?_⟩
  rw [hL, hsrc] at heq
  have h0 := congr_fun heq 0
  norm_num at h0

/-- **Source Discrepancy 2 (`main.tex` lines 575–589, Section III-A)**:
In `main.tex` lines 575–589, the text introduces $\nabla_\nu \boldsymbol{\mu}_t$ (with
$\tilde{\mathbf{P}}_\nu$, depending on $\nabla_\nu \mathbf{S}_U$) and $\nabla_\nu \mu_{t,u}$
(with $\mathbf{P}_\nu$, depending on $\nabla_\nu \mathbf{S}_B$) as corresponding "respectively" to
$\nu \in \mathbf{\Phi}_B$ and $\nu \in \mathbf{\Phi}_U$, swapping the source and destination
orientations. Evaluating at $\mathbf{p}_B = \mathbf{0}$, $\mathbf{p}_U = [0, 0, 1]^T$,
$\tilde{\mathbf{s}}_{B,0} = [1, 0, 0]^T$, $\tilde{\mathbf{s}}_{U,0} = \mathbf{0}$,
$\beta = f_c = c = \lambda = 1$, and $\mathbf{F} = \mathbf{x} = \mathbf{1}$, the true
`HasDerivAt` derivative with respect to $\Phi_{B,1}$ equals `farFieldDerivSourceEuler`
(nonzero, $-j 2\pi$), whereas the swapped $\tilde{\mathbf{P}}$-formula evaluates to $0$. -/
theorem erratum_farField_orientation_respectively_swap :
    let pB : Fin 3 → ℝ := 0
    let pU : Fin 3 → ℝ := ![0, 0, 1]
    let tildeSB : Fin 1 → Fin 3 → ℝ := fun _ ↦ ![1, 0, 0]
    let tildeSU : Fin 1 → Fin 3 → ℝ := fun _ ↦ 0
    let F : Matrix (Fin 1) (Fin 1) ℂ := 1
    let x : Fin 1 → ℂ := fun _ ↦ 1
    let trueDeriv := farFieldDerivSourceEuler (1 : ℂ) 1 1 1 pB 0 tildeSB pU 0 tildeSU
      (fun _ : Fin 1 ↦ F) (fun _ : Fin 1 ↦ x) 1 0 0
    let swappedDeriv := (1 : ℂ) *
      ((farFieldPtilde 1 pB pU 0 tildeSU 1 *ᵥ rxSteeringVec 1 0 tildeSU (unitLOS pB pU)) 0) *
      (∑ b : Fin 1, star (txSteeringVec 1 0 tildeSB (unitLOS pB pU) b) * (F *ᵥ x) b) *
      Complex.exp (-Complex.I * (2 * Real.pi * 1 * centroidDelay 1 pB pU))
    HasDerivAt
        (fun s ↦ farFieldSignal (1 : ℂ) 1 1 1 pB (Function.update (0 : Fin 3 → ℝ) 1 s)
          tildeSB pU 0 tildeSU F x 0)
        trueDeriv 0 ∧
      trueDeriv ≠ swappedDeriv := by
  dsimp only
  have hder := hasDerivAt_farFieldSignal_sourceEuler (1 : ℂ) 1 1 1 (0 : Fin 3 → ℝ) 0
    (fun _ : Fin 1 ↦ ![1, 0, 0]) ![0, 0, 1] 0 (fun _ : Fin 1 ↦ (0 : Fin 3 → ℝ))
    (1 : Matrix (Fin 1) (Fin 1) ℂ) (fun _ ↦ 1) 0 1
  have hupd : Function.update (0 : Fin 3 → ℝ) 1 ((0 : Fin 3 → ℝ) 1) = 0 := by simp
  refine ⟨?_, ?_⟩
  · simpa only [Pi.zero_apply] using hder
  · have hdist : centroidDist (0 : Fin 3 → ℝ) ![0, 0, 1] = 1 := by
      simp [centroidDist_def, dotProduct, Fin.sum_univ_three]
    have hlos : unitLOS (0 : Fin 3 → ℝ) ![0, 0, 1] = ![0, 0, 1] := by
      ext i; fin_cases i <;> simp [unitLOS_def, hdist]
    have hexp :
        Complex.exp (-Complex.I * (2 * Real.pi * (1 : ℂ) *
          centroidDelay 1 (0 : Fin 3 → ℝ) ![0, 0, 1])) = 1 := by
      have harg : -Complex.I * (2 * Real.pi * (1 : ℂ) *
          centroidDelay 1 (0 : Fin 3 → ℝ) ![0, 0, 1]) = (-1 : ℤ) * (2 * Real.pi * Complex.I) := by
        simp [centroidDelay_def, hdist]; ring
      rw [harg]; exact Complex.exp_int_mul_two_pi_mul_I (-1)
    have hdotP : (unitLOS (0 : Fin 3 → ℝ) ![0, 0, 1]) ⬝ᵥ
        (orientationMatrixDeriv 0 1 *ᵥ ![1, 0, 0]) = -1 := by
      simp only [hlos, orientationMatrixDeriv_def, TauCeti.crossProductMatrix_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two]
      norm_num
    have hrx : rxSteeringVec 1 0 (fun _ : Fin 1 ↦ (0 : Fin 3 → ℝ))
        (unitLOS (0 : Fin 3 → ℝ) ![0, 0, 1]) 0 = 1 := by
      simp [rxSteeringVec_apply, localCoord_def, orientationMatrix_zero, hlos]
    have htx : txSteeringVec 1 0 (fun _ : Fin 1 ↦ ![1, 0, 0])
        (unitLOS (0 : Fin 3 → ℝ) ![0, 0, 1]) 0 = 1 := by
      simp [txSteeringVec_apply, localCoord_def, orientationMatrix_zero, hlos, dotProduct,
        Fin.sum_univ_three]
    intro heq
    have hP0 : farFieldPtilde 1 (0 : Fin 3 → ℝ) ![0, 0, 1] 0
        (fun _ : Fin 1 ↦ (0 : Fin 3 → ℝ)) 1 = 0 := by
      ext a b
      fin_cases a; fin_cases b
      simp [farFieldPtilde_def]
    simp only [hP0, Matrix.zero_mulVec, Pi.zero_apply, mul_zero, zero_mul] at heq
    simp only [farFieldDerivSourceEuler_apply, hrx, htx, star_one, Matrix.one_mulVec,
      dotProduct, Fin.sum_univ_one, Fin.isValue] at heq
    simp only [farFieldP_def, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, hdotP,
      one_mul, Complex.ofReal_one, div_one, Complex.ofReal_neg] at heq
    rw [show Complex.exp (-Complex.I * (2 * Real.pi * 1 *
        centroidDelay 1 (0 : Fin 3 → ℝ) ![0, 0, 1])) = 1 from hexp, mul_one] at heq
    simp at heq

/-- **Source Discrepancy 3 (`main.tex` Eq. `(11)`, line 732, Appendix A)**:
In `main.tex` line 732, parentheses are omitted around the sum of the two rank-1 nuisance terms:
$\mathbf{J}_{\mathbf{\Phi}_B} - [\mathbf{J}_{\beta_{\mathrm{R}}}]^{-1}
\mathbf{J}_{[\mathbf{\Phi}_B, \beta_{\mathrm{R}}]}
\mathbf{J}_{[\mathbf{\Phi}_B, \beta_{\mathrm{R}}]}^T +
\mathbf{J}_{[\mathbf{\Phi}_B, \beta_{\mathrm{I}}]}
\mathbf{J}_{[\mathbf{\Phi}_B, \beta_{\mathrm{I}}]}^T$.
When $J_{\beta_{\mathrm{R}}} = 1$ and $\mathbf{J}_{[\mathbf{\Phi}_B, \beta_{\mathrm{R}}]} =
\mathbf{J}_{[\mathbf{\Phi}_B, \beta_{\mathrm{I}}]} = [1, 0, 0]^T$ with
$\mathbf{J}_{\mathbf{\Phi}_B} = \mathrm{diag}(2, 0, 0)$, the parenthesized EFIM
$\mathbf{J}_{\mathbf{\Phi}_B} -
1^{-1}(\mathbf{u}_R\mathbf{u}_R^T + \mathbf{u}_I\mathbf{u}_I^T) = 0$,
whereas the unparenthesized expression evaluates to $\mathrm{diag}(2, 0, 0) \neq 0$. -/
theorem erratum_appendixA_missing_parentheses :
    let JΦ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![2, 0, 0]
    let uR : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let uI : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let jR : ℝ := 1
    let parenthesizedEFIM := JΦ - jR⁻¹ • (uR * uRᵀ + uI * uIᵀ)
    let unparenthesizedExpr := JΦ - jR⁻¹ • (uR * uRᵀ) + uI * uIᵀ
    parenthesizedEFIM = 0 ∧ unparenthesizedExpr ≠ 0 := by
  dsimp only
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      (simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply,
        Matrix.diagonal_apply, Matrix.of_apply, Matrix.transpose_apply, Matrix.zero_apply,
        Fin.sum_univ_one, Fin.isValue, ↓reduceIte, smul_eq_mul];
       norm_num)
  · intro h
    have h00 := congr_fun (congr_fun h 0) 0
    simp [Matrix.mul_apply] at h00

/-- **Source Discrepancy 4 (`main.tex` line 737, Appendix A)**:
In `main.tex` line 737, the transpose is omitted on the second factor of
$\mathbf{J}_{[\mathbf{\Phi}_B, \beta_{\mathrm{I}}]}
\mathbf{J}_{[\mathbf{\Phi}_B, \beta_{\mathrm{I}}]}$ (which is dimensionally $3 \times 1$ times
$3 \times 1$). Even after zero-padding the $3 \times 1$ cross-information column
$\mathbf{u}_I = [0, 1, 0]^T$ to a $3 \times 3$ matrix $\mathbf{U}_I$, the outer product
$\mathbf{U}_I \mathbf{U}_I^T$ has $(1,1)$ entry $1$, whereas the untransposed square
$\mathbf{U}_I \mathbf{U}_I = \mathbf{0} \neq \mathbf{U}_I \mathbf{U}_I^T$. -/
theorem erratum_appendixA_missing_transpose :
    let uI : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 1 then 1 else 0
    let UI : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ if j = 0 then uI i 0 else 0
    UI * UI = 0 ∧ UI * UIᵀ = uI * uIᵀ ∧ UI * UIᵀ ≠ UI * UI := by
  dsimp only
  set uI : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 1 then 1 else 0
  set UI : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ if j = 0 then uI i 0 else 0
  have h1 : UI * UI = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [UI, uI, Matrix.mul_apply]
  have h2 : UI * UIᵀ = uI * uIᵀ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [UI, uI, Matrix.mul_apply]
  refine ⟨h1, h2, fun h ↦ ?_⟩
  have h11 := congr_fun (congr_fun (h1 ▸ h2 ▸ h) 1) 1
  simp [uI, Matrix.mul_apply] at h11

/-- **Source Discrepancy 5 (`main.tex` line 669, Section III)**:
In `main.tex` line 669, the four PEB/OEB definitions omit the matrix inverse `⁻¹` on
$\mathbf{J}^{\mathrm{e}}$, writing
$\mathrm{Tr}([\mathbf{J}_{\boldsymbol{\zeta}}^{\mathrm{e}}]_{[1:3,1:3]})$,
$\mathrm{Tr}([\mathbf{J}_{\boldsymbol{\zeta}}^{\mathrm{e}}]_{[4:6,4:6]})$,
$\mathrm{Tr}(\mathbf{J}_{\mathbf{p}_U}^{\mathrm{e}})$, and
$\mathrm{Tr}(\mathbf{J}_{\mathbf{\Phi}_B}^{\mathrm{e}})$ instead of taking the trace of
$(\mathbf{J}^{\mathrm{e}})^{-1}$ per Definition 1 (`main.tex` line 539).
For $\mathbf{J}^{\mathrm{e}} = 2\mathbf{I}$ and $\mathbf{C} = 2^{-1}\mathbf{I}$ in both
the $6 \times 6$ and $3 \times 3$ settings, the Cramér–Rao bound holds with equality, the true
`pebOfEFIM`, `oebOfEFIM`, `peb3x3OfEFIM`, and `oeb3x3OfEFIM` metrics all equal $3 / 2$ and
lower-bound the corresponding covariance traces, whereas all four literal uninverted formulas
evaluate to $6 > 3 / 2$, violating the MSE trace lower bound and differing from the true
CRLB metrics. -/
theorem erratum_peb_oeb_missing_inverse :
    let Je6 : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ := (2 : ℝ) • 1
    let Cov6 : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ := (2⁻¹ : ℝ) • 1
    let Je3 : Matrix (Fin 3) (Fin 3) ℝ := (2 : ℝ) • 1
    let Cov3 : Matrix (Fin 3) (Fin 3) ℝ := (2⁻¹ : ℝ) • 1
    (isEstimable Je6 ∧ cramerRaoBoundHolds Cov6 Je6 ∧
      pebOfEFIM Je6 = 3 / 2 ∧ oebOfEFIM Je6 = 3 / 2 ∧
      pebOfEFIM Je6 ≤ Matrix.trace Cov6.toBlocks₁₁ ∧
      oebOfEFIM Je6 ≤ Matrix.trace Cov6.toBlocks₂₂) ∧
    (¬ (Matrix.trace Je6.toBlocks₁₁ ≤ Matrix.trace Cov6.toBlocks₁₁) ∧
      ¬ (Matrix.trace Je6.toBlocks₂₂ ≤ Matrix.trace Cov6.toBlocks₂₂) ∧
      pebOfEFIM Je6 ≠ Matrix.trace Je6.toBlocks₁₁ ∧
      oebOfEFIM Je6 ≠ Matrix.trace Je6.toBlocks₂₂) ∧
    (isEstimable Je3 ∧ cramerRaoBoundHolds Cov3 Je3 ∧
      peb3x3OfEFIM Je3 = 3 / 2 ∧ oeb3x3OfEFIM Je3 = 3 / 2 ∧
      peb3x3OfEFIM Je3 ≤ Matrix.trace Cov3 ∧
      oeb3x3OfEFIM Je3 ≤ Matrix.trace Cov3) ∧
    (¬ (Matrix.trace Je3 ≤ Matrix.trace Cov3) ∧
      peb3x3OfEFIM Je3 ≠ Matrix.trace Je3 ∧
      oeb3x3OfEFIM Je3 ≠ Matrix.trace Je3) := by
  dsimp only
  set Je6 : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ := (2 : ℝ) • 1
  set Cov6 : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ := (2⁻¹ : ℝ) • 1
  set Je3 : Matrix (Fin 3) (Fin 3) ℝ := (2 : ℝ) • 1
  set Cov3 : Matrix (Fin 3) (Fin 3) ℝ := (2⁻¹ : ℝ) • 1
  have hJe6_est : isEstimable Je6 :=
    Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 2)
  have hJe6_inv : Je6⁻¹ = Cov6 := Matrix.inv_eq_right_inv (by
    simp [Je6, Cov6, smul_smul])
  have hcr6 : cramerRaoBoundHolds Cov6 Je6 := by
    refine ⟨hJe6_est, ?_⟩
    rw [hJe6_inv, sub_self]
    exact Matrix.PosSemidef.zero
  have hcov6_11 : Matrix.trace Cov6.toBlocks₁₁ = 3 / 2 := by
    simp [Cov6, Matrix.trace, Matrix.toBlocks₁₁]
    norm_num
  have hcov6_22 : Matrix.trace Cov6.toBlocks₂₂ = 3 / 2 := by
    simp [Cov6, Matrix.trace, Matrix.toBlocks₂₂]
    norm_num
  have hpeb6 : pebOfEFIM Je6 = 3 / 2 := by
    rw [pebOfEFIM_def, hJe6_inv, hcov6_11]
  have hoeb6 : oebOfEFIM Je6 = 3 / 2 := by
    rw [oebOfEFIM_def, hJe6_inv, hcov6_22]
  have hje6_11 : Matrix.trace Je6.toBlocks₁₁ = 6 := by
    simp [Je6, Matrix.trace, Matrix.toBlocks₁₁]
    norm_num
  have hje6_22 : Matrix.trace Je6.toBlocks₂₂ = 6 := by
    simp [Je6, Matrix.trace, Matrix.toBlocks₂₂]
    norm_num
  have hJe3_est : isEstimable Je3 :=
    Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 2)
  have hJe3_inv : Je3⁻¹ = Cov3 := Matrix.inv_eq_right_inv (by
    simp [Je3, Cov3, smul_smul])
  have hcr3 : cramerRaoBoundHolds Cov3 Je3 := by
    refine ⟨hJe3_est, ?_⟩
    rw [hJe3_inv, sub_self]
    exact Matrix.PosSemidef.zero
  have hcov3 : Matrix.trace Cov3 = 3 / 2 := by
    simp [Cov3, Matrix.trace]
    norm_num
  have hpeb3 : peb3x3OfEFIM Je3 = 3 / 2 := by
    rw [peb3x3OfEFIM_def, hJe3_inv, hcov3]
  have hoeb3 : oeb3x3OfEFIM Je3 = 3 / 2 := by
    rw [oeb3x3OfEFIM_def, hJe3_inv, hcov3]
  have hje3 : Matrix.trace Je3 = 6 := by
    simp [Je3, Matrix.trace]
    norm_num
  refine ⟨⟨hJe6_est, hcr6, hpeb6, hoeb6, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩,
    ⟨hJe3_est, hcr3, hpeb3, hoeb3, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · linarith
  · linarith
  · linarith
  · linarith
  · rw [hpeb6, hje6_11]; norm_num
  · rw [hoeb6, hje6_22]; norm_num
  · linarith
  · linarith
  · linarith
  · rw [hpeb3, hje3]; norm_num
  · rw [hoeb3, hje3]; norm_num

/-- **Source Discrepancy 6 (`main.tex` lines 714–737, Eq. `(11)`, Appendix A)**:
Appendix A states that with time-invariant precoding $\mathbf{F}_t \mathbf{x}_t = \mathbf{w}$
(including identity beamforming $\mathbf{F}_t = \mathbf{I}_{N_B}$), the $3 \times 3$ far-field
source-orientation EFIM vanishes ($\mathbf{J}_{\mathbf{\Phi}_B}^{\mathrm{e}} = \mathbf{0}$)
via Eq. `(11)` without stating the non-null array-response side condition
$\mathbf{a}_{BU}^{\mathrm{H}} \mathbf{w} \neq 0$. When
$\mathbf{a}_{BU}^{\mathrm{H}} \mathbf{w} = 0$,
$\mathbf{J}_{\boldsymbol{\beta}} = \mathbf{0}$ (so $[\mathbf{J}_{\beta_{\mathrm{R}}}]^{-1}$
does not exist), and $\mathbf{J}_{\mathbf{\Phi}_B}^{\mathrm{e}} = \mathbf{J}_{\mathbf{\Phi}_B}$
can be nonzero: for $N_B = 2, N_U = 1, T = 1$, zero-mean offsets $\tilde{\mathbf{s}}_{B,0} =
[0, -1, 0]^T$, $\tilde{\mathbf{s}}_{B,1} = [0, 1, 0]^T$, unit-norm pilot $\mathbf{x} =
2^{-1/2}[1, -1]^T$, $\mathbf{p}_B = \mathbf{0}$, $\mathbf{p}_U = [1, 0, 0]^T$, $\mathbf{F} =
\mathbf{I}_2$, and $\sigma^2 = 2$, we have $\mathbf{a}_{BU}^{\mathrm{H}} \mathbf{x} = 0$ and
$(\mathbf{J}_{\mathbf{\Phi}_B}^{\mathrm{e}})_{0,0} > 0$, hence
$\mathbf{J}_{\mathbf{\Phi}_B}^{\mathrm{e}} \neq \mathbf{0}$ (while unestimability
`¬ isEstimable (efim J)` still holds unconditionally via
`farField_sourceOrientation_not_isEstimable_of_identity`). -/
theorem erratum_appendixA_null_beam_efim_ne_zero :
    let pB : Fin 3 → ℝ := 0
    let ΦB : Fin 3 → ℝ := 0
    let tildeSB : Fin 2 → Fin 3 → ℝ := fun b ↦ if b = 0 then ![0, -1, 0] else ![0, 1, 0]
    let pU : Fin 3 → ℝ := ![1, 0, 0]
    let ΦU : Fin 3 → ℝ := 0
    let tildeSU : Fin 1 → Fin 3 → ℝ := fun _ ↦ 0
    let x : Fin 2 → ℂ := ![((Real.sqrt 2)⁻¹ : ℂ), -((Real.sqrt 2)⁻¹ : ℂ)]
    let F : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
    let xT : Fin 1 → Fin 2 → ℂ := fun _ ↦ x
    let dμΦ := farFieldDerivSourceEuler (1 : ℂ) 1 1 1 pB ΦB tildeSB pU ΦU tildeSU F xT
    let dμR := farFieldDerivBetaRe 1 1 1 pB ΦB tildeSB pU ΦU tildeSU F xT
    let dμI := farFieldDerivBetaIm 1 1 1 pB ΦB tildeSB pU ΦU tildeSU F xT
    let J := gaussianFIM 2 (Sum.elim dμΦ (fun b : Fin 2 ↦ if b = 0 then dμR else dμI))
    (∑ b : Fin 2, tildeSB b) = 0 ∧
      (∑ b : Fin 2, ‖x b‖ ^ 2) = 1 ∧
      (∑ b : Fin 2, star (txSteeringVec 1 ΦB tildeSB (unitLOS pB pU) b) * x b) = 0 ∧
      0 < efim J 0 0 ∧ efim J ≠ 0 ∧ ¬ isEstimable (efim J) := by
  dsimp only
  set pB : Fin 3 → ℝ := 0
  set ΦB : Fin 3 → ℝ := 0
  set tildeSB : Fin 2 → Fin 3 → ℝ := fun b ↦ if b = 0 then ![0, -1, 0] else ![0, 1, 0]
  set pU : Fin 3 → ℝ := ![1, 0, 0]
  set ΦU : Fin 3 → ℝ := 0
  set tildeSU : Fin 1 → Fin 3 → ℝ := fun _ ↦ 0
  set x : Fin 2 → ℂ := ![((Real.sqrt 2)⁻¹ : ℂ), -((Real.sqrt 2)⁻¹ : ℂ)]
  set F : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
  set xT : Fin 1 → Fin 2 → ℂ := fun _ ↦ x
  set dμΦ := farFieldDerivSourceEuler (1 : ℂ) 1 1 1 pB ΦB tildeSB pU ΦU tildeSU F xT
  set dμR := farFieldDerivBetaRe 1 1 1 pB ΦB tildeSB pU ΦU tildeSU F xT
  set dμI := farFieldDerivBetaIm 1 1 1 pB ΦB tildeSB pU ΦU tildeSU F xT
  set J := gaussianFIM 2 (Sum.elim dμΦ (fun b : Fin 2 ↦ if b = 0 then dμR else dμI))
  have hzero : (∑ b : Fin 2, tildeSB b) = 0 := by
    ext i
    fin_cases i <;> simp [tildeSB, Fin.sum_univ_two]
  have hnorm : (∑ b : Fin 2, ‖x b‖ ^ 2) = 1 := by
    have h2 : ‖((Real.sqrt 2)⁻¹ : ℂ)‖ ^ 2 = (1 / 2 : ℝ) := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), inv_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
    simp only [x, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      norm_neg, h2]
    norm_num
  have hdist : centroidDist pB pU = 1 := by
    simp [pB, pU, centroidDist_def, dotProduct, Fin.sum_univ_three]
  have hlos : unitLOS pB pU = ![1, 0, 0] := by
    ext i
    fin_cases i <;> simp [unitLOS_def, pB, pU, hdist]
  have htx : ∀ b : Fin 2, txSteeringVec 1 ΦB tildeSB (unitLOS pB pU) b = 1 := by
    intro b
    fin_cases b <;>
      simp [txSteeringVec_apply, ΦB, tildeSB, localCoord_def, orientationMatrix_zero, hlos,
        dotProduct, Fin.sum_univ_three]
  have hbeam0 : (∑ b : Fin 2, star (txSteeringVec 1 ΦB tildeSB (unitLOS pB pU) b) * x b) = 0 := by
    simp_rw [htx]
    simp [x, Fin.sum_univ_two]
  have hrx : rxSteeringVec 1 ΦU tildeSU (unitLOS pB pU) 0 = 1 := by
    simp [rxSteeringVec_apply, ΦU, tildeSU, localCoord_def, orientationMatrix_zero]
  have hdR : ∀ t u, dμR t u = 0 := by
    intro t u
    simp only [dμR, farFieldDerivBetaRe_apply, F, xT, Matrix.one_mulVec]
    rw [hbeam0, mul_zero]
  have hdI : ∀ t u, dμI t u = 0 := by
    intro t u
    simp only [dμI, farFieldDerivBetaIm_apply, farFieldDerivBetaRe_apply, F, xT,
      Matrix.one_mulVec]
    rw [hbeam0, mul_zero, mul_zero]
  have hzero_nuis : ∀ (j : Fin 2) (t u : Fin 1), (if j = 0 then dμR else dμI) t u = 0 :=
    fun j t u ↦ by split_ifs <;> simp only [hdR, hdI]
  have h12 : J.toBlocks₁₂ = 0 := by
    ext i j
    simp only [Matrix.toBlocks₁₂, Matrix.of_apply, J, gaussianFIM_apply, Sum.elim_inl,
      Sum.elim_inr, Matrix.zero_apply, hzero_nuis, mul_zero, Complex.zero_re,
      Finset.sum_const_zero]
  have h21 : J.toBlocks₂₁ = 0 := by
    ext i j
    simp only [Matrix.toBlocks₂₁, Matrix.of_apply, J, gaussianFIM_apply, Sum.elim_inl,
      Sum.elim_inr, Matrix.zero_apply, hzero_nuis, star_zero, zero_mul, Complex.zero_re,
      Finset.sum_const_zero, mul_zero]
  have hefim_eq : efim J = J.toBlocks₁₁ := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks J]
    rw [efim_fromBlocks, h12, h21, Matrix.zero_mul, Matrix.zero_mul, sub_zero]
  have hexp :
      Complex.exp (-Complex.I * (2 * Real.pi * centroidDelay 1 pB pU)) = 1 := by
    have harg : -Complex.I * (2 * Real.pi * (centroidDelay 1 pB pU : ℂ)) =
        (-1 : ℤ) * (2 * Real.pi * Complex.I) := by
      simp [centroidDelay_def, hdist]
      ring
    rw [harg]
    exact Complex.exp_int_mul_two_pi_mul_I (-1)
  have hdot0 : unitLOS pB pU ⬝ᵥ (orientationMatrixDeriv ΦB 0 *ᵥ tildeSB 0) = 1 := by
    simp only [hlos, ΦB, tildeSB, ↓reduceIte, orientationMatrixDeriv_def,
      TauCeti.crossProductMatrix_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num
  have hdot1 : unitLOS pB pU ⬝ᵥ (orientationMatrixDeriv ΦB 0 *ᵥ tildeSB 1) = -1 := by
    simp only [hlos, ΦB, tildeSB, one_ne_zero, ↓reduceIte, orientationMatrixDeriv_def,
      TauCeti.crossProductMatrix_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num
  have hdΦ : dμΦ 0 0 0 = Complex.I * ((4 * Real.pi / Real.sqrt 2 : ℝ) : ℂ) := by
    simp only [dμΦ, farFieldDerivSourceEuler_apply, hrx, one_mul, mul_one, farFieldP_def,
      F, xT, Matrix.one_mulVec, Complex.ofReal_one, hexp, htx, star_one]
    rw [dotProduct, Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, hdot0, hdot1,
      x, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.ofReal_one, Complex.ofReal_neg, div_one, one_mul]
    ring
  have h00_pos : 0 < efim J 0 0 := by
    rw [hefim_eq]
    simp only [Matrix.toBlocks₁₁, Matrix.of_apply, J, gaussianFIM_apply, Fin.sum_univ_one,
      Fin.isValue, Sum.elim_inl, hdΦ]
    have hre : (star (Complex.I * ((4 * Real.pi / Real.sqrt 2 : ℝ) : ℂ)) *
        (Complex.I * ((4 * Real.pi / Real.sqrt 2 : ℝ) : ℂ))).re =
        (4 * Real.pi / Real.sqrt 2) ^ 2 := by
      simp only [Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re,
        Complex.conj_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [show (2 / (2 : ℝ)) = 1 by norm_num, one_mul, hre]
    exact sq_pos_of_ne_zero (div_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero)
      (Real.sqrt_ne_zero'.mpr (by norm_num)))
  have hne0 : efim J ≠ 0 := by
    intro h
    have h00 := congr_fun (congr_fun h 0) 0
    simp only [Matrix.zero_apply] at h00
    linarith
  exact ⟨hzero, hnorm, hbeam0, h00_pos, hne0,
    (farField_sourceOrientation_not_isEstimable_of_identity 2 (1 : ℂ) 1 1 1
      pB ΦB tildeSB pU ΦU tildeSU x).2⟩

end Papers.arxiv_2307_00078
