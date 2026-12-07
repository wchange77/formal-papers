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
public import Papers.arxiv_2307_00078.FarFieldRankLimits

/-!
# Joint $6 \times 6$ Far-Field Rank-4 Identifiability Limits

Formalizes the four joint 6D position-and-orientation far-field identifiability ceilings
(`Section II-B`, Cases I–IV, `lines 519–524`, and `Section IV`, `Table 1`, `lines 675–698`):
even with arbitrary time-varying beamforming $\mathbf{F}_t$ and arbitrary extra nuisance
parameters, each of the four joint $6 \times 6$ EFIMs for $[\mathbf{p}_U, \mathbf{\Phi}_U]$,
$[\mathbf{p}_U, \mathbf{\Phi}_B]$, $[\mathbf{p}_B, \mathbf{\Phi}_U]$, and
$[\mathbf{p}_B, \mathbf{\Phi}_B]$ has two linearly independent null vectors (radial LOS
translation and passive rotation around the LOS axis), forcing
$\mathrm{rank}(\mathbf{J}^{\mathrm{e}}) \le 4 < 6$ (`¬ isEstimable`).

## Main declarations

- `Papers.arxiv_2307_00078.farField_jointDestPosDestEuler_efim_rank_le_four`: Case I rank-4
  ceiling for $[\mathbf{p}_U, \mathbf{\Phi}_U]$.
- `Papers.arxiv_2307_00078.farField_jointDestPosSourceEuler_efim_rank_le_four`: Case II rank-4
  ceiling for $[\mathbf{p}_U, \mathbf{\Phi}_B]$.
- `Papers.arxiv_2307_00078.farField_jointSourcePosDestEuler_efim_rank_le_four`: Case III rank-4
  ceiling for $[\mathbf{p}_B, \mathbf{\Phi}_U]$.
- `Papers.arxiv_2307_00078.farField_jointSourcePosSourceEuler_efim_rank_le_four`: Case IV rank-4
  ceiling for $[\mathbf{p}_B, \mathbf{\Phi}_B]$.

## Source correspondence

- `main.tex` Section II-B (`lines 519–524`) and Section IV
  (`Table 1`, `lines 675–698`).
-/

public section

noncomputable section

namespace Papers.arxiv_2307_00078

open Complex Real Matrix

/-! ### 1. Algebraic Rank-4 Ceiling and Block-EFIM Null-Vector Lemmas -/

private lemma rank_le_four_of_elim_inr_mulVec_eq_zero
    {M : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ}
    {u wL c : Fin 3 → ℝ} (hu : u ≠ 0) (hc : c ≠ 0)
    (hMu : M *ᵥ Sum.elim u wL = 0) (hMc : M *ᵥ Sum.elim 0 c = 0) :
    M.rank ≤ 4 ∧ ¬ isEstimable M := by
  let v₁ : Fin 3 ⊕ Fin 3 → ℝ := Sum.elim u wL
  let v₂ : Fin 3 ⊕ Fin 3 → ℝ := Sum.elim 0 c
  have hli : LinearIndependent ℝ ![v₁, v₂] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg0 : g 0 • v₁ + g 1 • v₂ = 0 := by
      simpa [Fin.sum_univ_two] using hg
    have ha0 : g 0 = 0 := by
      by_contra ha
      apply hu
      ext i
      have hi := congr_fun hg0 (Sum.inl i)
      simp only [v₁, v₂, Pi.add_apply, Pi.smul_apply, Sum.elim_inl, smul_eq_mul,
        Pi.zero_apply, mul_zero, add_zero] at hi
      exact (mul_eq_zero.mp hi).resolve_left ha
    have hb0 : g 1 = 0 := by
      by_contra hb
      apply hc
      ext i
      have hi := congr_fun hg0 (Sum.inr i)
      simp only [v₁, v₂, ha0, zero_smul, Pi.add_apply, Pi.smul_apply, Sum.elim_inr,
        smul_eq_mul, zero_add, Pi.zero_apply] at hi
      exact (mul_eq_zero.mp hi).resolve_left hb
    intro idx
    fin_cases idx
    · exact ha0
    · exact hb0
  have hle_ker : Submodule.span ℝ (Set.range ![v₁, v₂]) ≤ LinearMap.ker M.mulVecLin := by
    rw [Submodule.span_le]
    rintro _ ⟨idx, rfl⟩
    fin_cases idx
    · simpa [LinearMap.mem_ker, Matrix.mulVecLin_apply, v₁] using hMu
    · simpa [LinearMap.mem_ker, Matrix.mulVecLin_apply, v₂] using hMc
  have hspan_dim : Module.finrank ℝ (Submodule.span ℝ (Set.range ![v₁, v₂])) = 2 := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hker_ge : 2 ≤ Module.finrank ℝ (LinearMap.ker M.mulVecLin) := by
    rw [← hspan_dim]
    exact Submodule.finrank_mono hle_ker
  have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  have hcard : Module.finrank ℝ (Fin 3 ⊕ Fin 3 → ℝ) = 6 := by simp
  rw [hcard] at hrn
  refine ⟨?_, ?_⟩
  · dsimp only [Matrix.rank]
    omega
  · intro hpd
    have hvF : Finsupp.equivFunOnFinite.symm v₁ ≠ 0 := by
      intro h0
      apply hu
      ext i
      have hi := congr_fun (congrArg DFunLike.coe h0) (Sum.inl i)
      simpa [v₁] using hi
    have hpos := hpd.2 (x := Finsupp.equivFunOnFinite.symm v₁) hvF
    rw [finsupp_sum_eq_dotProduct_mulVec] at hpos
    dsimp only [v₁] at hpos
    rw [hMu, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos

private lemma efim_sum_inr_mulVec_eq_zero_of_linDep {T NU : ℕ} {n : Type*} [Fintype n]
    (σSq : ℝ) (dμ₁ dμ₂ : Fin 3 → Fin T → Fin NU → ℂ) (dμNuis : n → Fin T → Fin NU → ℂ)
    (c : Fin 3 → ℝ) (hlin : ∀ t u', ∑ k : Fin 3, (c k : ℂ) * dμ₂ k t u' = 0) :
    efim (gaussianFIM σSq (Sum.elim (Sum.elim dμ₁ dμ₂) dμNuis)) *ᵥ Sum.elim 0 c = 0 := by
  refine efim_mulVec_eq_zero_of_linDep σSq (Sum.elim dμ₁ dμ₂) dμNuis (Sum.elim 0 c)
    fun t u' ↦ ?_
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
    Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, zero_add]
  exact hlin t u'

private lemma unitLOS_ne_zero {pB pU : Fin 3 → ℝ} (hne : pU ≠ pB) :
    unitLOS pB pU ≠ 0 := by
  intro h0
  have h1 := dotProduct_unitLOS_self hne
  simp [h0] at h1

private lemma efim_nullVec_reassoc {m₁ m₂ mExtra : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype mExtra] {T NU : ℕ} {σSq : ℝ} (hσ : 0 ≤ σSq)
    (dμ₁ : m₁ → Fin T → Fin NU → ℂ) (dμ₂ : m₂ → Fin T → Fin NU → ℂ)
    (dμExtra : mExtra → Fin T → Fin NU → ℂ) (dμBeta : Fin 2 → Fin T → Fin NU → ℂ)
    (u : m₁ → ℝ)
    (h1 : efim (gaussianFIM σSq (Sum.elim dμ₁
      (Sum.elim (Sum.elim dμ₂ dμExtra) dμBeta))) *ᵥ u = 0) :
    efim (gaussianFIM σSq (Sum.elim dμ₁
      (Sum.elim dμ₂ (Sum.elim dμExtra dμBeta)))) *ᵥ u = 0 := by
  set dμSub := Sum.elim dμ₁ (Sum.elim (Sum.elim dμ₂ dμExtra) dμBeta)
  set J₁ := gaussianFIM σSq dμSub
  set dμAll := Sum.elim dμ₁ (Sum.elim dμ₂ (Sum.elim dμExtra dμBeta))
  set J := gaussianFIM σSq dμAll
  have hJ₁_psd := gaussianFIM_posSemidef hσ dμSub
  have hJ_psd := gaussianFIM_posSemidef hσ dμAll
  have hJe_psd := efim_posSemidef_of_posSemidef hJ_psd
  let w₁ : (m₂ ⊕ mExtra) ⊕ Fin 2 → ℝ := -(J₁.toBlocks₂₂.pinv *ᵥ (J₁.toBlocks₂₁ *ᵥ u))
  have hJ₁z := efim_min_extension hJ₁_psd u
  have hJ₁_quad0 : (Sum.elim u w₁) ⬝ᵥ (J₁ *ᵥ Sum.elim u w₁) = 0 := by
    rw [hJ₁z, h1]; simp [dotProduct]
  let w : m₂ ⊕ (mExtra ⊕ Fin 2) → ℝ := fun
    | Sum.inl a => w₁ (Sum.inl (Sum.inl a))
    | Sum.inr (Sum.inl b) => w₁ (Sum.inl (Sum.inr b))
    | Sum.inr (Sum.inr c) => w₁ (Sum.inr c)
  have hlin_eq : ∀ t u',
      (∑ i : m₁ ⊕ (m₂ ⊕ (mExtra ⊕ Fin 2)), ((Sum.elim u w i : ℝ) : ℂ) * dμAll i t u') =
      (∑ j : m₁ ⊕ ((m₂ ⊕ mExtra) ⊕ Fin 2), ((Sum.elim u w₁ j : ℝ) : ℂ) * dμSub j t u') := by
    intro t u'
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, dμAll, dμSub, w]
    ring
  have hJ_quad0 : (Sum.elim u w) ⬝ᵥ (J *ᵥ Sum.elim u w) = 0 := by
    rw [gaussianFIM_quadForm_eq]
    simp_rw [hlin_eq]
    rw [← gaussianFIM_quadForm_eq σSq dμSub (Sum.elim u w₁)]
    exact hJ₁_quad0
  have hquad0 : u ⬝ᵥ (efim J *ᵥ u) = 0 := by
    linarith [dotProduct_efim_mulVec_le_quad hJ_psd u w, posSemidef_quad_nonneg hJe_psd u]
  exact mulVec_eq_zero_of_posSemidef_dotProduct_eq_zero hJe_psd hquad0

private lemma joint_rank_le_four_of_single_and_linDep {NU T : ℕ}
    {mExtra : Type*} [Fintype mExtra]
    {σSq : ℝ} (hσ : 0 ≤ σSq) (pB pU : Fin 3 → ℝ) (hne : pU ≠ pB)
    (dμ₁ dμ₂ : Fin 3 → Fin T → Fin NU → ℂ)
    (dμR dμI : Fin T → Fin NU → ℂ)
    (dμExtra : mExtra → Fin T → Fin NU → ℂ)
    (h1 : efim (gaussianFIM σSq (Sum.elim dμ₁
      (Sum.elim (Sum.elim dμ₂ dμExtra) (fun b : Fin 2 ↦ if b = 0 then dμR else dμI)))) *ᵥ
      unitLOS pB pU = 0)
    (h2 : ∃ c : Fin 3 → ℝ, c ≠ 0 ∧ ∀ t u', ∑ k : Fin 3, (c k : ℂ) * dμ₂ k t u' = 0) :
    let dμNuis := Sum.elim dμExtra (fun b : Fin 2 ↦ if b = 0 then dμR else dμI)
    let J := gaussianFIM σSq (Sum.elim (Sum.elim dμ₁ dμ₂) dμNuis)
    (efim J).rank ≤ 4 ∧ ¬ isEstimable (efim J) := by
  dsimp only
  let dμBeta : Fin 2 → Fin T → Fin NU → ℂ := fun b ↦ if b = 0 then dμR else dμI
  let dμNuis := Sum.elim dμExtra dμBeta
  have h1' := efim_nullVec_reassoc hσ dμ₁ dμ₂ dμExtra dμBeta (unitLOS pB pU) h1
  obtain ⟨wL, hwL⟩ := efim_gaussianFIM_assoc_nullVec hσ dμ₁ dμ₂ dμNuis (unitLOS pB pU) h1'
  obtain ⟨c, hc0, hcsum⟩ := h2
  have hc := efim_sum_inr_mulVec_eq_zero_of_linDep σSq dμ₁ dμ₂ dμNuis c hcsum
  exact rank_le_four_of_elim_inr_mulVec_eq_zero (unitLOS_ne_zero hne) hc0 hwL hc

/-! ### 2. Joint $6 \times 6$ Far-Field Rank-4 Ceilings (Section II-B Cases I–IV & Table 1) -/

/-- **Case I (`main.tex` Section II-B line 520 & Table 1)**: Under the far-field model with
arbitrary beamforming $\mathbf{F}_t$, the joint $6 \times 6$ EFIM of destination position and
orientation $[\mathbf{p}_U, \mathbf{\Phi}_U]$ (with unknown $\boldsymbol{\beta}$ and arbitrary
extra nuisance parameters) has rank at most $4 < 6$ and is never 6D estimable. -/
theorem farField_jointDestPosDestEuler_efim_rank_le_four {NB NU ND T : ℕ}
    {mExtra : Type*} [Fintype mExtra]
    {σSq : ℝ} (hσ : 0 ≤ σSq) (β : ℂ) (fc c lam : ℝ)
    (pB ΦB : Fin 3 → ℝ) (tildeSB : Fin NB → Fin 3 → ℝ)
    (pU ΦU : Fin 3 → ℝ) (tildeSU : Fin NU → Fin 3 → ℝ)
    (F : Fin T → Matrix (Fin NB) (Fin ND) ℂ) (x : Fin T → Fin ND → ℂ)
    (dμExtra : mExtra → Fin T → Fin NU → ℂ) (hne : pU ≠ pB) :
    let dμpU := farFieldDerivDestPos β fc c lam pB ΦB tildeSB pU ΦU tildeSU F x
    let dμΦU := farFieldDerivDestEuler β fc c lam pB ΦB tildeSB pU ΦU tildeSU F x
    let dμR := farFieldDerivBetaRe fc c lam pB ΦB tildeSB pU ΦU tildeSU F x
    let dμI := farFieldDerivBetaIm fc c lam pB ΦB tildeSB pU ΦU tildeSU F x
    let dμNuis := Sum.elim dμExtra (fun b : Fin 2 ↦ if b = 0 then dμR else dμI)
    let J := gaussianFIM σSq (Sum.elim (Sum.elim dμpU dμΦU) dμNuis)
    (efim J).rank ≤ 4 ∧ ¬ isEstimable (efim J) := by
  dsimp only
  exact joint_rank_le_four_of_single_and_linDep hσ pB pU hne
    (farFieldDerivDestPos β fc c lam pB ΦB tildeSB pU ΦU tildeSU F x)
    (farFieldDerivDestEuler β fc c lam pB ΦB tildeSB pU ΦU tildeSU F x)
    (farFieldDerivBetaRe fc c lam pB ΦB tildeSB pU ΦU tildeSU F x)
    (farFieldDerivBetaIm fc c lam pB ΦB tildeSB pU ΦU tildeSU F x)
    dμExtra
    (farField_destPos_efim_rank_le_two hσ β fc c lam pB ΦB tildeSB pU ΦU tildeSU F x
      (Sum.elim _ dμExtra) hne).1
    (exists_farFieldDestEuler_linDep β fc c lam pB ΦB tildeSB pU ΦU tildeSU F x hne)

/-- **Case II (`main.tex` Section II-B line 521 & Table 1)**: Under the far-field model with
arbitrary beamforming $\mathbf{F}_t$, the joint $6 \times 6$ EFIM of destination position and
source orientation $[\mathbf{p}_U, \mathbf{\Phi}_B]$ (with unknown $\boldsymbol{\beta}$ and
arbitrary extra nuisance parameters) has rank at most $4 < 6$ and is never 6D estimable. -/
theorem farField_jointDestPosSourceEuler_efim_rank_le_four {NB NU ND T : ℕ}
    {mExtra : Type*} [Fintype mExtra]
    {σSq : ℝ} (hσ : 0 ≤ σSq) (β : ℂ) (fc c lam : ℝ)
    (pB ΦB : Fin 3 → ℝ) (tildeSB : Fin NB → Fin 3 → ℝ)
    (pU ΦU : Fin 3 → ℝ) (tildeSU : Fin NU → Fin 3 → ℝ)
    (F : Fin T → Matrix (Fin NB) (Fin ND) ℂ) (x : Fin T → Fin ND → ℂ)
    (dμExtra : mExtra → Fin T → Fin NU → ℂ) (hne : pU ≠ pB) :
    let dμpU := farFieldDerivDestPos β fc c lam pB ΦB tildeSB pU ΦU tildeSU F x
    let dμΦB := farFieldDerivSourceEuler β fc c lam pB ΦB tildeSB pU ΦU tildeSU F x
    let dμR := farFieldDerivBetaRe fc c lam pB ΦB tildeSB pU ΦU tildeSU F x
    let dμI := farFieldDerivBetaIm fc c lam pB ΦB tildeSB pU ΦU tildeSU F x
    let dμNuis := Sum.elim dμExtra (fun b : Fin 2 ↦ if b = 0 then dμR else dμI)
    let J := gaussianFIM σSq (Sum.elim (Sum.elim dμpU dμΦB) dμNuis)
    (efim J).rank ≤ 4 ∧ ¬ isEstimable (efim J) := by
  dsimp only
  exact joint_rank_le_four_of_single_and_linDep hσ pB pU hne
    (farFieldDerivDestPos β fc c lam pB ΦB tildeSB pU ΦU tildeSU F x)
    (farFieldDerivSourceEuler β fc c lam pB ΦB tildeSB pU ΦU tildeSU F x)
    (farFieldDerivBetaRe fc c lam pB ΦB tildeSB pU ΦU tildeSU F x)
    (farFieldDerivBetaIm fc c lam pB ΦB tildeSB pU ΦU tildeSU F x)
    dμExtra
    (farField_destPos_efim_rank_le_two hσ β fc c lam pB ΦB tildeSB pU ΦU tildeSU F x
      (Sum.elim _ dμExtra) hne).1
    (exists_farFieldSourceEuler_linDep β fc c lam pB ΦB tildeSB pU ΦU tildeSU F x hne)

/-- **Case III (`main.tex` Section II-B line 522 & Table 1)**: Under the far-field model with
arbitrary beamforming $\mathbf{F}_t$, the joint $6 \times 6$ EFIM of source position and
destination orientation $[\mathbf{p}_B, \mathbf{\Phi}_U]$ (with unknown $\boldsymbol{\beta}$
and arbitrary extra nuisance parameters) has rank at most $4 < 6$ and is never 6D estimable. -/
theorem farField_jointSourcePosDestEuler_efim_rank_le_four {NB NU ND T : ℕ}
    {mExtra : Type*} [Fintype mExtra]
    {σSq : ℝ} (hσ : 0 ≤ σSq) (β : ℂ) (fc c lam : ℝ)
    (pB ΦB : Fin 3 → ℝ) (tildeSB : Fin NB → Fin 3 → ℝ)
    (pU ΦU : Fin 3 → ℝ) (tildeSU : Fin NU → Fin 3 → ℝ)
    (F : Fin T → Matrix (Fin NB) (Fin ND) ℂ) (x : Fin T → Fin ND → ℂ)
    (dμExtra : mExtra → Fin T → Fin NU → ℂ) (hne : pU ≠ pB) :
    let dμpB := farFieldDerivSourcePos β fc c lam pB ΦB tildeSB pU ΦU tildeSU F x
    let dμΦU := farFieldDerivDestEuler β fc c lam pB ΦB tildeSB pU ΦU tildeSU F x
    let dμR := farFieldDerivBetaRe fc c lam pB ΦB tildeSB pU ΦU tildeSU F x
    let dμI := farFieldDerivBetaIm fc c lam pB ΦB tildeSB pU ΦU tildeSU F x
    let dμNuis := Sum.elim dμExtra (fun b : Fin 2 ↦ if b = 0 then dμR else dμI)
    let J := gaussianFIM σSq (Sum.elim (Sum.elim dμpB dμΦU) dμNuis)
    (efim J).rank ≤ 4 ∧ ¬ isEstimable (efim J) := by
  dsimp only
  exact joint_rank_le_four_of_single_and_linDep hσ pB pU hne
    (farFieldDerivSourcePos β fc c lam pB ΦB tildeSB pU ΦU tildeSU F x)
    (farFieldDerivDestEuler β fc c lam pB ΦB tildeSB pU ΦU tildeSU F x)
    (farFieldDerivBetaRe fc c lam pB ΦB tildeSB pU ΦU tildeSU F x)
    (farFieldDerivBetaIm fc c lam pB ΦB tildeSB pU ΦU tildeSU F x)
    dμExtra
    (farField_sourcePos_efim_rank_le_two hσ β fc c lam pB ΦB tildeSB pU ΦU tildeSU F x
      (Sum.elim _ dμExtra) hne).1
    (exists_farFieldDestEuler_linDep β fc c lam pB ΦB tildeSB pU ΦU tildeSU F x hne)

/-- **Case IV (`main.tex` Section II-B lines 523–524 & Table 1)**: Under the far-field model
with arbitrary beamforming $\mathbf{F}_t$, the joint $6 \times 6$ EFIM of source position and
orientation $[\mathbf{p}_B, \mathbf{\Phi}_B]$ (with unknown $\boldsymbol{\beta}$ and arbitrary
extra nuisance parameters) has rank at most $4 < 6$ and is never 6D estimable. -/
theorem farField_jointSourcePosSourceEuler_efim_rank_le_four {NB NU ND T : ℕ}
    {mExtra : Type*} [Fintype mExtra]
    {σSq : ℝ} (hσ : 0 ≤ σSq) (β : ℂ) (fc c lam : ℝ)
    (pB ΦB : Fin 3 → ℝ) (tildeSB : Fin NB → Fin 3 → ℝ)
    (pU ΦU : Fin 3 → ℝ) (tildeSU : Fin NU → Fin 3 → ℝ)
    (F : Fin T → Matrix (Fin NB) (Fin ND) ℂ) (x : Fin T → Fin ND → ℂ)
    (dμExtra : mExtra → Fin T → Fin NU → ℂ) (hne : pU ≠ pB) :
    let dμpB := farFieldDerivSourcePos β fc c lam pB ΦB tildeSB pU ΦU tildeSU F x
    let dμΦB := farFieldDerivSourceEuler β fc c lam pB ΦB tildeSB pU ΦU tildeSU F x
    let dμR := farFieldDerivBetaRe fc c lam pB ΦB tildeSB pU ΦU tildeSU F x
    let dμI := farFieldDerivBetaIm fc c lam pB ΦB tildeSB pU ΦU tildeSU F x
    let dμNuis := Sum.elim dμExtra (fun b : Fin 2 ↦ if b = 0 then dμR else dμI)
    let J := gaussianFIM σSq (Sum.elim (Sum.elim dμpB dμΦB) dμNuis)
    (efim J).rank ≤ 4 ∧ ¬ isEstimable (efim J) := by
  dsimp only
  exact joint_rank_le_four_of_single_and_linDep hσ pB pU hne
    (farFieldDerivSourcePos β fc c lam pB ΦB tildeSB pU ΦU tildeSU F x)
    (farFieldDerivSourceEuler β fc c lam pB ΦB tildeSB pU ΦU tildeSU F x)
    (farFieldDerivBetaRe fc c lam pB ΦB tildeSB pU ΦU tildeSU F x)
    (farFieldDerivBetaIm fc c lam pB ΦB tildeSB pU ΦU tildeSU F x)
    dμExtra
    (farField_sourcePos_efim_rank_le_two hσ β fc c lam pB ΦB tildeSB pU ΦU tildeSU F x
      (Sum.elim _ dμExtra) hne).1
    (exists_farFieldSourceEuler_linDep β fc c lam pB ΦB tildeSB pU ΦU tildeSU F x hne)


end Papers.arxiv_2307_00078
