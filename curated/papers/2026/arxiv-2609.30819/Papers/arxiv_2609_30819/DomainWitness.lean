module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhangyi Wang, Jiaxu Liu, Song Chen, Chao
   Xu, Shengze Cai, "Learning Provable Neural Network Observer for Uncertain Dynamical Systems",
   arXiv:2609.30819 (v2), https://arxiv.org/abs/2609.30819. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2609_30819.LMICertificate
public import Papers.arxiv_2609_30819.ObserverSystem
public import Papers.arxiv_2609_30819.PointwiseStability
public import Papers.arxiv_2609_30819.ProbabilisticCoverage
public import Papers.arxiv_2609_30819.RNNControllerExtension
public import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Intended-Domain Witnesses for Observer Stability, Probabilistic Coverage, and RNN Control

Concrete non-degenerate intended-domain instantiations witnessing that all standing and local
hypotheses across the main theorems hold jointly on genuine `Real.tanh` neural observer and
recurrent neural network (RNN) controller systems from `arXiv:2609.30819v2` (*Learning Provable
Neural Network Observer for Uncertain Dynamical Systems* by Zhangyi Wang, Jiaxu Liu, Song Chen,
Chao Xu, and Shengze Cai).

## Main declarations

- `witnessPlant`, `witnessController`: non-degenerate 2-state discrete LTI plant and 1-state
  `Real.tanh` RNN output-feedback controller satisfying `loopTransformSystem_eval_eq`.
- `witnessMultiObs`, `witnessMultiP`, `witnessMultiLam`, `witnessMultiLmi_posDef`: non-degenerate
  3-state, 2-hidden-layer (`L = 2`) `Real.tanh` observer with non-diagonal `P.PosDef` and strict
  global LMI feasibility `(-observerLmiMatrix ...).PosDef`.
- `witnessUncertainLure`, `witnessUncertainLure_lmi_psd`: non-degenerate 2-state uncertain Lur'e
  closed-loop system satisfying `rnnRobustLMI ⪰ O` with exponential decay rate `ρ = 1/2`.
- `intendedDomain_observer_and_controller_witness`: joint witness theorem combining observer
  pointwise/radius non-vacuity, finite-interval local exponential trajectory decay, 2-layer observer
  LMI feasibility, RNN loop-transformation and robust LMI decay, and `T ≥ 1` probabilistic coverage
  on both `closedBall 0 1` and `compactAnnulus (Fin 1 ⊕ Fin 1) 1 2`.

## Source correspondence

- `main.tex`, Sections 2–3 and Appendices B–D.

## Formalization Notes

None in this module; see `Papers/arxiv-2609.30819/README.md` (`#formalization-notes`) for the
disturbance-and-margin condition relating `Θ_LMI` and `Θ_point` in Remark 3.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace

namespace Papers.arxiv_2609_30819

open MeasureTheory Set

private lemma dotProduct_sum_elim_witness {α β : Type*} [Fintype α] [Fintype β]
    (a c : α → ℝ) (b d : β → ℝ) :
    dotProduct (Sum.elim a b) (Sum.elim c d) = dotProduct a c + dotProduct b d := by
  simp [dotProduct, Fintype.sum_sum_type]

/-! ### 1. Non-Degenerate Intended-Domain Witness Systems and Certificates -/

section IntendedDomainWitness

/-- Non-degenerate 2-state discrete LTI plant for the joint observer–controller domain witness. -/
noncomputable def witnessPlant : DiscreteLTIPlant 2 1 1 where
  AG := !![1 / 4, 0; 0, 1 / 4]
  BG := !![1 / 4; 0]
  CG := !![1, 0]

/-- Non-degenerate 1-state `Real.tanh` RNN output-feedback controller for the domain witness. -/
noncomputable def witnessController : RNNController 1 1 1 1 where
  AK := !![1 / 4]
  BK1 := !![1 / 8]
  BK2 := !![0]
  CK1 := !![0]
  DK1 := !![1 / 8]
  DK2 := !![0]
  CK2 := !![1]
  DK3 := !![1]
  phi := Real.tanh

/-- Non-degenerate 2-state, 2-output, 1-disturbance uncertain plant (`n_in = 2, n_out = 2, n_ω = 1`)
for multi-layer observer LMI verification. -/
def witnessMultiPlant : UncertainPlant 2 1 2 1 where
  A := !![-2, 0; 0, -2]
  B := !![1; 0]
  C := 1
  Bω := !![1; 0]

/-- Non-degenerate 2-hidden-layer (`L = 2`, widths `[1, 1]`) `Real.tanh` state subnetwork. -/
noncomputable def witnessMultiStateNet : ResidualNetwork where
  inDim := 2
  outDim := 2
  numHidden := 2
  widths := ![1, 1]
  hiddenWeights
    | ⟨0, _⟩ => !![1, 0]
    | ⟨1, _⟩ => !![1]
  outputWeight := !![1 / 2; 0]
  shortcutWeight := !![2, 0; 0, 2]
  activation := Real.tanh

/-- Non-degenerate 2-hidden-layer (`L = 2`, widths `[1, 1]`) `Real.tanh` disturbance subnetwork. -/
noncomputable def witnessMultiDistNet : ResidualNetwork where
  inDim := 2
  outDim := 1
  numHidden := 2
  widths := ![1, 1]
  hiddenWeights
    | ⟨0, _⟩ => !![1, 0]
    | ⟨1, _⟩ => !![1]
  outputWeight := !![-(1 / 4)]
  shortcutWeight := !![1, 0]
  activation := Real.tanh

/-- Non-degenerate 3-state, 2-hidden-layer `Real.tanh` neural observer
(`n_in = 2, n_ω = 1, L = 2`). -/
noncomputable def witnessMultiObs : ObserverConfig 2 1 2 1 where
  plant := witnessMultiPlant
  eps := 1
  stateNet := witnessMultiStateNet
  distNet := witnessMultiDistNet
  stateNet_in := rfl
  stateNet_out := rfl
  distNet_in := rfl
  distNet_out := rfl

/-- Non-diagonal `3 × 3` symmetric positive-definite Lyapunov matrix for `witnessMultiObs`. -/
def witnessMultiP : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ :=
  Matrix.fromBlocks !![2, 0; 0, 2] !![-1; 0] !![-1, 0] !![2]

/-- Strictly positive diagonal sector multiplier `Λ = diag(2, 2, 1/2, 1/2)` across the 4 hidden
neurons of `witnessMultiObs`. -/
noncomputable def witnessMultiLam : ObserverHiddenIdx witnessMultiObs → ℝ
  | Sum.inl _ => 2
  | Sum.inr _ => 1 / 2

/-- `witnessMultiP` is symmetric positive definite (`witnessMultiP.PosDef`). -/
theorem witnessMultiP_posDef : witnessMultiP.PosDef := by
  have hHerm : witnessMultiP.IsHermitian := by
    ext a b
    rcases a with i | i <;> rcases b with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [witnessMultiP]
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hHerm, fun x hx ↦ ?_⟩
  set x10 := x (Sum.inl 0)
  set x11 := x (Sum.inl 1)
  set x2 := x (Sum.inr 0)
  have hne : x10 ≠ 0 ∨ x11 ≠ 0 ∨ x2 ≠ 0 := by
    by_contra h
    push Not at h
    apply hx
    ext a
    rcases a with i | i <;> fin_cases i <;> simp [x10, x11, x2, h.1, h.2.1, h.2.2]
  have hid : dotProduct x (witnessMultiP *ᵥ x) =
      x10 ^ 2 + 2 * x11 ^ 2 + x2 ^ 2 + (x10 - x2) ^ 2 := by
    simp [dotProduct, Matrix.mulVec, witnessMultiP, Fintype.sum_sum_type,
      Fin.sum_univ_two, x10, x11, x2]
    ring
  simp only [star_trivial]
  rw [hid]
  rcases hne with h | h | h <;>
    nlinarith [sq_pos_of_ne_zero h, sq_nonneg x10, sq_nonneg x11, sq_nonneg x2,
      sq_nonneg (x10 - x2)]

/-- `witnessMultiLam` is strictly positive on every hidden neuron. -/
theorem witnessMultiLam_pos : ∀ k : ObserverHiddenIdx witnessMultiObs, 0 < witnessMultiLam k := by
  intro k
  rcases k with p | p <;> norm_num [witnessMultiLam]

private lemma fin_sum_of_eq_two_ctrl {n : ℕ} (hn : n = 2) (f : Fin n → ℝ) :
    (∑ j : Fin n, f j) = f ⟨0, hn.symm ▸ Nat.zero_lt_succ 1⟩ +
      f ⟨1, hn.symm ▸ Nat.lt_succ_self 1⟩ := by
  subst hn
  simp [Fin.sum_univ_two]

private lemma witnessMultiStateNet_hidden_cases (p : witnessMultiObs.stateNet.HiddenIdx) :
    p = ⟨⟨0, Nat.zero_lt_succ 1⟩, ⟨0, Nat.one_pos⟩⟩ ∨
      p = ⟨⟨1, Nat.lt_succ_self 1⟩, ⟨0, Nat.one_pos⟩⟩ := by
  rcases p with ⟨l, ⟨j, hj⟩⟩
  fin_cases l <;> obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma witnessMultiDistNet_hidden_cases (p : witnessMultiObs.distNet.HiddenIdx) :
    p = ⟨⟨0, Nat.zero_lt_succ 1⟩, ⟨0, Nat.one_pos⟩⟩ ∨
      p = ⟨⟨1, Nat.lt_succ_self 1⟩, ⟨0, Nat.one_pos⟩⟩ := by
  rcases p with ⟨l, ⟨j, hj⟩⟩
  fin_cases l <;> obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The 2-hidden-layer, 3-state observer `witnessMultiObs` strictly satisfies the global LMI
`H(θ) ≺ O` (`(-observerLmiMatrix witnessMultiObs witnessMultiP witnessMultiLam).PosDef`). -/
theorem witnessMultiLmi_posDef :
    (-observerLmiMatrix witnessMultiObs witnessMultiP witnessMultiLam).PosDef := by
  have hHerm : (-observerLmiMatrix witnessMultiObs witnessMultiP witnessMultiLam).IsHermitian :=
    (isHermitian_observerLmiMatrix witnessMultiObs witnessMultiP_posDef.isHermitian
      witnessMultiLam).neg
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hHerm, fun z hz ↦ ?_⟩
  let η : Fin 2 ⊕ Fin 1 → ℝ := fun i ↦ z (Sum.inl i)
  let s : ObserverHiddenIdx witnessMultiObs → ℝ := fun k ↦ z (Sum.inr k)
  have hz_eq : z = Sum.elim η s := by
    ext a
    rcases a with i | k <;> rfl
  rw [hz_eq, Matrix.neg_mulVec, dotProduct_neg]
  have hquad := quadForm_lmiCertificateMatrix_eq (errorStateMatrix witnessMultiObs)
    witnessMultiP_posDef.isHermitian (obsIsolationNνx witnessMultiObs)
    (obsIsolationNνs witnessMultiObs) (obsIsolationNξx witnessMultiObs)
    (obsIsolationNξs witnessMultiObs) witnessMultiLam η s
  change 0 < -dotProduct (Sum.elim η s)
      (lmiCertificateMatrix (errorStateMatrix witnessMultiObs) witnessMultiP
        (obsIsolationNνx witnessMultiObs) (obsIsolationNνs witnessMultiObs)
        (obsIsolationNξx witnessMultiObs) (obsIsolationNξs witnessMultiObs)
        witnessMultiLam *ᵥ Sum.elim η s)
  rw [hquad]
  let p10 : witnessMultiObs.stateNet.HiddenIdx := ⟨⟨0, Nat.zero_lt_succ 1⟩, ⟨0, Nat.one_pos⟩⟩
  let p11 : witnessMultiObs.stateNet.HiddenIdx := ⟨⟨1, Nat.lt_succ_self 1⟩, ⟨0, Nat.one_pos⟩⟩
  let p20 : witnessMultiObs.distNet.HiddenIdx := ⟨⟨0, Nat.zero_lt_succ 1⟩, ⟨0, Nat.one_pos⟩⟩
  let p21 : witnessMultiObs.distNet.HiddenIdx := ⟨⟨1, Nat.lt_succ_self 1⟩, ⟨0, Nat.one_pos⟩⟩
  set η10 := η (Sum.inl 0)
  set η11 := η (Sum.inl 1)
  set η2 := η (Sum.inr 0)
  set s10 := s (Sum.inl p10)
  set s11 := s (Sum.inl p11)
  set s20 := s (Sum.inr p20)
  set s21 := s (Sum.inr p21)
  have hne : η10 ≠ 0 ∨ η11 ≠ 0 ∨ η2 ≠ 0 ∨ s10 ≠ 0 ∨ s11 ≠ 0 ∨ s20 ≠ 0 ∨ s21 ≠ 0 := by
    by_contra h
    push Not at h
    apply hz
    ext a
    rcases a with (i | i) | (p | p)
    · fin_cases i
      · exact h.1
      · exact h.2.1
    · fin_cases i; exact h.2.2.1
    · rcases witnessMultiStateNet_hidden_cases p with rfl | rfl
      · exact h.2.2.2.1
      · exact h.2.2.2.2.1
    · rcases witnessMultiDistNet_hidden_cases p with rfl | rfl
      · exact h.2.2.2.2.2.1
      · exact h.2.2.2.2.2.2
  have hsum_s1 : ∀ f : witnessMultiObs.stateNet.HiddenIdx → ℝ,
      (∑ p : witnessMultiObs.stateNet.HiddenIdx, f p) = f p10 + f p11 := by
    intro f
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ p10)]
    congr 1
    refine Finset.sum_eq_single p11 (fun x hx hne ↦ ?_)
      (fun h ↦ absurd (Finset.mem_erase.mpr
        ⟨fun heq ↦ absurd (congrArg (fun p ↦ p.1.val) heq) one_ne_zero, Finset.mem_univ p11⟩) h)
    rcases witnessMultiStateNet_hidden_cases x with rfl | rfl
    · exact absurd rfl (Finset.ne_of_mem_erase hx)
    · exact absurd rfl hne
  have hsum_s2 : ∀ f : witnessMultiObs.distNet.HiddenIdx → ℝ,
      (∑ p : witnessMultiObs.distNet.HiddenIdx, f p) = f p20 + f p21 := by
    intro f
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ p20)]
    congr 1
    refine Finset.sum_eq_single p21 (fun x hx hne ↦ ?_)
      (fun h ↦ absurd (Finset.mem_erase.mpr
        ⟨fun heq ↦ absurd (congrArg (fun p ↦ p.1.val) heq) one_ne_zero, Finset.mem_univ p21⟩) h)
    rcases witnessMultiDistNet_hidden_cases x with rfl | rfl
    · exact absurd rfl (Finset.ne_of_mem_erase hx)
    · exact absurd rfl hne
  have hP_eval : (witnessMultiP *ᵥ η) (Sum.inl 0) = 2 * η10 - η2 ∧
      (witnessMultiP *ᵥ η) (Sum.inl 1) = 2 * η11 ∧
      (witnessMultiP *ᵥ η) (Sum.inr 0) = -η10 + 2 * η2 := by
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [witnessMultiP, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Fin.sum_univ_two, η10, η11, η2];
      ring
  have hA_eval : (errorStateMatrix witnessMultiObs *ᵥ η) (Sum.inl 0) = -2 * η10 + η2 ∧
      (errorStateMatrix witnessMultiObs *ᵥ η) (Sum.inl 1) = -2 * η11 ∧
      (errorStateMatrix witnessMultiObs *ᵥ η) (Sum.inr 0) = 0 := by
    rw [errorStateMatrix_def]
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [witnessMultiObs, witnessMultiPlant, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, Fin.sum_univ_two, η10, η11, η2]
  have hC_one : witnessMultiObs.plant.C = 1 := rfl
  have hNν_eval :
      (obsIsolationNνx witnessMultiObs *ᵥ η + obsIsolationNνs witnessMultiObs *ᵥ s) (Sum.inl 0) =
        2 * η10 + (1 / 2 : ℝ) * s11 ∧
      (obsIsolationNνx witnessMultiObs *ᵥ η + obsIsolationNνs witnessMultiObs *ᵥ s) (Sum.inl 1) =
        2 * η11 ∧
      (obsIsolationNνx witnessMultiObs *ᵥ η + obsIsolationNνs witnessMultiObs *ᵥ s) (Sum.inr 0) =
        η10 - (1 / 4 : ℝ) * s21 := by
    refine ⟨?_, ?_, ?_⟩
    · rw [obsIsolationNνx_def, obsIsolationNνs_def, hC_one, Matrix.mul_one]
      simp only [Pi.add_apply, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, Sum.elim_inl]
      rw [reindexMatrix_mulVec, reindexMatrix_mulVec]
      simp only [Matrix.mulVec, dotProduct]
      rw [fin_sum_of_eq_two_ctrl witnessMultiObs.stateNet_in, hsum_s1]
      have h1 : witnessMultiObs.stateNet.isolationNpiX
          ((finCastEquiv witnessMultiObs.stateNet_out).symm 0)
          ⟨0, witnessMultiObs.stateNet_in.symm ▸ Nat.zero_lt_succ 1⟩ = 2 := rfl
      have h2 : witnessMultiObs.stateNet.isolationNpiX
          ((finCastEquiv witnessMultiObs.stateNet_out).symm 0)
          ⟨1, witnessMultiObs.stateNet_in.symm ▸ Nat.lt_succ_self 1⟩ = 0 := rfl
      have hs0 : witnessMultiObs.stateNet.isolationNpiS
          ((finCastEquiv witnessMultiObs.stateNet_out).symm 0) p10 = 0 := rfl
      have hs1 : witnessMultiObs.stateNet.isolationNpiS
          ((finCastEquiv witnessMultiObs.stateNet_out).symm 0) p11 = 1 / 2 := rfl
      rw [h1, h2, hs0, hs1]
      change 2 * η10 + 0 * η11 + (0 * s10 + (1 / 2 : ℝ) * s11) = _
      ring
    · rw [obsIsolationNνx_def, obsIsolationNνs_def, hC_one, Matrix.mul_one]
      simp only [Pi.add_apply, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, Sum.elim_inl]
      rw [reindexMatrix_mulVec, reindexMatrix_mulVec]
      simp only [Matrix.mulVec, dotProduct]
      rw [fin_sum_of_eq_two_ctrl witnessMultiObs.stateNet_in, hsum_s1]
      have h1 : witnessMultiObs.stateNet.isolationNpiX
          ((finCastEquiv witnessMultiObs.stateNet_out).symm 1)
          ⟨0, witnessMultiObs.stateNet_in.symm ▸ Nat.zero_lt_succ 1⟩ = 0 := rfl
      have h2 : witnessMultiObs.stateNet.isolationNpiX
          ((finCastEquiv witnessMultiObs.stateNet_out).symm 1)
          ⟨1, witnessMultiObs.stateNet_in.symm ▸ Nat.lt_succ_self 1⟩ = 2 := rfl
      have hs0 : witnessMultiObs.stateNet.isolationNpiS
          ((finCastEquiv witnessMultiObs.stateNet_out).symm 1) p10 = 0 := rfl
      have hs1 : witnessMultiObs.stateNet.isolationNpiS
          ((finCastEquiv witnessMultiObs.stateNet_out).symm 1) p11 = 0 := rfl
      rw [h1, h2, hs0, hs1]
      change 0 * η10 + 2 * η11 + (0 * s10 + 0 * s11) = _
      ring
    · rw [obsIsolationNνx_def, obsIsolationNνs_def]
      simp only [hC_one, Matrix.mul_one, Pi.add_apply, Matrix.fromBlocks_mulVec,
        Matrix.zero_mulVec, add_zero, zero_add, Sum.elim_inr]
      rw [reindexMatrix_mulVec, reindexMatrix_mulVec]
      simp only [Matrix.mulVec, dotProduct]
      rw [fin_sum_of_eq_two_ctrl witnessMultiObs.distNet_in, hsum_s2]
      have h1 : witnessMultiObs.distNet.isolationNpiX
          ((finCastEquiv witnessMultiObs.distNet_out).symm 0)
          ⟨0, witnessMultiObs.distNet_in.symm ▸ Nat.zero_lt_succ 1⟩ = 1 := rfl
      have h2 : witnessMultiObs.distNet.isolationNpiX
          ((finCastEquiv witnessMultiObs.distNet_out).symm 0)
          ⟨1, witnessMultiObs.distNet_in.symm ▸ Nat.lt_succ_self 1⟩ = 0 := rfl
      have hs0 : witnessMultiObs.distNet.isolationNpiS
          ((finCastEquiv witnessMultiObs.distNet_out).symm 0) p20 = 0 := rfl
      have hs1 : witnessMultiObs.distNet.isolationNpiS
          ((finCastEquiv witnessMultiObs.distNet_out).symm 0) p21 = -(1 / 4 : ℝ) := rfl
      rw [h1, h2, hs0, hs1]
      change 1 * η10 + 0 * η11 + (0 * s20 + -(1 / 4 : ℝ) * s21) = _
      ring
  have hNξ_eval :
      (obsIsolationNξx witnessMultiObs *ᵥ η + obsIsolationNξs witnessMultiObs *ᵥ s)
          (Sum.inl p10) = η10 ∧
      (obsIsolationNξx witnessMultiObs *ᵥ η + obsIsolationNξs witnessMultiObs *ᵥ s)
          (Sum.inl p11) = s10 ∧
      (obsIsolationNξx witnessMultiObs *ᵥ η + obsIsolationNξs witnessMultiObs *ᵥ s)
          (Sum.inr p20) = η10 ∧
      (obsIsolationNξx witnessMultiObs *ᵥ η + obsIsolationNξs witnessMultiObs *ᵥ s)
          (Sum.inr p21) = s20 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [obsIsolationNξx_def, obsIsolationNξs_def, hC_one, Matrix.mul_one]
      simp only [Pi.add_apply, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, Sum.elim_inl]
      rw [reindexMatrix_mulVec]
      simp only [Matrix.mulVec, dotProduct]
      rw [fin_sum_of_eq_two_ctrl witnessMultiObs.stateNet_in, hsum_s1]
      have h1 : witnessMultiObs.stateNet.isolationNxiX
          ((Equiv.refl witnessMultiObs.stateNet.HiddenIdx).symm p10)
          ⟨0, witnessMultiObs.stateNet_in.symm ▸ Nat.zero_lt_succ 1⟩ = 1 := rfl
      have h2 : witnessMultiObs.stateNet.isolationNxiX
          ((Equiv.refl witnessMultiObs.stateNet.HiddenIdx).symm p10)
          ⟨1, witnessMultiObs.stateNet_in.symm ▸ Nat.lt_succ_self 1⟩ = 0 := rfl
      have hs0 : witnessMultiObs.stateNet.isolationNxiS p10 p10 = 0 := rfl
      have hs1 : witnessMultiObs.stateNet.isolationNxiS p10 p11 = 0 := rfl
      rw [h1, h2, hs0, hs1]
      change 1 * η10 + 0 * η11 + (0 * s10 + 0 * s11) = _
      ring
    · rw [obsIsolationNξx_def, obsIsolationNξs_def, hC_one, Matrix.mul_one]
      simp only [Pi.add_apply, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, Sum.elim_inl]
      rw [reindexMatrix_mulVec]
      simp only [Matrix.mulVec, dotProduct]
      rw [fin_sum_of_eq_two_ctrl witnessMultiObs.stateNet_in, hsum_s1]
      have h1 : witnessMultiObs.stateNet.isolationNxiX
          ((Equiv.refl witnessMultiObs.stateNet.HiddenIdx).symm p11)
          ⟨0, witnessMultiObs.stateNet_in.symm ▸ Nat.zero_lt_succ 1⟩ = 0 := rfl
      have h2 : witnessMultiObs.stateNet.isolationNxiX
          ((Equiv.refl witnessMultiObs.stateNet.HiddenIdx).symm p11)
          ⟨1, witnessMultiObs.stateNet_in.symm ▸ Nat.lt_succ_self 1⟩ = 0 := rfl
      have hs0 : witnessMultiObs.stateNet.isolationNxiS p11 p10 = 1 := rfl
      have hs1 : witnessMultiObs.stateNet.isolationNxiS p11 p11 = 0 := rfl
      rw [h1, h2, hs0, hs1]
      change 0 * _ + 0 * _ + (1 * s10 + 0 * s11) = _
      ring
    · rw [obsIsolationNξx_def, obsIsolationNξs_def]
      simp only [hC_one, Matrix.mul_one, Pi.add_apply, Matrix.fromBlocks_mulVec,
        Matrix.zero_mulVec, add_zero, zero_add, Sum.elim_inr]
      rw [reindexMatrix_mulVec]
      simp only [Matrix.mulVec, dotProduct]
      rw [fin_sum_of_eq_two_ctrl witnessMultiObs.distNet_in, hsum_s2]
      have h1 : witnessMultiObs.distNet.isolationNxiX
          ((Equiv.refl witnessMultiObs.distNet.HiddenIdx).symm p20)
          ⟨0, witnessMultiObs.distNet_in.symm ▸ Nat.zero_lt_succ 1⟩ = 1 := rfl
      have h2 : witnessMultiObs.distNet.isolationNxiX
          ((Equiv.refl witnessMultiObs.distNet.HiddenIdx).symm p20)
          ⟨1, witnessMultiObs.distNet_in.symm ▸ Nat.lt_succ_self 1⟩ = 0 := rfl
      have hs0 : witnessMultiObs.distNet.isolationNxiS p20 p20 = 0 := rfl
      have hs1 : witnessMultiObs.distNet.isolationNxiS p20 p21 = 0 := rfl
      rw [h1, h2, hs0, hs1]
      change 1 * η10 + 0 * η11 + (0 * s20 + 0 * s21) = _
      ring
    · rw [obsIsolationNξx_def, obsIsolationNξs_def]
      simp only [hC_one, Matrix.mul_one, Pi.add_apply, Matrix.fromBlocks_mulVec,
        Matrix.zero_mulVec, add_zero, zero_add, Sum.elim_inr]
      rw [reindexMatrix_mulVec]
      simp only [Matrix.mulVec, dotProduct]
      rw [fin_sum_of_eq_two_ctrl witnessMultiObs.distNet_in, hsum_s2]
      have h1 : witnessMultiObs.distNet.isolationNxiX
          ((Equiv.refl witnessMultiObs.distNet.HiddenIdx).symm p21)
          ⟨0, witnessMultiObs.distNet_in.symm ▸ Nat.zero_lt_succ 1⟩ = 0 := rfl
      have h2 : witnessMultiObs.distNet.isolationNxiX
          ((Equiv.refl witnessMultiObs.distNet.HiddenIdx).symm p21)
          ⟨1, witnessMultiObs.distNet_in.symm ▸ Nat.lt_succ_self 1⟩ = 0 := rfl
      have hs0 : witnessMultiObs.distNet.isolationNxiS p21 p20 = 1 := rfl
      have hs1 : witnessMultiObs.distNet.isolationNxiS p21 p21 = 0 := rfl
      rw [h1, h2, hs0, hs1]
      change 0 * _ + 0 * _ + (1 * s20 + 0 * s21) = _
      ring
  have hA_sym : dotProduct η (((errorStateMatrix witnessMultiObs)ᵀ * witnessMultiP +
      witnessMultiP * errorStateMatrix witnessMultiObs) *ᵥ η) =
      2 * dotProduct (errorStateMatrix witnessMultiObs *ᵥ η) (witnessMultiP *ᵥ η) := by
    rw [Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    have hp : dotProduct η (witnessMultiP *ᵥ (errorStateMatrix witnessMultiObs *ᵥ η)) =
        dotProduct (errorStateMatrix witnessMultiObs *ᵥ η) (witnessMultiP *ᵥ η) := by
      rw [Matrix.dotProduct_mulVec]
      nth_rw 1 [witnessMultiP_posDef.isHermitian.eq.symm]
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.vecMul_transpose, dotProduct_comm]
    rw [hp, two_mul]
  have hterm1 : dotProduct η (((errorStateMatrix witnessMultiObs)ᵀ * witnessMultiP +
      witnessMultiP * errorStateMatrix witnessMultiObs) *ᵥ η) =
      2 * ((-2 * η10 + η2) * (2 * η10 - η2) + (-2 * η11) * (2 * η11)) := by
    rw [hA_sym]
    simp only [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_one,
      hA_eval.1, hA_eval.2.1, hA_eval.2.2, hP_eval.1, hP_eval.2.1, hP_eval.2.2]
    dsimp only [η10, η11, η2]
    ring
  have hterm2 : dotProduct (obsIsolationNνx witnessMultiObs *ᵥ η +
      obsIsolationNνs witnessMultiObs *ᵥ s) (witnessMultiP *ᵥ η) =
      (2 * η10 + (1 / 2 : ℝ) * s11) * (2 * η10 - η2) + (2 * η11) * (2 * η11) +
        (η10 - (1 / 4 : ℝ) * s21) * (-η10 + 2 * η2) := by
    simp only [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_one,
      hNν_eval.1, hNν_eval.2.1, hNν_eval.2.2, hP_eval.1, hP_eval.2.1, hP_eval.2.2]
  have hterm3 : ∑ k : ObserverHiddenIdx witnessMultiObs,
      witnessMultiLam k * (((obsIsolationNξx witnessMultiObs *ᵥ η +
        obsIsolationNξs witnessMultiObs *ᵥ s) k - s k) * s k) =
      2 * ((η10 - s10) * s10) + 2 * ((s10 - s11) * s11) +
        (1 / 2 : ℝ) * ((η10 - s20) * s20) + (1 / 2 : ℝ) * ((s20 - s21) * s21) := by
    rw [Fintype.sum_sum_type, hsum_s1, hsum_s2]
    change witnessMultiLam (Sum.inl p10) * (((obsIsolationNξx witnessMultiObs *ᵥ η +
        obsIsolationNξs witnessMultiObs *ᵥ s) (Sum.inl p10) - s10) * s10) +
      witnessMultiLam (Sum.inl p11) * (((obsIsolationNξx witnessMultiObs *ᵥ η +
        obsIsolationNξs witnessMultiObs *ᵥ s) (Sum.inl p11) - s11) * s11) +
      (witnessMultiLam (Sum.inr p20) * (((obsIsolationNξx witnessMultiObs *ᵥ η +
        obsIsolationNξs witnessMultiObs *ᵥ s) (Sum.inr p20) - s20) * s20) +
      witnessMultiLam (Sum.inr p21) * (((obsIsolationNξx witnessMultiObs *ᵥ η +
        obsIsolationNξs witnessMultiObs *ᵥ s) (Sum.inr p21) - s21) * s21)) = _
    rw [hNξ_eval.1, hNξ_eval.2.1, hNξ_eval.2.2.1, hNξ_eval.2.2.2]
    simp only [witnessMultiLam]
    ring
  have hpoly :
      -(dotProduct η (((errorStateMatrix witnessMultiObs)ᵀ * witnessMultiP +
            witnessMultiP * errorStateMatrix witnessMultiObs) *ᵥ η) -
          2 * dotProduct (obsIsolationNνx witnessMultiObs *ᵥ η +
            obsIsolationNνs witnessMultiObs *ᵥ s) (witnessMultiP *ᵥ η) +
          2 * ∑ k : ObserverHiddenIdx witnessMultiObs,
            witnessMultiLam k * (((obsIsolationNξx witnessMultiObs *ᵥ η +
              obsIsolationNξs witnessMultiObs *ᵥ s) k - s k) * s k)) =
        16 * η11 ^ 2 +
        2 * (s10 - η10) ^ 2 +
        2 * (s10 - s11) ^ 2 +
        2 * (s11 + (1 / 4 : ℝ) * (2 * η10 - η2)) ^ 2 +
        (1 / 2 : ℝ) * (s20 - η10) ^ 2 +
        (1 / 2 : ℝ) * (s20 - s21) ^ 2 +
        (1 / 2 : ℝ) * (s21 + (1 / 2 : ℝ) * (η10 - 2 * η2)) ^ 2 +
        (11 / 8 : ℝ) * (η2 - (28 / 11 : ℝ) * η10) ^ 2 +
        (173 / 88 : ℝ) * η10 ^ 2 := by
    rw [hterm1, hterm2, hterm3]
    ring
  rw [hpoly]
  by_contra hle
  push Not at hle
  have hp : ∀ a b : ℝ, 0 < a → a * b ^ 2 ≤ 0 → b = 0 := fun a b ha h ↦
    sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right h ha) (sq_nonneg b))
  have t1 : 0 ≤ 16 * η11 ^ 2 := by positivity
  have t2 : 0 ≤ 2 * (s10 - η10) ^ 2 := by positivity
  have t3 : 0 ≤ 2 * (s10 - s11) ^ 2 := by positivity
  have t4 : 0 ≤ 2 * (s11 + (1 / 4 : ℝ) * (2 * η10 - η2)) ^ 2 := by positivity
  have t5 : 0 ≤ (1 / 2 : ℝ) * (s20 - η10) ^ 2 := by positivity
  have t6 : 0 ≤ (1 / 2 : ℝ) * (s20 - s21) ^ 2 := by positivity
  have t7 : 0 ≤ (1 / 2 : ℝ) * (s21 + (1 / 2 : ℝ) * (η10 - 2 * η2)) ^ 2 := by positivity
  have t8 : 0 ≤ (11 / 8 : ℝ) * (η2 - (28 / 11 : ℝ) * η10) ^ 2 := by positivity
  have t9 : 0 ≤ (173 / 88 : ℝ) * η10 ^ 2 := by positivity
  have hη10 : η10 = 0 := hp (173 / 88) η10 (by norm_num) (by linarith)
  have hη11 : η11 = 0 := hp 16 η11 (by norm_num) (by linarith)
  have hη2 : η2 = 0 := by
    have := hp (11 / 8) (η2 - (28 / 11 : ℝ) * η10) (by norm_num) (by linarith); linarith
  have hs10 : s10 = 0 := by
    have := hp 2 (s10 - η10) (by norm_num) (by linarith); linarith
  have hs11 : s11 = 0 := by
    have := hp 2 (s11 + (1 / 4 : ℝ) * (2 * η10 - η2)) (by norm_num) (by linarith); linarith
  have hs20 : s20 = 0 := by
    have := hp (1 / 2) (s20 - η10) (by norm_num) (by linarith); linarith
  have hs21 : s21 = 0 := by
    have := hp (1 / 2) (s21 + (1 / 2 : ℝ) * (η10 - 2 * η2)) (by norm_num) (by linarith); linarith
  rcases hne with h | h | h | h | h | h | h <;> exact h ‹_›

/-- Non-degenerate 2-state uncertain Lur'e closed-loop system (`n_ζ = 2, n_q = 1, n_v = 1, n_r = 2`)
for robust RNN controller LMI verification. -/
noncomputable def witnessUncertainLure : UncertainLureSystem 2 1 1 2 where
  calA := !![1 / 4, 0; 0, 1 / 4]
  calB1 := !![1 / 4; 0]
  calB2 := !![1 / 4; 0]
  calC1 := !![1 / 4, 0]
  calD1 := !![1 / 4]
  calD2 := !![0]
  calC2 := !![1 / 2, 0; 0, 0]
  calD3 := !![0; 1]
  calD4 := !![0; 0]

/-- Positive-definite closed-loop Lyapunov matrix `P = diag(4, 2)` for `witnessUncertainLure`. -/
def witnessCtrlP : Matrix (Fin 2) (Fin 2) ℝ := !![4, 0; 0, 2]

/-- Inverse Lyapunov matrix `Q_1 = diag(1/4, 1/2)` satisfying `Q_1 P = I`. -/
noncomputable def witnessCtrlQ1 : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 4, 0; 0, 1 / 2]

/-- Sector multiplier `Λ = [1]` for `witnessUncertainLure`. -/
def witnessCtrlLam : Matrix (Fin 1) (Fin 1) ℝ := !![1]

/-- IQC multiplier `M = diag(1, -1)` encoding the `ℓ_2`-gain uncertainty bound
`q_k^2 ≤ (1/4) ζ_{k,0}^2`. -/
def witnessCtrlM : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

theorem witnessCtrlP_isHermitian : witnessCtrlP.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [witnessCtrlP]

theorem witnessCtrlQ1P : witnessCtrlQ1 * witnessCtrlP = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [witnessCtrlQ1, witnessCtrlP]

theorem witnessCtrlLam_isHermitian : witnessCtrlLam.IsHermitian := by
  ext i j
  fin_cases i; fin_cases j; simp [witnessCtrlLam]

theorem witnessCtrlQ2Lam : (1 : Matrix (Fin 1) (Fin 1) ℝ) * witnessCtrlLam = 1 := by
  ext i j
  fin_cases i; fin_cases j; simp [witnessCtrlLam]

private lemma witnessCtrlP_conj :
    witnessCtrlPᵀ * witnessCtrlQ1 * witnessCtrlP = witnessCtrlP := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [witnessCtrlP, witnessCtrlQ1, Matrix.mul_apply, Fin.sum_univ_two]

private lemma witnessCtrlLam_conj :
    witnessCtrlLamᵀ * (1 : Matrix (Fin 1) (Fin 1) ℝ) * witnessCtrlLam = witnessCtrlLam := by
  ext i j
  fin_cases i; fin_cases j; simp [witnessCtrlLam, Matrix.mul_apply]

/-- `witnessUncertainLure` strictly satisfies the robust controller LMI `rnnRobustLMI ⪰ O` with
decay rate `ρ = 1/2`. -/
theorem witnessUncertainLure_lmi_psd :
    ∀ Y : ((Fin 2 ⊕ Fin 1) ⊕ Fin 1) ⊕ (Fin 2 ⊕ Fin 1) → ℝ,
      0 ≤ dotProduct Y (rnnRobustLMI witnessUncertainLure (1 / 2) witnessCtrlP witnessCtrlQ1
        witnessCtrlLam 1 witnessCtrlM *ᵥ Y) := by
  intro Y
  let ζ : Fin 2 → ℝ := fun i ↦ Y (Sum.inl (Sum.inl (Sum.inl i)))
  let q : Fin 1 → ℝ := fun i ↦ Y (Sum.inl (Sum.inl (Sum.inr i)))
  let z : Fin 1 → ℝ := fun i ↦ Y (Sum.inl (Sum.inr i))
  let w : Fin 2 → ℝ := fun i ↦ Y (Sum.inr (Sum.inl i))
  let wv : Fin 1 → ℝ := fun i ↦ Y (Sum.inr (Sum.inr i))
  let X := Sum.elim (Sum.elim ζ q) z
  let W := Sum.elim w wv
  have hY : Y = Sum.elim X W := by
    ext a
    rcases a with ((i | i) | i) | (i | i) <;> rfl
  rw [hY]
  have hQuad1 : dotProduct X
      (((rnnRobustLMI_R witnessUncertainLure)ᵀ *
        rnnRobustLMI_Gamma 2 1 2 (1 / 2) witnessCtrlP witnessCtrlQ1 witnessCtrlLam 1
          witnessCtrlM *
        rnnRobustLMI_R witnessUncertainLure) *ᵥ X) =
      (1 / 4 : ℝ) * (4 * ζ 0 ^ 2 + 2 * ζ 1 ^ 2) + z 0 ^ 2 -
        (((1 / 2 : ℝ) * ζ 0) ^ 2 - q 0 ^ 2) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec, rnnRobustLMI_R_mulVec]
    simp only [rnnRobustLMI_Gamma_def, witnessCtrlP_conj, witnessCtrlLam_conj,
      Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, zero_add, Matrix.neg_mulVec,
      Matrix.smul_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
    rw [dotProduct_sum_elim_witness, dotProduct_sum_elim_witness, dotProduct_neg, dotProduct_smul,
      smul_eq_mul]
    simp [witnessUncertainLure, witnessCtrlP, witnessCtrlLam, witnessCtrlM, dotProduct,
      Matrix.mulVec, Fin.sum_univ_two]
    ring
  have hQuad2 : dotProduct W (rnnRobustLMI_Sigma witnessUncertainLure *ᵥ X) =
      w 0 * ((1 / 4 : ℝ) * ζ 0 + (1 / 4 : ℝ) * q 0 + (1 / 4 : ℝ) * z 0) +
        w 1 * ((1 / 4 : ℝ) * ζ 1) +
        wv 0 * ((1 / 4 : ℝ) * ζ 0 + (1 / 4 : ℝ) * q 0) := by
    rw [rnnRobustLMI_Sigma_mulVec, dotProduct_sum_elim_witness]
    simp [witnessUncertainLure, dotProduct, Fin.sum_univ_two]
  have hQuad3 : dotProduct X ((rnnRobustLMI_Sigma witnessUncertainLure)ᵀ *ᵥ W) =
      dotProduct W (rnnRobustLMI_Sigma witnessUncertainLure *ᵥ X) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  have hQuad4 : dotProduct W (Matrix.fromBlocks witnessCtrlQ1 0 0 1 *ᵥ W) =
      (1 / 4 : ℝ) * w 0 ^ 2 + (1 / 2 : ℝ) * w 1 ^ 2 + wv 0 ^ 2 := by
    simp only [W, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, zero_add,
      Sum.elim_comp_inl, Sum.elim_comp_inr]
    rw [dotProduct_sum_elim_witness]
    simp [witnessCtrlQ1, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    ring
  have hLMI : rnnRobustLMI witnessUncertainLure (1 / 2) witnessCtrlP witnessCtrlQ1
      witnessCtrlLam 1 witnessCtrlM *ᵥ Sum.elim X W =
      Sum.elim
        (((rnnRobustLMI_R witnessUncertainLure)ᵀ *
          rnnRobustLMI_Gamma 2 1 2 (1 / 2) witnessCtrlP witnessCtrlQ1 witnessCtrlLam 1
            witnessCtrlM *
          rnnRobustLMI_R witnessUncertainLure) *ᵥ X +
          (rnnRobustLMI_Sigma witnessUncertainLure)ᵀ *ᵥ W)
        (rnnRobustLMI_Sigma witnessUncertainLure *ᵥ X +
          Matrix.fromBlocks witnessCtrlQ1 0 0 1 *ᵥ W) := by
    rw [rnnRobustLMI_def, Matrix.fromBlocks_mulVec]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
  have hExpand : dotProduct (Sum.elim X W)
      (rnnRobustLMI witnessUncertainLure (1 / 2) witnessCtrlP witnessCtrlQ1
        witnessCtrlLam 1 witnessCtrlM *ᵥ Sum.elim X W) =
      (1 / 4 : ℝ) * (w 0 + ζ 0 + q 0 + z 0) ^ 2 +
      (1 / 2 : ℝ) * (w 1 + (1 / 2 : ℝ) * ζ 1) ^ 2 +
      (wv 0 + (1 / 4 : ℝ) * (ζ 0 + q 0)) ^ 2 +
      (3 / 8 : ℝ) * ζ 1 ^ 2 +
      (3 / 4 : ℝ) * (z 0 - (1 / 3 : ℝ) * (ζ 0 + q 0)) ^ 2 +
      (17 / 48 : ℝ) * (ζ 0 - (19 / 17 : ℝ) * q 0) ^ 2 +
      (11 / 68 : ℝ) * q 0 ^ 2 := by
    rw [hLMI, dotProduct_sum_elim_witness, dotProduct_add, dotProduct_add,
      hQuad1, hQuad3, hQuad2, hQuad4]
    ring
  rw [hExpand]
  positivity

private lemma witness_sample_lyapunov_lt :
    let ηs : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
      (EuclideanSpace.equiv (Fin 1 ⊕ Fin 1) ℝ).symm (Sum.elim (fun _ ↦ 2) (fun _ ↦ 0))
    lyapunovUpperBound (errorStateMatrix remark3Obs) remark3P
      (observerNonlinearity remark3Obs) (1 / 10) remark3Obs.eps (1 / 2) ηs ≤ -(1 / 2) := by
  intro ηs
  rw [lyapunovUpperBound_eq_of_isHermitian (errorStateMatrix remark3Obs)
    remark3P_posDef.isHermitian (observerNonlinearity remark3Obs) (1 / 10) remark3Obs.eps
    (1 / 2) ηs]
  have hη1 : ηs.ofLp (Sum.inl 0) = 2 := rfl
  have hη2 : ηs.ofLp (Sum.inr 0) = 0 := rfl
  have hquad : ⟪ηs, (Matrix.toEuclideanCLM (n := Fin 1 ⊕ Fin 1) (𝕜 := ℝ)
      ((errorStateMatrix remark3Obs)ᵀ * remark3P + remark3P * errorStateMatrix remark3Obs +
        (1 / 10 : ℝ) • remark3P)) ηs⟫_ℝ = -(156 / 5 : ℝ) := by
    rw [remark3_quad_eval, hη1, hη2]
    norm_num
  have htanh_gt : (1 / 2 : ℝ) < Real.tanh 2 := by
    rw [Real.tanh_eq_sinh_div_cosh, lt_div_iff₀ (Real.cosh_pos 2), Real.sinh_eq, Real.cosh_eq]
    have hexp2 : (7 : ℝ) < Real.exp 2 := by
      have h1 : (65 / 24 : ℝ) ≤ Real.exp 1 := by
        have h := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) zero_le_one 5
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          Nat.factorial] at h
        linarith
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      have h3 : (7 : ℝ) < (65 / 24 : ℝ) * (65 / 24 : ℝ) := by norm_num
      nlinarith
    have hexp_neg2 : Real.exp (-2) < 1 / 7 := by
      rw [Real.exp_neg, one_div]
      exact (inv_lt_inv₀ (by positivity) (by norm_num)).mpr hexp2
    linarith
  obtain ⟨hν1_raw, hν2_raw⟩ := remark3_observerNonlinearity_eval ηs
  have hν1 : (observerNonlinearity remark3Obs ηs).ofLp (Sum.inl 0) = Real.tanh 2 + 4 := by
    rw [hν1_raw, hη1]
    ring
  have hν2 : (observerNonlinearity remark3Obs ηs).ofLp (Sum.inr 0) =
      -(1 / 4 : ℝ) * Real.tanh 2 + 2 := by
    rw [hν2_raw, hη1]
  obtain ⟨hP1, hP2⟩ := remark3P_mulVec_eval ηs.ofLp
  have hPη1 : ((Matrix.toEuclideanCLM (n := Fin 1 ⊕ Fin 1) (𝕜 := ℝ) remark3P) ηs).ofLp
      (Sum.inl 0) = 4 := by
    change (remark3P *ᵥ ηs.ofLp) (Sum.inl 0) = 4
    rw [hP1, hη1, hη2]
    norm_num
  have hPη2 : ((Matrix.toEuclideanCLM (n := Fin 1 ⊕ Fin 1) (𝕜 := ℝ) remark3P) ηs).ofLp
      (Sum.inr 0) = -2 := by
    change (remark3P *ᵥ ηs.ofLp) (Sum.inr 0) = -2
    rw [hP2, hη1, hη2]
    norm_num
  have hnonlin : (31 / 4 : ℝ) < 2 * ⟪observerNonlinearity remark3Obs ηs,
      (Matrix.toEuclideanCLM (n := Fin 1 ⊕ Fin 1) (𝕜 := ℝ) remark3P) ηs⟫_ℝ := by
    have hinner_eq : ⟪observerNonlinearity remark3Obs ηs,
        (Matrix.toEuclideanCLM (n := Fin 1 ⊕ Fin 1) (𝕜 := ℝ) remark3P) ηs⟫_ℝ =
        4 * (Real.tanh 2 + 4) - 2 * (-(1 / 4 : ℝ) * Real.tanh 2 + 2) := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        hν1, hν2, hPη1, hPη2]
      ring
    rw [hinner_eq]
    linarith
  have hPη : ‖(Matrix.toEuclideanCLM (n := Fin 1 ⊕ Fin 1) (𝕜 := ℝ) remark3P) ηs‖ ≤ 6 := by
    have hsq : ‖(Matrix.toEuclideanCLM (n := Fin 1 ⊕ Fin 1) (𝕜 := ℝ) remark3P) ηs‖ ^ 2 ≤
        (6 : ℝ) ^ 2 := by
      rw [remark3_Pη_norm_eval, hη1, hη2]
      norm_num
    have hle := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by norm_num)] at hle
  have heps1 : remark3Obs.eps = 1 := rfl
  rw [hquad, heps1]
  linarith

private lemma witness_local_exp_decay_Icc :
    let ηs : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
      (EuclideanSpace.equiv (Fin 1 ⊕ Fin 1) ℝ).symm (Sum.elim (fun _ ↦ 2) (fun _ ↦ 0))
    let r_s := localStabilityRadius
      (radiusLinearCoeff (errorStateMatrix remark3Obs) remark3P
        (observerNonlinearity remark3Obs) (1 / 10) remark3Obs.eps (1 / 2)
        ((remark3Obs.stateNet.evalLipschitz 1 + remark3Obs.distNet.evalLipschitz 1) *
          ‖remark3Obs.plant.C‖₊ : NNReal) ηs)
      (radiusQuadCoeff (errorStateMatrix remark3Obs) remark3P (1 / 10)
        ((remark3Obs.stateNet.evalLipschitz 1 + remark3Obs.distNet.evalLipschitz 1) *
          ‖remark3Obs.plant.C‖₊ : NNReal))
      (lyapunovUpperBound (errorStateMatrix remark3Obs) remark3P
        (observerNonlinearity remark3Obs) (1 / 10) remark3Obs.eps (1 / 2) ηs)
    ∃ (δ : ℝ) (η w : ℝ → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)),
      0 < δ ∧ η 0 = ηs ∧ η 0 ≠ 0 ∧ η 0 ≠ η δ ∧
      (∀ τ ∈ Icc 0 δ, η τ ∈ Metric.closedBall ηs r_s ∩ Metric.closedBall 0 3 ∧
        HasDerivAt η ((EuclideanSpace.equiv (Fin 1 ⊕ Fin 1) ℝ).symm
          (errorStateMatrix remark3Obs *ᵥ (η τ).ofLp) -
          observerNonlinearity remark3Obs (η τ) + remark3Obs.eps • w τ) τ ∧
        ‖w τ‖ ≤ (1 / 2 : ℝ)) ∧
      (∃ dV : ℝ, HasDerivAt (fun t ↦ quadLyapunov remark3P (η t)) dV 0 ∧
        dV ≤ -(1 / 10) * quadLyapunov remark3P (η 0)) ∧
      ∀ t ∈ Icc 0 δ,
        quadLyapunov remark3P (η t) ≤ quadLyapunov remark3P (η 0) * Real.exp (-(1 / 10) * t) := by
  intro ηs r_s
  let Lν : ℝ := ((remark3Obs.stateNet.evalLipschitz 1 + remark3Obs.distNet.evalLipschitz 1) *
    ‖remark3Obs.plant.C‖₊ : NNReal)
  have hFV_lt : lyapunovUpperBound (errorStateMatrix remark3Obs) remark3P
      (observerNonlinearity remark3Obs) (1 / 10) remark3Obs.eps (1 / 2) ηs < 0 :=
    lt_of_le_of_lt witness_sample_lyapunov_lt (by norm_num)
  have heps : (0 : ℝ) ≤ remark3Obs.eps := by change (0 : ℝ) ≤ 1; norm_num
  have hr_pos : 0 < r_s := localStabilityRadius_pos
    (radiusLinearCoeff_nonneg _ _ _ _ heps (by norm_num) (NNReal.coe_nonneg _) ηs)
    (radiusQuadCoeff_nonneg _ _ _ (NNReal.coe_nonneg _)) hFV_lt
  let f : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) := fun z ↦
    (EuclideanSpace.equiv (Fin 1 ⊕ Fin 1) ℝ).symm (errorStateMatrix remark3Obs *ᵥ z.ofLp) -
      observerNonlinearity remark3Obs z
  let v0 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) := f ηs
  have hv0_ne : v0 ≠ 0 := by
    intro h0
    have hcoord := congrArg (fun u : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ u.ofLp (Sum.inl 0)) h0
    simp only [PiLp.zero_apply] at hcoord
    have hA0 : (errorStateMatrix remark3Obs *ᵥ ηs.ofLp) (Sum.inl 0) = -4 := by
      have h00 : errorStateMatrix remark3Obs (Sum.inl 0) (Sum.inl 0) = (1 : ℝ) • (-2 : ℝ) := rfl
      have h01 : errorStateMatrix remark3Obs (Sum.inl 0) (Sum.inr 0) = 1 := rfl
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, h00, h01]
      have h1 : ηs.ofLp (Sum.inl 0) = 2 := rfl
      have h2 : ηs.ofLp (Sum.inr 0) = 0 := rfl
      rw [h1, h2]
      norm_num
    have hν0 := (remark3_observerNonlinearity_eval ηs).1
    have hηs0 : ηs.ofLp (Sum.inl 0) = 2 := rfl
    have htanh0 : 0 ≤ Real.tanh 2 := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_nonneg (Real.sinh_nonneg_iff.mpr (by norm_num)) (Real.cosh_pos 2).le
    have hf0 : v0.ofLp (Sum.inl 0) = -4 - (Real.tanh 2 + 4) := by
      change (errorStateMatrix remark3Obs *ᵥ ηs.ofLp) (Sum.inl 0) -
        (observerNonlinearity remark3Obs ηs).ofLp (Sum.inl 0) = _
      rw [hA0, hν0, hηs0]; ring_nf
    rw [hf0] at hcoord; linarith
  let η : ℝ → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) := fun τ ↦ ηs + τ • v0
  let w : ℝ → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) := fun τ ↦ v0 - f (η τ)
  have hη_cont : Continuous η := continuous_const.add (continuous_id.smul continuous_const)
  have hf_eq : f = fun z ↦ (Matrix.toEuclideanCLM (n := Fin 1 ⊕ Fin 1) (𝕜 := ℝ)
      (errorStateMatrix remark3Obs)) z - observerNonlinearity remark3Obs z := by
    ext z i; simp [f, Matrix.toEuclideanCLM_apply, Matrix.ofLp_toLpLin, Matrix.toLin'_apply]
  have hf_cont : Continuous f := by
    rw [hf_eq]
    have hlin : Continuous (Matrix.toEuclideanCLM (n := Fin 1 ⊕ Fin 1) (𝕜 := ℝ)
        (errorStateMatrix remark3Obs)) :=
      (Matrix.toEuclideanCLM (n := Fin 1 ⊕ Fin 1) (𝕜 := ℝ)
        (errorStateMatrix remark3Obs)).continuous
    have hnl : Continuous (observerNonlinearity remark3Obs) :=
      (lipschitzWith_observerNonlinearity remark3Obs lipschitzWith_tanh
        lipschitzWith_tanh).continuous
    exact hlin.sub hnl
  have hw_cont : Continuous w := continuous_const.sub (hf_cont.comp hη_cont)
  have hη0 : η 0 = ηs := by simp [η]
  have hw0 : w 0 = 0 := by simp [w, hη0, v0]
  obtain ⟨δ1, hδ1_pos, hδ1⟩ :=
    Metric.continuousAt_iff.mp hη_cont.continuousAt (min r_s 1) (lt_min hr_pos zero_lt_one)
  obtain ⟨δ2, hδ2_pos, hδ2⟩ := Metric.continuousAt_iff.mp hw_cont.continuousAt (1 / 2) (by norm_num)
  let δ : ℝ := min δ1 δ2 / 2
  have hδ_pos : 0 < δ := half_pos (lt_min hδ1_pos hδ2_pos)
  have hηs_norm : ‖ηs‖ = 2 := by
    have hsq : ‖ηs‖ ^ 2 = 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]; simp [ηs]
    nlinarith [norm_nonneg ηs]
  have hmem : ∀ τ ∈ Icc 0 δ, η τ ∈ Metric.closedBall ηs r_s ∩ Metric.closedBall 0 3 := fun τ hτ ↦ by
    have hτ1 : dist τ 0 < δ1 := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hτ.1]
      exact hτ.2.trans_lt ((half_lt_self (lt_min hδ1_pos hδ2_pos)).trans_le (min_le_left _ _))
    have hd := hδ1 hτ1; rw [hη0] at hd
    refine ⟨(hd.trans_le (min_le_left _ _)).le, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hd1 : ‖η τ - ηs‖ < 1 := (dist_eq_norm (η τ) ηs) ▸ (hd.trans_le (min_le_right _ _))
    calc ‖η τ‖ = ‖(η τ - ηs) + ηs‖ := by rw [sub_add_cancel]
      _ ≤ ‖η τ - ηs‖ + ‖ηs‖ := norm_add_le _ _
      _ ≤ 3 := by linarith
  have hode : ∀ τ ∈ Icc 0 δ, HasDerivAt η (f (η τ) + remark3Obs.eps • w τ) τ := fun τ _ ↦ by
    have heq : f (η τ) + remark3Obs.eps • w τ = v0 := by
      have heps1 : remark3Obs.eps = 1 := rfl; rw [heps1, one_smul]; dsimp only [w]; abel
    rw [heq]; simpa [η] using ((hasDerivAt_id τ).smul_const v0).const_add ηs
  have hw_bd : ∀ τ ∈ Icc 0 δ, ‖w τ‖ ≤ (1 / 2 : ℝ) := fun τ hτ ↦ by
    have hτ2 : dist τ 0 < δ2 := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hτ.1]
      exact hτ.2.trans_lt ((half_lt_self (lt_min hδ1_pos hδ2_pos)).trans_le (min_le_right _ _))
    have hd := hδ2 hτ2; rw [hw0, dist_zero_right] at hd; exact hd.le
  have hLip : ∀ η₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) 3,
      ∀ η₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) 3,
      ‖observerNonlinearity remark3Obs η₁ - observerNonlinearity remark3Obs η₂‖ ≤
        Lν * ‖η₁ - η₂‖ := fun η₁ _ η₂ _ ↦
    (lipschitzWith_observerNonlinearity remark3Obs lipschitzWith_tanh
      lipschitzWith_tanh).norm_sub_le η₁ η₂
  have hηs_mem : ηs ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) 3 := by
    rw [Metric.mem_closedBall, dist_zero_right, hηs_norm]; norm_num
  refine ⟨δ, η, w, hδ_pos, hη0, ?_, ?_, fun τ hτ ↦ ⟨hmem τ hτ, hode τ hτ, hw_bd τ hτ⟩, ?_, ?_⟩
  · rw [hη0]; intro h0
    have := congrArg (fun u : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ u.ofLp (Sum.inl 0)) h0
    simp [ηs] at this
  · intro heq
    have hdiff : η δ - η 0 = 0 := by rw [heq, sub_self]
    have hsmul : η δ - η 0 = δ • v0 := by simp [η]
    rw [hsmul] at hdiff; exact (smul_ne_zero hδ_pos.ne' hv0_ne) hdiff
  · exact lyapunov_deriv_le_neg_mul_on_closedBall (errorStateMatrix remark3Obs)
      remark3P_posDef.isHermitian (observerNonlinearity remark3Obs) (ρ := 1 / 10)
      (ε := remark3Obs.eps) (Mw := 1 / 2) (Lν := Lν) heps (by norm_num) (NNReal.coe_nonneg _)
      hLip hηs_mem hFV_lt (hmem 0 ⟨le_rfl, hδ_pos.le⟩) (hode 0 ⟨le_rfl, hδ_pos.le⟩)
      (hw_bd 0 ⟨le_rfl, hδ_pos.le⟩)
  · intro t ht
    simpa only [sub_zero] using quadLyapunov_exp_decay_Icc_on_closedBall
      (errorStateMatrix remark3Obs) remark3P_posDef.isHermitian (observerNonlinearity remark3Obs)
      (ρ := 1 / 10) (ε := remark3Obs.eps) (Mw := 1 / 2) (Lν := Lν) heps (by norm_num)
      (NNReal.coe_nonneg _) hLip hηs_mem hFV_lt hmem hode hw_bd ht

/-- **Intended-domain joint witness theorem**: simultaneously exhibits
1. A non-degenerate `Real.tanh` neural observer (`remark3Obs`) with `P.PosDef`,
   `(-observerLmiMatrix obs P lam).PosDef`, a nonzero error sample `η_s` where
   `F_V(η_s, θ) ≤ -1/2 < 0` with strictly positive local stability radius `r_s > 0`, and a
   non-trivial trajectory staying inside `closedBall η_s r_s ∩ closedBall 0 3` with
   `V̇ ≤ -(1/10) V` and `V(η(t)) ≤ V(η(0)) exp(-t/10)`;
2. A non-degenerate 3-state, 2-hidden-layer (`L = 2`) `Real.tanh` observer (`witnessMultiObs`)
   with non-diagonal `3 × 3` Lyapunov matrix `witnessMultiP.PosDef` and strict LMI feasibility;
3. A non-degenerate 3-state closed-loop plant–RNN interconnection (`witnessPlant`,
   `witnessController`, `loopTransformSystem`) whose coupled dynamics match
   `loopTransformRNNController_eq` and `loopTransformSystem_eval_eq`;
4. A non-degenerate 2-state uncertain Lur'e closed-loop system (`witnessUncertainLure`) satisfying
   the robust controller LMI `rnnRobustLMI ⪰ O` with exponential decay rate `ρ = 1/2`; and
5. Non-vacuous `T ≥ 1` probabilistic coverage witnesses on both `closedBall 0 1` (uniform ball
   measure) and `compactAnnulus (Fin 1 ⊕ Fin 1) 1 2` (Stage I Lyapunov coverage with `0 ∉ X`). -/
theorem intendedDomain_observer_and_controller_witness :
    (∃ (P : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)
        (lam : ObserverHiddenIdx remark3Obs → ℝ)
        (ηs : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)),
      P.PosDef ∧
      (∀ k, 0 < lam k) ∧
      (-observerLmiMatrix remark3Obs P lam).PosDef ∧
      lyapunovUpperBound (errorStateMatrix remark3Obs) P
        (observerNonlinearity remark3Obs) (1 / 10) remark3Obs.eps (1 / 2) ηs ≤ -(1 / 2) ∧
      0 < localStabilityRadius
        (radiusLinearCoeff (errorStateMatrix remark3Obs) P
          (observerNonlinearity remark3Obs) (1 / 10) remark3Obs.eps (1 / 2)
          ((remark3Obs.stateNet.evalLipschitz 1 + remark3Obs.distNet.evalLipschitz 1) *
            ‖remark3Obs.plant.C‖₊ : NNReal) ηs)
        (radiusQuadCoeff (errorStateMatrix remark3Obs) P (1 / 10)
          ((remark3Obs.stateNet.evalLipschitz 1 + remark3Obs.distNet.evalLipschitz 1) *
            ‖remark3Obs.plant.C‖₊ : NNReal))
        (lyapunovUpperBound (errorStateMatrix remark3Obs) P
          (observerNonlinearity remark3Obs) (1 / 10) remark3Obs.eps (1 / 2) ηs)) ∧
    (let ηs : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
        (EuclideanSpace.equiv (Fin 1 ⊕ Fin 1) ℝ).symm (Sum.elim (fun _ ↦ 2) (fun _ ↦ 0))
      let r_s := localStabilityRadius
        (radiusLinearCoeff (errorStateMatrix remark3Obs) remark3P
          (observerNonlinearity remark3Obs) (1 / 10) remark3Obs.eps (1 / 2)
          ((remark3Obs.stateNet.evalLipschitz 1 + remark3Obs.distNet.evalLipschitz 1) *
            ‖remark3Obs.plant.C‖₊ : NNReal) ηs)
        (radiusQuadCoeff (errorStateMatrix remark3Obs) remark3P (1 / 10)
          ((remark3Obs.stateNet.evalLipschitz 1 + remark3Obs.distNet.evalLipschitz 1) *
            ‖remark3Obs.plant.C‖₊ : NNReal))
        (lyapunovUpperBound (errorStateMatrix remark3Obs) remark3P
          (observerNonlinearity remark3Obs) (1 / 10) remark3Obs.eps (1 / 2) ηs)
      ∃ (δ : ℝ) (η w : ℝ → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)),
        0 < δ ∧ η 0 = ηs ∧ η 0 ≠ 0 ∧ η 0 ≠ η δ ∧
        (∀ τ ∈ Icc 0 δ, η τ ∈ Metric.closedBall ηs r_s ∩ Metric.closedBall 0 3 ∧
          HasDerivAt η ((EuclideanSpace.equiv (Fin 1 ⊕ Fin 1) ℝ).symm
            (errorStateMatrix remark3Obs *ᵥ (η τ).ofLp) -
            observerNonlinearity remark3Obs (η τ) + remark3Obs.eps • w τ) τ ∧
          ‖w τ‖ ≤ (1 / 2 : ℝ)) ∧
        (∃ dV : ℝ, HasDerivAt (fun t ↦ quadLyapunov remark3P (η t)) dV 0 ∧
          dV ≤ -(1 / 10) * quadLyapunov remark3P (η 0)) ∧
        ∀ t ∈ Icc 0 δ,
          quadLyapunov remark3P (η t) ≤ quadLyapunov remark3P (η 0) * Real.exp (-(1 / 10) * t)) ∧
    (witnessMultiP.PosDef ∧
      (∀ k, 0 < witnessMultiLam k) ∧
      (-observerLmiMatrix witnessMultiObs witnessMultiP witnessMultiLam).PosDef) ∧
    (∀ (x : Fin 2 → ℝ) (ξ : Fin 1 → ℝ),
      let sys := loopTransformSystem witnessPlant witnessController (1 / 2)
      let ζ : Fin (2 + 1) → ℝ := fun k ↦ Sum.elim x ξ (finSumFinEquiv.symm k)
      (fun k ↦ Sum.elim (rnnPlantNext witnessPlant witnessController x ξ)
        (rnnHiddenNext witnessPlant witnessController x ξ) (finSumFinEquiv.symm k)) =
      sys.calA *ᵥ ζ + sys.calB *ᵥ (fun i ↦ sys.phiTilde ((sys.calC *ᵥ ζ) i))) ∧
    (∀ (ζ : ℕ → Fin 2 → ℝ) (q : ℕ → Fin 1 → ℝ) (z : ℕ → Fin 1 → ℝ),
      (∀ k, ζ (k + 1) = witnessUncertainLure.calA *ᵥ ζ k +
        witnessUncertainLure.calB1 *ᵥ q k + witnessUncertainLure.calB2 *ᵥ z k) →
      (∀ k, dotProduct (z k) (witnessCtrlLam *ᵥ z k) ≤
        dotProduct (witnessUncertainLure.calC1 *ᵥ ζ k +
          witnessUncertainLure.calD1 *ᵥ q k + witnessUncertainLure.calD2 *ᵥ z k)
          (witnessCtrlLam *ᵥ (witnessUncertainLure.calC1 *ᵥ ζ k +
            witnessUncertainLure.calD1 *ᵥ q k + witnessUncertainLure.calD2 *ᵥ z k))) →
      (∀ k, 0 ≤ dotProduct (witnessUncertainLure.calC2 *ᵥ ζ k +
        witnessUncertainLure.calD3 *ᵥ q k + witnessUncertainLure.calD4 *ᵥ z k)
          (witnessCtrlM *ᵥ (witnessUncertainLure.calC2 *ᵥ ζ k +
            witnessUncertainLure.calD3 *ᵥ q k + witnessUncertainLure.calD4 *ᵥ z k))) →
      ∀ k : ℕ, dotProduct (ζ k) (witnessCtrlP *ᵥ ζ k) ≤
        ((1 / 2 : ℝ) ^ 2) ^ k * dotProduct (ζ 0) (witnessCtrlP *ᵥ ζ 0)) ∧
    (let X : Set (EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) := Metric.closedBall 0 1
      let μ := TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) 1
      let prob : Measure (ℕ → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) := Measure.infinitePi (fun _ ↦ μ)
      ∃ (T N_cov : ℕ) (q : ℝ), 1 ≤ T ∧ 0 < N_cov ∧ 0 < q ∧ q < 1 ∧
        0 < 1 - (N_cov : ℝ) * (1 - q) ^ T ∧
        (1 / 2 : ℝ) ≤
          prob.real {ω | X ⊆ certifiedUnion X T (fun i ↦ ω i) (fun _ ↦ (1 / 2 : ℝ))}) ∧
    (let X : Set (EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) := compactAnnulus (Fin 1 ⊕ Fin 1) 1 2
      let μ := uniformAnnulusMeasure (Fin 1 ⊕ Fin 1) 1 2
      let prob : Measure (ℕ → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) := Measure.infinitePi (fun _ ↦ μ)
      let Aε := errorStateMatrix remark3Obs
      let ν := observerNonlinearity remark3Obs
      ∃ (r_min : ℝ) (N_cov : ℕ) (q : ℝ) (T : ℕ),
        0 < r_min ∧ 0 < N_cov ∧ 0 < q ∧ q < 1 ∧ 1 ≤ T ∧
        0 < 1 - (N_cov : ℝ) * (1 - q) ^ T ∧
        (1 / 2 : ℝ) ≤ prob.real {ω | X ⊆ certifiedUnion X T (fun i ↦ ω i) (fun _ ↦ r_min)} ∧
        (∀ z ∈ X, lyapunovUpperBound Aε remark3P ν (1 / 100) remark3Obs.eps 0 z ≤ -(1 / 25) ∧
          lyapunovUpperBound Aε remark3P ν (1 / 100) remark3Obs.eps 0 z ≤ 0) ∧
        (∀ i : ℕ, ∀ᵐ ω ∂prob, ω i ∈ X ∧
          lyapunovUpperBound Aε remark3P ν (1 / 100) remark3Obs.eps 0 (ω i) ≤ -(1 / 25))) := by
  let ηs : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
    (EuclideanSpace.equiv (Fin 1 ⊕ Fin 1) ℝ).symm (Sum.elim (fun _ ↦ 2) (fun _ ↦ 0))
  have hFV : lyapunovUpperBound (errorStateMatrix remark3Obs) remark3P
      (observerNonlinearity remark3Obs) (1 / 10) remark3Obs.eps (1 / 2) ηs ≤ -(1 / 2) :=
    witness_sample_lyapunov_lt
  have hFV_neg : lyapunovUpperBound (errorStateMatrix remark3Obs) remark3P
      (observerNonlinearity remark3Obs) (1 / 10) remark3Obs.eps (1 / 2) ηs < 0 := by
    linarith
  have hradius : 0 < localStabilityRadius
      (radiusLinearCoeff (errorStateMatrix remark3Obs) remark3P
        (observerNonlinearity remark3Obs) (1 / 10) remark3Obs.eps (1 / 2)
        ((remark3Obs.stateNet.evalLipschitz 1 + remark3Obs.distNet.evalLipschitz 1) *
          ‖remark3Obs.plant.C‖₊ : NNReal) ηs)
      (radiusQuadCoeff (errorStateMatrix remark3Obs) remark3P (1 / 10)
        ((remark3Obs.stateNet.evalLipschitz 1 + remark3Obs.distNet.evalLipschitz 1) *
          ‖remark3Obs.plant.C‖₊ : NNReal))
      (lyapunovUpperBound (errorStateMatrix remark3Obs) remark3P
        (observerNonlinearity remark3Obs) (1 / 10) remark3Obs.eps (1 / 2) ηs) :=
    localStabilityRadius_pos
      (radiusLinearCoeff_nonneg (errorStateMatrix remark3Obs) remark3P
        (observerNonlinearity remark3Obs) (1 / 10) (by change (0 : ℝ) ≤ 1; norm_num)
        (by norm_num) (NNReal.coe_nonneg _) ηs)
      (radiusQuadCoeff_nonneg (errorStateMatrix remark3Obs) remark3P (1 / 10)
        (NNReal.coe_nonneg _))
      hFV_neg
  refine ⟨⟨remark3P, remark3Lam, ηs, remark3P_posDef, remark3Lam_pos, remark3Lmi_posDef, hFV,
    hradius⟩,
    witness_local_exp_decay_Icc,
    ⟨witnessMultiP_posDef, witnessMultiLam_pos, witnessMultiLmi_posDef⟩,
    fun x ξ ↦ loopTransformSystem_eval_eq witnessPlant witnessController (1 / 2) x ξ,
    fun ζ q z hdyn hsec hiqc ↦ rnnRobustLMI_trajectory_exp_decay witnessUncertainLure (1 / 2)
      witnessCtrlP witnessCtrlLam witnessCtrlP_isHermitian witnessCtrlQ1P
      witnessCtrlLam_isHermitian witnessCtrlQ2Lam witnessUncertainLure_lmi_psd
      ζ q z hdyn hsec hiqc,
    prob_subset_certifiedUnion_uniformBall_witness (Fin 1 ⊕ Fin 1) zero_lt_one (by norm_num),
    stageOne_probabilistic_lyapunov_coverage_annulus_witness⟩

end IntendedDomainWitness

end Papers.arxiv_2609_30819
