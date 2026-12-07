module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Murari, Takashi Furuya,
   Carola-Bibiane Schönlieb, "Approximation theory for 1-Lipschitz ResNets", arXiv:2505.12003
   (v1), https://arxiv.org/abs/2505.12003. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_12003.FixedWidth

/-!
# Fixed-Width Universal Approximation at Width $d + 3$

Formalizes Proposition 4.1, Theorem 4.2, and Theorem 4.1 of Murari, Furuya, and Schönlieb,
*Approximation theory for 1-Lipschitz ResNets* (`arXiv:2505.12003v1`): exact realization of
finite maxima and minima of 1-Lipschitz affine forms inside the fixed-width ResNet class
$\widetilde{\mathcal{G}}_{d,\mathrm{ReLU},d+3}(\mathcal{X},\mathbb{R})$ of width $h = d + 3$
(Proposition 4.1), exact representation of every continuous piecewise affine 1-Lipschitz function
on $\mathbb{R}^d$ at width $d + 3$ (Theorem 4.2), and uniform universal approximation on
arbitrary compact subsets $\mathcal{X} \subset \mathbb{R}^d$ at width $d + 3$ (Theorem 4.1).

## Main declarations

- `maxAffine_mem_fixedWidthResNetSet`, `minAffine_mem_fixedWidthResNetSet`: exact realization of
  finite max/min of 1-Lipschitz affine forms in width $d + 3$ (Proposition 4.1).
- `mem_fixedWidthResNetSet_of_isPiecewiseAffine`: exact representation of continuous piecewise
  affine 1-Lipschitz functions in $\widetilde{\mathcal{G}}_{d,\mathrm{ReLU},d+3}(\mathbb{R}^d,
  \mathbb{R})$ (Theorem 4.2).
- `fixedWidthResNetSet_universalApprox`: universal approximation on compact sets at fixed width
  $h = d + 3$ (Theorem 4.1).

## Source correspondence

- `mainArxiv.tex` (`\label{sec:second}`, `arXiv:2505.12003v1`):
  - Proposition 4.1: `maxAffine_mem_fixedWidthResNetSet`,
    `minAffine_mem_fixedWidthResNetSet`.
  - Theorem 4.2: `mem_fixedWidthResNetSet_of_isPiecewiseAffine`.
  - Theorem 4.1: `fixedWidthResNetSet_universalApprox`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function Matrix Set TopologicalSpace Topology WithLp
open scoped Matrix.Norms.L2Operator NNReal

namespace Papers.arxiv_2505_12003

/-! ### Realization of Max/Min Affine Forms, Piecewise Affine Maps, and Theorem 4.1 -/

section FixedWidthRepresentationAndApproximation

private lemma l2_opNorm_finOne_le (M : Matrix (Fin 1) (Fin 1) ℝ) : ‖M‖ ≤ |M 0 0| := by
  have hM : M = Matrix.diagonal (fun _ : Fin 1 ↦ M 0 0) := by
    ext i j; fin_cases i; fin_cases j; simp
  rw [hM, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i ↦ by fin_cases i; simp

private lemma l2_opNorm_row_le {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) :
    ‖Matrix.of (fun (_ : Fin 1) (c : Fin d) ↦ a.ofLp c)‖ ≤ ‖a‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  calc
    ‖((WithLp.equiv 2 (Fin 1 → ℝ)).symm
        (Matrix.toEuclideanLin (Matrix.of (fun (_ : Fin 1) (c : Fin d) ↦ a.ofLp c)) x))‖ =
        |∑ c : Fin d, a.ofLp c * x.ofLp c| := by
      simp [EuclideanSpace.norm_eq, Matrix.mulVec, dotProduct, Real.sqrt_sq_eq_abs]
    _ = |inner ℝ a x| := by
      congr 1
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
      refine Finset.sum_congr rfl fun c _ ↦ mul_comm _ _
    _ ≤ ‖a‖ * ‖x‖ := abs_real_inner_le_norm a x

private lemma l2_opNorm_id_le (d : ℕ) : ‖(1 : Matrix (Fin d) (Fin d) ℝ)‖ ≤ 1 := by
  rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by norm_num

private lemma sum_fixedWidth_sigma {d : ℕ}
    (g : (Σ i : Fin 4, Fin (fixedWidthBlocks d i)) → ℝ) :
    (∑ p : Σ i : Fin 4, Fin (fixedWidthBlocks d i), g p) =
      g ⟨0, ⟨0, by simp⟩⟩ + g ⟨1, ⟨0, by simp⟩⟩ + g ⟨2, ⟨0, by simp⟩⟩ +
        ∑ j : Fin d, g ⟨3, j⟩ := by
  rw [Fintype.sum_sigma, Fin.sum_univ_four]
  have h0 : (∑ y : Fin (fixedWidthBlocks d 0), g ⟨0, y⟩) = g ⟨0, ⟨0, by simp⟩⟩ :=
    Finset.sum_eq_single ⟨0, by simp⟩
      (fun y _ hy ↦ absurd (Fin.ext (by have := y.isLt; simp at this; omega)) hy)
      (fun h ↦ absurd (Finset.mem_univ _) h)
  have h1 : (∑ y : Fin (fixedWidthBlocks d 1), g ⟨1, y⟩) = g ⟨1, ⟨0, by simp⟩⟩ :=
    Finset.sum_eq_single ⟨0, by simp⟩
      (fun y _ hy ↦ absurd (Fin.ext (by have := y.isLt; simp at this; omega)) hy)
      (fun h ↦ absurd (Finset.mem_univ _) h)
  have h2 : (∑ y : Fin (fixedWidthBlocks d 2), g ⟨2, y⟩) = g ⟨2, ⟨0, by simp⟩⟩ :=
    Finset.sum_eq_single ⟨0, by simp⟩
      (fun y _ hy ↦ absurd (Fin.ext (by have := y.isLt; simp at this; omega)) hy)
      (fun h ↦ absurd (Finset.mem_univ _) h)
  rw [h0, h1, h2]
  rfl

private lemma l1Norm_ofFixedWidthVec_single_le_one {d : ℕ} (idx₀ : Fin (d + 3)) :
    let v : EuclideanSpace ℝ (Σ i : Fin 4, Fin (fixedWidthBlocks d i)) :=
      ofFixedWidthVec (toLp 2 (Pi.single idx₀ 1))
    (∑ p : Σ i : Fin 4, Fin (fixedWidthBlocks d i), |v.ofLp p|) ≤ 1 := by
  intro v
  have hsum : (∑ p : Σ i : Fin 4, Fin (fixedWidthBlocks d i), |v.ofLp p|) =
      ∑ idx : Fin (d + 3), |(toFixedWidthVec v).ofLp idx| := by
    rw [← Equiv.sum_comp (fixedWidthEquiv d).symm (fun p ↦ |v.ofLp p|)]
    rfl
  rw [hsum, toFixedWidthVec_ofFixedWidthVec]
  rw [Finset.sum_eq_single idx₀]
  · simp
  · intro i _ hi; simp [hi]
  · intro h; exact absurd (Finset.mem_univ idx₀) h

private lemma inner_ofFixedWidthVec_single {d : ℕ} (idx₀ : Fin (d + 3))
    (z : EuclideanSpace ℝ (Fin (d + 3))) :
    inner ℝ (ofFixedWidthVec (toLp 2 (Pi.single idx₀ 1))) (ofFixedWidthVec z) = z.ofLp idx₀ := by
  let v := ofFixedWidthVec (toLp 2 (Pi.single idx₀ 1))
  have hsum : inner ℝ v (ofFixedWidthVec z) =
      ∑ idx : Fin (d + 3), (toFixedWidthVec v).ofLp idx * z.ofLp idx := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    rw [← Equiv.sum_comp (fixedWidthEquiv d).symm
      (fun p ↦ (ofFixedWidthVec z).ofLp p * v.ofLp p)]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    simp only [toFixedWidthVec_apply, ofFixedWidthVec_apply, Equiv.apply_symm_apply]
    ring
  rw [hsum]
  simp [v]

/-- Construct a block-constrained affine map on `ℝ^{1+1+1+d}` whose rows are:
- slot 0: either `x ↦ ⟪a₀, x⟫ + b₀` (from block 3) or copy of slot `idx₀ ∈ {0, 1, 2}`,
- slot 1: copy of slot `idx₁ ∈ {0, 1, 2}`,
- slot 2: either constant `c₂` or copy of slot `idx₂ ∈ {0, 1, 2}`,
- block 3: identity `x ↦ x`. -/
private noncomputable def makeFixedWidthSlotAffine {d : ℕ}
    (row0 : (EuclideanSpace ℝ (Fin d) × ℝ) ⊕ Fin 3)
    (hrow0 : match row0 with | Sum.inl (a₀, _) => ‖a₀‖ ≤ 1 | Sum.inr _ => True)
    (idx₁ : Fin 3) (row2 : ℝ ⊕ Fin 3) :
    {A : EuclideanSpace ℝ (Σ i : Fin 4, Fin (fixedWidthBlocks d i)) →
      EuclideanSpace ℝ (Σ i : Fin 4, Fin (fixedWidthBlocks d i)) //
      A ∈ BlockAffineConstrained (fixedWidthBlocks d) ∧
      ∀ (u : EuclideanSpace ℝ (Fin (d + 3))) (x : EuclideanSpace ℝ (Fin d)),
        (∀ j : Fin d, u.ofLp (Fin.addNat j 3) = x.ofLp j) →
        let w := toFixedWidthVec (A (ofFixedWidthVec u))
        w.ofLp ⟨0, by omega⟩ =
          (match row0 with
          | Sum.inl (a₀, b₀) => inner ℝ a₀ x + b₀
          | Sum.inr idx₀ => u.ofLp ⟨idx₀.1, by omega⟩) ∧
        w.ofLp ⟨1, by omega⟩ = u.ofLp ⟨idx₁.1, by omega⟩ ∧
        w.ofLp ⟨2, by omega⟩ =
          (match row2 with
          | Sum.inl c₂ => c₂
          | Sum.inr idx₂ => u.ofLp ⟨idx₂.1, by omega⟩) ∧
        ∀ j : Fin d, w.ofLp (Fin.addNat j 3) = x.ofLp j} := by
  let Ahat : Matrix (Σ i : Fin 4, Fin (fixedWidthBlocks d i))
      (Σ j : Fin 4, Fin (fixedWidthBlocks d j)) ℝ :=
    Matrix.of fun p q ↦
      if p.1 = 0 then
        if hq0 : q.1 = 0 then (if row0 = Sum.inr 0 then 1 else 0)
        else if hq1 : q.1 = 1 then (if row0 = Sum.inr 1 then 1 else 0)
        else if hq2 : q.1 = 2 then (if row0 = Sum.inr 2 then 1 else 0)
        else match row0 with
          | Sum.inl (a₀, _) => a₀.ofLp ⟨q.2.1, by
              have hq3 : q.1 = 3 := by ext; have := q.1.isLt; omega
              have hlen : fixedWidthBlocks d q.1 = d := by rw [hq3]; exact fixedWidthBlocks_three d
              exact Nat.lt_of_lt_of_eq q.2.isLt hlen⟩
          | Sum.inr _ => 0
      else if p.1 = 1 then
        if q.1 = 0 then (if idx₁ = 0 then 1 else 0)
        else if q.1 = 1 then (if idx₁ = 1 then 1 else 0)
        else if q.1 = 2 then (if idx₁ = 2 then 1 else 0)
        else 0
      else if p.1 = 2 then
        if q.1 = 0 then (if row2 = Sum.inr 0 then 1 else 0)
        else if q.1 = 1 then (if row2 = Sum.inr 1 then 1 else 0)
        else if q.1 = 2 then (if row2 = Sum.inr 2 then 1 else 0)
        else 0
      else
        if q.1 = 3 then (if p.2.1 = q.2.1 then 1 else 0) else 0
  let b0val : ℝ := match row0 with | Sum.inl (_, b₀) => b₀ | Sum.inr _ => 0
  let b2val : ℝ := match row2 with | Sum.inl c₂ => c₂ | Sum.inr _ => 0
  let ahat : EuclideanSpace ℝ (Σ i : Fin 4, Fin (fixedWidthBlocks d i)) :=
    ofFixedWidthVec (toLp 2 fun idx : Fin (d + 3) ↦
      if idx.1 = 0 then b0val else if idx.1 = 2 then b2val else 0)
  have hAhat : Ahat ∈ BlockLinearConstrained (fixedWidthBlocks d) := by
    intro i
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.sum_univ_four]
    · have h0 : ‖blockEntry (fixedWidthBlocks d) Ahat 0 0‖ ≤
          |if row0 = Sum.inr 0 then (1 : ℝ) else 0| :=
        (l2_opNorm_finOne_le _).trans
          (by change |Ahat ⟨0, ⟨0, by simp⟩⟩ ⟨0, ⟨0, by simp⟩⟩| ≤ _; simp [Ahat])
      have h1 : ‖blockEntry (fixedWidthBlocks d) Ahat 0 1‖ ≤
          |if row0 = Sum.inr 1 then (1 : ℝ) else 0| :=
        (l2_opNorm_finOne_le _).trans
          (by change |Ahat ⟨0, ⟨0, by simp⟩⟩ ⟨1, ⟨0, by simp⟩⟩| ≤ _; simp [Ahat])
      have h2 : ‖blockEntry (fixedWidthBlocks d) Ahat 0 2‖ ≤
          |if row0 = Sum.inr 2 then (1 : ℝ) else 0| :=
        (l2_opNorm_finOne_le _).trans
          (by change |Ahat ⟨0, ⟨0, by simp⟩⟩ ⟨2, ⟨0, by simp⟩⟩| ≤ _; simp [Ahat])
      cases row0 with
      | inl ab =>
        simp only [reduceCtorEq, ↓reduceIte, abs_zero] at h0 h1 h2
        have hb3 : blockEntry (fixedWidthBlocks d) Ahat 0 3 =
            Matrix.of fun (_ : Fin 1) (c : Fin d) ↦ ab.1.ofLp c := by
          ext r c
          rfl
        have h3 : ‖blockEntry (fixedWidthBlocks d) Ahat 0 3‖ ≤ 1 := by
          rw [hb3]; exact (l2_opNorm_row_le ab.1).trans hrow0
        linarith
      | inr idx₀ =>
        have hb3 : blockEntry (fixedWidthBlocks d) Ahat 0 3 = 0 := by
          ext r c
          change Ahat ⟨0, r⟩ ⟨3, c⟩ = 0
          simp [Ahat]
        rw [hb3, norm_zero, add_zero]
        fin_cases idx₀ <;>
          (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Sum.inr.injEq,
            Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two] at h0 h1 h2;
           norm_num at h0 h1 h2;
           simp only [h0, h1, h2, norm_zero, zero_add, add_zero])
    · have h0 : ‖blockEntry (fixedWidthBlocks d) Ahat 1 0‖ ≤
          |if idx₁ = 0 then (1 : ℝ) else 0| :=
        (l2_opNorm_finOne_le _).trans
          (by change |Ahat ⟨1, ⟨0, by simp⟩⟩ ⟨0, ⟨0, by simp⟩⟩| ≤ _; simp [Ahat])
      have h1 : ‖blockEntry (fixedWidthBlocks d) Ahat 1 1‖ ≤
          |if idx₁ = 1 then (1 : ℝ) else 0| :=
        (l2_opNorm_finOne_le _).trans
          (by change |Ahat ⟨1, ⟨0, by simp⟩⟩ ⟨1, ⟨0, by simp⟩⟩| ≤ _; simp [Ahat])
      have h2 : ‖blockEntry (fixedWidthBlocks d) Ahat 1 2‖ ≤
          |if idx₁ = 2 then (1 : ℝ) else 0| :=
        (l2_opNorm_finOne_le _).trans
          (by change |Ahat ⟨1, ⟨0, by simp⟩⟩ ⟨2, ⟨0, by simp⟩⟩| ≤ _; simp [Ahat])
      have hb3 : blockEntry (fixedWidthBlocks d) Ahat 1 3 = 0 := by
        ext r c
        change Ahat ⟨1, r⟩ ⟨3, c⟩ = 0
        simp [Ahat]
      rw [hb3, norm_zero, add_zero]
      fin_cases idx₁ <;>
        (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two] at h0 h1 h2;
         norm_num at h0 h1 h2;
         simp only [h0, h1, h2, norm_zero, zero_add, add_zero])
    · have h0 : ‖blockEntry (fixedWidthBlocks d) Ahat 2 0‖ ≤
          |if row2 = Sum.inr 0 then (1 : ℝ) else 0| :=
        (l2_opNorm_finOne_le _).trans
          (by change |Ahat ⟨2, ⟨0, by simp⟩⟩ ⟨0, ⟨0, by simp⟩⟩| ≤ _; simp [Ahat])
      have h1 : ‖blockEntry (fixedWidthBlocks d) Ahat 2 1‖ ≤
          |if row2 = Sum.inr 1 then (1 : ℝ) else 0| :=
        (l2_opNorm_finOne_le _).trans
          (by change |Ahat ⟨2, ⟨0, by simp⟩⟩ ⟨1, ⟨0, by simp⟩⟩| ≤ _; simp [Ahat])
      have h2 : ‖blockEntry (fixedWidthBlocks d) Ahat 2 2‖ ≤
          |if row2 = Sum.inr 2 then (1 : ℝ) else 0| :=
        (l2_opNorm_finOne_le _).trans
          (by change |Ahat ⟨2, ⟨0, by simp⟩⟩ ⟨2, ⟨0, by simp⟩⟩| ≤ _; simp [Ahat])
      have hb3 : blockEntry (fixedWidthBlocks d) Ahat 2 3 = 0 := by
        ext r c
        change Ahat ⟨2, r⟩ ⟨3, c⟩ = 0
        simp [Ahat]
      rw [hb3, norm_zero, add_zero]
      cases row2 with
      | inl c₂ =>
        simp only [reduceCtorEq, ↓reduceIte, abs_zero] at h0 h1 h2
        linarith
      | inr idx₂ =>
        fin_cases idx₂ <;>
          (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Sum.inr.injEq,
            Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two] at h0 h1 h2;
           norm_num at h0 h1 h2;
           simp only [h0, h1, h2, norm_zero, zero_add, add_zero])
    · have hb0 : blockEntry (fixedWidthBlocks d) Ahat 3 0 = 0 := by
        ext r c
        change Ahat ⟨3, r⟩ ⟨0, c⟩ = 0
        simp [Ahat]
      have hb1 : blockEntry (fixedWidthBlocks d) Ahat 3 1 = 0 := by
        ext r c
        change Ahat ⟨3, r⟩ ⟨1, c⟩ = 0
        simp [Ahat]
      have hb2 : blockEntry (fixedWidthBlocks d) Ahat 3 2 = 0 := by
        ext r c
        change Ahat ⟨3, r⟩ ⟨2, c⟩ = 0
        simp [Ahat]
      have hb3 : blockEntry (fixedWidthBlocks d) Ahat 3 3 =
          (1 : Matrix (Fin d) (Fin d) ℝ) := by
        ext (r : Fin d) (c : Fin d)
        change Ahat ⟨3, r⟩ ⟨3, c⟩ = (1 : Matrix (Fin d) (Fin d) ℝ) r c
        by_cases h : r = c
        · subst h; simp [Ahat]
        · have hne : r.1 ≠ c.1 := fun hv ↦ h (Fin.ext hv)
          simp [Ahat, h, hne]
      simp only [hb0, hb1, hb2, hb3, norm_zero, zero_add]
      exact l2_opNorm_id_le d
  refine ⟨fun u ↦ toLp 2 (Ahat *ᵥ u.ofLp) + ahat, ⟨Ahat, hAhat, ahat, rfl⟩, ?_⟩
  intro u x hx_tail
  refine ⟨?_, ?_, ?_, ?_⟩
  · have ha0 : ahat.ofLp ⟨0, ⟨0, by simp⟩⟩ = b0val := by
      rw [ofFixedWidthVec_apply, fixedWidthEquiv_zero]
      simp
    simp only [toFixedWidthVec_apply, ofFixedWidthVec_apply, fixedWidthEquiv_symm_zero,
      PiLp.add_apply, ha0, Matrix.mulVec, dotProduct]
    rw [sum_fixedWidth_sigma]
    have hr00 : Ahat ⟨0, ⟨0, by simp⟩⟩ ⟨0, ⟨0, by simp⟩⟩ =
        if row0 = Sum.inr 0 then 1 else 0 := by simp [Ahat]
    have hr01 : Ahat ⟨0, ⟨0, by simp⟩⟩ ⟨1, ⟨0, by simp⟩⟩ =
        if row0 = Sum.inr 1 then 1 else 0 := by simp [Ahat]
    have hr02 : Ahat ⟨0, ⟨0, by simp⟩⟩ ⟨2, ⟨0, by simp⟩⟩ =
        if row0 = Sum.inr 2 then 1 else 0 := by simp [Ahat]
    have hr03 : ∀ j : Fin d, Ahat ⟨0, ⟨0, by simp⟩⟩ ⟨3, j⟩ =
        match row0 with | Sum.inl (a₀, _) => a₀.ofLp j | Sum.inr _ => 0 := by
      intro j; cases row0 <;> simp [Ahat]
    simp only [hr00, hr01, hr02, hr03, fixedWidthEquiv_zero, fixedWidthEquiv_one,
      fixedWidthEquiv_two]
    cases row0 with
    | inl ab =>
      simp only [b0val, reduceCtorEq, ↓reduceIte, zero_mul,
        zero_add, add_zero, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change ab.1.ofLp j * u.ofLp (Fin.addNat j 3) = x.ofLp j * ab.1.ofLp j
      rw [hx_tail j, mul_comm]
    | inr idx₀ =>
      simp only [b0val, zero_mul, Finset.sum_const_zero, add_zero]
      fin_cases idx₀ <;> simp
  · have ha1 : ahat.ofLp ⟨1, ⟨0, by simp⟩⟩ = 0 := by
      rw [ofFixedWidthVec_apply, fixedWidthEquiv_one]
      simp
    simp only [toFixedWidthVec_apply, ofFixedWidthVec_apply, fixedWidthEquiv_symm_one,
      PiLp.add_apply, ha1, add_zero, Matrix.mulVec, dotProduct]
    rw [sum_fixedWidth_sigma]
    have hr10 : Ahat ⟨1, ⟨0, by simp⟩⟩ ⟨0, ⟨0, by simp⟩⟩ =
        if idx₁ = 0 then 1 else 0 := by simp [Ahat]
    have hr11 : Ahat ⟨1, ⟨0, by simp⟩⟩ ⟨1, ⟨0, by simp⟩⟩ =
        if idx₁ = 1 then 1 else 0 := by simp [Ahat]
    have hr12 : Ahat ⟨1, ⟨0, by simp⟩⟩ ⟨2, ⟨0, by simp⟩⟩ =
        if idx₁ = 2 then 1 else 0 := by simp [Ahat]
    have hr13 : ∀ j : Fin d, Ahat ⟨1, ⟨0, by simp⟩⟩ ⟨3, j⟩ = 0 := fun j ↦ by
      simp [Ahat]
    simp only [hr10, hr11, hr12, hr13, fixedWidthEquiv_zero, fixedWidthEquiv_one,
      fixedWidthEquiv_two, zero_mul, Finset.sum_const_zero, add_zero]
    fin_cases idx₁ <;> simp
  · have ha2 : ahat.ofLp ⟨2, ⟨0, by simp⟩⟩ = b2val := by
      rw [ofFixedWidthVec_apply, fixedWidthEquiv_two]
      simp
    simp only [toFixedWidthVec_apply, ofFixedWidthVec_apply, fixedWidthEquiv_symm_two,
      PiLp.add_apply, ha2, Matrix.mulVec, dotProduct]
    rw [sum_fixedWidth_sigma]
    have hr20 : Ahat ⟨2, ⟨0, by simp⟩⟩ ⟨0, ⟨0, by simp⟩⟩ =
        if row2 = Sum.inr 0 then 1 else 0 := by simp [Ahat]
    have hr21 : Ahat ⟨2, ⟨0, by simp⟩⟩ ⟨1, ⟨0, by simp⟩⟩ =
        if row2 = Sum.inr 1 then 1 else 0 := by simp [Ahat]
    have hr22 : Ahat ⟨2, ⟨0, by simp⟩⟩ ⟨2, ⟨0, by simp⟩⟩ =
        if row2 = Sum.inr 2 then 1 else 0 := by simp [Ahat]
    have hr23 : ∀ j : Fin d, Ahat ⟨2, ⟨0, by simp⟩⟩ ⟨3, j⟩ = 0 := fun j ↦ by
      simp [Ahat]
    simp only [hr20, hr21, hr22, hr23, fixedWidthEquiv_zero, fixedWidthEquiv_one,
      fixedWidthEquiv_two, zero_mul, Finset.sum_const_zero, add_zero]
    cases row2 with
    | inl c₂ =>
      simp [b2val]
    | inr idx₂ =>
      simp only [b2val, add_zero]
      fin_cases idx₂ <;> simp
  · intro j
    have ha3 : ahat.ofLp ⟨3, j⟩ = 0 := by
      have h1 : (toFixedWidthVec ahat).ofLp (Fin.addNat j 3) = 0 := by
        rw [toFixedWidthVec_ofFixedWidthVec]
        simp [Fin.val_addNat]
      rw [ofFixedWidthVec_apply, fixedWidthEquiv_three d (j : Fin (fixedWidthBlocks d 3))]
      exact h1
    simp only [toFixedWidthVec_apply, fixedWidthEquiv_symm_addNat, PiLp.add_apply]
    change (Ahat *ᵥ ofFixedWidthVec u) ⟨3, j⟩ + ahat.ofLp ⟨3, j⟩ = x.ofLp j
    rw [ha3, add_zero]
    simp only [Matrix.mulVec, dotProduct]
    rw [sum_fixedWidth_sigma]
    have hr30 : Ahat ⟨3, j⟩ ⟨0, ⟨0, by simp⟩⟩ = 0 := by simp [Ahat]
    have hr31 : Ahat ⟨3, j⟩ ⟨1, ⟨0, by simp⟩⟩ = 0 := by simp [Ahat]
    have hr32 : Ahat ⟨3, j⟩ ⟨2, ⟨0, by simp⟩⟩ = 0 := by simp [Ahat]
    have hr33 : ∀ r : Fin d, Ahat ⟨3, j⟩ ⟨3, r⟩ =
        if j.1 = r.1 then 1 else 0 := fun r ↦ by simp [Ahat]
    simp only [hr30, hr31, hr32, zero_mul, zero_add]
    have hsum : (∑ r : Fin d,
        (if j.1 = r.1 then (1 : ℝ) else 0) * u.ofLp (r.addNat 3)) = u.ofLp (j.addNat 3) := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro r _ hr
        have hne : j.1 ≠ r.1 := fun h ↦ hr (Fin.ext h.symm)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hrew : (∑ r : Fin d, Ahat ⟨3, j⟩ ⟨3, r⟩ * (ofFixedWidthVec u).ofLp ⟨3, r⟩) =
        ∑ r : Fin d, (if j.1 = r.1 then (1 : ℝ) else 0) * u.ofLp (r.addNat 3) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [hr33 r, ofFixedWidthVec_apply, fixedWidthEquiv_three d (r : Fin (fixedWidthBlocks d 3))]
      rfl
    rw [hrew, hsum]
    exact hx_tail j

private noncomputable def maxMinIdLayer (h₀ : ℕ) :
    {Φ : EuclideanSpace ℝ (Fin (h₀ + 3)) → EuclideanSpace ℝ (Fin (h₀ + 3)) //
      Φ ∈ extendedGradFlowLayerSet h₀ Real.relu ∧
      ∀ x : EuclideanSpace ℝ (Fin (h₀ + 3)),
        (Φ x).ofLp ⟨0, by omega⟩ = max (x.ofLp ⟨0, by omega⟩) (x.ofLp ⟨1, by omega⟩) ∧
        (Φ x).ofLp ⟨1, by omega⟩ = min (x.ofLp ⟨0, by omega⟩) (x.ofLp ⟨1, by omega⟩) ∧
        (Φ x).ofLp ⟨2, by omega⟩ = x.ofLp ⟨2, by omega⟩ ∧
        ∀ j : Fin h₀, (Φ x).ofLp (Fin.addNat j 3) = x.ofLp (Fin.addNat j 3)} := by
  let Φ : EuclideanSpace ℝ (Fin (h₀ + 3)) → EuclideanSpace ℝ (Fin (h₀ + 3)) :=
    fun x ↦ toLp 2 fun idx : Fin (h₀ + 3) ↦
      if idx.1 = 0 then max (x.ofLp ⟨0, by omega⟩) (x.ofLp ⟨1, by omega⟩)
      else if idx.1 = 1 then min (x.ofLp ⟨0, by omega⟩) (x.ofLp ⟨1, by omega⟩)
      else x.ofLp idx
  refine ⟨Φ, ⟨id, mem_gradFlowLayerSet_id h₀ Real.relu, fun x ↦ ?_⟩, fun x ↦ ?_⟩ <;>
    refine ⟨by simp [Φ], by simp [Φ], by simp [Φ], fun j ↦ ?_⟩ <;>
    simp [Φ]

/-- Core inductive building block for Proposition 4.1: in width `d + 3`, computes either
`sup'_{j ≤ n} (⟪a j, x⟫ + b j)` into slot `0` or `inf'_{j ≤ n} (⟪a j, x⟫ + b j)` into slot `1`,
while keeping `x` in block 3 and a constant `c₂` in slot `2`. -/
private lemma fixedWidth_piece_inf_or_sup {d : ℕ} (isSup : Bool) (n : ℕ)
    (a : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) (ha : ∀ j, ‖a j‖ ≤ 1)
    (b : Fin (n + 1) → ℝ) (c₂ : ℝ) :
    ∃ (L' : ℕ)
      (Q : EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Σ i : Fin 4, Fin (fixedWidthBlocks d i)))
      (A : Fin L' →
        EuclideanSpace ℝ (Σ i : Fin 4, Fin (fixedWidthBlocks d i)) →
        EuclideanSpace ℝ (Σ i : Fin 4, Fin (fixedWidthBlocks d i)))
      (Φ : Fin (L' + 1) → EuclideanSpace ℝ (Fin (d + 3)) → EuclideanSpace ℝ (Fin (d + 3))),
      Q ∈ BlockLiftAffineConstrained d (fixedWidthBlocks d) ∧
      (∀ l, A l ∈ BlockAffineConstrained (fixedWidthBlocks d)) ∧
      (∀ l, Φ l ∈ extendedGradFlowLayerSet d Real.relu) ∧
      ∀ x : EuclideanSpace ℝ (Fin d),
        let z := composeAlternating (L' + 1) Φ
          (fun l u ↦ toFixedWidthVec (A l (ofFixedWidthVec u)))
          (toFixedWidthVec (Q x))
        (if isSup then z.ofLp ⟨0, by omega⟩ else z.ofLp ⟨1, by omega⟩) =
          (if isSup then
            Finset.univ.sup' Finset.univ_nonempty fun j : Fin (n + 1) ↦ inner ℝ (a j) x + b j
          else
            Finset.univ.inf' Finset.univ_nonempty fun j : Fin (n + 1) ↦ inner ℝ (a j) x + b j) ∧
        z.ofLp ⟨2, by omega⟩ = c₂ ∧
        ∀ j : Fin d, z.ofLp (Fin.addNat j 3) = x.ofLp j := by
  induction n with
  | zero =>
    let Qhat : Matrix (Σ i : Fin 4, Fin (fixedWidthBlocks d i)) (Fin d) ℝ :=
      Matrix.of fun p c ↦
        match p.1 with
        | ⟨0, _⟩ => (a 0).ofLp c
        | ⟨1, _⟩ => (a 0).ofLp c
        | ⟨2, _⟩ => 0
        | ⟨3, _⟩ => if p.2.1 = c.1 then 1 else 0
    let qhat : EuclideanSpace ℝ (Σ i : Fin 4, Fin (fixedWidthBlocks d i)) :=
      ofFixedWidthVec (toLp 2 fun idx : Fin (d + 3) ↦
        if idx.1 = 0 then b 0 else if idx.1 = 1 then b 0 else if idx.1 = 2 then c₂ else 0)
    have hQhat : Qhat ∈ BlockLiftLinearConstrained d (fixedWidthBlocks d) := by
      rintro ⟨n, hi⟩
      interval_cases n
      · have hr : Matrix.of (fun (r : Fin (fixedWidthBlocks d ⟨0, hi⟩)) (c : Fin d) ↦
              Qhat ⟨⟨0, hi⟩, r⟩ c) =
            Matrix.of fun (_ : Fin 1) (c : Fin d) ↦ (a 0).ofLp c := by
          ext r c; rfl
        rw [hr]
        exact (l2_opNorm_row_le (a 0)).trans (ha 0)
      · have hr : Matrix.of (fun (r : Fin (fixedWidthBlocks d ⟨1, hi⟩)) (c : Fin d) ↦
              Qhat ⟨⟨1, hi⟩, r⟩ c) =
            Matrix.of fun (_ : Fin 1) (c : Fin d) ↦ (a 0).ofLp c := by
          ext r c; rfl
        rw [hr]
        exact (l2_opNorm_row_le (a 0)).trans (ha 0)
      · have hr : Matrix.of (fun (r : Fin (fixedWidthBlocks d ⟨2, hi⟩)) (c : Fin d) ↦
              Qhat ⟨⟨2, hi⟩, r⟩ c) = 0 := by
          ext r c; rfl
        rw [hr, norm_zero]
        exact zero_le_one
      · have h3eq : (⟨3, hi⟩ : Fin 4) = 3 := rfl
        have hr : Matrix.of (fun (r : Fin (fixedWidthBlocks d 3)) (c : Fin d) ↦
              Qhat ⟨3, r⟩ c) = (1 : Matrix (Fin d) (Fin d) ℝ) := by
          ext (r : Fin d) (c : Fin d)
          change Qhat ⟨3, r⟩ c = (1 : Matrix (Fin d) (Fin d) ℝ) r c
          by_cases h : r = c
          · subst h; simp [Qhat]
          · have hne : r.1 ≠ c.1 := fun hv ↦ h (Fin.ext hv)
            simp [Qhat, h, hne]
        rw [h3eq, hr]
        exact l2_opNorm_id_le d
    obtain ⟨Ψ, hΨ_mem, hΨ_act⟩ := maxMinIdLayer d
    refine ⟨0, fun x ↦ toLp 2 (Qhat *ᵥ x.ofLp) + qhat, Fin.elim0, fun _ ↦ Ψ,
      ⟨Qhat, hQhat, qhat, rfl⟩, fun l ↦ Fin.elim0 l, fun _ ↦ hΨ_mem, ?_⟩
    intro x
    let u₀ := toFixedWidthVec (toLp 2 (Qhat *ᵥ x.ofLp) + qhat)
    have hu₀0 : u₀.ofLp ⟨0, by omega⟩ = inner ℝ (a 0) x + b 0 := by
      simp only [u₀, toFixedWidthVec_apply, ofFixedWidthVec_apply, fixedWidthEquiv_symm_zero,
        fixedWidthEquiv_zero, PiLp.add_apply, Matrix.mulVec, dotProduct,
        Qhat, qhat, Matrix.of_apply, ↓reduceIte, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial]
      refine congr_arg (· + b 0) (Finset.sum_congr rfl fun j _ ↦ mul_comm _ _)
    have hu₀1 : u₀.ofLp ⟨1, by omega⟩ = inner ℝ (a 0) x + b 0 := by
      simp only [u₀, toFixedWidthVec_apply, ofFixedWidthVec_apply, fixedWidthEquiv_symm_one,
        fixedWidthEquiv_one, PiLp.add_apply, Matrix.mulVec, dotProduct,
        Qhat, qhat, Matrix.of_apply, one_ne_zero, ↓reduceIte,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      refine congr_arg (· + b 0) (Finset.sum_congr rfl fun j _ ↦ mul_comm _ _)
    have hu₀2 : u₀.ofLp ⟨2, by omega⟩ = c₂ := by
      simp only [u₀, toFixedWidthVec_apply, ofFixedWidthVec_apply, fixedWidthEquiv_symm_two,
        fixedWidthEquiv_two, PiLp.add_apply, Matrix.mulVec, dotProduct,
        Qhat, qhat, Matrix.of_apply, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte,
        zero_mul, Finset.sum_const_zero, zero_add]
    have hu₀3 : ∀ j : Fin d, u₀.ofLp (Fin.addNat j 3) = x.ofLp j := by
      intro j
      have hq3 : qhat.ofLp ⟨3, j⟩ = 0 := by
        have heq : fixedWidthEquiv d ⟨3, j⟩ = Fin.addNat j 3 := fixedWidthEquiv_three d j
        have h0 : ¬ j.1 + 3 = 0 := by omega
        have h1 : ¬ j.1 + 3 = 1 := by omega
        have h2 : ¬ j.1 + 3 = 2 := by omega
        rw [ofFixedWidthVec_apply, heq]
        simp only [Fin.val_addNat, h0, h1, h2, ↓reduceIte]
      simp only [u₀, toFixedWidthVec_apply, fixedWidthEquiv_symm_addNat,
        PiLp.add_apply]
      change (Qhat *ᵥ x.ofLp) ⟨3, j⟩ + qhat.ofLp ⟨3, j⟩ = x.ofLp j
      rw [hq3, add_zero]
      simp only [Matrix.mulVec, dotProduct, Qhat, Matrix.of_apply]
      have hsum : (∑ r : Fin d, (if j.1 = r.1 then (1 : ℝ) else 0) * x.ofLp r) = x.ofLp j := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro r _ hr
          have hne : j.1 ≠ r.1 := fun h ↦ hr (Fin.ext h.symm)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ j) h
      exact hsum
    obtain ⟨ha0, ha1, ha2, ha3⟩ := hΨ_act u₀
    have hinf1 :
        (Finset.univ.inf' Finset.univ_nonempty fun j : Fin (0 + 1) ↦ inner ℝ (a j) x + b j) =
        inner ℝ (a 0) x + b 0 := by
      apply le_antisymm
      · exact Finset.inf'_le (fun j : Fin (0 + 1) ↦ inner ℝ (a j) x + b j) (Finset.mem_univ 0)
      · refine Finset.le_inf' _ _ fun j _ ↦ ?_
        have hj : j = 0 := Fin.ext (by omega); subst hj; exact le_rfl
    have hsup1 :
        (Finset.univ.sup' Finset.univ_nonempty fun j : Fin (0 + 1) ↦ inner ℝ (a j) x + b j) =
        inner ℝ (a 0) x + b 0 := by
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun j _ ↦ ?_
        have hj : j = 0 := Fin.ext (by omega); subst hj; exact le_rfl
      · exact Finset.le_sup' (fun j : Fin (0 + 1) ↦ inner ℝ (a j) x + b j) (Finset.mem_univ 0)
    dsimp only
    rw [composeAlternating_one]
    change (if isSup then (Ψ u₀).ofLp ⟨0, by omega⟩ else (Ψ u₀).ofLp ⟨1, by omega⟩) = _ ∧
      (Ψ u₀).ofLp ⟨2, by omega⟩ = c₂ ∧
      ∀ j : Fin d, (Ψ u₀).ofLp (Fin.addNat j 3) = x.ofLp j
    cases isSup
    · simp only [Bool.false_eq_true, ↓reduceIte, ha1, hu₀0, hu₀1, min_self, hinf1,
        ha2, hu₀2, true_and]
      exact fun j ↦ (ha3 j).trans (hu₀3 j)
    · simp only [↓reduceIte, ha0, hu₀0, hu₀1, max_self, hsup1,
        ha2, hu₀2, true_and]
      exact fun j ↦ (ha3 j).trans (hu₀3 j)
  | succ n ih =>
    obtain ⟨L₀', Q₀, A₀, Φ₀, hQ₀, hA₀, hΦ₀, hspec₀⟩ :=
      ih (fun j ↦ a j.castSucc) (fun j ↦ ha j.castSucc) (fun j ↦ b j.castSucc)
    let idx₁ : Fin 3 := if isSup then ⟨0, by omega⟩ else ⟨1, by omega⟩
    obtain ⟨A_new, hA_new_mem, hA_new_act⟩ :=
      makeFixedWidthSlotAffine (Sum.inl (a (Fin.last (n + 1)), b (Fin.last (n + 1))))
        (ha (Fin.last (n + 1))) idx₁ (Sum.inr ⟨2, by omega⟩)
    obtain ⟨Ψ, hΨ_mem, hΨ_act⟩ := maxMinIdLayer d
    let A_snoc : Fin (L₀' + 1) →
        EuclideanSpace ℝ (Σ i : Fin 4, Fin (fixedWidthBlocks d i)) →
        EuclideanSpace ℝ (Σ i : Fin 4, Fin (fixedWidthBlocks d i)) :=
      Fin.snoc A₀ A_new
    let Φ_snoc : Fin (L₀' + 2) → EuclideanSpace ℝ (Fin (d + 3)) → EuclideanSpace ℝ (Fin (d + 3)) :=
      Fin.snoc Φ₀ Ψ
    refine ⟨L₀' + 1, Q₀, A_snoc, Φ_snoc, hQ₀, ?_, ?_, ?_⟩
    · intro l
      refine Fin.lastCases ?_ (fun j ↦ ?_) l
      · simp only [A_snoc, Fin.snoc_last]; exact hA_new_mem
      · simp only [A_snoc, Fin.snoc_castSucc]; exact hA₀ j
    · intro l
      refine Fin.lastCases ?_ (fun j ↦ ?_) l
      · simp only [Φ_snoc, Fin.snoc_last]; exact hΨ_mem
      · simp only [Φ_snoc, Fin.snoc_castSucc]; exact hΦ₀ j
    · intro x
      let z₀ := composeAlternating (L₀' + 1) Φ₀
        (fun l u ↦ toFixedWidthVec (A₀ l (ofFixedWidthVec u))) (toFixedWidthVec (Q₀ x))
      obtain ⟨hz₀_val, hz₀_2, hz₀_tail⟩ := hspec₀ x
      have hcomp : composeAlternating (L₀' + 2) Φ_snoc
          (fun l u ↦ toFixedWidthVec (A_snoc l (ofFixedWidthVec u)))
          (toFixedWidthVec (Q₀ x)) =
          Ψ (toFixedWidthVec (A_new (ofFixedWidthVec z₀))) := by
        rw [composeAlternating_succ_succ]
        simp only [Φ_snoc, A_snoc, Fin.snoc_last, Fin.snoc_castSucc]
        rfl
      rw [hcomp]
      obtain ⟨hw0, hw1, hw2, hw_tail⟩ := hA_new_act z₀ x hz₀_tail
      obtain ⟨hψ0, hψ1, hψ2, hψ_tail⟩ := hΨ_act (toFixedWidthVec (A_new (ofFixedWidthVec z₀)))
      have hslot_eq : z₀.ofLp ⟨idx₁.1, by omega⟩ =
          if isSup then z₀.ofLp ⟨0, by omega⟩ else z₀.ofLp ⟨1, by omega⟩ := by
        cases isSup <;> rfl
      let g : Fin (n + 2) → ℝ := fun j ↦ inner ℝ (a j) x + b j
      cases isSup
      · simp only [Bool.false_eq_true, ↓reduceIte] at hz₀_val
        simp only [Bool.false_eq_true, ↓reduceIte, hψ1, hw0, hw1, hslot_eq,
          hψ2, hw2, z₀, hz₀_2, true_and]
        rw [hz₀_val]
        refine ⟨?_, fun j ↦ (hψ_tail j).trans (hw_tail j)⟩
        change min (g (Fin.last (n + 1)))
          (Finset.univ.inf' Finset.univ_nonempty (fun i ↦ g (Fin.castSucc i))) =
          Finset.univ.inf' Finset.univ_nonempty g
        apply le_antisymm
        · refine Finset.le_inf' _ _ fun j _ ↦ ?_
          refine Fin.lastCases ?_ (fun i ↦ ?_) j
          · exact min_le_left _ _
          · exact (min_le_right _ _).trans
              (Finset.inf'_le (fun i ↦ g (Fin.castSucc i)) (Finset.mem_univ i))
        · refine le_min (Finset.inf'_le g (Finset.mem_univ (Fin.last (n + 1)))) ?_
          refine Finset.le_inf' _ _ fun i _ ↦ ?_
          exact Finset.inf'_le g (Finset.mem_univ (Fin.castSucc i))
      · simp only [↓reduceIte] at hz₀_val
        simp only [↓reduceIte, hψ0, hw0, hw1, hslot_eq,
          hψ2, hw2, z₀, hz₀_2, true_and]
        rw [hz₀_val]
        refine ⟨?_, fun j ↦ (hψ_tail j).trans (hw_tail j)⟩
        change max (g (Fin.last (n + 1)))
          (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ g (Fin.castSucc i))) =
          Finset.univ.sup' Finset.univ_nonempty g
        apply le_antisymm
        · refine max_le (Finset.le_sup' g (Finset.mem_univ (Fin.last (n + 1)))) ?_
          refine Finset.sup'_le _ _ fun i _ ↦ ?_
          exact Finset.le_sup' g (Finset.mem_univ (Fin.castSucc i))
        · refine Finset.sup'_le _ _ fun j _ ↦ ?_
          refine Fin.lastCases ?_ (fun i ↦ ?_) j
          · exact le_max_left _ _
          · exact (Finset.le_sup' (fun i ↦ g (Fin.castSucc i)) (Finset.mem_univ i)).trans
              (le_max_right _ _)

/-- **Proposition 4.1 (`prop:hdp2`, finite maximum)**: every finite maximum
$x \mapsto \max_{j \le n} (\langle a_j, x \rangle + b_j)$ with $\|a_j\|_2 \le 1$ belongs to
`fixedWidthResNetSet d Real.relu d X` (width $d + 3$). -/
theorem maxAffine_mem_fixedWidthResNetSet {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d))) (n : ℕ)
    (a : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) (ha : ∀ j, ‖a j‖ ≤ 1) (b : Fin (n + 1) → ℝ) :
    (fun x : EuclideanSpace ℝ (Fin d) ↦
      Finset.univ.sup' Finset.univ_nonempty fun j : Fin (n + 1) ↦ inner ℝ (a j) x + b j) ∈
    fixedWidthResNetSet d Real.relu d X := by
  obtain ⟨L', Q, A, Φ, hQ, hA, hΦ, hspec⟩ := fixedWidth_piece_inf_or_sup true n a ha b 0
  let v : EuclideanSpace ℝ (Σ i : Fin 4, Fin (fixedWidthBlocks d i)) :=
    ofFixedWidthVec (toLp 2 (Pi.single ⟨0, by omega⟩ 1))
  refine ⟨L' + 1, Q, v, A, Φ, hQ, l1Norm_ofFixedWidthVec_single_le_one ⟨0, by omega⟩,
    hA, hΦ, ?_⟩
  ext x
  obtain ⟨h0, _, _⟩ := hspec x
  simp only [↓reduceIte] at h0
  rw [← h0]
  exact (inner_ofFixedWidthVec_single ⟨0, by omega⟩ _).symm

/-- **Proposition 4.1 (`prop:hdp2`, finite minimum)**: every finite minimum
$x \mapsto \min_{j \le n} (\langle a_j, x \rangle + b_j)$ with $\|a_j\|_2 \le 1$ belongs to
`fixedWidthResNetSet d Real.relu d X` (width $d + 3$). -/
theorem minAffine_mem_fixedWidthResNetSet {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d))) (n : ℕ)
    (a : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) (ha : ∀ j, ‖a j‖ ≤ 1) (b : Fin (n + 1) → ℝ) :
    (fun x : EuclideanSpace ℝ (Fin d) ↦
      Finset.univ.inf' Finset.univ_nonempty fun j : Fin (n + 1) ↦ inner ℝ (a j) x + b j) ∈
    fixedWidthResNetSet d Real.relu d X := by
  obtain ⟨L', Q, A, Φ, hQ, hA, hΦ, hspec⟩ := fixedWidth_piece_inf_or_sup false n a ha b 0
  let v : EuclideanSpace ℝ (Σ i : Fin 4, Fin (fixedWidthBlocks d i)) :=
    ofFixedWidthVec (toLp 2 (Pi.single ⟨1, by omega⟩ 1))
  refine ⟨L' + 1, Q, v, A, Φ, hQ, l1Norm_ofFixedWidthVec_single_le_one ⟨1, by omega⟩,
    hA, hΦ, ?_⟩
  ext x
  obtain ⟨h1, _, _⟩ := hspec x
  simp only [Bool.false_eq_true, ↓reduceIte] at h1
  rw [← h1]
  exact (inner_ofFixedWidthVec_single ⟨1, by omega⟩ _).symm

private lemma composeAlternating_reidx {α : Type*} {m n : ℕ} (h : m = n) (h' : m - 1 = n - 1)
    (Φ : Fin m → α → α) (A : Fin (m - 1) → α → α) (x : α) :
    composeAlternating n (fun i ↦ Φ (finCongr h.symm i))
      (fun i ↦ A (finCongr h'.symm i)) x =
    composeAlternating m Φ A x := by
  subst h
  rfl

private lemma composeAlternating_snoc {α : Type*} {L : ℕ}
    (Φ : Fin (L + 1) → α → α) (A : Fin L → α → α)
    (Ψ : α → α) (B : α → α) (x : α) :
    composeAlternating ((L + 1) + 1) (Fin.snoc Φ Ψ) (Fin.snoc A B) x =
      Ψ (B (composeAlternating (L + 1) Φ A x)) := by
  rw [composeAlternating_succ_succ]
  simp only [Fin.snoc_last, Fin.snoc_castSucc]

private def appendLayers {m n : ℕ} {α : Type*} (f : Fin m → α) (g : Fin n → α) :
    Fin (m + n) → α :=
  fun k ↦ if h : k.1 < m then f ⟨k.1, h⟩ else g ⟨k.1 - m, by omega⟩

private lemma appendLayers_left {m n : ℕ} {α : Type*} (f : Fin m → α) (g : Fin n → α)
    (i : Fin m) : appendLayers f g ⟨i.1, by omega⟩ = f i := by
  simp [appendLayers, i.isLt]

private lemma appendLayers_right {m n : ℕ} {α : Type*} (f : Fin m → α) (g : Fin n → α)
    (j : Fin n) : appendLayers f g ⟨m + j.1, by omega⟩ = g j := by
  have hnot : ¬ m + j.1 < m := by omega
  simp [appendLayers, hnot]

/-- Append a sequence of width-`d + 3` layers computing `inf'_{j ≤ n} (⟪a j, x⟫ + b j)` into slot
`1` while preserving slot `2` and block `3`. -/
private lemma appendFixedWidthPieceInf {d : ℕ} (n : ℕ)
    (a : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) (ha : ∀ j, ‖a j‖ ≤ 1)
    (b : Fin (n + 1) → ℝ) :
    ∃ (K : ℕ)
      (A_ext : Fin K →
        EuclideanSpace ℝ (Σ i : Fin 4, Fin (fixedWidthBlocks d i)) →
        EuclideanSpace ℝ (Σ i : Fin 4, Fin (fixedWidthBlocks d i)))
      (Φ_ext : Fin K → EuclideanSpace ℝ (Fin (d + 3)) → EuclideanSpace ℝ (Fin (d + 3))),
      (∀ l, A_ext l ∈ BlockAffineConstrained (fixedWidthBlocks d)) ∧
      (∀ l, Φ_ext l ∈ extendedGradFlowLayerSet d Real.relu) ∧
      ∀ (L₀' : ℕ)
        (A₀ : Fin L₀' →
          EuclideanSpace ℝ (Σ i : Fin 4, Fin (fixedWidthBlocks d i)) →
          EuclideanSpace ℝ (Σ i : Fin 4, Fin (fixedWidthBlocks d i)))
        (Φ₀ : Fin (L₀' + 1) → EuclideanSpace ℝ (Fin (d + 3)) → EuclideanSpace ℝ (Fin (d + 3)))
        (u₀ : EuclideanSpace ℝ (Fin (d + 3))) (x : EuclideanSpace ℝ (Fin d)),
        (∀ j : Fin d, (composeAlternating (L₀' + 1) Φ₀
          (fun l u ↦ toFixedWidthVec (A₀ l (ofFixedWidthVec u))) u₀).ofLp (Fin.addNat j 3) =
          x.ofLp j) →
        (composeAlternating ((L₀' + 1) + K)
          (appendLayers Φ₀ Φ_ext)
          (fun l u ↦ toFixedWidthVec (appendLayers A₀ A_ext (finCongr (by omega) l)
            (ofFixedWidthVec u))) u₀).ofLp
            ⟨1, by omega⟩ =
          (Finset.univ.inf' Finset.univ_nonempty fun j : Fin (n + 1) ↦ inner ℝ (a j) x + b j) ∧
        (composeAlternating ((L₀' + 1) + K)
          (appendLayers Φ₀ Φ_ext)
          (fun l u ↦ toFixedWidthVec (appendLayers A₀ A_ext (finCongr (by omega) l)
            (ofFixedWidthVec u))) u₀).ofLp
            ⟨2, by omega⟩ =
          (composeAlternating (L₀' + 1) Φ₀
            (fun l u ↦ toFixedWidthVec (A₀ l (ofFixedWidthVec u))) u₀).ofLp ⟨2, by omega⟩ ∧
        ∀ j : Fin d, (composeAlternating ((L₀' + 1) + K)
          (appendLayers Φ₀ Φ_ext)
          (fun l u ↦ toFixedWidthVec (appendLayers A₀ A_ext (finCongr (by omega) l)
            (ofFixedWidthVec u))) u₀).ofLp
            (Fin.addNat j 3) = x.ofLp j := by
  induction n with
  | zero =>
    obtain ⟨A₁, hA₁_mem, hA₁_act⟩ :=
      makeFixedWidthSlotAffine (Sum.inl (a 0, b 0)) (ha 0) ⟨0, by omega⟩ (Sum.inr ⟨2, by omega⟩)
    obtain ⟨A₂, hA₂_mem, hA₂_act⟩ :=
      makeFixedWidthSlotAffine (Sum.inl (a 0, b 0)) (ha 0) ⟨0, by omega⟩ (Sum.inr ⟨2, by omega⟩)
    obtain ⟨Ψ, hΨ_mem, hΨ_act⟩ := maxMinIdLayer d
    let A_ext : Fin 2 →
        EuclideanSpace ℝ (Σ i : Fin 4, Fin (fixedWidthBlocks d i)) →
        EuclideanSpace ℝ (Σ i : Fin 4, Fin (fixedWidthBlocks d i)) :=
      ![A₁, A₂]
    let Φ_ext : Fin 2 → EuclideanSpace ℝ (Fin (d + 3)) → EuclideanSpace ℝ (Fin (d + 3)) :=
      ![Ψ, Ψ]
    refine ⟨2, A_ext, Φ_ext, ?_, ?_, ?_⟩
    · intro l; fin_cases l <;> simp [A_ext, hA₁_mem, hA₂_mem]
    · intro l; fin_cases l <;> simp [Φ_ext, hΨ_mem]
    · intro L₀' A₀ Φ₀ u₀ x hz₀_tail
      let z₀ := composeAlternating (L₀' + 1) Φ₀
        (fun l u ↦ toFixedWidthVec (A₀ l (ofFixedWidthVec u))) u₀
      have hstep1 : composeAlternating (L₀' + 2)
          (fun i : Fin (L₀' + 2) ↦ appendLayers Φ₀ Φ_ext i.castSucc)
          (fun i : Fin (L₀' + 1) ↦ fun u ↦
            toFixedWidthVec (appendLayers A₀ A_ext (finCongr (by omega) i.castSucc)
              (ofFixedWidthVec u))) u₀ =
          Ψ (toFixedWidthVec (A₁ (ofFixedWidthVec z₀))) := by
        have h1 : ∀ i : Fin (L₀' + 2), appendLayers Φ₀ Φ_ext i.castSucc =
            (Fin.snoc Φ₀ Ψ : Fin (L₀' + 2) →
              EuclideanSpace ℝ (Fin (d + 3)) → EuclideanSpace ℝ (Fin (d + 3))) i := by
          intro i
          refine Fin.lastCases ?_ ?_ i
          · have hlast : (Fin.last (L₀' + 1)).castSucc =
                (⟨(L₀' + 1) + (0 : Fin 2).1, by omega⟩ : Fin ((L₀' + 1) + 2)) := by
              ext; simp
            rw [hlast, appendLayers_right, Fin.snoc_last]; rfl
          · intro j
            have hcast : j.castSucc.castSucc =
                (⟨j.1, by omega⟩ : Fin ((L₀' + 1) + 2)) := by
              ext; simp
            rw [hcast, appendLayers_left, Fin.snoc_castSucc]
        have h2 : ∀ i : Fin (L₀' + 1), appendLayers A₀ A_ext (finCongr (by omega) i.castSucc) =
            (Fin.snoc A₀ A₁ : Fin (L₀' + 1) →
              EuclideanSpace ℝ (Σ i : Fin 4, Fin (fixedWidthBlocks d i)) →
              EuclideanSpace ℝ (Σ i : Fin 4, Fin (fixedWidthBlocks d i))) i := by
          intro i
          refine Fin.lastCases ?_ ?_ i
          · have hlast : finCongr (by omega) (Fin.last L₀').castSucc =
                (⟨L₀' + (0 : Fin 2).1, by omega⟩ : Fin (L₀' + 2)) := by
              ext; simp
            rw [hlast, appendLayers_right, Fin.snoc_last]; rfl
          · intro j
            have hcast : finCongr (by omega) j.castSucc.castSucc =
                (⟨j.1, by omega⟩ : Fin (L₀' + 2)) := by
              ext; simp
            rw [hcast, appendLayers_left, Fin.snoc_castSucc]
        rw [composeAlternating_succ_succ]
        simp only [h1, h2, Fin.snoc_last, Fin.snoc_castSucc]
        rfl
      have hstep2 : composeAlternating ((L₀' + 1) + 2) (appendLayers Φ₀ Φ_ext)
          (fun l u ↦ toFixedWidthVec (appendLayers A₀ A_ext (finCongr (by omega) l)
            (ofFixedWidthVec u))) u₀ =
          Ψ (toFixedWidthVec (A₂ (ofFixedWidthVec
            (Ψ (toFixedWidthVec (A₁ (ofFixedWidthVec z₀))))))) := by
        rw [composeAlternating_succ_succ (L₀' + 1)]
        have hlastΦ : appendLayers Φ₀ Φ_ext (Fin.last (L₀' + 1 + 1)) = Ψ := by
          have hlast : Fin.last (L₀' + 1 + 1) =
              (⟨(L₀' + 1) + (1 : Fin 2).1, by omega⟩ : Fin ((L₀' + 1) + 2)) := by
            ext; simp
          rw [hlast, appendLayers_right]; rfl
        have hlastA : appendLayers A₀ A_ext (finCongr (by omega) (Fin.last (L₀' + 1))) = A₂ := by
          have hlast : finCongr (by omega) (Fin.last (L₀' + 1)) =
              (⟨L₀' + (1 : Fin 2).1, by omega⟩ : Fin (L₀' + 2)) := by
            ext; simp
          rw [hlast, appendLayers_right]; rfl
        rw [hlastΦ, hlastA]
        exact congrArg (fun w ↦ Ψ (toFixedWidthVec (A₂ (ofFixedWidthVec w)))) hstep1
      rw [hstep2]
      obtain ⟨hw1_0, _, hw1_2, hw1_tail⟩ := hA₁_act z₀ x hz₀_tail
      obtain ⟨hψ1_0, _, hψ1_2, hψ1_tail⟩ := hΨ_act (toFixedWidthVec (A₁ (ofFixedWidthVec z₀)))
      obtain ⟨hw2_0, hw2_1, hw2_2, hw2_tail⟩ :=
        hA₂_act (Ψ (toFixedWidthVec (A₁ (ofFixedWidthVec z₀)))) x (fun j ↦ by
          rw [hψ1_tail, hw1_tail])
      obtain ⟨_, hψ2_1, hψ2_2, hψ2_tail⟩ :=
        hΨ_act (toFixedWidthVec (A₂ (ofFixedWidthVec
          (Ψ (toFixedWidthVec (A₁ (ofFixedWidthVec z₀)))))))
      have hinf1 :
          (Finset.univ.inf' Finset.univ_nonempty fun j : Fin (0 + 1) ↦ inner ℝ (a j) x + b j) =
          inner ℝ (a 0) x + b 0 := by
        apply le_antisymm
        · exact Finset.inf'_le (fun j : Fin (0 + 1) ↦ inner ℝ (a j) x + b j) (Finset.mem_univ 0)
        · refine Finset.le_inf' _ _ fun j _ ↦ ?_
          have hj : j = 0 := Fin.ext (by omega); subst hj; exact le_rfl
      simp only [hψ2_1, hw2_0, hw2_1, hψ1_0, hw1_0, hinf1,
        hψ2_2, hw2_2, hψ1_2, hw1_2, hψ2_tail, hw2_tail]
      exact ⟨min_eq_left (le_max_left (inner ℝ (a 0) x + b 0) _), rfl, fun _ ↦ trivial⟩
  | succ n ih =>
    obtain ⟨K₀, A_ext₀, Φ_ext₀, hA_ext₀, hΦ_ext₀, hspec₀⟩ :=
      ih (fun j ↦ a j.castSucc) (fun j ↦ ha j.castSucc) (fun j ↦ b j.castSucc)
    obtain ⟨A_new, hA_new_mem, hA_new_act⟩ :=
      makeFixedWidthSlotAffine (Sum.inl (a (Fin.last (n + 1)), b (Fin.last (n + 1))))
        (ha (Fin.last (n + 1))) ⟨1, by omega⟩ (Sum.inr ⟨2, by omega⟩)
    obtain ⟨Ψ, hΨ_mem, hΨ_act⟩ := maxMinIdLayer d
    let A_ext : Fin (K₀ + 1) →
        EuclideanSpace ℝ (Σ i : Fin 4, Fin (fixedWidthBlocks d i)) →
        EuclideanSpace ℝ (Σ i : Fin 4, Fin (fixedWidthBlocks d i)) :=
      Fin.snoc A_ext₀ A_new
    let Φ_ext : Fin (K₀ + 1) → EuclideanSpace ℝ (Fin (d + 3)) → EuclideanSpace ℝ (Fin (d + 3)) :=
      Fin.snoc Φ_ext₀ Ψ
    refine ⟨K₀ + 1, A_ext, Φ_ext, ?_, ?_, ?_⟩
    · intro l
      refine Fin.lastCases ?_ (fun j ↦ ?_) l
      · simp only [A_ext, Fin.snoc_last]; exact hA_new_mem
      · simp only [A_ext, Fin.snoc_castSucc]; exact hA_ext₀ j
    · intro l
      refine Fin.lastCases ?_ (fun j ↦ ?_) l
      · simp only [Φ_ext, Fin.snoc_last]; exact hΨ_mem
      · simp only [Φ_ext, Fin.snoc_castSucc]; exact hΦ_ext₀ j
    · intro L₀' A₀ Φ₀ u₀ x hz₀_tail
      obtain ⟨hz1_1, hz1_2, hz1_tail⟩ := hspec₀ L₀' A₀ Φ₀ u₀ x hz₀_tail
      let z₁ := composeAlternating ((L₀' + 1) + K₀)
        (appendLayers Φ₀ Φ_ext₀)
        (fun l u ↦ toFixedWidthVec (appendLayers A₀ A_ext₀ (finCongr (by omega) l)
          (ofFixedWidthVec u))) u₀
      have hcastΦ : (fun i : Fin ((L₀' + 1) + K₀) ↦ appendLayers Φ₀ Φ_ext i.castSucc) =
          appendLayers Φ₀ Φ_ext₀ := by
        ext i idx
        simp only [appendLayers, Fin.val_castSucc]
        split_ifs with hlt
        · rfl
        · have hlt_k : i.1 - (L₀' + 1) < K₀ := by omega
          have heq_idx : (⟨i.1 - (L₀' + 1), by omega⟩ : Fin (K₀ + 1)) =
              (⟨i.1 - (L₀' + 1), hlt_k⟩ : Fin K₀).castSucc := rfl
          rw [heq_idx]
          simp only [Φ_ext, Fin.snoc_castSucc]
      have hcastA : (fun i : Fin (L₀' + K₀) ↦ appendLayers A₀ A_ext i.castSucc) =
          appendLayers A₀ A_ext₀ := by
        ext i p
        simp only [appendLayers, Fin.val_castSucc]
        split_ifs with hlt
        · rfl
        · have hlt_k : i.1 - L₀' < K₀ := by omega
          have heq_idx : (⟨i.1 - L₀', by omega⟩ : Fin (K₀ + 1)) =
              (⟨i.1 - L₀', hlt_k⟩ : Fin K₀).castSucc := rfl
          rw [heq_idx]
          simp only [A_ext, Fin.snoc_castSucc]
      have hlastΦ : appendLayers Φ₀ Φ_ext (Fin.last ((L₀' + 1) + K₀)) = Ψ := by
        have hlast : Fin.last ((L₀' + 1) + K₀) =
            (⟨(L₀' + 1) + (Fin.last K₀).1, by omega⟩ : Fin ((L₀' + 1) + (K₀ + 1))) := by
          ext; simp
        rw [hlast, appendLayers_right]
        simp only [Φ_ext, Fin.snoc_last]
      have hlastA : appendLayers A₀ A_ext (Fin.last (L₀' + K₀)) = A_new := by
        have hlast : Fin.last (L₀' + K₀) =
            (⟨L₀' + (Fin.last K₀).1, by omega⟩ : Fin (L₀' + (K₀ + 1))) := by
          ext; simp
        rw [hlast, appendLayers_right]
        simp only [A_ext, Fin.snoc_last]
      have hcomp : composeAlternating ((L₀' + 1) + (K₀ + 1))
          (appendLayers Φ₀ Φ_ext)
          (fun l u ↦ toFixedWidthVec (appendLayers A₀ A_ext (finCongr (by omega) l)
            (ofFixedWidthVec u))) u₀ =
          Ψ (toFixedWidthVec (A_new (ofFixedWidthVec z₁))) := by
        let Φ_pre : Fin ((L₀' + K₀) + 1) →
            EuclideanSpace ℝ (Fin (d + 3)) → EuclideanSpace ℝ (Fin (d + 3)) :=
          fun i ↦ appendLayers Φ₀ Φ_ext₀ (finCongr (by omega) i)
        let A_pre : Fin (L₀' + K₀) →
            EuclideanSpace ℝ (Fin (d + 3)) → EuclideanSpace ℝ (Fin (d + 3)) :=
          fun i u ↦ toFixedWidthVec (appendLayers A₀ A_ext₀ i (ofFixedWidthVec u))
        have hz1_eq : z₁ = composeAlternating ((L₀' + K₀) + 1) Φ_pre A_pre u₀ := by
          have hm0 : (L₀' + 1) + K₀ = (L₀' + K₀) + 1 := by omega
          have hm0' : ((L₀' + 1) + K₀) - 1 = ((L₀' + K₀) + 1) - 1 := by omega
          refine (@composeAlternating_reidx _ ((L₀' + 1) + K₀) ((L₀' + K₀) + 1) hm0 hm0'
            (appendLayers Φ₀ Φ_ext₀)
            (fun l u ↦ toFixedWidthVec (appendLayers A₀ A_ext₀ (finCongr (by omega) l)
              (ofFixedWidthVec u))) u₀).symm.trans ?_
          congr 1
        have hm : ((L₀' + K₀) + 1) + 1 = (L₀' + 1) + (K₀ + 1) := by omega
        have hm' : (((L₀' + K₀) + 1) + 1) - 1 = ((L₀' + 1) + (K₀ + 1)) - 1 := by omega
        have hreidx := @composeAlternating_reidx _ (((L₀' + K₀) + 1) + 1)
          ((L₀' + 1) + (K₀ + 1)) hm hm'
          (Fin.snoc Φ_pre Ψ)
          (Fin.snoc A_pre (fun u ↦ toFixedWidthVec (A_new (ofFixedWidthVec u)))) u₀
        have hmatch : composeAlternating ((L₀' + 1) + (K₀ + 1))
            (appendLayers Φ₀ Φ_ext)
            (fun l u ↦ toFixedWidthVec (appendLayers A₀ A_ext (finCongr (by omega) l)
              (ofFixedWidthVec u))) u₀ =
            composeAlternating (((L₀' + K₀) + 1) + 1)
              (Fin.snoc Φ_pre Ψ)
              (Fin.snoc A_pre (fun u ↦ toFixedWidthVec (A_new (ofFixedWidthVec u)))) u₀ := by
          refine Eq.trans ?_ hreidx
          congr 1
          · have hm1 : (L₀' + K₀) + 1 = (L₀' + 1) + K₀ := by omega
            have hfunΦ :
                (fun k : Fin (((L₀' + K₀) + 1) + 1) ↦ appendLayers Φ₀ Φ_ext (finCongr hm k)) =
                Fin.snoc Φ_pre Ψ := by
              funext k
              refine Fin.lastCases ?_ (fun (j : Fin ((L₀' + K₀) + 1)) ↦ ?_) k
              · have hk : finCongr hm (Fin.last ((L₀' + K₀) + 1)) =
                    Fin.last ((L₀' + 1) + K₀) := by ext; simp
                rw [hk, hlastΦ]
                simp only [Fin.snoc_last]
              · have hk : finCongr hm j.castSucc = (finCongr hm1 j).castSucc := by
                  ext; simp [Fin.val_castSucc]
                rw [hk]
                simp only [Fin.snoc_castSucc]
                exact congr_fun hcastΦ (finCongr hm1 j)
            funext i
            have h1 := congr_fun hfunΦ (finCongr hm.symm i)
            have hi : finCongr hm (finCongr hm.symm i) = i := by ext; simp
            simpa only [hi] using h1
          · have hfunA :
                (fun (k : Fin (((L₀' + K₀) + 1) + 1 - 1)) u ↦
                  toFixedWidthVec (appendLayers A₀ A_ext (finCongr (by omega) k)
                    (ofFixedWidthVec u))) =
                Fin.snoc A_pre (fun u ↦ toFixedWidthVec (A_new (ofFixedWidthVec u))) := by
              funext k
              refine Fin.lastCases ?_ (fun (j : Fin (L₀' + K₀)) ↦ ?_) k
              · have hk : finCongr (by omega) (Fin.last (L₀' + K₀)) = Fin.last (L₀' + K₀) := by
                  ext; simp
                rw [hk, hlastA]
                simp only [Fin.snoc_last]
              · have hk : finCongr (by omega) j.castSucc = j.castSucc := by
                  ext; simp [Fin.val_castSucc]
                rw [hk]
                simp only [Fin.snoc_castSucc]
                funext u
                have h1 := congr_fun (congr_fun hcastA j) (ofFixedWidthVec u)
                simpa [A_pre] using congr_arg toFixedWidthVec h1
            funext i u
            have h1 := congr_fun (congr_fun hfunA (finCongr hm'.symm i)) u
            refine Eq.trans ?_ h1
            congr 3
        rw [hmatch, composeAlternating_snoc, ← hz1_eq]
      rw [hcomp]
      obtain ⟨hw0, hw1, hw2, hw_tail⟩ := hA_new_act z₁ x hz1_tail
      obtain ⟨_, hψ1, hψ2, hψ_tail⟩ := hΨ_act (toFixedWidthVec (A_new (ofFixedWidthVec z₁)))
      simp only [hψ1, hw0, hw1, hψ2, hw2]
      refine ⟨?_, ?_, ?_⟩
      · change min (inner ℝ (a (Fin.last (n + 1))) x + b (Fin.last (n + 1)))
            (z₁.ofLp ⟨1, by omega⟩) =
          Finset.univ.inf' Finset.univ_nonempty fun j : Fin (n + 2) ↦ inner ℝ (a j) x + b j
        rw [hz1_1]
        apply le_antisymm
        · refine Finset.le_inf' _ _ fun j _ ↦ ?_
          refine Fin.lastCases ?_ (fun i ↦ ?_) j
          · exact min_le_left _ _
          · exact (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ i))
        · refine le_min (Finset.inf'_le _ (Finset.mem_univ (Fin.last (n + 1)))) ?_
          refine Finset.le_inf' _ _ fun i _ ↦ ?_
          exact Finset.inf'_le _ (Finset.mem_univ i.castSucc)
      · exact hz1_2
      · exact fun j ↦ (hψ_tail j).trans (hw_tail j)

/-- **Theorem 4.2 (`thm:pwlGtilde`)**: every continuous piecewise affine 1-Lipschitz function
$f : \mathbb{R}^d \to \mathbb{R}$ belongs to
$\widetilde{\mathcal{G}}_{d,\mathrm{ReLU},d+3}(\mathbb{R}^d, \mathbb{R})$. -/
theorem mem_fixedWidthResNetSet_of_isPiecewiseAffine {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hpwl : IsPiecewiseAffine f) (hf : LipschitzWith 1 f) :
    f ∈ fixedWidthResNetSet d Real.relu d Set.univ := by
  obtain ⟨k, l, a, b, ha, hrepr⟩ := exists_max_min_affine_repr hpwl hf
  have hprefix : ∀ (m : ℕ) (hm : m ≤ k),
      ∃ (L' : ℕ)
        (Q : EuclideanSpace ℝ (Fin d) →
          EuclideanSpace ℝ (Σ i : Fin 4, Fin (fixedWidthBlocks d i)))
        (A : Fin L' →
          EuclideanSpace ℝ (Σ i : Fin 4, Fin (fixedWidthBlocks d i)) →
          EuclideanSpace ℝ (Σ i : Fin 4, Fin (fixedWidthBlocks d i)))
        (Φ : Fin (L' + 1) → EuclideanSpace ℝ (Fin (d + 3)) → EuclideanSpace ℝ (Fin (d + 3))),
        Q ∈ BlockLiftAffineConstrained d (fixedWidthBlocks d) ∧
        (∀ r, A r ∈ BlockAffineConstrained (fixedWidthBlocks d)) ∧
        (∀ r, Φ r ∈ extendedGradFlowLayerSet d Real.relu) ∧
        ∀ x : EuclideanSpace ℝ (Fin d),
          let z := composeAlternating (L' + 1) Φ
            (fun r u ↦ toFixedWidthVec (A r (ofFixedWidthVec u)))
            (toFixedWidthVec (Q x))
          z.ofLp ⟨0, by omega⟩ =
            ((Finset.univ.filter fun i : Fin (k + 1) ↦ (i : ℕ) ≤ m).sup'
              ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, Nat.zero_le m⟩⟩
              fun i ↦ Finset.univ.inf' Finset.univ_nonempty fun j ↦ inner ℝ (a i j) x + b i j) ∧
          z.ofLp ⟨2, by omega⟩ = z.ofLp ⟨0, by omega⟩ ∧
          ∀ j : Fin d, z.ofLp (Fin.addNat j 3) = x.ofLp j := by
    intro m
    induction m with
    | zero =>
      intro hm
      let i₀ : Fin (k + 1) := ⟨0, Nat.lt_of_le_of_lt hm (Nat.lt_succ_self k)⟩
      obtain ⟨L₀', Q₀, A₀, Φ₀, hQ₀, hA₀, hΦ₀, hspec₀⟩ :=
        fixedWidth_piece_inf_or_sup false (l i₀) (a i₀) (ha i₀) (b i₀) 0
      obtain ⟨A_cp, hA_cp_mem, hA_cp_act⟩ :=
        makeFixedWidthSlotAffine (Sum.inr ⟨1, by omega⟩) trivial ⟨1, by omega⟩
          (Sum.inr ⟨1, by omega⟩)
      obtain ⟨Ψ, hΨ_mem, hΨ_act⟩ := maxMinIdLayer d
      let A_snoc : Fin (L₀' + 1) →
          EuclideanSpace ℝ (Σ i : Fin 4, Fin (fixedWidthBlocks d i)) →
          EuclideanSpace ℝ (Σ i : Fin 4, Fin (fixedWidthBlocks d i)) :=
        Fin.snoc A₀ A_cp
      let Φ_snoc : Fin (L₀' + 2) →
          EuclideanSpace ℝ (Fin (d + 3)) → EuclideanSpace ℝ (Fin (d + 3)) :=
        Fin.snoc Φ₀ Ψ
      refine ⟨L₀' + 1, Q₀, A_snoc, Φ_snoc, hQ₀, ?_, ?_, ?_⟩
      · intro r
        refine Fin.lastCases ?_ (fun j ↦ ?_) r
        · simp only [A_snoc, Fin.snoc_last]; exact hA_cp_mem
        · simp only [A_snoc, Fin.snoc_castSucc]; exact hA₀ j
      · intro r
        refine Fin.lastCases ?_ (fun j ↦ ?_) r
        · simp only [Φ_snoc, Fin.snoc_last]; exact hΨ_mem
        · simp only [Φ_snoc, Fin.snoc_castSucc]; exact hΦ₀ j
      · intro x
        let z₀ := composeAlternating (L₀' + 1) Φ₀
          (fun r u ↦ toFixedWidthVec (A₀ r (ofFixedWidthVec u))) (toFixedWidthVec (Q₀ x))
        obtain ⟨hz₀_1, _, hz₀_tail⟩ := hspec₀ x
        simp only [Bool.false_eq_true, ↓reduceIte] at hz₀_1
        have hcomp : composeAlternating (L₀' + 2) Φ_snoc
            (fun r u ↦ toFixedWidthVec (A_snoc r (ofFixedWidthVec u)))
            (toFixedWidthVec (Q₀ x)) =
            Ψ (toFixedWidthVec (A_cp (ofFixedWidthVec z₀))) := by
          rw [composeAlternating_succ_succ]
          simp only [Φ_snoc, A_snoc, Fin.snoc_last, Fin.snoc_castSucc]
          rfl
        rw [hcomp]
        obtain ⟨hw0, hw1, hw2, hw_tail⟩ := hA_cp_act z₀ x hz₀_tail
        obtain ⟨hψ0, _, hψ2, hψ_tail⟩ := hΨ_act (toFixedWidthVec (A_cp (ofFixedWidthVec z₀)))
        have hset : (Finset.univ.filter fun i : Fin (k + 1) ↦ (i : ℕ) ≤ 0) = {i₀} := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff, i₀]
          omega
        simp only [hψ0, hw0, hw1, max_self, hψ2, hw2, hψ_tail, hw_tail, true_and]
        rw [hz₀_1]
        simp_rw [hset]
        simp
    | succ m ih =>
      intro hm
      obtain ⟨L₀', Q₀, A₀, Φ₀, hQ₀, hA₀, hΦ₀, hspec₀⟩ := ih (Nat.le_of_succ_le hm)
      let i_m : Fin (k + 1) := ⟨m + 1, Nat.lt_of_le_of_lt hm (Nat.lt_succ_self k)⟩
      obtain ⟨K, A_ext, Φ_ext, hA_ext, hΦ_ext, hpiece_act⟩ :=
        appendFixedWidthPieceInf (l i_m) (a i_m) (ha i_m) (b i_m)
      obtain ⟨A_mrg, hA_mrg_mem, hA_mrg_act⟩ :=
        makeFixedWidthSlotAffine (Sum.inr ⟨2, by omega⟩) trivial ⟨1, by omega⟩
          (Sum.inr ⟨2, by omega⟩)
      obtain ⟨A_cp, hA_cp_mem, hA_cp_act⟩ :=
        makeFixedWidthSlotAffine (Sum.inr ⟨0, by omega⟩) trivial ⟨0, by omega⟩
          (Sum.inr ⟨0, by omega⟩)
      obtain ⟨Ψ, hΨ_mem, hΨ_act⟩ := maxMinIdLayer d
      let A₁ : Fin (L₀' + K) →
          EuclideanSpace ℝ (Σ i : Fin 4, Fin (fixedWidthBlocks d i)) →
          EuclideanSpace ℝ (Σ i : Fin 4, Fin (fixedWidthBlocks d i)) :=
        appendLayers A₀ A_ext
      let Φ₁ : Fin ((L₀' + 1) + K) →
          EuclideanSpace ℝ (Fin (d + 3)) → EuclideanSpace ℝ (Fin (d + 3)) :=
        appendLayers Φ₀ Φ_ext
      let A₂ : Fin ((L₀' + K) + 1) →
          EuclideanSpace ℝ (Σ i : Fin 4, Fin (fixedWidthBlocks d i)) →
          EuclideanSpace ℝ (Σ i : Fin 4, Fin (fixedWidthBlocks d i)) :=
        Fin.snoc A₁ A_mrg
      let Φ₂ : Fin (((L₀' + 1) + K) + 1) →
          EuclideanSpace ℝ (Fin (d + 3)) → EuclideanSpace ℝ (Fin (d + 3)) :=
        Fin.snoc Φ₁ Ψ
      let A₃ : Fin (((L₀' + K) + 1) + 1) →
          EuclideanSpace ℝ (Σ i : Fin 4, Fin (fixedWidthBlocks d i)) →
          EuclideanSpace ℝ (Σ i : Fin 4, Fin (fixedWidthBlocks d i)) :=
        Fin.snoc A₂ A_cp
      let Φ₃ : Fin ((((L₀' + 1) + K) + 1) + 1) →
          EuclideanSpace ℝ (Fin (d + 3)) → EuclideanSpace ℝ (Fin (d + 3)) :=
        Fin.snoc Φ₂ Ψ
      have hA₁ : ∀ r, A₁ r ∈ BlockAffineConstrained (fixedWidthBlocks d) := fun r ↦ by
        dsimp only [A₁, appendLayers]
        split_ifs with hlt
        · exact hA₀ ⟨r.1, hlt⟩
        · exact hA_ext ⟨r.1 - L₀', by omega⟩
      have hΦ₁ : ∀ r, Φ₁ r ∈ extendedGradFlowLayerSet d Real.relu := fun r ↦ by
        dsimp only [Φ₁, appendLayers]
        split_ifs with hlt
        · exact hΦ₀ ⟨r.1, hlt⟩
        · exact hΦ_ext ⟨r.1 - (L₀' + 1), by omega⟩
      have hA₂ : ∀ r, A₂ r ∈ BlockAffineConstrained (fixedWidthBlocks d) := fun r ↦
        Fin.lastCases (by simp only [A₂, Fin.snoc_last]; exact hA_mrg_mem)
          (fun j ↦ by simp only [A₂, Fin.snoc_castSucc]; exact hA₁ j) r
      have hΦ₂ : ∀ r, Φ₂ r ∈ extendedGradFlowLayerSet d Real.relu := fun r ↦
        Fin.lastCases (by simp only [Φ₂, Fin.snoc_last]; exact hΨ_mem)
          (fun j ↦ by simp only [Φ₂, Fin.snoc_castSucc]; exact hΦ₁ j) r
      have hA₃ : ∀ r, A₃ r ∈ BlockAffineConstrained (fixedWidthBlocks d) := fun r ↦
        Fin.lastCases (by simp only [A₃, Fin.snoc_last]; exact hA_cp_mem)
          (fun j ↦ by simp only [A₃, Fin.snoc_castSucc]; exact hA₂ j) r
      have hΦ₃ : ∀ r, Φ₃ r ∈ extendedGradFlowLayerSet d Real.relu := fun r ↦
        Fin.lastCases (by simp only [Φ₃, Fin.snoc_last]; exact hΨ_mem)
          (fun j ↦ by simp only [Φ₃, Fin.snoc_castSucc]; exact hΦ₂ j) r
      let Φ₃' : Fin ((((L₀' + K) + 1) + 1) + 1) →
          EuclideanSpace ℝ (Fin (d + 3)) → EuclideanSpace ℝ (Fin (d + 3)) :=
        fun r ↦ Φ₃ (finCongr (by omega) r)
      refine ⟨((L₀' + K) + 1) + 1, Q₀, A₃, Φ₃', hQ₀, hA₃, fun r ↦ hΦ₃ _, ?_⟩
      intro x
      let z₀ := composeAlternating (L₀' + 1) Φ₀
        (fun r u ↦ toFixedWidthVec (A₀ r (ofFixedWidthVec u))) (toFixedWidthVec (Q₀ x))
      obtain ⟨hz₀_0, hz₀_2, hz₀_tail⟩ := hspec₀ x
      obtain ⟨hz₁_1, hz₁_2, hz₁_tail⟩ := hpiece_act L₀' A₀ Φ₀ (toFixedWidthVec (Q₀ x)) x hz₀_tail
      let z₁ := composeAlternating ((L₀' + 1) + K) (appendLayers Φ₀ Φ_ext)
        (fun l u ↦ toFixedWidthVec (appendLayers A₀ A_ext (finCongr (by omega) l)
          (ofFixedWidthVec u))) (toFixedWidthVec (Q₀ x))
      let Φ₁' : Fin ((L₀' + K) + 1) →
          EuclideanSpace ℝ (Fin (d + 3)) → EuclideanSpace ℝ (Fin (d + 3)) :=
        fun i ↦ Φ₁ (finCongr (by omega) i)
      let A₁' : Fin (L₀' + K) →
          EuclideanSpace ℝ (Fin (d + 3)) → EuclideanSpace ℝ (Fin (d + 3)) :=
        fun i u ↦ toFixedWidthVec (A₁ i (ofFixedWidthVec u))
      have hz1_eq : z₁ = composeAlternating ((L₀' + K) + 1) Φ₁' A₁' (toFixedWidthVec (Q₀ x)) := by
        have hm0 : (L₀' + 1) + K = (L₀' + K) + 1 := by omega
        have hm0' : ((L₀' + 1) + K) - 1 = ((L₀' + K) + 1) - 1 := by omega
        refine (@composeAlternating_reidx _ ((L₀' + 1) + K) ((L₀' + K) + 1) hm0 hm0'
          (appendLayers Φ₀ Φ_ext)
          (fun l u ↦ toFixedWidthVec (appendLayers A₀ A_ext (finCongr (by omega) l)
            (ofFixedWidthVec u))) (toFixedWidthVec (Q₀ x))).symm.trans ?_
        congr 1
      let Φ₂' : Fin (((L₀' + K) + 1) + 1) →
          EuclideanSpace ℝ (Fin (d + 3)) → EuclideanSpace ℝ (Fin (d + 3)) :=
        Fin.snoc Φ₁' Ψ
      have hcomp2 : composeAlternating (((L₀' + K) + 1) + 1) Φ₂'
          (fun r u ↦ toFixedWidthVec (A₂ r (ofFixedWidthVec u)))
          (toFixedWidthVec (Q₀ x)) =
          Ψ (toFixedWidthVec (A_mrg (ofFixedWidthVec z₁))) := by
        have hA2 : (fun (r : Fin ((L₀' + K) + 1)) (u : EuclideanSpace ℝ (Fin (d + 3))) ↦
            toFixedWidthVec (A₂ r (ofFixedWidthVec u))) =
            Fin.snoc A₁' (fun u ↦ toFixedWidthVec (A_mrg (ofFixedWidthVec u))) := by
          ext i u
          refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [A₂, A₁']
        change composeAlternating (((L₀' + K) + 1) + 1) (Fin.snoc Φ₁' Ψ)
          (fun (r : Fin ((L₀' + K) + 1)) (u : EuclideanSpace ℝ (Fin (d + 3))) ↦
            toFixedWidthVec (A₂ r (ofFixedWidthVec u))) (toFixedWidthVec (Q₀ x)) = _
        rw [hA2]
        exact (composeAlternating_snoc Φ₁' A₁' Ψ
          (fun u ↦ toFixedWidthVec (A_mrg (ofFixedWidthVec u)))
          (toFixedWidthVec (Q₀ x))).trans (by rw [← hz1_eq])
      have hcomp3 : composeAlternating ((((L₀' + K) + 1) + 1) + 1) Φ₃'
          (fun r u ↦ toFixedWidthVec (A₃ r (ofFixedWidthVec u))) (toFixedWidthVec (Q₀ x)) =
          Ψ (toFixedWidthVec (A_cp (ofFixedWidthVec
            (Ψ (toFixedWidthVec (A_mrg (ofFixedWidthVec z₁))))))) := by
        have hPhi3 : Φ₃' = Fin.snoc Φ₂' Ψ := by
          ext i idx
          refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · have hi : finCongr (by omega) (Fin.last (((L₀' + K) + 1) + 1)) =
                Fin.last (((L₀' + 1) + K) + 1) := by ext; simp
            dsimp only [Φ₃']
            rw [hi, Fin.snoc_last]
            simp only [Φ₃, Fin.snoc_last]
          · have hi : finCongr (by omega) j.castSucc =
                (finCongr (by omega : ((L₀' + K) + 1) + 1 = ((L₀' + 1) + K) + 1) j).castSucc := by
              ext; simp
            dsimp only [Φ₃']
            rw [hi, Fin.snoc_castSucc]
            simp only [Φ₃, Φ₂', Φ₂, Φ₁']
            refine Fin.lastCases ?_ (fun r ↦ ?_) j
            · have hr : finCongr (by omega : ((L₀' + K) + 1) + 1 = ((L₀' + 1) + K) + 1)
                  (Fin.last ((L₀' + K) + 1)) = Fin.last ((L₀' + 1) + K) := by ext; simp
              rw [hr, Fin.snoc_castSucc, Fin.snoc_last, Fin.snoc_last]
            · have hr : finCongr (by omega : ((L₀' + K) + 1) + 1 = ((L₀' + 1) + K) + 1)
                  r.castSucc =
                  (finCongr (by omega : (L₀' + K) + 1 = (L₀' + 1) + K) r).castSucc := by
                ext; simp
              rw [hr, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
        rw [hPhi3, composeAlternating_succ_succ]
        simp only [Fin.snoc_last, Fin.snoc_castSucc, A₃]
        congr 1
        exact congrArg (fun w ↦ toFixedWidthVec (A_cp (ofFixedWidthVec w))) hcomp2
      rw [hcomp3]
      obtain ⟨hwm0, hwm1, _, hwm_tail⟩ := hA_mrg_act z₁ x hz₁_tail
      obtain ⟨hψm0, _, _, hψm_tail⟩ := hΨ_act (toFixedWidthVec (A_mrg (ofFixedWidthVec z₁)))
      obtain ⟨hwc0, hwc1, hwc2, hwc_tail⟩ :=
        hA_cp_act (Ψ (toFixedWidthVec (A_mrg (ofFixedWidthVec z₁)))) x (fun j ↦ by
          rw [hψm_tail, hwm_tail])
      obtain ⟨hψc0, _, hψc2, hψc_tail⟩ :=
        hΨ_act (toFixedWidthVec (A_cp (ofFixedWidthVec
          (Ψ (toFixedWidthVec (A_mrg (ofFixedWidthVec z₁)))))))
      have hval0 : (Ψ (toFixedWidthVec (A_mrg (ofFixedWidthVec z₁)))).ofLp ⟨0, by omega⟩ =
          ((Finset.univ.filter fun i : Fin (k + 1) ↦ (i : ℕ) ≤ m + 1).sup'
            ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, Nat.zero_le (m + 1)⟩⟩
            fun i ↦ Finset.univ.inf' Finset.univ_nonempty fun j ↦ inner ℝ (a i j) x + b i j) := by
        rw [hψm0, hwm0, hwm1]
        change max (z₁.ofLp ⟨2, by omega⟩) (z₁.ofLp ⟨1, by omega⟩) = _
        rw [hz₁_2, hz₀_2, hz₀_0, hz₁_1, max_comm]
        let g : Fin (k + 1) → ℝ := fun i ↦
          Finset.univ.inf' Finset.univ_nonempty fun j ↦ inner ℝ (a i j) x + b i j
        change max (g i_m)
            ((Finset.univ.filter fun i : Fin (k + 1) ↦ (i : ℕ) ≤ m).sup' _ g) =
          (Finset.univ.filter fun i : Fin (k + 1) ↦ (i : ℕ) ≤ m + 1).sup' _ g
        apply le_antisymm
        · refine max_le ?_ ?_
          · exact Finset.le_sup' g (Finset.mem_filter.mpr ⟨Finset.mem_univ i_m, by simp [i_m]⟩)
          · refine Finset.sup'_le _ _ fun i hi ↦ ?_
            have hi' : (i : ℕ) ≤ m := (Finset.mem_filter.mp hi).2
            exact Finset.le_sup' g (Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩)
        · refine Finset.sup'_le _ _ fun i hi ↦ ?_
          have hi' : (i : ℕ) ≤ m + 1 := (Finset.mem_filter.mp hi).2
          rcases Nat.eq_or_lt_of_le hi' with heq | hlt
          · have hi_eq : i = i_m := Fin.ext heq
            rw [hi_eq]
            exact le_max_left _ _
          · refine le_max_of_le_right ?_
            exact Finset.le_sup' g
              (Finset.mem_filter.mpr ⟨Finset.mem_univ i, Nat.lt_succ_iff.mp hlt⟩)
      simp only [hψc0, hwc0, hwc1, max_self, hψc2, hwc2, hψc_tail, hwc_tail]
      exact ⟨hval0, trivial, fun _ ↦ trivial⟩
  obtain ⟨L', Q, A, Φ, hQ, hA, hΦ, hspec⟩ := hprefix k le_rfl
  let v : EuclideanSpace ℝ (Σ i : Fin 4, Fin (fixedWidthBlocks d i)) :=
    ofFixedWidthVec (toLp 2 (Pi.single ⟨0, by omega⟩ 1))
  refine ⟨L' + 1, Q, v, A, Φ, hQ, l1Norm_ofFixedWidthVec_single_le_one ⟨0, by omega⟩,
    hA, hΦ, ?_⟩
  ext x
  obtain ⟨h0, _, _⟩ := hspec x
  have hset : (Finset.univ.filter fun i : Fin (k + 1) ↦ (i : ℕ) ≤ k) = Finset.univ := by
    ext i
    simp [Nat.lt_succ_iff.mp i.isLt]
  simp_rw [hset] at h0
  rw [hrepr x, ← h0]
  exact (inner_ofFixedWidthVec_single ⟨0, by omega⟩ _).symm

/-- **Theorem 4.1 (`thm:gradFixedInner`)**: on any compact set $\mathcal{X} \subset \mathbb{R}^d$,
the fixed-width class $\widetilde{\mathcal{G}}_{d,\mathrm{ReLU},d+3}(\mathcal{X}, \mathbb{R})$ of
width $h = d + 3$ is uniformly dense in $\mathcal{C}_1(\mathcal{X}, \mathbb{R})$. -/
theorem fixedWidthResNetSet_universalApprox (d : ℕ) {X : Set (EuclideanSpace ℝ (Fin d))}
    (hX_comp : IsCompact X) :
    HasUniversalApprox X (fixedWidthResNetSet d Real.relu d X) := by
  intro f hf ε hε
  obtain ⟨g, hg_pwl, hfg⟩ := piecewiseAffine1Lip_universalApprox d hX_comp f hf ε hε
  refine ⟨g, ?_, hfg⟩
  exact mem_fixedWidthResNetSet_of_isPiecewiseAffine hg_pwl.1 hg_pwl.2

end FixedWidthRepresentationAndApproximation

end Papers.arxiv_2505_12003
