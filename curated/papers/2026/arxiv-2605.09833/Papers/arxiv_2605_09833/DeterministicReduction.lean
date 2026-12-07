module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nam Nguyen, Hassan Tavakoli, An Vuong,
   Thinh Nguyen, Bella Bose, "Cross-Domain Lossy Compression via Constrained Minimum Entropy
   Coupling", arXiv:2605.09833 (v1), https://arxiv.org/abs/2605.09833. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_09833.ProblemFormulation

/-!
# Deterministic Common-Randomness Reduction for MEC-B-R

Formalization of Theorem 1 and Appendix A of `arXiv:2605.09833v1`: under shared common
randomness $U$,
eliminating the intermediate stochastic representation $Z$ and restricting to deterministic encoders
$Y = g(X, U)$ leaves the rate-constrained minimum entropy coupling objective
$\mathcal{I}_{\mathrm{MEC\text{-}B\text{-}R}}(p_X, p_Y, R)$ unchanged.

## Main declarations

- `Papers.arxiv_2605_09833.functionalSeedPMF`: product probability mass function on function
  space `A → W` realizing a finite Markov kernel `K : A → PMF W`.
- `Papers.arxiv_2605_09833.functional_representation_splitting`: constructive finite functional
  representation lemma showing `f ↦ f a` pushes `functionalSeedPMF K` forward to `K a`.
- `Papers.arxiv_2605_09833.mecbrFeasible_of_mecbrDetFeasible`: embedding of any deterministic
  coupling in `MECBRDetFeasible` into `MECBRFeasible` via $Z = Y$.
- `Papers.arxiv_2605_09833.iMECBRDet_le_iMECBR`: converse inequality
  $\mathcal{I}_{\mathrm{MEC\text{-}B\text{-}R}}^{\mathrm{det}}(p_X, p_Y, R) \le
  \mathcal{I}_{\mathrm{MEC\text{-}B\text{-}R}}(p_X, p_Y, R)$.
- `Papers.arxiv_2605_09833.iMECBR_le_iMECBRDet`: achievability / upper bound
  $\mathcal{I}_{\mathrm{MEC\text{-}B\text{-}R}}(p_X, p_Y, R) \le
  \mathcal{I}_{\mathrm{MEC\text{-}B\text{-}R}}^{\mathrm{det}}(p_X, p_Y, R)$ via double functional
  representation splitting.
- `Papers.arxiv_2605_09833.iMECBR_eq_iMECBRDet`: Theorem 1,
  $\mathcal{I}_{\mathrm{MEC\text{-}B\text{-}R}}(p_X, p_Y, R) =
  \mathcal{I}_{\mathrm{MEC\text{-}B\text{-}R}}^{\mathrm{det}}(p_X, p_Y, R)$.

## Source correspondence

In `main.tex` (`arXiv:2605.09833v1`):
- Section III.A, Theorem 1 (`\label{thm:oneshot_random}`,
  Eq. `\eqref{prob:mecb_randomness_deterministic_convert}`): `iMECBR_eq_iMECBRDet`.
- Appendix A:
  - Converse: `mecbrFeasible_of_mecbrDetFeasible`, `iMECBRDet_le_iMECBR`.
  - Functional representation splitting: `functionalSeedPMF`,
    `functional_representation_splitting`.
  - Upper bound: `iMECBR_le_iMECBRDet`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory

namespace Papers.arxiv_2605_09833

section InfoHelpers

/-- Conditional data-processing under a joint deterministic map on the target variable:
$H(f(X, Y) \mid Y) \le H(X \mid Y)$ for any function $f : \alpha \times \beta \to \delta$. -/
lemma pmfCondEntropy_map_fst_dep_le {α β δ : Type*} [Fintype α] [Fintype β] [Fintype δ]
    (p : PMF (α × β)) (f : α → β → δ) :
    pmfCondEntropy (p.map (fun q ↦ (f q.1 q.2, q.2))) ≤ pmfCondEntropy p := by
  have h1 := pmfShannonEntropyReal_eq_snd_add_pmfCondEntropy (p.map (fun q ↦ (f q.1 q.2, q.2)))
  have h2 := pmfShannonEntropyReal_eq_snd_add_pmfCondEntropy p
  have hsnd : (p.map (fun q ↦ (f q.1 q.2, q.2))).map Prod.snd = p.map Prod.snd := by
    rw [PMF.map_comp]; rfl
  have hle := pmfShannonEntropyReal_map_le p (fun q ↦ (f q.1 q.2, q.2))
  rw [hsnd] at h1
  linarith

/-- Mutual information vanishes for an independent product distribution: if
$p(a, b) = p_A(a)\,p_B(b)$ for all $(a, b)$, then $I(A; B) = 0$. -/
lemma pmfMutualInfo_of_prod {α β : Type*} [Fintype α] [Fintype β]
    (pA : PMF α) (pB : PMF β) (p : PMF (α × β))
    (hp : ∀ a b, p (a, b) = pA a * pB b) :
    pmfMutualInfo p = 0 := by
  have hfst : p.map Prod.fst = pA := by
    rw [PMF.map_fst_eq_iff_fintype]
    intro a
    simp_rw [hp, ← Finset.mul_sum]
    have hsumB : ∑ b : β, pB b = 1 := (tsum_fintype _).symm.trans pB.tsum_coe
    rw [hsumB, mul_one]
  have hcond : pmfCondEntropy p = pmfShannonEntropyReal pA := by
    rw [pmfCondEntropy_kernel pB (fun _ ↦ pA) p (fun a b ↦ by rw [hp, mul_comm]),
      ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  rw [pmfMutualInfo_eq_fst_sub_cond, hfst, hcond, sub_self]

end InfoHelpers

section FunctionalRepresentation

/-- Product probability mass function over deterministic functions `A → W` induced by a finite
Markov kernel `K : A → PMF W`, assigning mass $\prod_{a \in A} K(a)(f(a))$ to $f : A \to W$. -/
@[expose] def functionalSeedPMF {A W : Type*} [Fintype A] [DecidableEq A] [Fintype W]
    (K : A → PMF W) : PMF (A → W) :=
  PMF.ofFintype (fun f : A → W ↦ ∏ a : A, K a (f a)) (by
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun a _ ↦ (tsum_fintype _).symm.trans (K a).tsum_coe)

/-- Definitional unfolding of `functionalSeedPMF`. -/
lemma functionalSeedPMF_def {A W : Type*} [Fintype A] [DecidableEq A] [Fintype W]
    (K : A → PMF W) :
    functionalSeedPMF K =
      PMF.ofFintype (fun f : A → W ↦ ∏ a : A, K a (f a)) (by
        rw [← Fintype.prod_sum]
        exact Finset.prod_eq_one fun a _ ↦ (tsum_fintype _).symm.trans (K a).tsum_coe) := rfl

/-- Pointwise probability mass of `functionalSeedPMF K` at `f : A → W`. -/
@[simp, grind =] lemma functionalSeedPMF_apply {A W : Type*} [Fintype A] [DecidableEq A] [Fintype W]
    (K : A → PMF W) (f : A → W) :
    functionalSeedPMF K f = ∏ a : A, K a (f a) := rfl

/-- Constructive finite functional representation lemma: for any Markov kernel `K : A → PMF W` on
finite alphabets, evaluating a random function `f : A → W` distributed according to
`functionalSeedPMF K` at `a₀ : A` has distribution `K a₀`. -/
theorem functional_representation_splitting {A W : Type*} [Fintype A] [DecidableEq A] [Fintype W]
    (K : A → PMF W) (a₀ : A) :
    (functionalSeedPMF K).map (fun f : A → W ↦ f a₀) = K a₀ := by
  classical
  ext w
  let g : A → W → ℝ≥0∞ := fun a y ↦ if a = a₀ then (if y = w then K a₀ w else 0) else K a y
  have hprod : ∀ f : A → W,
      (if f a₀ = w then ∏ a : A, K a (f a) else 0) = ∏ a : A, g a (f a) := by
    intro f
    by_cases hf : f a₀ = w
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hf).elim)]
      refine Finset.prod_congr rfl fun a _ ↦ ?_
      by_cases ha : a = a₀
      · subst ha; simp [g, hf]
      · simp [g, ha]
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hf h).elim), eq_comm]
      refine Finset.prod_eq_zero (Finset.mem_univ a₀) ?_
      simp [g, hf]
  have hsum_a₀ : ∑ y : W, g a₀ y = K a₀ w := by
    simp [g]
  calc (functionalSeedPMF K).map (fun f : A → W ↦ f a₀) w
      = ∑ f : A → W, if f a₀ = w then ∏ a : A, K a (f a) else 0 := by
          rw [PMF.map_apply, tsum_fintype]
          refine Finset.sum_congr rfl fun f _ ↦ ?_
          simp [eq_comm]
    _ = ∑ f : A → W, ∏ a : A, g a (f a) :=
          Finset.sum_congr rfl fun f _ ↦ hprod f
    _ = ∏ a : A, ∑ y : W, g a y := (Fintype.prod_sum g).symm
    _ = ∑ y : W, g a₀ y := by
          refine Finset.prod_eq_single a₀ (fun a _ ha ↦ ?_)
            (fun h ↦ (h (Finset.mem_univ a₀)).elim)
          simp only [g, ha, ↓reduceIte]
          exact (tsum_fintype _).symm.trans (K a).tsum_coe
    _ = K a₀ w := hsum_a₀

/-- Sum form of `functional_representation_splitting`: summing `functionalSeedPMF K f` over all
functions `f : A → W` satisfying `f a = w` equals `K a w`. -/
lemma sum_functionalSeedPMF_ite_eq {A W : Type*} [Fintype A] [DecidableEq A] [Fintype W]
    [DecidableEq W] (K : A → PMF W) (a : A) (w : W) :
    (∑ f : A → W, if f a = w then functionalSeedPMF K f else 0) = K a w := by
  have h := DFunLike.congr_fun (functional_representation_splitting K a) w
  rw [PMF.map_apply, tsum_fintype] at h
  refine (Finset.sum_congr rfl fun f _ ↦ ?_).trans h
  simp [eq_comm]

end FunctionalRepresentation

section Theorem1DeterministicReduction

universe u v

/-- Objective set of `iMECBRDet` is bounded above by `min (H(pX)) (H(pY))`. -/
lemma iMECBRDet_bddAbove {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]
    (pX : PMF X) (pY : PMF Y) (R : ℝ) :
    BddAbove {v : ℝ | ∃ (U : Type (max u v)) (_ : Fintype U) (pUXY : PMF (U × X × Y)),
      MECBRDetFeasible pX pY R pUXY ∧
      v = pmfMutualInfo (pUXY.map (fun t ↦ (t.2.1, t.2.2)))} := by
  refine ⟨min (pmfShannonEntropyReal pX) (pmfShannonEntropyReal pY), ?_⟩
  rintro v ⟨U, _, pUXY, ⟨⟨hX, hY, _⟩, _⟩, rfl⟩
  have hm := pmfMutualInfo_le_min_entropies (pUXY.map (fun t ↦ (t.2.1, t.2.2)))
  rw [PMF.map_comp, PMF.map_comp] at hm
  have hf1 : (Prod.fst ∘ fun t : U × X × Y ↦ (t.2.1, t.2.2)) = fun t ↦ t.2.1 := rfl
  have hf2 : (Prod.snd ∘ fun t : U × X × Y ↦ (t.2.1, t.2.2)) = fun t ↦ t.2.2 := rfl
  rw [hf1, hf2, hX, hY] at hm
  exact hm

/-- Helper embedding a deterministic `MECBRDetFeasible` distribution `pUXY` into `MECBRFeasible`
along any equivalence `e : Y ≃ Z` by setting $Z = e(Y)$ and $p_{Y \mid Z, U}(y \mid z, u) =
\delta_{y, e^{-1}(z)}$. -/
private lemma mecbrFeasible_embed_equiv {U X Y Z : Type*} [Fintype U] [Fintype X] [Fintype Y]
    [Fintype Z] (pX : PMF X) (pY : PMF Y) (R : ℝ) (pUXY : PMF (U × X × Y))
    (hdet : MECBRDetFeasible pX pY R pUXY) (e : Y ≃ Z) :
    let pUXZY : PMF (U × X × Z × Y) := pUXY.map (fun t ↦ (t.1, t.2.1, e t.2.2, t.2.2))
    MECBRFeasible pX pY R pUXZY ∧
      pmfMutualInfo (pUXZY.map (fun t ↦ (t.2.1, t.2.2.2))) =
        pmfMutualInfo (pUXY.map (fun t ↦ (t.2.1, t.2.2))) := by
  classical
  intro pUXZY
  rcases hdet with ⟨⟨hX, hY, pU, pY_XU, hfac⟩, _, _, hR⟩
  have hX' : pUXZY.map (fun t ↦ t.2.1) = pX := by
    rw [PMF.map_comp]; exact hX
  have hY' : pUXZY.map (fun t ↦ t.2.2.2) = pY := by
    rw [PMF.map_comp]; exact hY
  let pZ_XU : U × X → PMF Z := fun ux ↦ (pY_XU ux).map e
  let pY_ZU : U × Z → PMF Y := fun uz ↦ PMF.pure (e.symm uz.2)
  have hfac' : ∀ u x z y, pUXZY (u, x, z, y) = pU u * pX x * pZ_XU (u, x) z * pY_ZU (u, z) y := by
    intro u x z y
    have hpZ : pZ_XU (u, x) z = pY_XU (u, x) (e.symm z) := by
      rw [PMF.map_apply, tsum_eq_single (e.symm z)]
      · simp
      · intro y' hy'
        have hne : z ≠ e y' := fun h ↦ hy' (e.symm_apply_eq.2 h).symm
        simp [hne]
    by_cases hy : y = e.symm z
    · subst hy
      have hsingle : pUXZY (u, x, z, e.symm z) = pUXY (u, x, e.symm z) := by
        rw [PMF.map_apply, tsum_eq_single (u, x, e.symm z)]
        · simp
        · rintro ⟨u', x', y'⟩ hne
          have hnot : ¬(u' = u ∧ x' = x ∧ y' = e.symm z) := fun h ↦ hne (by ext <;> simp [h])
          simp only [Prod.mk.injEq, ite_eq_right_iff]
          intro h
          exact (hnot ⟨h.1.symm, h.2.1.symm, h.2.2.2.symm⟩).elim
      rw [hsingle, hfac, hpZ]
      simp [pY_ZU]
    · have hzero : pUXZY (u, x, z, y) = 0 := by
        rw [PMF.map_apply, tsum_fintype]
        refine Finset.sum_eq_zero fun t _ ↦ ?_
        simp only [Prod.mk.injEq, ite_eq_right_iff]
        intro h
        exact (hy (h.2.2.2.trans (e.eq_symm_apply.2 h.2.2.1.symm))).elim
      have hpY0 : pY_ZU (u, z) y = 0 := by
        simp [pY_ZU, hy]
      rw [hzero, hpY0, mul_zero]
  have hCondZ : pmfCondEntropy (pUXZY.map (fun t ↦ (t.2.2.1, t.1))) ≤ R := by
    have hcomp : pUXZY.map (fun t ↦ (t.2.2.1, t.1)) =
        (pUXY.map (fun t ↦ (t.2.2, t.1))).map (Prod.map e id) := by
      rw [PMF.map_comp, PMF.map_comp]; rfl
    rw [hcomp]
    exact (pmfCondEntropy_map_fst_dep_le (pUXY.map (fun t ↦ (t.2.2, t.1)))
      (fun y _ ↦ e y)).trans hR
  have hMI : pmfMutualInfo (pUXZY.map (fun t ↦ (t.2.1, t.2.2.2))) =
      pmfMutualInfo (pUXY.map (fun t ↦ (t.2.1, t.2.2))) := by
    rw [PMF.map_comp]; rfl
  exact ⟨⟨⟨hX', hY', pU, pZ_XU, pY_ZU, hfac'⟩, hCondZ⟩, hMI⟩

/-- Converse embedding (Appendix A): every deterministic coupling `pUXY` satisfying
`MECBRDetFeasible pX pY R pUXY` induces a feasible `MECBRFeasible` coupling with $Z = Y$ and
identical `(X, Y)` mutual information. -/
theorem mecbrFeasible_of_mecbrDetFeasible {U X Y : Type*} [Fintype U] [Fintype X] [Fintype Y]
    (pX : PMF X) (pY : PMF Y) (R : ℝ) (pUXY : PMF (U × X × Y))
    (hdet : MECBRDetFeasible pX pY R pUXY) :
    let pUXZY : PMF (U × X × Y × Y) := pUXY.map (fun t ↦ (t.1, t.2.1, t.2.2, t.2.2))
    MECBRFeasible pX pY R pUXZY ∧
      pmfMutualInfo (pUXZY.map (fun t ↦ (t.2.1, t.2.2.2))) =
        pmfMutualInfo (pUXY.map (fun t ↦ (t.2.1, t.2.2))) :=
  mecbrFeasible_embed_equiv pX pY R pUXY hdet (Equiv.refl Y)

/-- Converse bound in Theorem 1 (Appendix A): whenever the deterministic feasible set is nonempty,
$\mathcal{I}_{\mathrm{MEC\text{-}B\text{-}R}}^{\mathrm{det}}(p_X, p_Y, R) \le
\mathcal{I}_{\mathrm{MEC\text{-}B\text{-}R}}(p_X, p_Y, R)$. -/
theorem iMECBRDet_le_iMECBR {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]
    (pX : PMF X) (pY : PMF Y) (R : ℝ)
    (hne : ∃ (U : Type (max u v)) (_ : Fintype U) (pUXY : PMF (U × X × Y)),
      MECBRDetFeasible pX pY R pUXY) :
    iMECBRDet pX pY R ≤ iMECBR pX pY R := by
  refine csSup_le_csSup (iMECBR_bddAbove pX pY R) ?_ ?_
  · obtain ⟨U, hfinU, pUXY, hdet⟩ := hne
    exact ⟨_, U, hfinU, pUXY, hdet, rfl⟩
  · rintro w ⟨U, hfinU, pUXY, hdet, rfl⟩
    have hpair := mecbrFeasible_embed_equiv pX pY R pUXY hdet Equiv.ulift.symm
    dsimp only at hpair
    exact ⟨U, hfinU, ULift.{max u v} Y, inferInstance, _, hpair.1, hpair.2.symm⟩

/-- Helper specializing `pmfCondEntropy_map_fst_dep_le` along a given equality `hmap` so callers
with large product auxiliary types never unfold the type structure during rewriting. -/
private lemma condEntropy_map_decode_le {W Z Y : Type*} [Fintype W] [Fintype Z] [Fintype Y]
    (pYW : PMF (Y × W)) (pZW : PMF (Z × W)) (decode : Z → W → Y)
    (hmap : pYW = pZW.map (fun q ↦ (decode q.1 q.2, q.2))) :
    pmfCondEntropy pYW ≤ pmfCondEntropy pZW := by
  rw [hmap]
  exact pmfCondEntropy_map_fst_dep_le pZW decode

/-- Helper specializing `pmfCondEntropy_le_map_snd` along a given equality `hmap` so callers
with large product auxiliary types never unfold the type structure during rewriting. -/
private lemma condEntropy_le_proj_snd {W U Z : Type*} [Fintype W] [Fintype U] [Fintype Z]
    (pZW : PMF (Z × W)) (pZU : PMF (Z × U)) (proj : W → U)
    (hmap : pZW.map (Prod.map id proj) = pZU) :
    pmfCondEntropy pZW ≤ pmfCondEntropy pZU := by
  rw [← hmap]
  exact pmfCondEntropy_le_map_snd pZW proj

/-- Private witness lift realizing any `MECBRFeasible` coupling `pUXZY` as a deterministic
`MECBRDetFeasible` coupling over $U' = U \times V_1 \times V_2$ with identical `(X, Y)` mutual
information. -/
private lemma lift_mecbrFeasible_to_det {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]
    (pX : PMF X) (pY : PMF Y) (R : ℝ)
    (U : Type (max u v)) [Fintype U] (Z : Type (max u v)) [Fintype Z]
    (pUXZY : PMF (U × X × Z × Y)) (hfeas : MECBRFeasible pX pY R pUXZY) :
    ∃ (U' : Type (max u v)) (_ : Fintype U') (pU'XY : PMF (U' × X × Y)),
      MECBRDetFeasible pX pY R pU'XY ∧
      pmfMutualInfo (pU'XY.map (fun t ↦ (t.2.1, t.2.2))) =
        pmfMutualInfo (pUXZY.map (fun t ↦ (t.2.1, t.2.2.2))) := by
  classical
  rcases hfeas with ⟨⟨hX, hY, pU, pZ_XU, pY_ZU, hfac⟩, hR⟩
  let V1 := U × X → Z
  let V2 := U × Z → Y
  let pV1 : PMF V1 := functionalSeedPMF pZ_XU
  let pV2 : PMF V2 := functionalSeedPMF pY_ZU
  let U' := U × V1 × V2
  let instU' : Fintype U' := inferInstance
  have hsumU : ∑ u : U, pU u = 1 := (tsum_fintype _).symm.trans pU.tsum_coe
  have hsumV1 : ∑ v1 : V1, pV1 v1 = 1 := (tsum_fintype _).symm.trans pV1.tsum_coe
  have hsumV2 : ∑ v2 : V2, pV2 v2 = 1 := (tsum_fintype _).symm.trans pV2.tsum_coe
  have hsumX : ∑ x : X, pX x = 1 := (tsum_fintype _).symm.trans pX.tsum_coe
  have hsumU' : ∑ u' : U', pU u'.1 * pV1 u'.2.1 * pV2 u'.2.2 = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, ← Finset.mul_sum, hsumV2, mul_one,
      hsumV1, hsumU]
  let pU' : PMF U' := PMF.ofFintype (fun u' : U' ↦ pU u'.1 * pV1 u'.2.1 * pV2 u'.2.2) hsumU'
  have hU'_apply : ∀ u' : U', pU' u' = pU u'.1 * pV1 u'.2.1 * pV2 u'.2.2 := fun _ ↦ rfl
  let pU'XZY : PMF (U' × X × Z × Y) :=
    PMF.ofFintype
      (fun t : U' × X × Z × Y ↦
        pU t.1.1 * pV1 t.1.2.1 * pV2 t.1.2.2 * pX t.2.1 *
          (if t.2.2.1 = t.1.2.1 (t.1.1, t.2.1) then 1 else 0) *
          (if t.2.2.2 = t.1.2.2 (t.1.1, t.2.2.1) then 1 else 0))
      (by
        calc ∑ t : U' × X × Z × Y,
              pU t.1.1 * pV1 t.1.2.1 * pV2 t.1.2.2 * pX t.2.1 *
                (if t.2.2.1 = t.1.2.1 (t.1.1, t.2.1) then 1 else 0) *
                (if t.2.2.2 = t.1.2.2 (t.1.1, t.2.2.1) then 1 else 0)
            = ∑ u' : U', ∑ x : X, ∑ z : Z, ∑ y : Y,
                pU u'.1 * pV1 u'.2.1 * pV2 u'.2.2 * pX x *
                  (if z = u'.2.1 (u'.1, x) then 1 else 0) *
                  (if y = u'.2.2 (u'.1, z) then 1 else 0) := by
                rw [Fintype.sum_prod_type]
                simp only [Fintype.sum_prod_type]
          _ = ∑ u' : U', ∑ x : X, pU u'.1 * pV1 u'.2.1 * pV2 u'.2.2 * pX x := by
                refine Finset.sum_congr rfl fun u' _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
                have hsumY : ∀ z : Z,
                    ∑ y : Y, (if y = u'.2.2 (u'.1, z) then (1 : ℝ≥0∞) else 0) = 1 :=
                  fun z ↦ by rw [Finset.sum_ite_eq']; simp
                simp only [← Finset.mul_sum, hsumY, mul_one]
                have hsumZ :
                    ∑ z : Z, (if z = u'.2.1 (u'.1, x) then (1 : ℝ≥0∞) else 0) = 1 := by
                  rw [Finset.sum_ite_eq']; simp
                rw [hsumZ, mul_one]
          _ = 1 := by
                simp only [← Finset.mul_sum, hsumX, mul_one]
                exact hsumU')
  have hU'XZY_apply : ∀ (u : U) (v1 : V1) (v2 : V2) (x : X) (z : Z) (y : Y),
      pU'XZY ((u, v1, v2), x, z, y) =
        pU u * pV1 v1 * pV2 v2 * pX x *
          (if z = v1 (u, x) then 1 else 0) *
          (if y = v2 (u, z) then 1 else 0) := fun _ _ _ _ _ _ ↦ rfl
  clear_value pU' pU'XZY
  have hmarg : pU'XZY.map (fun t ↦ (t.1.1, t.2.1, t.2.2.1, t.2.2.2)) = pUXZY := by
    ext ⟨u, x, z, y⟩
    calc (pU'XZY.map (fun t ↦ (t.1.1, t.2.1, t.2.2.1, t.2.2.2))) (u, x, z, y)
        = ∑ u' : U', ∑ x' : X, ∑ z' : Z, ∑ y' : Y,
            if (u, x, z, y) = (u'.1, x', z', y') then pU'XZY (u', x', z', y') else 0 := by
            rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
            simp only [Fintype.sum_prod_type]
            congr!
      _ = ∑ u' : U', if u = u'.1 then pU'XZY (u', x, z, y) else 0 := by
            refine Finset.sum_congr rfl fun u' _ ↦ ?_
            by_cases hu : u = u'.1
            · subst hu
              simp only [Prod.mk.injEq, true_and, ↓reduceIte]
              refine (Finset.sum_eq_single x (fun x' _ hx ↦ Finset.sum_eq_zero fun z' _ ↦
                Finset.sum_eq_zero fun y' _ ↦ ite_eq_right_iff.mpr fun h ↦ (hx h.1.symm).elim)
                (fun h ↦ (h (Finset.mem_univ x)).elim)).trans ?_
              refine (Finset.sum_eq_single z (fun z' _ hz ↦ Finset.sum_eq_zero fun y' _ ↦
                ite_eq_right_iff.mpr fun h ↦ (hz h.2.1.symm).elim)
                (fun h ↦ (h (Finset.mem_univ z)).elim)).trans ?_
              refine (Finset.sum_eq_single y (fun y' _ hy ↦
                ite_eq_right_iff.mpr fun h ↦ (hy h.2.2.symm).elim)
                (fun h ↦ (h (Finset.mem_univ y)).elim)).trans ?_
              simp
            · simp only [Prod.mk.injEq, hu, false_and, ↓reduceIte]
              exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
                Finset.sum_eq_zero fun _ _ ↦ rfl
      _ = pUXZY (u, x, z, y) := by
            rw [Fintype.sum_prod_type]
            refine (Finset.sum_eq_single u (fun a _ hau ↦ Finset.sum_eq_zero fun b _ ↦ by
              simp [Ne.symm hau]) (fun h ↦ (h (Finset.mem_univ u)).elim)).trans ?_
            simp only [↓reduceIte, Fintype.sum_prod_type]
            have hstep : ∀ (v1 : V1) (v2 : V2),
                pU u * pV1 v1 * pV2 v2 * pX x *
                  (if z = v1 (u, x) then 1 else 0) *
                  (if y = v2 (u, z) then 1 else 0) =
                (pU u * pX x) *
                  (if v1 (u, x) = z then pV1 v1 else 0) *
                  (if v2 (u, z) = y then pV2 v2 else 0) := by
              intro v1 v2
              by_cases hz1 : v1 (u, x) = z <;> by_cases hy2 : v2 (u, z) = y
              · simp [hz1, hy2, mul_comm, mul_assoc]
              · simp [hz1, hy2, Ne.symm hy2]
              · simp [hz1, hy2, Ne.symm hz1]
              · simp [hz1, hy2, Ne.symm hz1, Ne.symm hy2]
            simp only [hU'XZY_apply, hstep, ← Finset.mul_sum, pV1, pV2]
            rw [sum_functionalSeedPMF_ite_eq pY_ZU (u, z) y, ← Finset.sum_mul, ← Finset.mul_sum,
              sum_functionalSeedPMF_ite_eq pZ_XU (u, x) z, ← hfac]
  let pU'XY : PMF (U' × X × Y) := pU'XZY.map (fun t ↦ (t.1, t.2.1, t.2.2.2))
  have hU'XY_apply : ∀ (u' : U') (x : X) (y : Y),
      pU'XY (u', x, y) =
        pU' u' * pX x * (if y = u'.2.2 (u'.1, u'.2.1 (u'.1, x)) then 1 else 0) := by
    rintro ⟨u, v1, v2⟩ x y
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    refine (Finset.sum_eq_single (u, v1, v2)
      (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by simp [Ne.symm ha])
      (fun h ↦ (h (Finset.mem_univ _)).elim)).trans ?_
    simp only [Fintype.sum_prod_type]
    refine (Finset.sum_eq_single x
      (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_)
      (fun h ↦ (h (Finset.mem_univ x)).elim)).trans ?_
    · by_cases h : ((u, v1, v2), x, y) = ((u, v1, v2), a, c)
      · exact (ha (Prod.mk.inj (Prod.mk.inj h).2).1.symm).elim
      · simp [h]
    · simp only [Prod.mk.injEq, true_and]
      refine (Finset.sum_eq_single (v1 (u, x))
        (fun z _ hz ↦ Finset.sum_eq_zero fun y' _ ↦ by
          simp [hU'XZY_apply, hz])
        (fun h ↦ (h (Finset.mem_univ _)).elim)).trans ?_
      refine (Finset.sum_eq_single y
        (fun y' _ hy ↦ ite_eq_right_iff.mpr fun h ↦ (hy h.symm).elim)
        (fun h ↦ (h (Finset.mem_univ y)).elim)).trans ?_
      simp [hU'XZY_apply, hU'_apply, mul_assoc]
  have hX' : pU'XY.map (fun t ↦ t.2.1) = pX := by
    have hc : pU'XY.map (fun t ↦ t.2.1) =
        (pU'XZY.map (fun t ↦ (t.1.1, t.2.1, t.2.2.1, t.2.2.2))).map (fun t ↦ t.2.1) := by
      rw [PMF.map_comp, PMF.map_comp]; rfl
    rw [hc, hmarg, hX]
  have hY' : pU'XY.map (fun t ↦ t.2.2) = pY := by
    have hc : pU'XY.map (fun t ↦ t.2.2) =
        (pU'XZY.map (fun t ↦ (t.1.1, t.2.1, t.2.2.1, t.2.2.2))).map (fun t ↦ t.2.2.2) := by
      rw [PMF.map_comp, PMF.map_comp]; rfl
    rw [hc, hmarg, hY]
  let pY_XU' : U' × X → PMF Y := fun ux ↦ PMF.pure (ux.1.2.2 (ux.1.1, ux.1.2.1 (ux.1.1, ux.2)))
  have hfac' : ∀ u' x y, pU'XY (u', x, y) = pU' u' * pX x * pY_XU' (u', x) y := by
    intro u' x y
    rw [hU'XY_apply]
    by_cases hy : y = u'.2.2 (u'.1, u'.2.1 (u'.1, x)) <;> simp [pY_XU', hy]
  have hDetY : @pmfCondEntropy Y (X × U') _ (@instFintypeProd X U' _ instU')
      (pU'XY.map (fun t ↦ (t.2.2, (t.2.1, t.1)))) = 0 := by
    rw [pmfCondEntropy_eq_zero_iff]
    rintro ⟨x, u'⟩ _
    refine ⟨u'.2.2 (u'.1, u'.2.1 (u'.1, x)), ?_⟩
    rw [PMF.map_snd_apply_fintype, Fintype.sum_eq_single (u'.2.2 (u'.1, u'.2.1 (u'.1, x)))]
    intro y hy
    rw [PMF.map_apply, tsum_fintype]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    simp only [Prod.mk.injEq, ite_eq_right_iff]
    rintro ⟨rfl, rfl, rfl⟩
    rw [hU'XY_apply]
    simp [hy]
  have hIndep : @pmfMutualInfo X U' _ instU' (pU'XY.map (fun t ↦ (t.2.1, t.1))) = 0 := by
    refine pmfMutualInfo_of_prod pX pU' _ fun x u' ↦ ?_
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    refine (Finset.sum_eq_single u'
      (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by simp [Ne.symm ha])
      (fun h ↦ (h (Finset.mem_univ u')).elim)).trans ?_
    simp only [Fintype.sum_prod_type]
    refine (Finset.sum_eq_single x
      (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by simp [Ne.symm ha])
      (fun h ↦ (h (Finset.mem_univ x)).elim)).trans ?_
    simp only [↓reduceIte, hU'XY_apply, ← Finset.mul_sum]
    have hsum1 : ∑ y : Y, (if y = u'.2.2 (u'.1, u'.2.1 (u'.1, x)) then (1 : ℝ≥0∞) else 0) = 1 := by
      rw [Finset.sum_ite_eq']; simp
    rw [hsum1, mul_one, mul_comm]
  have hRateY : @pmfCondEntropy Y U' _ instU' (pU'XY.map (fun t ↦ (t.2.2, t.1))) ≤ R := by
    let decodeFunc : Z → U' → Y := fun z u' ↦ u'.2.2 (u'.1, z)
    have hmapYU' : pU'XY.map (fun t ↦ (t.2.2, t.1)) =
        (pU'XZY.map (fun t ↦ (t.2.2.1, t.1))).map
          (fun q ↦ (decodeFunc q.1 q.2, q.2)) := by
      ext ⟨y, u'⟩
      rw [PMF.map_comp, PMF.map_comp, PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rcases t with ⟨⟨u, v1, v2⟩, x, z, y'⟩
      simp only [Function.comp_apply, Prod.mk.injEq, decodeFunc]
      by_cases hu : y = y' ∧ u' = (u, v1, v2)
      · obtain ⟨rfl, rfl⟩ := hu
        by_cases hy : y = v2 (u, z)
        · simp [hy]
        · simp [hU'XZY_apply, hy]
      · obtain hy_ne | hu_ne := not_and_or.1 hu
        · simp only [hy_ne, false_and, ↓reduceIte]
          refine (ite_eq_right_iff.mpr fun h ↦ ?_).symm
          rcases h with ⟨rfl, rfl⟩
          have h0 : (if y' = v2 (u, z) then (1 : ℝ≥0∞) else 0) = 0 :=
            ite_eq_right_iff.mpr fun h' ↦ (hy_ne h'.symm).elim
          rw [hU'XZY_apply, h0, mul_zero]
        · simp [hu_ne]
    have h3 : (pU'XZY.map (fun t ↦ (t.2.2.1, t.1))).map (Prod.map id Prod.fst) =
        pUXZY.map (fun t ↦ (t.2.2.1, t.1)) := by
      rw [← hmarg, PMF.map_comp, PMF.map_comp]; rfl
    have h1 := @condEntropy_map_decode_le U' Z Y instU' _ _
      (pU'XY.map (fun t ↦ (t.2.2, t.1))) (pU'XZY.map (fun t ↦ (t.2.2.1, t.1)))
      decodeFunc hmapYU'
    have h2 := @condEntropy_le_proj_snd U' U Z instU' _ _
      (pU'XZY.map (fun t ↦ (t.2.2.1, t.1))) (pUXZY.map (fun t ↦ (t.2.2.1, t.1)))
      Prod.fst h3
    exact (h1.trans h2).trans hR
  have hMI : pmfMutualInfo (pU'XY.map (fun t ↦ (t.2.1, t.2.2))) =
      pmfMutualInfo (pUXZY.map (fun t ↦ (t.2.1, t.2.2.2))) := by
    have hc : pU'XY.map (fun t ↦ (t.2.1, t.2.2)) =
        (pU'XZY.map (fun t ↦ (t.1.1, t.2.1, t.2.2.1, t.2.2.2))).map
          (fun t ↦ (t.2.1, t.2.2.2)) := by
      rw [PMF.map_comp, PMF.map_comp]; rfl
    rw [hc, hmarg]
  exact ⟨U', instU', pU'XY, ⟨⟨hX', hY', pU', pY_XU', hfac'⟩, hDetY, hIndep, hRateY⟩, hMI⟩

/-- Upper bound in Theorem 1 (Appendix A): applying functional representation splitting to
$p_{Z \mid X, U}$ and $p_{Y \mid Z, U}$ produces an enlarged common randomness variable
$U' = (U, V_1, V_2)$ with deterministic encoding $Y = \phi_2(U, \phi_1(U, X, V_1), V_2)$ and
$H(Y \mid U') \le H(Z \mid U') \le H(Z \mid U) \le R$. -/
theorem iMECBR_le_iMECBRDet {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]
    (pX : PMF X) (pY : PMF Y) (R : ℝ)
    (hne : ∃ (U : Type (max u v)) (_ : Fintype U)
      (Z : Type (max u v)) (_ : Fintype Z) (pUXZY : PMF (U × X × Z × Y)),
      MECBRFeasible pX pY R pUXZY) :
    iMECBR pX pY R ≤ iMECBRDet pX pY R := by
  refine csSup_le_csSup (iMECBRDet_bddAbove pX pY R) ?_ ?_
  · obtain ⟨U, hfinU, Z, hfinZ, pUXZY, hfeas⟩ := hne
    exact ⟨_, U, hfinU, Z, hfinZ, pUXZY, hfeas, rfl⟩
  · rintro w ⟨U, _, Z, _, pUXZY, hfeas, rfl⟩
    obtain ⟨U', hfinU', pU'XY, hdet, hMI⟩ :=
      lift_mecbrFeasible_to_det pX pY R U Z pUXZY hfeas
    exact ⟨U', hfinU', pU'XY, hdet, hMI.symm⟩

/-- Theorem 1 (`\label{thm:oneshot_random}`,
Eq. `\eqref{prob:mecb_randomness_deterministic_convert}`): under shared common randomness $U$, the
rate-constrained minimum entropy coupling objective
$\mathcal{I}_{\mathrm{MEC\text{-}B\text{-}R}}(p_X, p_Y, R)$ coincides unconditionally with the
deterministic-encoding formulation
$\mathcal{I}_{\mathrm{MEC\text{-}B\text{-}R}}^{\mathrm{det}}(p_X, p_Y, R)$. -/
theorem iMECBR_eq_iMECBRDet {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]
    (pX : PMF X) (pY : PMF Y) (R : ℝ) :
    iMECBR pX pY R = iMECBRDet pX pY R := by
  by_cases hne : ∃ (U : Type (max u v)) (_ : Fintype U)
      (Z : Type (max u v)) (_ : Fintype Z) (pUXZY : PMF (U × X × Z × Y)),
      MECBRFeasible pX pY R pUXZY
  · refine le_antisymm (iMECBR_le_iMECBRDet pX pY R hne) (iMECBRDet_le_iMECBR pX pY R ?_)
    obtain ⟨U, _, Z, _, pUXZY, hfeas⟩ := hne
    obtain ⟨U', hfinU', pU'XY, hdet, _⟩ := lift_mecbrFeasible_to_det pX pY R U Z pUXZY hfeas
    exact ⟨U', hfinU', pU'XY, hdet⟩
  · have hM_empty : {v : ℝ | ∃ (U : Type (max u v)) (_ : Fintype U)
        (Z : Type (max u v)) (_ : Fintype Z) (pUXZY : PMF (U × X × Z × Y)),
        MECBRFeasible pX pY R pUXZY ∧
        v = pmfMutualInfo (pUXZY.map (fun t ↦ (t.2.1, t.2.2.2)))} = ∅ := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro U hfinU Z hfinZ pUXZY hfeas _
      exact hne ⟨U, hfinU, Z, hfinZ, pUXZY, hfeas⟩
    have hQ_empty : {v : ℝ | ∃ (U' : Type (max u v)) (_ : Fintype U') (pUXY : PMF (U' × X × Y)),
        MECBRDetFeasible pX pY R pUXY ∧
        v = pmfMutualInfo (pUXY.map (fun t ↦ (t.2.1, t.2.2)))} = ∅ := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro U' hfinU' pUXY hdet _
      have hpair := mecbrFeasible_embed_equiv pX pY R pUXY hdet Equiv.ulift.symm
      dsimp only at hpair
      exact hne ⟨U', hfinU', ULift.{max u v} Y, inferInstance, _, hpair.1⟩
    rw [iMECBR_def, iMECBRDet_def, hM_empty, hQ_empty]

/-- Corollary combining `iMECB_le_iMECBR` with Theorem 1 (`iMECBR_eq_iMECBRDet`):
$\mathcal{I}_{\mathrm{MEC\text{-}B}}(p_X, p_Y, R) \le
\mathcal{I}_{\mathrm{MEC\text{-}B\text{-}R}}^{\mathrm{det}}(p_X, p_Y, R)$. -/
theorem iMECB_le_iMECBRDet {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]
    (pX : PMF X) (pY : PMF Y) (R : ℝ)
    (hne : ∃ (Z : Type (max u v)) (_ : Fintype Z) (pXZY : PMF (X × Z × Y)),
      MECBFeasible pX pY R pXZY) :
    iMECB pX pY R ≤ iMECBRDet pX pY R :=
  (iMECB_le_iMECBR pX pY R hne).trans_eq (iMECBR_eq_iMECBRDet pX pY R)

end Theorem1DeterministicReduction

end Papers.arxiv_2605_09833
