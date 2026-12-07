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

public import Papers.arxiv_2505_12003.UnboundedWidth

/-!
# Piecewise Affine 1-Lipschitz Representation and Universal Approximation

Formalizes Section 3.2 and Appendix A.2 of Murari, Furuya, and Schönlieb, *Approximation theory
for 1-Lipschitz ResNets* (`arXiv:2505.12003v1`): continuous piecewise affine functions on
$\mathbb{R}^d$, Ovchinnikov's finite max-min affine representation with unit-norm slope bounds for
1-Lipschitz functions, exact representation of coordinatewise `max` and `min` and of arbitrary
piecewise affine 1-Lipschitz functions inside $\mathcal{G}_{d,\mathrm{ReLU}}(\mathbb{R}^d,
\mathbb{R})$, density of piecewise affine 1-Lipschitz functions (both via Restricted
Stone–Weierstrass and via convex-polytope simplex triangulation), and the resulting second proof
of Theorem 3.1.

## Main declarations

- `IsPiecewiseAffine`, `isPiecewiseAffine_affine`, `isPiecewiseAffine_const`: continuous piecewise
  affine functions on $\mathbb{R}^d$ (Section 3.2 definition).
- `exists_max_min_affine_repr`: Ovchinnikov max-min affine representation of continuous piecewise
  affine functions, with `‖a i j‖ ≤ 1` when 1-Lipschitz (Lemma 3.4 & Section 3.2 remark).
- `coordMax_mem_unboundedResNetSet`, `coordMin_mem_unboundedResNetSet`: exact realization of
  coordinatewise `max` and `min` in $\mathcal{G}_{d,\mathrm{ReLU}}(\mathbb{R}^d, \mathbb{R})$
  (Proposition 3.1).
- `mem_unboundedResNetSet_of_isPiecewiseAffine`: exact representation of every piecewise affine
  1-Lipschitz function in $\mathcal{G}_{d,\mathrm{ReLU}}(\mathbb{R}^d, \mathbb{R})$ (Theorem 3.2).
- `piecewiseAffine1Lip_universalApprox`, `piecewiseAffine1Lip_universalApprox_of_simplexCover`,
  `unboundedResNetSet_universalApprox_via_pwl`: density of piecewise affine 1-Lipschitz maps
  (Lemma 3.5 & Appendix A.2) and second proof of Theorem 3.1.

## Source correspondence

- `mainArxiv.tex` (`\label{sec:pwlInG}` &
  `\label{app:alt:thm:gradFreeInner}`, `arXiv:2505.12003v1`):
  - Section 3.2 definition & Lemma 3.4: `IsPiecewiseAffine`,
    `exists_max_min_affine_repr`.
  - Proposition 3.1: `coordMax_mem_unboundedResNetSet`,
    `coordMin_mem_unboundedResNetSet`.
  - Theorem 3.2: `mem_unboundedResNetSet_of_isPiecewiseAffine`.
  - Lemma 3.5 & Appendix A.2: `piecewiseAffine1Lip_universalApprox`,
    `piecewiseAffine1Lip_universalApprox_of_simplexCover`,
    `unboundedResNetSet_universalApprox_via_pwl`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function Matrix Set TopologicalSpace Topology WithLp
open scoped Matrix.Norms.L2Operator NNReal

namespace Papers.arxiv_2505_12003

/-! ### Piecewise Affine Functions and Ovchinnikov's Max-Min Representation (Lemma 3.4) -/

section PiecewiseAffineDef

/-- A continuous function $f : \mathbb{R}^d \to \mathbb{R}$ is piecewise affine if there exists
a finite family of open, pairwise disjoint, connected sets whose closures cover $\mathbb{R}^d$
and on each of which $f$ agrees with an affine functional. -/
def IsPiecewiseAffine {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  Continuous f ∧
    ∃ (ι : Type) (_ : Fintype ι) (P : ι → Set (EuclideanSpace ℝ (Fin d)))
      (a : ι → EuclideanSpace ℝ (Fin d)) (b : ι → ℝ),
      (∀ i, IsOpen (P i)) ∧
      Pairwise (Disjoint on P) ∧
      (∀ i, IsConnected (P i)) ∧
      (⋃ i, closure (P i)) = Set.univ ∧
      ∀ i, ∀ x ∈ P i, f x = inner ℝ (a i) x + b i

/-- Every affine functional $x \mapsto \langle a, x \rangle + b$ is piecewise affine. -/
theorem isPiecewiseAffine_affine {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    IsPiecewiseAffine (fun x : EuclideanSpace ℝ (Fin d) ↦ inner ℝ a x + b) := by
  refine ⟨by fun_prop, Unit, inferInstance, fun _ ↦ Set.univ, fun _ ↦ a, fun _ ↦ b,
    fun _ ↦ isOpen_univ, fun i j hij ↦ (hij rfl).elim, fun _ ↦ isConnected_univ,
    by simp [Set.iUnion_const], fun _ _ _ ↦ rfl⟩

/-- Every constant function on $\mathbb{R}^d$ is piecewise affine. -/
lemma isPiecewiseAffine_const {d : ℕ} (c : ℝ) :
    IsPiecewiseAffine (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) := by
  simpa using isPiecewiseAffine_affine (0 : EuclideanSpace ℝ (Fin d)) c

private lemma norm_le_one_of_eqOn_open_lipschitz {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : LipschitzWith 1 f) {P : Set (EuclideanSpace ℝ (Fin d))} (hP_open : IsOpen P)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ P)
    {a : EuclideanSpace ℝ (Fin d)} {b : ℝ}
    (haff : ∀ x ∈ P, f x = inner ℝ a x + b) :
    ‖a‖ ≤ 1 := by
  by_cases ha : a = 0
  · simp [ha]
  · obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hP_open x₀ hx₀
    have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
    let t : ℝ := r / (2 * ‖a‖)
    have ht_pos : 0 < t := div_pos hr_pos (by positivity)
    let y : EuclideanSpace ℝ (Fin d) := x₀ + t • a
    have hy_mem : y ∈ P := by
      apply hr_ball
      rw [Metric.mem_ball, dist_eq_norm]
      have hyx : y - x₀ = t • a := add_sub_cancel_left x₀ (t • a)
      rw [hyx, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
      have hmul : r / (2 * ‖a‖) * ‖a‖ = r / 2 := by field_simp [ha_pos.ne']
      dsimp only [t]
      linarith
    have hdiff : f y - f x₀ = t * ‖a‖ ^ 2 := by
      rw [haff y hy_mem, haff x₀ hx₀]
      have hyx : y - x₀ = t • a := add_sub_cancel_left x₀ (t • a)
      calc
        inner ℝ a y + b - (inner ℝ a x₀ + b) = inner ℝ a (y - x₀) := by
          rw [inner_sub_right]
          ring
        _ = inner ℝ a (t • a) := by rw [hyx]
        _ = t * ‖a‖ ^ 2 := by rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hlip : |f y - f x₀| ≤ ‖y - x₀‖ := by
      simpa [Real.dist_eq, dist_eq_norm] using hf.dist_le_mul y x₀
    have hyx_norm : ‖y - x₀‖ = t * ‖a‖ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
    rw [hdiff, hyx_norm, abs_of_pos (by positivity)] at hlip
    have hta_pos : 0 < t * ‖a‖ := mul_pos ht_pos ha_pos
    nlinarith

/-- **Lemma 3.4 (Ovchinnikov's max-min representation) & Section 3.2 Remark**: every continuous
piecewise affine 1-Lipschitz function $f : \mathbb{R}^d \to \mathbb{R}$ admits a finite max-min
representation $f(x) = \max_{i} \min_{j} (\langle a_{i,j}, x \rangle + b_{i,j})$ with
$\|a_{i,j}\|_2 \le 1$. -/
theorem exists_max_min_affine_repr {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hpwl : IsPiecewiseAffine f) (hf : LipschitzWith 1 f) :
    ∃ (k : ℕ) (l : Fin (k + 1) → ℕ)
      (a : (i : Fin (k + 1)) → Fin (l i + 1) → EuclideanSpace ℝ (Fin d))
      (b : (i : Fin (k + 1)) → Fin (l i + 1) → ℝ),
      (∀ i j, ‖a i j‖ ≤ 1) ∧
      ∀ x : EuclideanSpace ℝ (Fin d),
        f x = Finset.univ.sup' Finset.univ_nonempty fun i ↦
          Finset.univ.inf' Finset.univ_nonempty fun j ↦ inner ℝ (a i j) x + b i j := by
  classical
  obtain ⟨hf_cont, ι, instFin, P, a₀, b₀, hP_open, _, _, hP_cover, hP_aff⟩ := hpwl
  let κ := {i : ι // (P i).Nonempty}
  have hκ_ne : Nonempty κ := by
    have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ ⋃ i, closure (P i) := by
      rw [hP_cover]
      trivial
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h0
    have hPi_ne : (P i).Nonempty := closure_nonempty_iff.mp ⟨0, hi⟩
    exact ⟨⟨i, hPi_ne⟩⟩
  let g : κ → EuclideanSpace ℝ (Fin d) → ℝ := fun i x ↦ inner ℝ (a₀ i.1) x + b₀ i.1
  have hg_cont : ∀ i : κ, Continuous (g i) := fun i ↦ by dsimp [g]; fun_prop
  have hg_norm : ∀ i : κ, ‖a₀ i.1‖ ≤ 1 := by
    intro i
    obtain ⟨x₀, hx₀⟩ := i.2
    exact norm_le_one_of_eqOn_open_lipschitz hf (hP_open i.1) hx₀ (hP_aff i.1)
  have hf_closure : ∀ (i : κ) {x : EuclideanSpace ℝ (Fin d)},
      x ∈ closure (P i.1) → f x = g i x := by
    intro i x hx
    exact Set.EqOn.closure (fun z hz ↦ hP_aff i.1 z hz) hf_cont (hg_cont i) hx
  have hf_exists_piece : ∀ x : EuclideanSpace ℝ (Fin d), ∃ i : κ, x ∈ closure (P i.1) := by
    intro x
    have hx : x ∈ ⋃ i, closure (P i) := by rw [hP_cover]; trivial
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact ⟨⟨i, closure_nonempty_iff.mp ⟨x, hi⟩⟩, hi⟩
  let S : EuclideanSpace ℝ (Fin d) → Finset κ := fun y ↦ Finset.univ.filter fun i ↦ f y ≤ g i y
  have hS_ne : ∀ y, (S y).Nonempty := by
    intro y
    obtain ⟨i, hi⟩ := hf_exists_piece y
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, (hf_closure i hi).le⟩⟩
  have hS_upper : ∀ y, f y ≤ (S y).inf' (hS_ne y) fun i ↦ g i y := fun y ↦
    Finset.le_inf' (hS_ne y) _ fun i hi ↦ (Finset.mem_filter.mp hi).2
  have hS_lower : ∀ y x, ((S y).inf' (hS_ne y) fun i ↦ g i x) ≤ f x := by
    intro y x
    by_contra hlt
    push Not at hlt
    have hgt_x : ∀ i ∈ S y, f x < g i x := fun i hi ↦
      lt_of_lt_of_le hlt (Finset.inf'_le (fun j ↦ g j x) hi)
    let U : Set (EuclideanSpace ℝ (Fin d)) := ⋂ i ∈ S y, {z | f z < g i z}
    have hU_open : IsOpen U :=
      isOpen_biInter_finset fun i _ ↦ isOpen_lt hf_cont (hg_cont i)
    have hx_U : x ∈ U := Set.mem_iInter₂.mpr hgt_x
    have hx_cover : x ∈ ⋃ i, closure (P i) := by rw [hP_cover]; trivial
    obtain ⟨i_x, hix_cl⟩ := Set.mem_iUnion.mp hx_cover
    obtain ⟨x', hx'_U, hx'_P⟩ := mem_closure_iff.mp hix_cl U hU_open hx_U
    have hgt_x' : ∀ i ∈ S y, f x' < g i x' := fun i hi ↦ Set.mem_iInter₂.mp hx'_U i hi
    let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ (1 - t) • y + t • x'
    have hγ_cont : Continuous γ := by dsimp [γ]; fun_prop
    let φ : ℝ → ℝ := fun t ↦ f (γ t)
    have hφ_cont : Continuous φ := hf_cont.comp hγ_cont
    have hg_line : ∀ (i : κ) (t : ℝ), g i (γ t) = (1 - t) * g i y + t * g i x' := by
      intro i t
      simp only [g, γ, inner_add_right, real_inner_smul_right]
      ring
    let seq₀ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
    have hseq₀_mem : ∀ n : ℕ, seq₀ n ∈ Set.Icc (0 : ℝ) 1 := by
      intro n
      have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hn1 : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact ⟨div_nonneg zero_le_one hn.le, div_le_one_of_le₀ hn1 hn.le⟩
    let idx₀ : ℕ → κ := fun n ↦ (hf_exists_piece (γ (seq₀ n))).choose
    have hidx₀_spec : ∀ n : ℕ, φ (seq₀ n) = g (idx₀ n) (γ (seq₀ n)) := fun n ↦
      hf_closure (idx₀ n) (hf_exists_piece (γ (seq₀ n))).choose_spec
    obtain ⟨m₀, hm₀_inf⟩ := Finite.exists_infinite_fiber idx₀
    have hφ_zero : φ 0 = g m₀ (γ 0) := by
      have htend₀ : Tendsto seq₀ atTop (𝓝 0) := by
        refine tendsto_const_nhds.div_atTop ?_
        exact tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop
      have htend_lhs : Tendsto (fun n : ℕ ↦ φ (seq₀ n)) atTop (𝓝 (φ 0)) :=
        (hφ_cont.tendsto 0).comp htend₀
      have htend_rhs : Tendsto (fun n : ℕ ↦ g m₀ (γ (seq₀ n))) atTop (𝓝 (g m₀ (γ 0))) :=
        (((hg_cont m₀).comp hγ_cont).tendsto 0).comp htend₀
      have hfreq : ∃ᶠ n in atTop, φ (seq₀ n) = g m₀ (γ (seq₀ n)) := by
        rw [Filter.frequently_atTop]
        intro N
        have hm_set : (idx₀ ⁻¹' {m₀}).Infinite := Set.infinite_coe_iff.mp hm₀_inf
        obtain ⟨n, hn_mem, hn_gt⟩ := hm_set.exists_gt N
        have hm_n : idx₀ n = m₀ := hn_mem
        exact ⟨n, hn_gt.le, by simpa [hm_n] using hidx₀_spec n⟩
      exact tendsto_nhds_unique_of_frequently_eq htend_lhs htend_rhs hfreq
    have hm₀_S : m₀ ∈ S y := by
      have h0eq : f y = g m₀ y := by simpa [φ, γ] using hφ_zero
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ m₀, h0eq.le⟩
    let E : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | ∃ i ∈ S y, g i (γ t) ≤ φ t}
    have hE_ne : E.Nonempty := ⟨0, ⟨le_rfl, zero_le_one⟩, m₀, hm₀_S, hφ_zero.ge⟩
    have hE_bdd : BddAbove E := ⟨1, fun _ ht ↦ ht.1.2⟩
    have hE_closed : IsClosed E := by
      have heq : E = Set.Icc (0 : ℝ) 1 ∩ ⋃ i ∈ S y, {t : ℝ | g i (γ t) ≤ φ t} := by
        ext t
        simp [E]
      rw [heq]
      exact isClosed_Icc.inter (isClosed_biUnion_finset fun i _ ↦
        isClosed_le ((hg_cont i).comp hγ_cont) hφ_cont)
    let tStar : ℝ := sSup E
    have htStar_mem : tStar ∈ E := hE_closed.csSup_mem hE_ne hE_bdd
    obtain ⟨⟨htStar0, htStar1⟩, i₀, hi₀_S, hi₀_le⟩ := htStar_mem
    have htStar_lt_one : tStar < 1 := by
      refine lt_of_le_of_ne htStar1 fun h1 ↦ ?_
      have hγ1 : γ 1 = x' := by simp [γ]
      have hle1 : g i₀ x' ≤ f x' := by simpa [φ, hγ1, h1] using hi₀_le
      linarith [hgt_x' i₀ hi₀_S]
    have hgt_after : ∀ t ∈ Set.Ioo tStar 1, ∀ i ∈ S y, φ t < g i (γ t) := by
      intro t ht i hi
      by_contra hle
      push Not at hle
      have ht_E : t ∈ E := ⟨⟨htStar0.trans ht.1.le, ht.2.le⟩, i, hi, hle⟩
      exact not_lt_of_ge (le_csSup hE_bdd ht_E) ht.1
    let seq : ℕ → ℝ := fun n ↦ tStar + (1 - tStar) / ((n : ℝ) + 2)
    have hseq_mem : ∀ n : ℕ, seq n ∈ Set.Ioo tStar 1 := by
      intro n
      have h1t : 0 < 1 - tStar := sub_pos.mpr htStar_lt_one
      have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hn1 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      constructor
      · dsimp [seq]
        linarith [div_pos h1t hn]
      · dsimp [seq]
        have hdiv : (1 - tStar) / ((n : ℝ) + 2) < 1 - tStar :=
          div_lt_self h1t hn1
        linarith
    let idxOf : ℕ → κ := fun n ↦ (hf_exists_piece (γ (seq n))).choose
    have hidx_spec : ∀ n : ℕ, φ (seq n) = g (idxOf n) (γ (seq n)) := fun n ↦
      hf_closure (idxOf n) (hf_exists_piece (γ (seq n))).choose_spec
    obtain ⟨m, hm_inf⟩ := Finite.exists_infinite_fiber idxOf
    obtain ⟨n₁, hn₁⟩ := hm_inf.nonempty
    let t₁ : ℝ := seq n₁
    have ht₁_mem : t₁ ∈ Set.Ioo tStar 1 := hseq_mem n₁
    have hφ_t₁ : φ t₁ = g m (γ t₁) := by
      have hm1 : idxOf n₁ = m := hn₁
      simpa [t₁, hm1] using hidx_spec n₁
    have hφ_tStar : φ tStar = g m (γ tStar) := by
      have htend_seq : Tendsto seq atTop (𝓝 tStar) := by
        have hdiv : Tendsto (fun n : ℕ ↦ (1 - tStar) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
          refine tendsto_const_nhds.div_atTop ?_
          exact tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop
        simpa [seq] using tendsto_const_nhds.add hdiv
      have htend_lhs : Tendsto (fun n : ℕ ↦ φ (seq n)) atTop (𝓝 (φ tStar)) :=
        (hφ_cont.tendsto tStar).comp htend_seq
      have htend_rhs : Tendsto (fun n : ℕ ↦ g m (γ (seq n))) atTop (𝓝 (g m (γ tStar))) :=
        (((hg_cont m).comp hγ_cont).tendsto tStar).comp htend_seq
      have hfreq : ∃ᶠ n in atTop, φ (seq n) = g m (γ (seq n)) := by
        rw [Filter.frequently_atTop]
        intro N
        have hm_set : (idxOf ⁻¹' {m}).Infinite := Set.infinite_coe_iff.mp hm_inf
        obtain ⟨n, hn_mem, hn_gt⟩ := hm_set.exists_gt N
        have hm_n : idxOf n = m := hn_mem
        exact ⟨n, hn_gt.le, by simpa [hm_n] using hidx_spec n⟩
      exact tendsto_nhds_unique_of_frequently_eq htend_lhs htend_rhs hfreq
    have h0_le : g i₀ (γ tStar) ≤ g m (γ tStar) := by linarith [hi₀_le, hφ_tStar]
    have h1_lt : g m (γ t₁) < g i₀ (γ t₁) := by
      rw [← hφ_t₁]
      exact hgt_after t₁ ht₁_mem i₀ hi₀_S
    rw [hg_line i₀ tStar, hg_line m tStar] at h0_le
    rw [hg_line m t₁, hg_line i₀ t₁] at h1_lt
    have ht_diff : 0 < t₁ - tStar := sub_pos.mpr ht₁_mem.1
    have hslope : g m x' - g m y < g i₀ x' - g i₀ y := by
      have hcomb : (t₁ - tStar) * (g m x' - g m y) < (t₁ - tStar) * (g i₀ x' - g i₀ y) := by
        linarith
      exact (mul_lt_mul_iff_of_pos_left ht_diff).mp hcomb
    have hm_ge_y : g i₀ y ≤ g m y := by
      nlinarith
    have hm_in_S : m ∈ S y :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ m, (Finset.mem_filter.mp hi₀_S).2.trans hm_ge_y⟩
    have hcontra := hgt_after t₁ ht₁_mem m hm_in_S
    linarith
  let fam : Finset (Finset κ) := Finset.univ.powerset.filter fun A ↦ ∃ y, A = S y
  have hS_mem_fam : ∀ y, S y ∈ fam := fun y ↦
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), y, rfl⟩
  have hfam_ne : fam.Nonempty := ⟨S 0, hS_mem_fam 0⟩
  let k : ℕ := fam.card - 1
  have hk_card : k + 1 = fam.card := Nat.succ_pred_eq_of_pos hfam_ne.card_pos
  let eFam : Fin (k + 1) ≃ fam := (fam.equivFin.trans (finCongr hk_card.symm)).symm
  have heFam_ne : ∀ i : Fin (k + 1), (eFam i).1.Nonempty := by
    intro i
    obtain ⟨_, y, hy⟩ := Finset.mem_filter.mp (eFam i).2
    rw [hy]
    exact hS_ne y
  let l : Fin (k + 1) → ℕ := fun i ↦ (eFam i).1.card - 1
  have hl_card : ∀ i, l i + 1 = (eFam i).1.card := fun i ↦
    Nat.succ_pred_eq_of_pos (heFam_ne i).card_pos
  let eInner : (i : Fin (k + 1)) → Fin (l i + 1) ≃ (eFam i).1 := fun i ↦
    ((eFam i).1.equivFin.trans (finCongr (hl_card i).symm)).symm
  refine ⟨k, l, fun i j ↦ a₀ (eInner i j).1.1, fun i j ↦ b₀ (eInner i j).1.1,
    fun i j ↦ hg_norm (eInner i j).1, ?_⟩
  intro x
  have hinner_eq : ∀ i : Fin (k + 1),
      (Finset.univ.inf' Finset.univ_nonempty fun j : Fin (l i + 1) ↦
        inner ℝ (a₀ (eInner i j).1.1) x + b₀ (eInner i j).1.1) =
      (eFam i).1.inf' (heFam_ne i) fun r ↦ g r x := by
    intro i
    refine le_antisymm ?_ ?_
    · refine Finset.le_inf' (heFam_ne i) _ fun r hr ↦ ?_
      let j : Fin (l i + 1) := (eInner i).symm ⟨r, hr⟩
      have hj : (eInner i j).1 = r := congr_arg Subtype.val ((eInner i).apply_symm_apply ⟨r, hr⟩)
      exact (Finset.inf'_le _ (Finset.mem_univ j)).trans_eq (by simp [g, hj])
    · refine Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦ ?_
      exact Finset.inf'_le (fun r ↦ g r x) (eInner i j).2
  simp_rw [hinner_eq]
  refine le_antisymm ?_ ?_
  · let i_x : Fin (k + 1) := eFam.symm ⟨S x, hS_mem_fam x⟩
    have hix_eq : (eFam i_x).1 = S x := congr_arg Subtype.val (eFam.apply_symm_apply _)
    have h1 : f x ≤ (eFam i_x).1.inf' (heFam_ne i_x) fun r ↦ g r x := by
      have h2 := hS_upper x
      convert h2 using 2
    exact h1.trans (Finset.le_sup' (fun i ↦ (eFam i).1.inf' (heFam_ne i) fun r ↦ g r x)
      (Finset.mem_univ i_x))
  · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
    obtain ⟨_, y, hy⟩ := Finset.mem_filter.mp (eFam i).2
    have h1 := hS_lower y x
    convert h1 using 2

end PiecewiseAffineDef

/-! ### Exact Realization in $\mathcal{G}_{d,\mathrm{ReLU}}$ (Proposition 3.1 & Theorem 3.2) -/

section RealizationInG

/-- **Proposition 3.1 (coordinatewise max)**: $x \mapsto \max\{x_1, \dots, x_{d+1}\}$ belongs to
`unboundedResNetSet (d + 1) Real.relu X`. -/
theorem coordMax_mem_unboundedResNetSet (d : ℕ) (X : Set (EuclideanSpace ℝ (Fin (d + 1)))) :
    (fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦
      Finset.univ.sup' Finset.univ_nonempty fun j : Fin (d + 1) ↦ x.ofLp j) ∈
    unboundedResNetSet (d + 1) Real.relu X := by
  refine ⟨?_, ?_⟩
  · rw [mem_lipschitzUnitSet_iff, lipschitzOnWith_iff_dist_le_mul]
    intro x _ y _
    simp only [NNReal.coe_one, one_mul, dist_eq_norm]
    rw [Real.norm_eq_abs, abs_le]
    have hcoord : ∀ j : Fin (d + 1), |x.ofLp j - y.ofLp j| ≤ ‖x - y‖ := by
      intro j
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) j
    constructor
    · rw [neg_le_sub_iff_le_add]
      refine Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_
      have hj := (abs_le.mp (hcoord j)).1
      have hle : x.ofLp j ≤ Finset.univ.sup' Finset.univ_nonempty fun l ↦ x.ofLp l :=
        Finset.le_sup' (fun l ↦ x.ofLp l) (Finset.mem_univ j)
      linarith
    · rw [sub_le_iff_le_add]
      refine Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_
      have hj := (abs_le.mp (hcoord j)).2
      have hle : y.ofLp j ≤ Finset.univ.sup' Finset.univ_nonempty fun l ↦ y.ofLp l :=
        Finset.le_sup' (fun l ↦ y.ofLp l) (Finset.mem_univ j)
      linarith
  · let c : ℝ := 1 / Real.sqrt 2
    have hc_nonneg : 0 ≤ c := by positivity
    have hc_sq : c ^ 2 = 1 / 2 := by
      rw [show c ^ 2 = (1 / Real.sqrt 2) ^ 2 from rfl, div_pow, one_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    let W : Fin d → Matrix (Fin 1) (Fin (d + 1)) ℝ := fun m ↦
      Matrix.of fun _ l ↦ if l = 0 then -c else if l = m.succ then c else 0
    have hW_norm : ∀ m : Fin d, ‖W m‖ ≤ 1 := by
      intro m
      rw [Matrix.l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
      rw [one_mul]
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      have h0_ne : (0 : Fin (d + 1)) ≠ m.succ := (Fin.succ_ne_zero m).symm
      have hrow : (W m *ᵥ u.ofLp) 0 = c * (u.ofLp m.succ - u.ofLp 0) := by
        simp only [W, Matrix.of_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
          ↓reduceIte, Fin.succ_ne_zero, Fin.succ_inj, ite_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ]
        ring
      have hW0 : ‖toLp 2 (W m *ᵥ u.ofLp)‖ ^ 2 = ((W m *ᵥ u.ofLp) 0) ^ 2 := by
        simp [EuclideanSpace.norm_sq_eq]
      have hu_sq : u.ofLp 0 ^ 2 + u.ofLp m.succ ^ 2 ≤ ‖u‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
        simp only [Real.norm_eq_abs, sq_abs]
        have hle : (u.ofLp m.succ) ^ 2 ≤ ∑ i : Fin d, (u.ofLp i.succ) ^ 2 :=
          Finset.single_le_sum (fun i _ ↦ sq_nonneg (u.ofLp i.succ)) (Finset.mem_univ m)
        linarith
      refine hW0.le.trans ?_
      rw [hrow, mul_pow, hc_sq]
      nlinarith [sq_nonneg (u.ofLp m.succ + u.ofLp 0)]
    let Φ : Fin d → EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1)) :=
      fun m ↦ gradFlowStep Real.relu (W m) 0 2
    have hΦ : ∀ m, Φ m ∈ gradFlowLayerSet (d + 1) Real.relu :=
      fun m ↦ ⟨1, W m, 0, 2, by norm_num, le_rfl, hW_norm m, rfl⟩
    let v : EuclideanSpace ℝ (Fin (d + 1)) := toLp 2 (Pi.single 0 1)
    have hv : ‖v‖ = 1 := by
      simp [v]
    have hstep_val : ∀ (m : Fin d) (u : EuclideanSpace ℝ (Fin (d + 1))),
        (Φ m u).ofLp 0 = max (u.ofLp 0) (u.ofLp m.succ) := by
      intro m u
      have h0_ne : (0 : Fin (d + 1)) ≠ m.succ := (Fin.succ_ne_zero m).symm
      have hlin : (∑ l : Fin (d + 1), W m 0 l * u.ofLp l) = c * (u.ofLp m.succ - u.ofLp 0) := by
        simp only [W, Matrix.of_apply, Fin.sum_univ_succ, ↓reduceIte, Fin.succ_ne_zero,
          Fin.succ_inj, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ]
        ring
      have hrelu : Real.relu (c * (u.ofLp m.succ - u.ofLp 0)) =
          c * Real.relu (u.ofLp m.succ - u.ofLp 0) := by
        simpa [smul_eq_mul] using Real.relu_smul_of_nonneg hc_nonneg (u.ofLp m.succ - u.ofLp 0)
      simp only [Φ, gradFlowStep_apply, Fin.sum_univ_one, PiLp.zero_apply, add_zero, hlin, hrelu]
      simp only [W, Matrix.of_apply, ↓reduceIte]
      have hmax : u.ofLp 0 + Real.relu (u.ofLp m.succ - u.ofLp 0) =
          max (u.ofLp 0) (u.ofLp m.succ) := by
        rw [Real.relu_def]
        rcases le_total (u.ofLp 0) (u.ofLp m.succ) with h | h
        · simp [max_eq_right (sub_nonneg.mpr h), max_eq_right h]
        · simp [max_eq_left (sub_nonpos.mpr h), max_eq_left h]
      calc
        u.ofLp 0 - 2 * (-c * (c * Real.relu (u.ofLp m.succ - u.ofLp 0))) =
            u.ofLp 0 + 2 * c ^ 2 * Real.relu (u.ofLp m.succ - u.ofLp 0) := by ring
        _ = u.ofLp 0 + Real.relu (u.ofLp m.succ - u.ofLp 0) := by rw [hc_sq]; ring
        _ = max (u.ofLp 0) (u.ofLp m.succ) := hmax
    have hstep_other : ∀ (m : Fin d) (u : EuclideanSpace ℝ (Fin (d + 1))) (j : Fin d),
        m ≠ j → (Φ m u).ofLp j.succ = u.ofLp j.succ := by
      intro m u j hmj
      simp only [Φ, gradFlowStep_apply, Fin.sum_univ_one, PiLp.zero_apply, add_zero]
      have hW0 : W m 0 j.succ = 0 := by
        simp [W, Fin.succ_ne_zero, Fin.succ_inj, hmj.symm]
      simp [hW0]
    have hind : ∀ (k : ℕ) (hk : k ≤ d) (x : EuclideanSpace ℝ (Fin (d + 1))),
        (composeLayers k (fun m : Fin k ↦ Φ ⟨m, lt_of_lt_of_le m.isLt hk⟩) x).ofLp 0 =
          (Finset.univ.filter fun j : Fin (d + 1) ↦ (j : ℕ) ≤ k).sup'
            ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, Nat.zero_le k⟩⟩
            (fun j ↦ x.ofLp j) ∧
        ∀ j : Fin d, k ≤ (j : ℕ) →
          (composeLayers k (fun m : Fin k ↦ Φ ⟨m, lt_of_lt_of_le m.isLt hk⟩) x).ofLp j.succ =
            x.ofLp j.succ := by
      intro k hk x
      induction k with
      | zero =>
        constructor
        · have hset : (Finset.univ.filter fun j : Fin (d + 1) ↦ (j : ℕ) ≤ 0) = {0} := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              Fin.ext_iff, Fin.val_zero]
            omega
          simp only [composeLayers_zero]
          simp_rw [hset]
          simp
        · intro j _
          rfl
      | succ k ih =>
        have hk' : k ≤ d := Nat.le_of_succ_le hk
        obtain ⟨ih0, ih_other⟩ := ih hk'
        let m : Fin d := ⟨k, hk⟩
        let u := composeLayers k (fun r : Fin k ↦ Φ ⟨r, lt_of_lt_of_le r.isLt hk'⟩) x
        have hu_succ : u.ofLp m.succ = x.ofLp m.succ := ih_other m le_rfl
        have hne_k : (Finset.univ.filter fun j : Fin (d + 1) ↦ (j : ℕ) ≤ k).Nonempty :=
          ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, Nat.zero_le k⟩⟩
        constructor
        · simp only [composeLayers_succ]
          change (Φ m u).ofLp 0 = _
          rw [hstep_val m u, ih0, hu_succ]
          have hset : (Finset.univ.filter fun j : Fin (d + 1) ↦ (j : ℕ) ≤ k + 1) =
              insert m.succ (Finset.univ.filter fun j : Fin (d + 1) ↦ (j : ℕ) ≤ k) := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff, Fin.val_succ, m]
            omega
          simp_rw [hset]
          rw [Finset.sup'_insert hne_k, max_comm]
        · intro j hj
          simp only [composeLayers_succ]
          change (Φ m u).ofLp j.succ = x.ofLp j.succ
          have hmj : m ≠ j := by
            intro h
            have : k = j := congr_arg Fin.val h
            omega
          rw [hstep_other m u j hmj, ih_other j (Nat.le_of_succ_le hj)]
    refine ⟨d + 1, d, 1, 0, Φ, v, hv, hΦ, ?_⟩
    ext x
    have hlift : affineLift (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) 0 x = x := by
      ext j
      simp [affineLift_apply, Matrix.one_apply]
    obtain ⟨h0, _⟩ := hind d le_rfl x
    have hset : (Finset.univ.filter fun j : Fin (d + 1) ↦ (j : ℕ) ≤ d) = Finset.univ := by
      ext j
      simp [Nat.lt_succ_iff.mp j.isLt]
    rw [evalUnboundedResNet_def]
    simp only [hlift, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, v, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    rw [h0]
    simp_rw [hset]

/-- **Proposition 3.1 (coordinatewise min)**: $x \mapsto \min\{x_1, \dots, x_{d+1}\}$ belongs to
`unboundedResNetSet (d + 1) Real.relu X`. -/
theorem coordMin_mem_unboundedResNetSet (d : ℕ) (X : Set (EuclideanSpace ℝ (Fin (d + 1)))) :
    (fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦
      Finset.univ.inf' Finset.univ_nonempty fun j : Fin (d + 1) ↦ x.ofLp j) ∈
    unboundedResNetSet (d + 1) Real.relu X := by
  have hfold : ∀ (s : Finset (Fin (d + 1))) (hs : s.Nonempty),
      (fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦ s.inf' hs fun j ↦ x.ofLp j) ∈
      unboundedResNetSet (d + 1) Real.relu X := by
    intro s hs
    induction hs using Finset.Nonempty.cons_induction with
    | singleton j =>
      let ej : EuclideanSpace ℝ (Fin (d + 1)) := toLp 2 (Pi.single j 1)
      have hej : ‖ej‖ ≤ 1 := by
        have h1 : ‖ej‖ = 1 := by simp [ej]
        exact h1.le
      convert affine_mem_unboundedResNetSet Real.relu X hej 0 using 1
      ext x
      simp [ej, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.single_apply]
    | cons j s hj hs ih =>
      have hstep : (fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦
          (Finset.cons j s hj).inf' (Finset.cons_nonempty hj) fun l ↦ x.ofLp l) =
          fun x ↦ min (x.ofLp j) (s.inf' hs fun l ↦ x.ofLp l) := by
        ext x
        exact Finset.inf'_cons (f := fun l ↦ x.ofLp l) hs
      rw [hstep]
      let ej : EuclideanSpace ℝ (Fin (d + 1)) := toLp 2 (Pi.single j 1)
      have hej : ‖ej‖ ≤ 1 := by
        have h1 : ‖ej‖ = 1 := by simp [ej]
        exact h1.le
      have hcoord : (fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦ x.ofLp j) ∈
          unboundedResNetSet (d + 1) Real.relu X := by
        convert affine_mem_unboundedResNetSet Real.relu X hej 0 using 1
        ext x
        simp [ej, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.single_apply]
      exact (unboundedResNetSet_isFunctionLattice (d + 1) X).2 _ hcoord _ ih
  exact hfold Finset.univ Finset.univ_nonempty

/-- **Theorem 3.2**: every continuous piecewise affine 1-Lipschitz function
$f : \mathbb{R}^d \to \mathbb{R}$ belongs to $\mathcal{G}_{d,\mathrm{ReLU}}(\mathbb{R}^d,
\mathbb{R})$. -/
theorem mem_unboundedResNetSet_of_isPiecewiseAffine {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hpwl : IsPiecewiseAffine f) (hf : LipschitzWith 1 f) :
    f ∈ unboundedResNetSet d Real.relu Set.univ := by
  obtain ⟨k, l, a, b, ha, hrepr⟩ := exists_max_min_affine_repr hpwl hf
  have hlat := unboundedResNetSet_isFunctionLattice d Set.univ
  have hmin_mem : ∀ (i : Fin (k + 1)) (s : Finset (Fin (l i + 1))) (hs : s.Nonempty),
      (fun x ↦ s.inf' hs fun j ↦ inner ℝ (a i j) x + b i j) ∈
      unboundedResNetSet d Real.relu Set.univ := by
    intro i s hs
    induction hs using Finset.Nonempty.cons_induction with
    | singleton j =>
      simpa using affine_mem_unboundedResNetSet Real.relu Set.univ (ha i j) (b i j)
    | cons j s hj hs ih =>
      have hstep : (fun x ↦ (Finset.cons j s hj).inf' (Finset.cons_nonempty hj) fun r ↦
          inner ℝ (a i r) x + b i r) =
          fun x ↦ min (inner ℝ (a i j) x + b i j)
            (s.inf' hs fun r ↦ inner ℝ (a i r) x + b i r) := by
        ext x
        exact Finset.inf'_cons (f := fun r ↦ inner ℝ (a i r) x + b i r) hs
      rw [hstep]
      exact hlat.2 _ (affine_mem_unboundedResNetSet Real.relu Set.univ (ha i j) (b i j)) _ ih
  have hmax_mem : ∀ (s : Finset (Fin (k + 1))) (hs : s.Nonempty),
      (fun x ↦ s.sup' hs fun i ↦
        Finset.univ.inf' Finset.univ_nonempty fun j ↦ inner ℝ (a i j) x + b i j) ∈
      unboundedResNetSet d Real.relu Set.univ := by
    intro s hs
    induction hs using Finset.Nonempty.cons_induction with
    | singleton i =>
      simpa using hmin_mem i Finset.univ Finset.univ_nonempty
    | cons i s hi hs ih =>
      have hstep : (fun x ↦ (Finset.cons i s hi).sup' (Finset.cons_nonempty hi) fun r ↦
          Finset.univ.inf' Finset.univ_nonempty fun j ↦ inner ℝ (a r j) x + b r j) =
          fun x ↦ max
            (Finset.univ.inf' Finset.univ_nonempty fun j ↦ inner ℝ (a i j) x + b i j)
            (s.sup' hs fun r ↦
              Finset.univ.inf' Finset.univ_nonempty fun j ↦ inner ℝ (a r j) x + b r j) := by
        ext x
        exact Finset.sup'_cons
          (f := fun r ↦ Finset.univ.inf' Finset.univ_nonempty fun j ↦ inner ℝ (a r j) x + b r j) hs
      rw [hstep]
      exact hlat.1 _ (hmin_mem i Finset.univ Finset.univ_nonempty) _ ih
  have hf_eq : f = fun x ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦
      Finset.univ.inf' Finset.univ_nonempty fun j ↦ inner ℝ (a i j) x + b i j :=
    funext hrepr
  rw [hf_eq]
  exact hmax_mem Finset.univ Finset.univ_nonempty

end RealizationInG

/-! ### Density of Piecewise Affine 1-Lipschitz Functions and Second Proof of Theorem 3.1 -/

section DensityPWL

/-- The set of continuous piecewise affine 1-Lipschitz functions on $\mathbb{R}^d$. -/
def piecewiseAffine1LipSet (d : ℕ) : Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  {f | IsPiecewiseAffine f ∧ LipschitzWith 1 f}

private lemma isPiecewiseAffine_max_min {d : ℕ} {f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf₁ : IsPiecewiseAffine f₁) (hf₂ : IsPiecewiseAffine f₂) :
    IsPiecewiseAffine (fun x ↦ max (f₁ x) (f₂ x)) ∧
      IsPiecewiseAffine (fun x ↦ min (f₁ x) (f₂ x)) := by
  classical
  obtain ⟨hf₁_cont, ι₁, inst₁, P₁, a₁, b₁, _, _, _, hP₁_cov, hP₁_aff⟩ := hf₁
  obtain ⟨hf₂_cont, ι₂, inst₂, P₂, a₂, b₂, _, _, _, hP₂_cov, hP₂_aff⟩ := hf₂
  let evalP : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p x ↦ inner ℝ p.1 x + p.2
  have hevalP_cont : ∀ p : EuclideanSpace ℝ (Fin d) × ℝ, Continuous (evalP p) := by
    intro p
    dsimp [evalP]
    fun_prop
  have hevalP_inj : Function.Injective evalP := by
    intro p q hpq
    have h0 : p.2 = q.2 := by simpa [evalP] using congr_fun hpq 0
    have hv : p.1 = q.1 := by
      apply ext_inner_right ℝ
      intro x
      have hx := congr_fun hpq x
      dsimp [evalP] at hx
      linarith
    exact Prod.ext hv h0
  let S₁ : Finset (EuclideanSpace ℝ (Fin d) × ℝ) := Finset.univ.image fun i ↦ (a₁ i, b₁ i)
  let S₂ : Finset (EuclideanSpace ℝ (Fin d) × ℝ) := Finset.univ.image fun i ↦ (a₂ i, b₂ i)
  let Sall : Finset (EuclideanSpace ℝ (Fin d) × ℝ) := S₁ ∪ S₂
  have hSall_ne : Sall.Nonempty := by
    have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ ⋃ i, closure (P₁ i) := by rw [hP₁_cov]; trivial
    obtain ⟨i, _⟩ := Set.mem_iUnion.mp h0
    exact ⟨(a₁ i, b₁ i), Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩
  let M : ℕ := Sall.card
  let eP : Fin M ≃ Sall := Sall.equivFin.symm
  let G : Fin M → EuclideanSpace ℝ (Fin d) → ℝ := fun r ↦ evalP (eP r).1
  have hG_cont : ∀ r, Continuous (G r) := fun r ↦ hevalP_cont _
  have hG_inj : Function.Injective G := fun r s hrs ↦ eP.injective (Subtype.ext (hevalP_inj hrs))
  have hf₁_range : ∀ x, ∃ r : Fin M, f₁ x = G r x := by
    intro x
    have hx : x ∈ ⋃ i, closure (P₁ i) := by rw [hP₁_cov]; trivial
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    have hmem : (a₁ i, b₁ i) ∈ Sall :=
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    refine ⟨eP.symm ⟨(a₁ i, b₁ i), hmem⟩, ?_⟩
    have hcl : f₁ x = evalP (a₁ i, b₁ i) x :=
      Set.EqOn.closure (fun z hz ↦ hP₁_aff i z hz) hf₁_cont (hevalP_cont (a₁ i, b₁ i)) hi
    simpa [G] using hcl
  have hf₂_range : ∀ x, ∃ r : Fin M, f₂ x = G r x := by
    intro x
    have hx : x ∈ ⋃ i, closure (P₂ i) := by rw [hP₂_cov]; trivial
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    have hmem : (a₂ i, b₂ i) ∈ Sall :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    refine ⟨eP.symm ⟨(a₂ i, b₂ i), hmem⟩, ?_⟩
    have hcl : f₂ x = evalP (a₂ i, b₂ i) x :=
      Set.EqOn.closure (fun z hz ↦ hP₂_aff i z hz) hf₂_cont (hevalP_cont (a₂ i, b₂ i)) hi
    simpa [G] using hcl
  let H : Fin M × Fin M → Set (EuclideanSpace ℝ (Fin d)) := fun p ↦ {x | G p.1 x = G p.2 x}
  have hH_closed : ∀ p, IsClosed (H p) := fun p ↦ isClosed_eq (hG_cont p.1) (hG_cont p.2)
  have hH_nwd : ∀ r s : Fin M, r ≠ s → Dense (H (r, s))ᶜ := by
    intro r s hrs
    rw [dense_iff_inter_open]
    intro U hU_open hU_ne
    by_contra hdisj
    rw [Set.not_nonempty_iff_eq_empty] at hdisj
    have hsub : U ⊆ H (r, s) := fun x hx ↦ by
      by_contra hnot
      have : x ∈ U ∩ (H (r, s))ᶜ := ⟨hx, hnot⟩
      rw [hdisj] at this
      exact this
    obtain ⟨x₀, hx₀⟩ := hU_ne
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hU_open x₀ hx₀
    have heq : G r = G s := by
      ext x
      by_cases hx : x = x₀
      · subst hx; exact hsub hx₀
      · have hxn : 0 < ‖x - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
        let t : ℝ := δ / (2 * ‖x - x₀‖)
        have ht_pos : 0 < t := div_pos hδ_pos (by positivity)
        let y : EuclideanSpace ℝ (Fin d) := x₀ + t • (x - x₀)
        have hy_mem : y ∈ Metric.ball x₀ δ := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_of_pos ht_pos]
          have : δ / (2 * ‖x - x₀‖) * ‖x - x₀‖ = δ / 2 := by field_simp [hxn.ne']
          dsimp [t]; linarith
        have hy_eq : G r y = G s y := hsub (hball hy_mem)
        have hx₀_eq : G r x₀ = G s x₀ := hsub hx₀
        dsimp [G, evalP, y] at hy_eq hx₀_eq ⊢
        simp only [inner_add_right, real_inner_smul_right, inner_sub_right] at hy_eq
        have hmul : t * (inner ℝ (eP r).1.1 x - inner ℝ (eP r).1.1 x₀) =
            t * (inner ℝ (eP s).1.1 x - inner ℝ (eP s).1.1 x₀) := by linarith
        have hlin := (mul_eq_mul_left_iff.mp hmul).resolve_right ht_pos.ne'
        linarith
    exact hrs (hG_inj heq)
  let offDiag : Finset (Fin M × Fin M) := Finset.univ.filter fun p : Fin M × Fin M ↦ p.1 ≠ p.2
  let W : Set (EuclideanSpace ℝ (Fin d)) := ⋂ p ∈ offDiag, (H p)ᶜ
  have hW_open : IsOpen W := isOpen_biInter_finset fun p _ ↦ (hH_closed p).isOpen_compl
  have hW_dense : Dense W := by
    have hind : ∀ s : Finset (Fin M × Fin M),
        (∀ p ∈ s, p.1 ≠ p.2) → Dense (⋂ p ∈ s, (H p)ᶜ) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro _
        simp
      | insert a s ha ih =>
        intro hs
        rw [Finset.set_biInter_insert, dense_iff_inter_open]
        intro U hU_open hU_ne
        have ha_dense : Dense (H a)ᶜ := hH_nwd a.1 a.2 (hs a (Finset.mem_insert_self a s))
        have hs_dense : Dense (⋂ p ∈ s, (H p)ᶜ) :=
          ih fun p hp ↦ hs p (Finset.mem_insert_of_mem hp)
        have ha_open : IsOpen (H a)ᶜ := (hH_closed a).isOpen_compl
        obtain ⟨x₁, hx₁_U, hx₁_a⟩ := dense_iff_inter_open.mp ha_dense U hU_open hU_ne
        obtain ⟨x₂, hx₂_Ua, hx₂_s⟩ := dense_iff_inter_open.mp hs_dense (U ∩ (H a)ᶜ)
          (hU_open.inter ha_open) ⟨x₁, hx₁_U, hx₁_a⟩
        exact ⟨x₂, hx₂_Ua.1, hx₂_Ua.2, hx₂_s⟩
    exact hind offDiag fun p hp ↦ (Finset.mem_filter.mp hp).2
  let C : Finset (Fin M × Fin M) → Set (EuclideanSpace ℝ (Fin d)) := fun E ↦
    (⋂ p ∈ E, {x | G p.1 x < G p.2 x}) ∩ (⋂ p ∈ offDiag \ E, {x | G p.2 x < G p.1 x})
  have hC_open : ∀ E, IsOpen (C E) := fun E ↦
    (isOpen_biInter_finset fun p _ ↦ isOpen_lt (hG_cont p.1) (hG_cont p.2)).inter
      (isOpen_biInter_finset fun p _ ↦ isOpen_lt (hG_cont p.2) (hG_cont p.1))
  have hC_conv : ∀ E, Convex ℝ (C E) := by
    intro E
    refine (convex_iInter fun p ↦ convex_iInter fun _ ↦ ?_).inter
      (convex_iInter fun p ↦ convex_iInter fun _ ↦ ?_)
    · intro x hx y hy a b ha hb hab
      simp only [Set.mem_ofPred_eq, G, evalP] at hx hy ⊢
      have h1 : a * (inner ℝ (eP p.1).1.1 x + (eP p.1).1.2) +
          b * (inner ℝ (eP p.1).1.1 y + (eP p.1).1.2) <
          a * (inner ℝ (eP p.2).1.1 x + (eP p.2).1.2) +
          b * (inner ℝ (eP p.2).1.1 y + (eP p.2).1.2) := by
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · have hb1 : b = 1 := by linarith
          subst hb1
          simpa using hy
        · rcases eq_or_lt_of_le hb with rfl | hb_pos
          · have ha1 : a = 1 := by linarith
            subst ha1
            simpa using hx
          · exact add_lt_add (mul_lt_mul_of_pos_left hx ha_pos) (mul_lt_mul_of_pos_left hy hb_pos)
      calc
        inner ℝ (eP p.1).1.1 (a • x + b • y) + (eP p.1).1.2 =
            a * (inner ℝ (eP p.1).1.1 x + (eP p.1).1.2) +
            b * (inner ℝ (eP p.1).1.1 y + (eP p.1).1.2) := by
          simp only [inner_add_right, real_inner_smul_right]
          linear_combination -(eP p.1).1.2 * hab
        _ < a * (inner ℝ (eP p.2).1.1 x + (eP p.2).1.2) +
            b * (inner ℝ (eP p.2).1.1 y + (eP p.2).1.2) := h1
        _ = inner ℝ (eP p.2).1.1 (a • x + b • y) + (eP p.2).1.2 := by
          simp only [inner_add_right, real_inner_smul_right]
          linear_combination (eP p.2).1.2 * hab
    · intro x hx y hy a b ha hb hab
      simp only [Set.mem_ofPred_eq, G, evalP] at hx hy ⊢
      have h1 : a * (inner ℝ (eP p.2).1.1 x + (eP p.2).1.2) +
          b * (inner ℝ (eP p.2).1.1 y + (eP p.2).1.2) <
          a * (inner ℝ (eP p.1).1.1 x + (eP p.1).1.2) +
          b * (inner ℝ (eP p.1).1.1 y + (eP p.1).1.2) := by
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · have hb1 : b = 1 := by linarith
          subst hb1
          simpa using hy
        · rcases eq_or_lt_of_le hb with rfl | hb_pos
          · have ha1 : a = 1 := by linarith
            subst ha1
            simpa using hx
          · exact add_lt_add (mul_lt_mul_of_pos_left hx ha_pos) (mul_lt_mul_of_pos_left hy hb_pos)
      calc
        inner ℝ (eP p.2).1.1 (a • x + b • y) + (eP p.2).1.2 =
            a * (inner ℝ (eP p.2).1.1 x + (eP p.2).1.2) +
            b * (inner ℝ (eP p.2).1.1 y + (eP p.2).1.2) := by
          simp only [inner_add_right, real_inner_smul_right]
          linear_combination -(eP p.2).1.2 * hab
        _ < a * (inner ℝ (eP p.1).1.1 x + (eP p.1).1.2) +
            b * (inner ℝ (eP p.1).1.1 y + (eP p.1).1.2) := h1
        _ = inner ℝ (eP p.1).1.1 (a • x + b • y) + (eP p.1).1.2 := by
          simp only [inner_add_right, real_inner_smul_right]
          linear_combination (eP p.1).1.2 * hab
  have hC_disj : Pairwise (Disjoint on C) := by
    intro E₁ E₂ hne
    change Disjoint (C E₁) (C E₂)
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    apply hne
    ext p
    constructor
    · intro hp
      by_contra hnot
      have h1 : G p.1 x < G p.2 x := Set.mem_iInter₂.mp hx₁.1 p hp
      have hp_off : p ∈ offDiag := Finset.mem_filter.mpr ⟨Finset.mem_univ p, by
        intro heq; rw [heq] at h1; exact lt_irrefl _ h1⟩
      have h2 : G p.2 x < G p.1 x :=
        Set.mem_iInter₂.mp hx₂.2 p (Finset.mem_sdiff.mpr ⟨hp_off, hnot⟩)
      linarith
    · intro hp
      by_contra hnot
      have h2 : G p.1 x < G p.2 x := Set.mem_iInter₂.mp hx₂.1 p hp
      have hp_off : p ∈ offDiag := Finset.mem_filter.mpr ⟨Finset.mem_univ p, by
        intro heq; rw [heq] at h2; exact lt_irrefl _ h2⟩
      have h1 : G p.2 x < G p.1 x :=
        Set.mem_iInter₂.mp hx₁.2 p (Finset.mem_sdiff.mpr ⟨hp_off, hnot⟩)
      linarith
  let κ := {E : Finset (Fin M × Fin M) // (C E).Nonempty}
  have hW_sub : W ⊆ ⋃ E : κ, C E.1 := by
    intro x hxW
    let E_x : Finset (Fin M × Fin M) := offDiag.filter fun p ↦ G p.1 x < G p.2 x
    have hx_mem : x ∈ C E_x := by
      refine ⟨Set.mem_iInter₂.mpr fun p hp ↦ (Finset.mem_filter.mp hp).2,
        Set.mem_iInter₂.mpr fun p hp ↦ ?_⟩
      obtain ⟨hp_off, hp_not⟩ := Finset.mem_sdiff.mp hp
      have hne_rs : p.1 ≠ p.2 := (Finset.mem_filter.mp hp_off).2
      have hnot : ¬ G p.1 x < G p.2 x := fun hlt ↦
        hp_not (Finset.mem_filter.mpr ⟨hp_off, hlt⟩)
      have hne_val : G p.1 x ≠ G p.2 x := Set.mem_iInter₂.mp hxW p hp_off
      exact lt_of_le_of_ne (not_lt.mp hnot) hne_val.symm
    exact Set.mem_iUnion.mpr ⟨⟨E_x, ⟨x, hx_mem⟩⟩, hx_mem⟩
  have hC_cover : (⋃ E : κ, closure (C E.1)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    have hx_cl : x ∈ closure (⋃ E : κ, C E.1) :=
      closure_mono hW_sub (hW_dense.closure_eq ▸ Set.mem_univ x)
    have hfull : closure (⋃ E : κ, C E.1) = ⋃ E : κ, closure (C E.1) := by
      simp
    rwa [hfull] at hx_cl
  have hpiece_of_range : ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ), Continuous f →
      (∀ x, ∃ r : Fin M, f x = G r x) → ∀ E : κ, ∃ r : Fin M, ∀ x ∈ C E.1, f x = G r x := by
    intro f hf_cont hf_rng E
    obtain ⟨x₀, hx₀⟩ := E.2
    obtain ⟨r₀, hr₀⟩ := hf_rng x₀
    refine ⟨r₀, fun x hx ↦ ?_⟩
    have hconn : IsConnected (C E.1) := ⟨E.2, (hC_conv E.1).isPreconnected⟩
    let Z : Set (EuclideanSpace ℝ (Fin d)) := {z | f z = G r₀ z}
    let Zc : Set (EuclideanSpace ℝ (Fin d)) := ⋃ r ∈ Finset.univ.erase r₀, {z | f z = G r z}
    have hZ_closed : IsClosed Z := isClosed_eq hf_cont (hG_cont r₀)
    have hZc_closed : IsClosed Zc :=
      isClosed_biUnion_finset fun r _ ↦ isClosed_eq hf_cont (hG_cont r)
    have hsub_union : C E.1 ⊆ Z ∪ Zc := by
      intro z _
      obtain ⟨r, hr⟩ := hf_rng z
      by_cases hrr₀ : r = r₀
      · refine Or.inl ?_
        dsimp [Z]
        rw [← hrr₀]
        exact hr
      · exact Or.inr (Set.mem_iUnion₂.mpr ⟨r, Finset.mem_erase.mpr ⟨hrr₀, Finset.mem_univ r⟩, hr⟩)
    have hdisj_zz : Disjoint (C E.1 ∩ Z) (C E.1 ∩ Zc) := by
      rw [Set.disjoint_left]
      intro z ⟨hzC, hz0⟩ ⟨_, hzr⟩
      obtain ⟨r, hr_mem, hzr'⟩ := Set.mem_iUnion₂.mp hzr
      have hrr₀ : r ≠ r₀ := (Finset.mem_erase.mp hr_mem).1
      have heq_val : G r₀ z = G r z := hz0.symm.trans hzr'
      by_cases hmem : (r₀, r) ∈ E.1
      · have hlt : G r₀ z < G r z := Set.mem_iInter₂.mp hzC.1 (r₀, r) hmem
        linarith
      · have hp_off : (r₀, r) ∈ offDiag := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrr₀.symm⟩
        have hlt : G r z < G r₀ z :=
          Set.mem_iInter₂.mp hzC.2 (r₀, r) (Finset.mem_sdiff.mpr ⟨hp_off, hmem⟩)
        linarith
    let U₁ : Set (EuclideanSpace ℝ (Fin d)) := C E.1 ∩ Zcᶜ
    let U₂ : Set (EuclideanSpace ℝ (Fin d)) := C E.1 ∩ Zᶜ
    have hU₁_open : IsOpen U₁ := (hC_open E.1).inter hZc_closed.isOpen_compl
    have hU₂_open : IsOpen U₂ := (hC_open E.1).inter hZ_closed.isOpen_compl
    have hdisj_U : Disjoint U₁ U₂ := by
      rw [Set.disjoint_left]
      intro z ⟨hzC, hzZc⟩ ⟨_, hzZ⟩
      rcases hsub_union hzC with h1 | h2
      · exact hzZ h1
      · exact hzZc h2
    have hsub_U : C E.1 ⊆ U₁ ∪ U₂ := by
      intro z hzC
      by_cases hzZc : z ∈ Zc
      · refine Or.inr ⟨hzC, fun hzZ ↦ ?_⟩
        exact Set.disjoint_left.mp hdisj_zz ⟨hzC, hzZ⟩ ⟨hzC, hzZc⟩
      · exact Or.inl ⟨hzC, hzZc⟩
    rcases hconn.isPreconnected.subset_or_subset hU₁_open hU₂_open hdisj_U hsub_U with h1 | h2
    · by_cases hxZ : x ∈ Z
      · exact hxZ
      · exact False.elim ((h1 hx).2 (Or.resolve_left (hsub_union hx) hxZ))
    · exact False.elim ((h2 hx₀).2 hr₀)
  choose r₁ hr₁ using hpiece_of_range f₁ hf₁_cont hf₁_range
  choose r₂ hr₂ using hpiece_of_range f₂ hf₂_cont hf₂_range
  let rMax : κ → Fin M := fun E ↦ if (r₁ E, r₂ E) ∈ E.1 then r₂ E else r₁ E
  let rMin : κ → Fin M := fun E ↦ if (r₁ E, r₂ E) ∈ E.1 then r₁ E else r₂ E
  refine ⟨⟨hf₁_cont.sup hf₂_cont, κ, inferInstance, fun E ↦ C E.1,
      fun E ↦ (eP (rMax E)).1.1, fun E ↦ (eP (rMax E)).1.2,
      fun E ↦ hC_open E.1, fun E₁ E₂ hne ↦ hC_disj (Subtype.coe_ne_coe.mpr hne),
      fun E ↦ ⟨E.2, (hC_conv E.1).isPreconnected⟩, hC_cover, fun E x hx ↦ ?_⟩,
    ⟨hf₁_cont.inf hf₂_cont, κ, inferInstance, fun E ↦ C E.1,
      fun E ↦ (eP (rMin E)).1.1, fun E ↦ (eP (rMin E)).1.2,
      fun E ↦ hC_open E.1, fun E₁ E₂ hne ↦ hC_disj (Subtype.coe_ne_coe.mpr hne),
      fun E ↦ ⟨E.2, (hC_conv E.1).isPreconnected⟩, hC_cover, fun E x hx ↦ ?_⟩⟩
  · dsimp only [rMax]
    rw [hr₁ E x hx, hr₂ E x hx]
    split_ifs with hmem
    · have hlt : G (r₁ E) x < G (r₂ E) x := Set.mem_iInter₂.mp hx.1 (r₁ E, r₂ E) hmem
      exact max_eq_right hlt.le
    · have hle : G (r₂ E) x ≤ G (r₁ E) x := by
        by_cases heq : r₁ E = r₂ E
        · simp [heq]
        · have hp_off : (r₁ E, r₂ E) ∈ offDiag := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
          exact (Set.mem_iInter₂.mp hx.2 (r₁ E, r₂ E)
            (Finset.mem_sdiff.mpr ⟨hp_off, hmem⟩)).le
      exact max_eq_left hle
  · dsimp only [rMin]
    rw [hr₁ E x hx, hr₂ E x hx]
    split_ifs with hmem
    · have hlt : G (r₁ E) x < G (r₂ E) x := Set.mem_iInter₂.mp hx.1 (r₁ E, r₂ E) hmem
      exact min_eq_left hlt.le
    · have hle : G (r₂ E) x ≤ G (r₁ E) x := by
        by_cases heq : r₁ E = r₂ E
        · simp [heq]
        · have hp_off : (r₁ E, r₂ E) ∈ offDiag := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
          exact (Set.mem_iInter₂.mp hx.2 (r₁ E, r₂ E)
            (Finset.mem_sdiff.mpr ⟨hp_off, hmem⟩)).le
      exact min_eq_right hle

/-- **Lemma 3.5**: `piecewiseAffine1LipSet d` satisfies the universal approximation property for
$\mathcal{C}_1(\mathcal{X}, \mathbb{R})$ on any compact set $\mathcal{X} \subset \mathbb{R}^d$. -/
theorem piecewiseAffine1Lip_universalApprox (d : ℕ) {X : Set (EuclideanSpace ℝ (Fin d))}
    (hX_comp : IsCompact X) :
    HasUniversalApprox X (piecewiseAffine1LipSet d) := by
  by_cases htwo : ∃ x ∈ X, ∃ y ∈ X, x ≠ y
  · have hsub : piecewiseAffine1LipSet d ⊆ lipschitzUnitSet X :=
      fun _ hg ↦ hg.2.lipschitzOnWith
    have hsep : SeparatesPairs1Lip X (piecewiseAffine1LipSet d) := by
      intro x _ y _ hxy a b hab
      have hr_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      let r : ℝ := ‖x - y‖
      let u : EuclideanSpace ℝ (Fin d) := ((a - b) / r ^ 2) • (x - y)
      have hu_norm : ‖u‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_div, abs_sq, sq]
        have hmul : |a - b| / (r * r) * r = |a - b| / r := by field_simp [hr_pos.ne']
        rw [hmul, div_le_one hr_pos]
        simpa [dist_eq_norm, r] using hab
      let w : ℝ := a - inner ℝ u x
      refine ⟨fun z ↦ inner ℝ u z + w, ⟨isPiecewiseAffine_affine u w, ?_⟩, ?_, ?_⟩
      · rw [lipschitzWith_iff_dist_le_mul]
        intro z₁ z₂
        simp only [NNReal.coe_one, one_mul, dist_eq_norm]
        have hsub' : inner ℝ u z₁ + w - (inner ℝ u z₂ + w) = inner ℝ u (z₁ - z₂) := by
          rw [inner_sub_right]; ring
        rw [Real.norm_eq_abs, hsub']
        exact (abs_real_inner_le_norm u (z₁ - z₂)).trans
          (mul_le_of_le_one_left (norm_nonneg _) hu_norm)
      · simp [w]
      · have hinner : inner ℝ u (x - y) = a - b := by
          simp only [u, real_inner_smul_left, real_inner_self_eq_norm_sq, r]
          field_simp [hr_pos.ne']
        have hsub' : inner ℝ u x - inner ℝ u y = a - b := by rw [← inner_sub_right, hinner]
        simp only [w]
        linarith
    have hlat : IsFunctionLattice (piecewiseAffine1LipSet d) := by
      refine ⟨fun f₁ hf₁ f₂ hf₂ ↦ ?_, fun f₁ hf₁ f₂ hf₂ ↦ ?_⟩
      · exact ⟨(isPiecewiseAffine_max_min hf₁.1 hf₂.1).1,
          lipschitzOnWith_univ.mp (lipschitzUnitSet_max (S := Set.univ)
            hf₁.2.lipschitzOnWith hf₂.2.lipschitzOnWith)⟩
      · exact ⟨(isPiecewiseAffine_max_min hf₁.1 hf₂.1).2,
          lipschitzOnWith_univ.mp (lipschitzUnitSet_min (S := Set.univ)
            hf₁.2.lipschitzOnWith hf₂.2.lipschitzOnWith)⟩
    exact restricted_stone_weierstrass hX_comp htwo hsub hlat hsep
  · intro ε hε f _
    rcases X.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · exact ⟨fun _ ↦ 0,
        ⟨isPiecewiseAffine_const 0, (LipschitzWith.const 0).weaken zero_le_one⟩,
        fun _ hx ↦ False.elim hx⟩
    · refine ⟨fun _ ↦ f x₀,
        ⟨isPiecewiseAffine_const (f x₀), (LipschitzWith.const (f x₀)).weaken zero_le_one⟩,
        fun x hx ↦ ?_⟩
      have hxx₀ : x = x₀ := by
        by_contra hne
        exact htwo ⟨x, hx, x₀, hx₀, hne⟩
      subst hxx₀
      simpa using hε

/-- **Appendix A.2 Convex-Polytope Simplex Gluing Lemma**: given a finite family of closed sets
covering a convex set `X`, a continuous function `g` that is 1-Lipschitz on each cell `S i` and
within `ε` of `f` on each cell is 1-Lipschitz on `X` and approximates `f` within `ε` on `X`. -/
theorem piecewiseAffine1Lip_universalApprox_of_simplexCover {d N : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX_conv : Convex ℝ X)
    {S : Fin N → Set (EuclideanSpace ℝ (Fin d))}
    (hcover : X ⊆ ⋃ i, S i) (hS_closed : ∀ i, IsClosed (S i))
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_cont : Continuous g)
    (hg_lip : ∀ i, LipschitzOnWith 1 g (S i))
    {ε : ℝ} (happrox : ∀ i, ∀ x ∈ S i, |f x - g x| ≤ ε) :
    LipschitzOnWith 1 g X ∧ ∀ x ∈ X, |f x - g x| ≤ ε := by
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    simp only [NNReal.coe_one, one_mul, dist_eq_norm]
    let seg : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ (1 - t) • x + t • y
    have hseg_cont : Continuous seg := by dsimp [seg]; fun_prop
    have hseg_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, seg t ∈ X := by
      intro t ht
      exact hX_conv hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
    have hseg_dist : ∀ t₁ t₂ : ℝ, ‖seg t₂ - seg t₁‖ = |t₂ - t₁| * ‖y - x‖ := by
      intro t₁ t₂
      have hdiff : seg t₂ - seg t₁ = (t₂ - t₁) • (y - x) := by
        dsimp [seg]
        module
      rw [hdiff, norm_smul, Real.norm_eq_abs]
    let T : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | |g (seg t) - g x| ≤ t * ‖y - x‖}
    have hT_ne : T.Nonempty := ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [seg]⟩
    have hT_bdd : BddAbove T := ⟨1, fun _ ht ↦ ht.1.2⟩
    have hT_closed : IsClosed T :=
      isClosed_Icc.inter (isClosed_le (hg_cont.comp hseg_cont |>.sub continuous_const |>.abs)
        (continuous_id.mul continuous_const))
    let tStar : ℝ := sSup T
    have htStar_mem : tStar ∈ T := hT_closed.csSup_mem hT_ne hT_bdd
    have htStar_eq_one : tStar = 1 := by
      by_contra hne
      have htStar_lt : tStar < 1 := lt_of_le_of_ne htStar_mem.1.2 hne
      let seq : ℕ → ℝ := fun n ↦ tStar + (1 - tStar) / ((n : ℝ) + 2)
      have hseq_mem : ∀ n : ℕ, seq n ∈ Set.Ioo tStar 1 := by
        intro n
        have h1t : 0 < 1 - tStar := sub_pos.mpr htStar_lt
        have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hn1 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        refine ⟨by dsimp [seq]; linarith [div_pos h1t hn], ?_⟩
        have hdiv : (1 - tStar) / ((n : ℝ) + 2) < 1 - tStar := div_lt_self h1t hn1
        dsimp [seq]; linarith
      have hseq_cover : ∀ n : ℕ, ∃ i : Fin N, seg (seq n) ∈ S i := by
        intro n
        have hm := hseg_mem (seq n) ⟨htStar_mem.1.1.trans (hseq_mem n).1.le, (hseq_mem n).2.le⟩
        exact Set.mem_iUnion.mp (hcover hm)
      let idxOf : ℕ → Fin N := fun n ↦ (hseq_cover n).choose
      obtain ⟨i₀, hi₀_inf⟩ := Finite.exists_infinite_fiber idxOf
      obtain ⟨n₁, hn₁⟩ := hi₀_inf.nonempty
      have hs_n₁ : seg (seq n₁) ∈ S i₀ := by
        have hm : idxOf n₁ = i₀ := hn₁
        exact hm ▸ (hseq_cover n₁).choose_spec
      have hs_tStar : seg tStar ∈ S i₀ := by
        have htend : Tendsto (fun n : ℕ ↦ seg (seq n)) atTop (𝓝 (seg tStar)) := by
          refine (hseg_cont.tendsto tStar).comp ?_
          have hdiv : Tendsto (fun n : ℕ ↦ (1 - tStar) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
          simpa [seq] using tendsto_const_nhds.add hdiv
        have hfreq : ∃ᶠ n in atTop, seg (seq n) ∈ S i₀ := by
          rw [Filter.frequently_atTop]
          intro N
          have hi₀_set : (idxOf ⁻¹' {i₀}).Infinite := Set.infinite_coe_iff.mp hi₀_inf
          obtain ⟨n, hn_mem, hn_gt⟩ := hi₀_set.exists_gt N
          have hm : idxOf n = i₀ := hn_mem
          exact ⟨n, hn_gt.le, hm ▸ (hseq_cover n).choose_spec⟩
        exact (hS_closed i₀).mem_of_frequently_of_tendsto hfreq htend
      have hstep_lip : |g (seg (seq n₁)) - g (seg tStar)| ≤ (seq n₁ - tStar) * ‖y - x‖ := by
        have h0 := hg_lip i₀ hs_n₁ hs_tStar
        rw [edist_dist, edist_dist, ENNReal.coe_one, one_mul,
          ENNReal.ofReal_le_ofReal_iff dist_nonneg] at h0
        rw [Real.dist_eq, dist_eq_norm, hseg_dist, abs_of_pos (sub_pos.mpr (hseq_mem n₁).1)] at h0
        exact h0
      have htri : |g (seg (seq n₁)) - g x| ≤ seq n₁ * ‖y - x‖ := by
        calc
          |g (seg (seq n₁)) - g x| ≤
              |g (seg (seq n₁)) - g (seg tStar)| + |g (seg tStar) - g x| :=
            abs_sub_le _ _ _
          _ ≤ (seq n₁ - tStar) * ‖y - x‖ + tStar * ‖y - x‖ := add_le_add hstep_lip htStar_mem.2
          _ = seq n₁ * ‖y - x‖ := by ring
      have hmem_T : seq n₁ ∈ T :=
        ⟨⟨htStar_mem.1.1.trans (hseq_mem n₁).1.le, (hseq_mem n₁).2.le⟩, htri⟩
      exact not_lt_of_ge (le_csSup hT_bdd hmem_T) (hseq_mem n₁).1
    have h1 := htStar_mem.2
    rw [htStar_eq_one] at h1
    rw [Real.norm_eq_abs, abs_sub_comm, norm_sub_rev]
    simpa [seg] using h1
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcover hx)
    exact happrox i x hi

/-- **Second Proof of Theorem 3.1**: combining `mem_unboundedResNetSet_of_isPiecewiseAffine`
(Theorem 3.2) with `piecewiseAffine1Lip_universalApprox` (Lemma 3.5) yields universal
approximation for $\mathcal{G}_{d,\mathrm{ReLU}}(\mathcal{X}, \mathbb{R})$ on compact sets. -/
theorem unboundedResNetSet_universalApprox_via_pwl (d : ℕ) {X : Set (EuclideanSpace ℝ (Fin d))}
    (hX_comp : IsCompact X) :
    HasUniversalApprox X (unboundedResNetSet d Real.relu X) := by
  intro ε hε f hf
  obtain ⟨g, ⟨hg_pwl, hg_lip⟩, happrox⟩ := piecewiseAffine1Lip_universalApprox d hX_comp ε hε f hf
  obtain ⟨_, h, L, Qhat, qhat, Φ, v, hv, hΦ, hg_eq⟩ :=
    mem_unboundedResNetSet_of_isPiecewiseAffine hg_pwl hg_lip
  exact ⟨g, ⟨hg_lip.lipschitzOnWith, h, L, Qhat, qhat, Φ, v, hv, hΦ, hg_eq⟩, happrox⟩

end DensityPWL

end Papers.arxiv_2505_12003
