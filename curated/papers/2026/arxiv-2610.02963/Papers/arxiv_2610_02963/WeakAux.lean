module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Zhang,
   "An Adaptive Symplectic Proximal Point Algorithm: Faster Convergence and Improved Numerical
   Performance", arXiv:2610.02963, https://arxiv.org/abs/2610.02963.
   Original paper copyright (c) 2026 Yi Zhang, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md. -/

public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Papers.arxiv_2610_02963.ConvergenceRate

import PaperLib.Analysis.FormalizedPaper.FejerMonotone
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Appendix A Auxiliary Lemmas and Quasi-Fejér Estimates for ASPPA

Formalization of the adaptive-step summability condition `\eqref{eq:sumbeta}`, the SPPA remark
($\varphi_k = k$), the repaired Cauchy condensation test, the shifted quasi-Fejér convergence lemma,
Opial's weak convergence lemma in real Hilbert spaces, uniform boundedness of $\{z_k\}$, and Step 1
of the weak convergence proof for ASPPA, proved under standard Lean axioms.

## Main declarations

All declarations below live in namespace `Papers.arxiv_2610_02963`:

- `AsppaBetaSummable`, `asppaBetaSummable_def`, `asppaBetaSummable_iff`: the sufficient
  summability condition $\sum_{k=0}^\infty (\varphi_{k+1} - \varphi_k - 1)^2 \varphi_k
  \|a_{k+1}\|^2 < +\infty$.
- `asppaBetaSummable_of_eventually_asppaPhi_succ`,
  `asppaBetaSummable_of_forall_asppaPhi_eq_natCast`: verification of `AsppaBetaSummable` when
  $\varphi_{k+1} = \varphi_k + 1$ eventually (or $\varphi_k = k$ for all $k$).
- `cauchy_condensation_iff`, `tendsto_natCast_div_asppaPhi_zero_of_summable`: Cauchy condensation
  test for nonnegative antitone sequences and the ratio decay $k / \varphi_k \to 0$ when
  $\sum_{k=1}^\infty 1 / \varphi_k < +\infty$.
- `quasi_fejer_summable_and_tendsto`, `opial_weak_convergence`: quasi-Fejér scalar convergence
  lemma on $k \ge 1$ and Opial's weak convergence lemma in real Hilbert spaces.
- `asppaLyapunov_eq_four_terms`, `norm_asppaZ_sub_sq_le`: four-term Lyapunov identity and uniform
  boundedness $\|z_k - x^*\|^2 \le \frac{r - 1}{r - 1 - c} \|x_0 - x^*\|^2$.
- `summable_norm_asppaX_sub_asppaZ_sq_div_asppaPhi`, `exists_tendsto_norm_asppaZ_sub_sq`,
  `exists_tendsto_norm_asppaX_sub_asppaZ_sq`: Step 1 summability of
  $\|x_{k+1} - z_{k+1}\|^2 / \varphi_k$ and convergence of $\|z_k - x^*\|^2$ and
  $\|x_k - z_k\|^2$ along non-halting trajectories.

## Source correspondence

Anchored to `Manuscript.tex` (`arXiv:2610.02963`):
- `\label{eq:sumbeta}` (Appendix A, lines 628–630): `AsppaBetaSummable`, `asppaBetaSummable_def`,
  `asppaBetaSummable_iff`.
- Proposition A.1 (Cauchy Condensation Test, Appendix A, lines 633–635; repaired with `Antitone`):
  `cauchy_condensation_iff`.
- `\label{prop:sumprop}` (Appendix A, lines 637–648): `quasi_fejer_summable_and_tendsto`.
- `\label{prop:discreteopial}` (Appendix A, lines 650–653): `opial_weak_convergence`.
- `\label{lem:zbounded}` (Appendix A, lines 660–675): `asppaLyapunov_eq_four_terms`,
  `norm_asppaZ_sub_sq_le`.
- `\label{eq:xzsum}` and `\label{eq:xzlimit}` (Appendix A, lines 686–746):
  `summable_norm_asppaX_sub_asppaZ_sq_div_asppaPhi`, `exists_tendsto_norm_asppaZ_sub_sq`,
  `exists_tendsto_norm_asppaX_sub_asppaZ_sq`.
- Remark A.7 (Appendix A, lines 852–854): `asppaBetaSummable_of_eventually_asppaPhi_succ`,
  `asppaBetaSummable_of_forall_asppaPhi_eq_natCast`.

## Formalization Notes

See `README.md#formalization-notes` for the omitted nonincreasing (`Antitone`) hypothesis in
Proposition A.1 (Cauchy Condensation Test), repaired in `cauchy_condensation_iff`.
-/

@[expose] public section

open Filter MonotoneOperator
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2610_02963

/-! ### Adaptive-Step Summability Condition `\eqref{eq:sumbeta}` and SPPA Specialization -/

section BetaCondition

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Summability condition $\sum_{k=0}^\infty (\varphi_{k+1} - \varphi_k - 1)^2 \varphi_k
\|a_{k+1}\|^2 < +\infty$ sufficient for weak convergence and the $o(1 / k^2)$ residual rate of
ASPPA. -/
def AsppaBetaSummable (A : H → Set H) (r c α : ℝ) (x₀ : H) : Prop :=
  Summable (fun k : ℕ ↦
    (asppaPhi A r c α x₀ (k + 1) - asppaPhi A r c α x₀ k - 1) ^ 2 *
      asppaPhi A r c α x₀ k * ‖asppaA A r c α x₀ (k + 1)‖ ^ 2)

/-- Definitional unfolding of `AsppaBetaSummable`. -/
theorem asppaBetaSummable_def (A : H → Set H) (r c α : ℝ) (x₀ : H) :
    AsppaBetaSummable A r c α x₀ ↔
      Summable (fun k : ℕ ↦
        (asppaPhi A r c α x₀ (k + 1) - asppaPhi A r c α x₀ k - 1) ^ 2 *
          asppaPhi A r c α x₀ k * ‖asppaA A r c α x₀ (k + 1)‖ ^ 2) := Iff.rfl

/-- Characterization of `AsppaBetaSummable`. -/
@[simp, grind =]
theorem asppaBetaSummable_iff (A : H → Set H) (r c α : ℝ) (x₀ : H) :
    AsppaBetaSummable A r c α x₀ ↔
      Summable (fun k : ℕ ↦
        (asppaPhi A r c α x₀ (k + 1) - asppaPhi A r c α x₀ k - 1) ^ 2 *
          asppaPhi A r c α x₀ k * ‖asppaA A r c α x₀ (k + 1)‖ ^ 2) := Iff.rfl

/-- If $\varphi_{k+1} = \varphi_k + 1$ holds eventually as $k \to \infty$, then
`AsppaBetaSummable` holds automatically. -/
theorem asppaBetaSummable_of_eventually_asppaPhi_succ (A : H → Set H) (r c α : ℝ) (x₀ : H)
    (hstep : ∀ᶠ k : ℕ in atTop,
      asppaPhi A r c α x₀ (k + 1) = asppaPhi A r c α x₀ k + 1) :
    AsppaBetaSummable A r c α x₀ := by
  rw [asppaBetaSummable_iff]
  obtain ⟨K, hK⟩ := eventually_atTop.mp hstep
  refine summable_of_ne_finset_zero (s := Finset.range K) fun k hk ↦ ?_
  have hge : K ≤ k := by simpa [Finset.mem_range, not_lt] using hk
  simp [hK k hge]

/-- Original SPPA specialization: whenever $\varphi_k = k$ for all $k \in \mathbb{N}$,
`AsppaBetaSummable` holds automatically. -/
theorem asppaBetaSummable_of_forall_asppaPhi_eq_natCast (A : H → Set H) (r c α : ℝ) (x₀ : H)
    (hphi : ∀ k : ℕ, asppaPhi A r c α x₀ k = (k : ℝ)) :
    AsppaBetaSummable A r c α x₀ :=
  asppaBetaSummable_of_eventually_asppaPhi_succ A r c α x₀ <|
    Eventually.of_forall fun k ↦ by
      rw [hphi (k + 1), hphi k]
      push_cast
      ring

end BetaCondition

/-! ### Auxiliary Analysis Tools (Cauchy Condensation, Quasi-Fejér, and Opial) -/

section Auxiliary

/-- Repaired Cauchy condensation test: for a nonnegative antitone sequence $\{a_k\}$,
$\sum_{k=0}^\infty a_k < +\infty$ if and only if $\sum_{k=0}^\infty 2^k a_{2^k} < +\infty$. -/
theorem cauchy_condensation_iff {a : ℕ → ℝ} (ha_nn : ∀ k : ℕ, 0 ≤ a k) (ha_anti : Antitone a) :
    Summable a ↔ Summable (fun k : ℕ ↦ (2 : ℝ) ^ k * a (2 ^ k)) :=
  (summable_condensed_iff_of_nonneg ha_nn fun _ _ _ hmn ↦ ha_anti hmn).symm

/-- Ratio decay from Cauchy condensation: if $\sum_{k=0}^\infty \frac{1}{\varphi_{k+1}} < +\infty$,
then $k / \varphi_k \to 0$ as $k \to \infty$. -/
theorem tendsto_natCast_div_asppaPhi_zero_of_summable {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A : H → Set H} (hA : IsMaximalMonotone A)
    {r c α : ℝ} (hr : 1 < r) (hc0 : 0 < c) (hcr : c < r - 1) (hα1 : α < 1) (x₀ : H)
    (hsum : Summable (fun k : ℕ ↦ 1 / asppaPhi A r c α x₀ (k + 1))) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) / asppaPhi A r c α x₀ k) atTop (𝓝 0) := by
  let b : ℕ → ℝ := fun k ↦
    if k = 0 then 1 / asppaPhi A r c α x₀ 1 else 1 / asppaPhi A r c α x₀ k
  have hb_nn : ∀ k : ℕ, 0 ≤ b k := fun k ↦ by
    dsimp only [b]
    split_ifs with h0
    · positivity [asppaPhi_pos_of_pos hA hr hc0 hcr hα1 x₀ le_rfl]
    · have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr h0
      positivity [asppaPhi_pos_of_pos hA hr hc0 hcr hα1 x₀ hk]
  have hb_anti : Antitone b := antitone_nat_of_succ_le fun k ↦ by
    cases k with
    | zero =>
      dsimp only [b]
      simp
    | succ m =>
      dsimp only [b]
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      have hpos : 0 < asppaPhi A r c α x₀ (m + 1) :=
        asppaPhi_pos_of_pos hA hr hc0 hcr hα1 x₀ (Nat.succ_pos m)
      have hle : asppaPhi A r c α x₀ (m + 1) ≤ asppaPhi A r c α x₀ (m + 2) := by
        linarith [asppaPhi_add_one_le_succ hA hr hc0 hcr hα1 x₀ (m + 1)]
      exact one_div_le_one_div_of_le hpos hle
  have hb_sum : Summable b := by
    rw [← summable_nat_add_iff 1]
    refine hsum.congr fun k ↦ ?_
    dsimp only [b]
    simp
  have hcond := (cauchy_condensation_iff hb_nn hb_anti).mp hb_sum
  have hpow_lim :
      Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ n / asppaPhi A r c α x₀ (2 ^ n)) atTop (𝓝 0) := by
    refine hcond.tendsto_atTop_zero.congr fun n ↦ ?_
    dsimp only [b]
    split_ifs with h0
    · exact absurd h0 (pow_ne_zero n two_ne_zero)
    · rw [mul_one_div]
  have hlog_top : Tendsto (fun k : ℕ ↦ Nat.log 2 k) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro N
    refine ⟨2 ^ N, fun k hk ↦ ?_⟩
    have hlog := Nat.log_mono_right (b := 2) hk
    rwa [Nat.log_pow one_lt_two N] at hlog
  have hupper : Tendsto (fun k : ℕ ↦
      2 * ((2 : ℝ) ^ (Nat.log 2 k) / asppaPhi A r c α x₀ (2 ^ (Nat.log 2 k))))
      atTop (𝓝 0) := by
    simpa using (hpow_lim.comp hlog_top).const_mul 2
  have hphi_mono : Monotone (asppaPhi A r c α x₀) := monotone_nat_of_le_succ fun m ↦ by
    linarith [asppaPhi_add_one_le_succ hA hr hc0 hcr hα1 x₀ m]
  refine squeeze_zero' (Eventually.of_forall fun k ↦ ?_)
    (eventually_ge_atTop 1 |>.mono fun k hk ↦ ?_) hupper
  · have hnn := asppaPhi_nonneg hA hr hc0 hcr hα1 x₀ k
    positivity
  · set n : ℕ := Nat.log 2 k
    have hpow_le : 2 ^ n ≤ k := Nat.pow_log_le_self 2 (by omega)
    have hlt_pow : k < 2 ^ (n + 1) := Nat.lt_pow_succ_log_self one_lt_two k
    have hk_le : (k : ℝ) ≤ 2 * (2 : ℝ) ^ n := by
      have h1 : (k : ℝ) ≤ ((2 ^ (n + 1) : ℕ) : ℝ) := by exact_mod_cast hlt_pow.le
      simpa [pow_succ'] using h1
    have hφ_pow_pos : 0 < asppaPhi A r c α x₀ (2 ^ n) :=
      asppaPhi_pos_of_pos hA hr hc0 hcr hα1 x₀ (Nat.one_le_two_pow)
    have hφ_le : asppaPhi A r c α x₀ (2 ^ n) ≤ asppaPhi A r c α x₀ k := hphi_mono hpow_le
    have hstep1 : (k : ℝ) / asppaPhi A r c α x₀ k ≤ (k : ℝ) / asppaPhi A r c α x₀ (2 ^ n) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg k) hφ_pow_pos hφ_le
    have hstep2 : (k : ℝ) / asppaPhi A r c α x₀ (2 ^ n) ≤
        2 * (2 : ℝ) ^ n / asppaPhi A r c α x₀ (2 ^ n) :=
      div_le_div_of_nonneg_right hk_le hφ_pow_pos.le
    linarith [show 2 * (2 : ℝ) ^ n / asppaPhi A r c α x₀ (2 ^ n) =
      2 * ((2 : ℝ) ^ n / asppaPhi A r c α x₀ (2 ^ n)) by ring]

/-- Quasi-Fejér scalar convergence lemma for sequences indexed from $k \ge 1$: if $\{a_k\}$ is
bounded below on $\{k \mid k \ge 1\}$, $\{b_k\}$ and $\{d_k\}$ are nonnegative on $k \ge 1$ with
$\sum_{k=1}^\infty d_k < +\infty$, and $a_{k+1} \le a_k - b_k + d_k$ for all $k \ge 1$, then
$\sum_{k=1}^\infty b_k < +\infty$ and $\{a_k\}$ converges to a finite real limit. -/
theorem quasi_fejer_summable_and_tendsto {a b d : ℕ → ℝ}
    (ha_bdd : BddBelow (a '' Set.Ici 1))
    (hb_nn : ∀ k : ℕ, 1 ≤ k → 0 ≤ b k) (hd_nn : ∀ k : ℕ, 1 ≤ k → 0 ≤ d k)
    (hd_sum : Summable (fun k : ℕ ↦ d (k + 1)))
    (hrec : ∀ k : ℕ, 1 ≤ k → a (k + 1) ≤ a k - b k + d k) :
    Summable (fun k : ℕ ↦ b (k + 1)) ∧ ∃ l : ℝ, Tendsto a atTop (𝓝 l) := by
  let c : ℝ := sInf (a '' Set.Ici 1)
  let u : ℕ → ℝ := fun n ↦ a (n + 1) - c
  have hu_nn : ∀ n : ℕ, 0 ≤ u n := fun n ↦
    sub_nonneg.mpr (csInf_le ha_bdd (Set.mem_image_of_mem a (Nat.succ_pos n)))
  have hrec' : ∀ n : ℕ, u (n + 1) ≤ u n - b (n + 1) + d (n + 1) := fun n ↦ by
    dsimp only [u]
    linarith [hrec (n + 1) (Nat.succ_pos n)]
  obtain ⟨hb_sum, -, l', -, hu_lim⟩ :=
    quasi_fejer_additive hu_nn (fun n ↦ hb_nn (n + 1) (Nat.succ_pos n))
      (fun n ↦ hd_nn (n + 1) (Nat.succ_pos n)) hrec' hd_sum
  refine ⟨hb_sum, l' + c, ?_⟩
  rw [← tendsto_add_atTop_iff_nat 1]
  have heq : (fun n : ℕ ↦ a (n + 1)) = fun n : ℕ ↦ u n + c := funext fun n ↦ by
    dsimp only [u]
    ring
  rw [heq]
  exact hu_lim.add tendsto_const_nhds

/-- Opial's lemma in a real Hilbert space: if $S \subseteq H$ is nonempty, $\|x_k - z\|$
converges for every $z \in S$, and every weak sequential cluster point of $\{x_k\}$ belongs to
$S$, then $\{x_k\}$ converges weakly to a unique point $x^* \in S$. -/
theorem opial_weak_convergence {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {S : Set H} (hS : S.Nonempty) {x : ℕ → H}
    (hlim : ∀ z ∈ S, ∃ l : ℝ, Tendsto (fun k : ℕ ↦ ‖x k - z‖) atTop (𝓝 l))
    (hcluster : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ z : H,
      Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k))) atTop (𝓝 (toWeakSpace ℝ H z)) → z ∈ S) :
    ∃! xStar : H, xStar ∈ S ∧
      Tendsto (fun k : ℕ ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  obtain ⟨z₀, hz₀⟩ := hS
  obtain ⟨l₀, hl₀⟩ := hlim z₀ hz₀
  obtain ⟨R, hR⟩ := hl₀.bddAbove_range
  have hbdd : Bornology.IsBounded (Set.range x) := by
    rw [Metric.isBounded_iff]
    refine ⟨2 * R, ?_⟩
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    have hm : dist (x m) z₀ ≤ R := by rw [dist_eq_norm]; exact hR (Set.mem_range_self m)
    have hn : dist (x n) z₀ ≤ R := by rw [dist_eq_norm]; exact hR (Set.mem_range_self n)
    calc
      dist (x m) (x n) ≤ dist (x m) z₀ + dist z₀ (x n) := dist_triangle (x m) z₀ (x n)
      _ = dist (x m) z₀ + dist (x n) z₀ := by rw [dist_comm z₀ (x n)]
      _ ≤ 2 * R := by linarith
  have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) :=
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
  have hcomp : IsCompact (closure (toWeakSpace ℝ H '' Set.range x)) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded hrefl hbdd
  obtain ⟨xStar, φ₀, hφ₀, hlim₀⟩ :=
    TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp fun n ↦ Set.mem_range_self n
  have hxStar_mem : xStar ∈ S := hcluster φ₀ hφ₀ xStar hlim₀
  have huniq_cluster : ∀ (ψ : ℕ → ℕ) (z : H), StrictMono ψ → z ∈ S →
      Tendsto (fun k ↦ toWeakSpace ℝ H (x (ψ k))) atTop (𝓝 (toWeakSpace ℝ H z)) →
      z = xStar := by
    intro ψ z hψ hz hlim_z
    obtain ⟨l₁, hl₁⟩ := hlim z hz
    obtain ⟨l₂, hl₂⟩ := hlim xStar hxStar_mem
    have hdiff : Tendsto (fun n ↦ ‖x n - z‖ ^ 2 - ‖x n - xStar‖ ^ 2)
        atTop (𝓝 (l₁ ^ 2 - l₂ ^ 2)) := (hl₁.pow 2).sub (hl₂.pow 2)
    have hid (w : H) :
        ‖w - z‖ ^ 2 - ‖w - xStar‖ ^ 2 =
          ‖z‖ ^ 2 - ‖xStar‖ ^ 2 - 2 * ⟪z - xStar, w⟫_ℝ := by
      rw [norm_sub_sq_real w z, norm_sub_sq_real w xStar]
      have hinner : ⟪w, z⟫_ℝ - ⟪w, xStar⟫_ℝ = ⟪z - xStar, w⟫_ℝ := by
        rw [← inner_sub_right, real_inner_comm]
      linarith
    have hψ_diff := hdiff.comp hψ.tendsto_atTop
    have hφ_diff := hdiff.comp hφ₀.tendsto_atTop
    have hψ_inner : Tendsto (fun k ↦ ⟪z - xStar, x (ψ k)⟫_ℝ) atTop (𝓝 ⟪z - xStar, z⟫_ℝ) :=
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim_z) (innerSL ℝ (z - xStar))
    have hφ_inner :
        Tendsto (fun k ↦ ⟪z - xStar, x (φ₀ k)⟫_ℝ) atTop (𝓝 ⟪z - xStar, xStar⟫_ℝ) :=
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim₀) (innerSL ℝ (z - xStar))
    have hψ_rhs : Tendsto (fun k ↦ ‖x (ψ k) - z‖ ^ 2 - ‖x (ψ k) - xStar‖ ^ 2)
        atTop (𝓝 (‖z‖ ^ 2 - ‖xStar‖ ^ 2 - 2 * ⟪z - xStar, z⟫_ℝ)) :=
      (tendsto_const_nhds.sub (hψ_inner.const_mul 2)).congr fun k ↦ (hid (x (ψ k))).symm
    have hφ_rhs : Tendsto (fun k ↦ ‖x (φ₀ k) - z‖ ^ 2 - ‖x (φ₀ k) - xStar‖ ^ 2)
        atTop (𝓝 (‖z‖ ^ 2 - ‖xStar‖ ^ 2 - 2 * ⟪z - xStar, xStar⟫_ℝ)) :=
      (tendsto_const_nhds.sub (hφ_inner.const_mul 2)).congr fun k ↦ (hid (x (φ₀ k))).symm
    have heq₁ := tendsto_nhds_unique hψ_diff hψ_rhs
    have heq₂ := tendsto_nhds_unique hφ_diff hφ_rhs
    have hzero : ⟪z - xStar, z - xStar⟫_ℝ = 0 := by
      rw [inner_sub_right]
      linarith
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)
  have hfull : Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
    refine tendsto_of_subseq_tendsto fun ν hν ↦ ?_
    obtain ⟨σ, -, hνσ⟩ := strictMono_subseq_of_tendsto_atTop hν
    obtain ⟨z, τ, hτ, hlim_z⟩ :=
      TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp
        (u := fun k ↦ x (ν (σ k))) fun k ↦ Set.mem_range_self _
    have hψ : StrictMono (fun k ↦ ν (σ (τ k))) := hνσ.comp hτ
    have hz_mem : z ∈ S := hcluster (fun k ↦ ν (σ (τ k))) hψ z hlim_z
    have hz_eq : z = xStar := huniq_cluster (fun k ↦ ν (σ (τ k))) z hψ hz_mem hlim_z
    exact ⟨fun k ↦ σ (τ k), hz_eq ▸ hlim_z⟩
  refine ⟨xStar, ⟨hxStar_mem, hfull⟩, ?_⟩
  rintro y ⟨-, hy_lim⟩
  exact (toWeakSpace ℝ H).injective (tendsto_nhds_unique hy_lim hfull)

end Auxiliary

/-! ### Uniform Boundedness of $\{z_k\}$ -/

section ZBounded

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Four-term decomposition of `asppaLyapunov` isolating $\frac{r - 1 - c}{2 c} \|z_k - x^*\|^2$
when $r \ne 0$ and $c \ne 0$. -/
theorem asppaLyapunov_eq_four_terms (A : H → Set H) {r c : ℝ} (hr : r ≠ 0) (hc : c ≠ 0)
    (α : ℝ) (x₀ xStar : H) (k : ℕ) :
    asppaLyapunov A r c α x₀ xStar k =
      asppaPhi A r c α x₀ k / (2 * r) * ‖asppaA A r c α x₀ k‖ ^ 2 +
        asppaPhi A r c α x₀ k / r * ⟪asppaA A r c α x₀ k, asppaX A r c α x₀ k - xStar⟫_ℝ +
        (r - 1 - c) / (2 * c) * ‖asppaZ A r c α x₀ k - xStar‖ ^ 2 +
        1 / 2 * ‖(asppaPhi A r c α x₀ k / r) • asppaA A r c α x₀ k +
          (xStar - asppaZ A r c α x₀ k)‖ ^ 2 := by
  rw [asppaLyapunov_def]
  set φk : ℝ := asppaPhi A r c α x₀ k
  set xk : H := asppaX A r c α x₀ k
  set zk : H := asppaZ A r c α x₀ k
  set ak : H := asppaA A r c α x₀ k
  have hinner : ⟪ak, xk - zk⟫_ℝ = ⟪ak, xk - xStar⟫_ℝ + ⟪ak, xStar - zk⟫_ℝ := by
    rw [← inner_add_right, sub_add_sub_cancel]
  have hnorm_sq : ‖(φk / r) • ak + (xStar - zk)‖ ^ 2 =
      (φk / r) ^ 2 * ‖ak‖ ^ 2 + 2 * (φk / r) * ⟪ak, xStar - zk⟫_ℝ + ‖zk - xStar‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left,
      norm_sub_rev xStar zk]
    ring
  rw [hinner, hnorm_sq]
  field_simp
  ring

/-- Uniform boundedness of $\{z_k\}$: under maximal monotonicity of $A$, $r > 1$,
$0 < c < r - 1$, $0 \le \alpha < 1$, and $x^* \in \mathrm{zero}(A)$,
$\|z_k - x^*\|^2 \le \frac{r - 1}{r - 1 - c} \|x_0 - x^*\|^2$ for all $k \in \mathbb{N}$. -/
theorem norm_asppaZ_sub_sq_le [CompleteSpace H] {A : H → Set H} (hA : IsMaximalMonotone A)
    {r c α : ℝ} (hr : 1 < r) (hc0 : 0 < c) (hcr : c < r - 1) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (x₀ : H) {xStar : H} (hxStar : xStar ∈ zeroSet A) (k : ℕ) :
    ‖asppaZ A r c α x₀ k - xStar‖ ^ 2 ≤ (r - 1) / (r - 1 - c) * ‖x₀ - xStar‖ ^ 2 := by
  have hr0 : r ≠ 0 := by linarith
  have hrc : 0 < r - 1 - c := sub_pos.mpr hcr
  have hE := asppaLyapunov_le_init hA hr hc0 hcr hα0 hα1 x₀ hxStar k
  rw [asppaLyapunov_eq_four_terms A hr0 hc0.ne' α x₀ xStar k] at hE
  have hφk : 0 ≤ asppaPhi A r c α x₀ k := asppaPhi_nonneg hA hr hc0 hcr hα1 x₀ k
  have hterm1 : 0 ≤ asppaPhi A r c α x₀ k / (2 * r) * ‖asppaA A r c α x₀ k‖ ^ 2 :=
    mul_nonneg (div_nonneg hφk (by linarith)) (sq_nonneg _)
  have hterm2 : 0 ≤ asppaPhi A r c α x₀ k / r *
      ⟪asppaA A r c α x₀ k, asppaX A r c α x₀ k - xStar⟫_ℝ := by
    have hinner : 0 ≤ ⟪asppaA A r c α x₀ k, asppaX A r c α x₀ k - xStar⟫_ℝ := by
      cases k with
      | zero => simp
      | succ m =>
        have hmono := hA.isSetMonotone (asppaA_mem_apply hA r c α x₀ (Nat.succ_pos m))
          (mem_zeroSet_iff.mp hxStar)
        rwa [sub_zero, real_inner_comm] at hmono
    exact mul_nonneg (div_nonneg hφk (by linarith)) hinner
  have hterm4 : 0 ≤ 1 / 2 * ‖(asppaPhi A r c α x₀ k / r) • asppaA A r c α x₀ k +
      (xStar - asppaZ A r c α x₀ k)‖ ^ 2 := by positivity
  have hle : (r - 1 - c) / (2 * c) * ‖asppaZ A r c α x₀ k - xStar‖ ^ 2 ≤
      (r - 1) / (2 * c) * ‖x₀ - xStar‖ ^ 2 := by linarith
  have hcoef : 0 < (r - 1 - c) / (2 * c) := by positivity
  rw [← le_div_iff₀' hcoef] at hle
  refine hle.trans_eq ?_
  field_simp

end ZBounded

/-! ### Step 1 Auxiliary Energy Estimate and Limit Existence -/

section Step1Algebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private noncomputable def asppaAuxG (A : H → Set H) (r c α : ℝ) (x₀ xStar : H) (k : ℕ) : ℝ :=
  1 / 2 * ‖asppaX A r c α x₀ k - asppaZ A r c α x₀ k‖ ^ 2 +
    (r - c) * (asppaPhi A r c α x₀ k + r) ^ 2 / (2 * c * asppaPhi A r c α x₀ k ^ 2) *
      ‖asppaZ A r c α x₀ k - xStar‖ ^ 2

private lemma asppaAuxG_nonneg {A : H → Set H} {r c α : ℝ} (hc0 : 0 < c) (hcr : c < r - 1)
    (x₀ xStar : H) (k : ℕ) :
    0 ≤ asppaAuxG A r c α x₀ xStar k := by
  dsimp only [asppaAuxG]
  have hrc : 0 < r - c := by linarith
  positivity

private lemma inner_le_sq_div_plus_mul {v w : H} {p : ℝ} (hp : 0 < p) :
    ⟪v, w⟫_ℝ ≤ ‖v‖ ^ 2 / (4 * p) + p * ‖w‖ ^ 2 := by
  have hsq : 0 ≤ ‖v - (2 * p) • w‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (by positivity), real_inner_smul_right]
    at hsq
  have hdiv : 0 ≤ (‖v‖ ^ 2 - 4 * p * ⟪v, w⟫_ℝ + 4 * p ^ 2 * ‖w‖ ^ 2) / (4 * p) :=
    div_nonneg (by linarith) (by positivity)
  have hid : (‖v‖ ^ 2 - 4 * p * ⟪v, w⟫_ℝ + 4 * p ^ 2 * ‖w‖ ^ 2) / (4 * p) =
      ‖v‖ ^ 2 / (4 * p) + p * ‖w‖ ^ 2 - ⟪v, w⟫_ℝ := by
    have hp0 : p ≠ 0 := hp.ne'
    field_simp
    ring
  linarith

private lemma auxG_step_xz_part {r c φk φNext : ℝ} (hc0 : 0 < c) (hcr : c < r - 1)
    (hφ_ge : 1 ≤ φk) {xk zk xNext zNext aNext : H}
    (hxk : xk = ((φk + r) / φk) • xNext - (r / φk) • zk + ((φk + r) / φk) • aNext)
    (hzNext : zNext = zk - (c * (φNext - φk) / r) • aNext) :
    1 / 2 * ‖xNext - zNext‖ ^ 2 - 1 / 2 * ‖xk - zk‖ ^ 2 ≤
      -(r / 2 * (‖xNext - zNext‖ ^ 2 / φk)) +
        (1 + r) ^ 4 / (2 * r) * ((φNext - φk - 1) ^ 2 * φk * ‖aNext‖ ^ 2) -
        (r - c) * (φNext - φk) * (φk + r) ^ 2 / (r * φk ^ 2) * ⟪aNext, xNext - zNext⟫_ℝ := by
  have hφ_pos : 0 < φk := by linarith
  have hφr_pos : 0 < φk + r := by linarith
  have hr_pos : 0 < r := by linarith
  have hxk_zk : xk - zk = ((φk + r) / φk) • (xNext - zNext) +
      ((φk + r) / φk * (1 - c * (φNext - φk) / r)) • aNext := by
    have hzk_eq : zk = zNext + (c * (φNext - φk) / r) • aNext := by rw [hzNext]; abel
    have hcoeff : r / φk + 1 = (φk + r) / φk := by
      have hne : φk ≠ 0 := hφ_pos.ne'
      field_simp; ring
    calc
      xk - zk = ((φk + r) / φk) • xNext - (r / φk) • zk + ((φk + r) / φk) • aNext - zk := by
        rw [hxk]
      _ = ((φk + r) / φk) • xNext - (r / φk + 1) • zk + ((φk + r) / φk) • aNext := by
        rw [add_smul, one_smul]; abel
      _ = ((φk + r) / φk) • (xNext - zk) + ((φk + r) / φk) • aNext := by
        rw [hcoeff, smul_sub]
      _ = ((φk + r) / φk) • (xNext - zNext - (c * (φNext - φk) / r) • aNext) +
          ((φk + r) / φk) • aNext := by
        rw [hzk_eq, sub_add_eq_sub_sub]
      _ = ((φk + r) / φk) • (xNext - zNext) +
          ((φk + r) / φk * (1 - c * (φNext - φk) / r)) • aNext := by
        have h1 : ((φk + r) / φk * (1 - c * (φNext - φk) / r)) • aNext =
            ((φk + r) / φk) • aNext - ((φk + r) / φk * (c * (φNext - φk) / r)) • aNext := by
          rw [← smul_smul, sub_smul, one_smul, smul_sub, smul_smul]
        rw [h1, smul_sub, smul_sub, smul_smul]
        abel
  have hnorm_xz : 1 / 2 * ‖xNext - zNext‖ ^ 2 - 1 / 2 * ‖xk - zk‖ ^ 2 =
      -(r * (2 * φk + r) / (2 * φk ^ 2) * ‖xNext - zNext‖ ^ 2) -
        1 / 2 * ((φk + r) / φk * (1 - c * (φNext - φk) / r)) ^ 2 * ‖aNext‖ ^ 2 +
        (-(((φk + r) / φk) ^ 2 * (1 - c * (φNext - φk) / r))) * ⟪aNext, xNext - zNext⟫_ℝ := by
    have hcomm : ⟪xNext - zNext, aNext⟫_ℝ = ⟪aNext, xNext - zNext⟫_ℝ := real_inner_comm _ _
    rw [hxk_zk, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right, hcomm]
    have hs_sq : 1 / 2 - 1 / 2 * ((φk + r) / φk) ^ 2 = -(r * (2 * φk + r) / (2 * φk ^ 2)) := by
      have hne : φk ≠ 0 := hφ_pos.ne'
      field_simp; ring
    calc
      1 / 2 * ‖xNext - zNext‖ ^ 2 -
          1 / 2 * (((φk + r) / φk) ^ 2 * ‖xNext - zNext‖ ^ 2 +
            2 * ((φk + r) / φk * ((φk + r) / φk * (1 - c * (φNext - φk) / r) *
              ⟪aNext, xNext - zNext⟫_ℝ)) +
            ((φk + r) / φk * (1 - c * (φNext - φk) / r)) ^ 2 * ‖aNext‖ ^ 2)
        = (1 / 2 - 1 / 2 * ((φk + r) / φk) ^ 2) * ‖xNext - zNext‖ ^ 2 -
            1 / 2 * ((φk + r) / φk * (1 - c * (φNext - φk) / r)) ^ 2 * ‖aNext‖ ^ 2 +
            (-(((φk + r) / φk) ^ 2 * (1 - c * (φNext - φk) / r))) *
              ⟪aNext, xNext - zNext⟫_ℝ := by ring
      _ = _ := by rw [hs_sq]; ring
  have ht_split : -(((φk + r) / φk) ^ 2 * (1 - c * (φNext - φk) / r)) =
      -((r - c) * (φNext - φk) * (φk + r) ^ 2 / (r * φk ^ 2)) +
        (φNext - φk - 1) * (φk + r) ^ 2 / φk ^ 2 := by
    have h1 : φk ≠ 0 := hφ_pos.ne'
    have h2 : r ≠ 0 := hr_pos.ne'
    field_simp; ring
  have hyoung := inner_le_sq_div_plus_mul
    (v := ((φNext - φk - 1) * (φk + r) ^ 2 / φk ^ 2) • aNext)
    (w := xNext - zNext) (p := r * (2 * φk + r) / (4 * φk ^ 2)) (by positivity)
  have hv_inner :
      ⟪((φNext - φk - 1) * (φk + r) ^ 2 / φk ^ 2) • aNext, xNext - zNext⟫_ℝ =
        (φNext - φk - 1) * (φk + r) ^ 2 / φk ^ 2 * ⟪aNext, xNext - zNext⟫_ℝ := by
    rw [real_inner_smul_left]
  have hv_norm :
      ‖((φNext - φk - 1) * (φk + r) ^ 2 / φk ^ 2) • aNext‖ ^ 2 /
          (4 * (r * (2 * φk + r) / (4 * φk ^ 2))) =
        (φNext - φk - 1) ^ 2 * (φk + r) ^ 4 / (r * φk ^ 2 * (2 * φk + r)) * ‖aNext‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have h1 : φk ≠ 0 := hφ_pos.ne'
    have h2 : r ≠ 0 := hr_pos.ne'
    have h3 : 2 * φk + r ≠ 0 := by linarith
    field_simp
  rw [hv_inner, hv_norm] at hyoung
  have hcoef_err :
      (φNext - φk - 1) ^ 2 * (φk + r) ^ 4 / (r * φk ^ 2 * (2 * φk + r)) * ‖aNext‖ ^ 2 ≤
        (1 + r) ^ 4 / (2 * r) * ((φNext - φk - 1) ^ 2 * φk * ‖aNext‖ ^ 2) := by
    have hpow4 : (φk + r) ^ 4 ≤ ((1 + r) * φk) ^ 4 :=
      pow_le_pow_left₀ hφr_pos.le (by nlinarith) 4
    have hden : r * φk ^ 2 * (2 * φk) ≤ r * φk ^ 2 * (2 * φk + r) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hdiv_le : (φk + r) ^ 4 / (r * φk ^ 2 * (2 * φk + r)) ≤
        ((1 + r) * φk) ^ 4 / (r * φk ^ 2 * (2 * φk)) :=
      div_le_div₀ (by positivity) hpow4 (by positivity) hden
    have hrew : ((1 + r) * φk) ^ 4 / (r * φk ^ 2 * (2 * φk)) = (1 + r) ^ 4 / (2 * r) * φk := by
      have h1 : φk ≠ 0 := hφ_pos.ne'
      have h2 : r ≠ 0 := hr_pos.ne'
      field_simp
    rw [hrew] at hdiv_le
    calc
      (φNext - φk - 1) ^ 2 * (φk + r) ^ 4 / (r * φk ^ 2 * (2 * φk + r)) * ‖aNext‖ ^ 2
        = (φNext - φk - 1) ^ 2 *
            ((φk + r) ^ 4 / (r * φk ^ 2 * (2 * φk + r)) * ‖aNext‖ ^ 2) := by ring
      _ ≤ (φNext - φk - 1) ^ 2 * ((1 + r) ^ 4 / (2 * r) * φk * ‖aNext‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdiv_le (sq_nonneg _))
            (sq_nonneg _)
      _ = (1 + r) ^ 4 / (2 * r) * ((φNext - φk - 1) ^ 2 * φk * ‖aNext‖ ^ 2) := by ring
  have hxz_diss : r / 2 * (‖xNext - zNext‖ ^ 2 / φk) ≤
      r * (2 * φk + r) / (2 * φk ^ 2) * ‖xNext - zNext‖ ^ 2 -
        r * (2 * φk + r) / (4 * φk ^ 2) * ‖xNext - zNext‖ ^ 2 := by
    have hcoef : r / (2 * φk) ≤ r * (2 * φk + r) / (4 * φk ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hdiff : r * (2 * φk + r) * (2 * φk) - r * (4 * φk ^ 2) = 2 * r ^ 2 * φk := by ring
      linarith [show (0 : ℝ) ≤ 2 * r ^ 2 * φk by positivity]
    have hmul := mul_le_mul_of_nonneg_right hcoef (sq_nonneg ‖xNext - zNext‖)
    linarith [show r / 2 * (‖xNext - zNext‖ ^ 2 / φk) =
        r / (2 * φk) * ‖xNext - zNext‖ ^ 2 by ring,
      show r * (2 * φk + r) / (2 * φk ^ 2) * ‖xNext - zNext‖ ^ 2 -
          r * (2 * φk + r) / (4 * φk ^ 2) * ‖xNext - zNext‖ ^ 2 =
        r * (2 * φk + r) / (4 * φk ^ 2) * ‖xNext - zNext‖ ^ 2 by ring]
  have ha_nn : 0 ≤ 1 / 2 * ((φk + r) / φk * (1 - c * (φNext - φk) / r)) ^ 2 * ‖aNext‖ ^ 2 := by
    positivity
  have hsplit_inner :
      (-(((φk + r) / φk) ^ 2 * (1 - c * (φNext - φk) / r))) * ⟪aNext, xNext - zNext⟫_ℝ =
        -((r - c) * (φNext - φk) * (φk + r) ^ 2 / (r * φk ^ 2) * ⟪aNext, xNext - zNext⟫_ℝ) +
          (φNext - φk - 1) * (φk + r) ^ 2 / φk ^ 2 * ⟪aNext, xNext - zNext⟫_ℝ := by
    rw [ht_split]; ring
  linarith

private lemma auxG_step_z_part {r c φk φNext : ℝ} (hc0 : 0 < c) (hcr : c < r - 1)
    (hφ_ge : 1 ≤ φk) (hφ_step : φk + 1 ≤ φNext) {zk zNext aNext xStar : H}
    (hzNext : zNext = zk - (c * (φNext - φk) / r) • aNext) :
    (r - c) * (φNext + r) ^ 2 / (2 * c * φNext ^ 2) * ‖zNext - xStar‖ ^ 2 -
        (r - c) * (φk + r) ^ 2 / (2 * c * φk ^ 2) * ‖zk - xStar‖ ^ 2 ≤
      -((r - c) * (φNext - φk) * (φk + r) ^ 2 / (r * φk ^ 2) * ⟪aNext, zNext - xStar⟫_ℝ) := by
  have hφ_pos : 0 < φk := by linarith
  have hφNext_pos : 0 < φNext := by linarith
  have hr_pos : 0 < r := by linarith
  have hrc : 0 < r - c := by linarith
  have hratio : (φNext + r) ^ 2 / φNext ^ 2 ≤ (φk + r) ^ 2 / φk ^ 2 := by
    have h1 : (φNext + r) / φNext ≤ (φk + r) / φk := by
      rw [div_le_div_iff₀ hφNext_pos hφ_pos]
      nlinarith
    simpa only [div_pow] using pow_le_pow_left₀ (by positivity) h1 2
  have hcoef_le : (r - c) * (φNext + r) ^ 2 / (2 * c * φNext ^ 2) ≤
      (r - c) * (φk + r) ^ 2 / (2 * c * φk ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left hratio (show (0 : ℝ) ≤ (r - c) / (2 * c) by positivity)
    calc
      (r - c) * (φNext + r) ^ 2 / (2 * c * φNext ^ 2)
        = (r - c) / (2 * c) * ((φNext + r) ^ 2 / φNext ^ 2) := by ring
      _ ≤ (r - c) / (2 * c) * ((φk + r) ^ 2 / φk ^ 2) := hmul
      _ = (r - c) * (φk + r) ^ 2 / (2 * c * φk ^ 2) := by ring
  have hstep1 := mul_le_mul_of_nonneg_right hcoef_le (sq_nonneg ‖zNext - xStar‖)
  have hzk_exp : ‖zk - xStar‖ ^ 2 = ‖zNext - xStar‖ ^ 2 +
      2 * (c * (φNext - φk) / r) * ⟪aNext, zNext - xStar⟫_ℝ +
      (c * (φNext - φk) / r) ^ 2 * ‖aNext‖ ^ 2 := by
    have hzk_eq : zk - xStar = (zNext - xStar) + (c * (φNext - φk) / r) • aNext := by
      rw [hzNext]; abel
    rw [hzk_eq, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_right, real_inner_comm (zNext - xStar)]
    ring
  have hzk_mul : (r - c) * (φk + r) ^ 2 / (2 * c * φk ^ 2) * ‖zk - xStar‖ ^ 2 =
      (r - c) * (φk + r) ^ 2 / (2 * c * φk ^ 2) * ‖zNext - xStar‖ ^ 2 +
        (r - c) * (φNext - φk) * (φk + r) ^ 2 / (r * φk ^ 2) * ⟪aNext, zNext - xStar⟫_ℝ +
        (r - c) * (φk + r) ^ 2 / (2 * c * φk ^ 2) *
          ((c * (φNext - φk) / r) ^ 2 * ‖aNext‖ ^ 2) := by
    rw [hzk_exp]
    have h1 : φk ≠ 0 := hφ_pos.ne'
    have h2 : c ≠ 0 := hc0.ne'
    have h3 : r ≠ 0 := hr_pos.ne'
    field_simp
  have hnonneg_a : 0 ≤ (r - c) * (φk + r) ^ 2 / (2 * c * φk ^ 2) *
      ((c * (φNext - φk) / r) ^ 2 * ‖aNext‖ ^ 2) := by positivity
  linarith

private lemma auxG_step_algebra {r c φk φNext : ℝ} (hc0 : 0 < c) (hcr : c < r - 1)
    (hφ_ge : 1 ≤ φk) (hφ_step : φk + 1 ≤ φNext) {xk zk xNext zNext aNext xStar : H}
    (hxk : xk = ((φk + r) / φk) • xNext - (r / φk) • zk + ((φk + r) / φk) • aNext)
    (hzNext : zNext = zk - (c * (φNext - φk) / r) • aNext)
    (hmono : 0 ≤ ⟪aNext, xNext - xStar⟫_ℝ) :
    1 / 2 * ‖xNext - zNext‖ ^ 2 +
        (r - c) * (φNext + r) ^ 2 / (2 * c * φNext ^ 2) * ‖zNext - xStar‖ ^ 2 ≤
      1 / 2 * ‖xk - zk‖ ^ 2 +
        (r - c) * (φk + r) ^ 2 / (2 * c * φk ^ 2) * ‖zk - xStar‖ ^ 2 -
        r / 2 * (‖xNext - zNext‖ ^ 2 / φk) +
        (1 + r) ^ 4 / (2 * r) * ((φNext - φk - 1) ^ 2 * φk * ‖aNext‖ ^ 2) := by
  have hφ_pos : 0 < φk := by linarith
  have hr_pos : 0 < r := by linarith
  have hrc : 0 < r - c := by linarith
  have h1 := auxG_step_xz_part hc0 hcr hφ_ge hxk hzNext
  have h2 := auxG_step_z_part (xStar := xStar) hc0 hcr hφ_ge hφ_step hzNext
  have hmono_term : 0 ≤ (r - c) * (φNext - φk) * (φk + r) ^ 2 / (r * φk ^ 2) *
      ⟪aNext, xNext - zNext⟫_ℝ +
      (r - c) * (φNext - φk) * (φk + r) ^ 2 / (r * φk ^ 2) * ⟪aNext, zNext - xStar⟫_ℝ := by
    rw [← mul_add, ← inner_add_right, sub_add_sub_cancel]
    exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg hrc.le (by linarith)) (sq_nonneg _))
      (by positivity)) hmono
  linarith

end Step1Algebra

section Step1Main

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma step1_asppaAuxG {A : H → Set H} (hA : IsMaximalMonotone A)
    {r c α : ℝ} (hr : 1 < r) (hc0 : 0 < c) (hcr : c < r - 1) (hα1 : α < 1)
    (x₀ : H) {xStar : H} (hxStar : xStar ∈ zeroSet A)
    (hbeta : AsppaBetaSummable A r c α x₀)
    (hactive : ∀ m : ℕ, asppaHalted A r c α x₀ m = false) :
    Summable (fun k : ℕ ↦ ‖asppaX A r c α x₀ (k + 1) - asppaZ A r c α x₀ (k + 1)‖ ^ 2 /
        asppaPhi A r c α x₀ k) ∧
      ∃ lG ≥ 0, Tendsto (asppaAuxG A r c α x₀ xStar) atTop (𝓝 lG) := by
  let a := asppaAuxG A r c α x₀ xStar
  let b : ℕ → ℝ := fun k ↦
    r / 2 * (‖asppaX A r c α x₀ (k + 1) - asppaZ A r c α x₀ (k + 1)‖ ^ 2 /
      asppaPhi A r c α x₀ k)
  let d : ℕ → ℝ := fun k ↦
    (1 + r) ^ 4 / (2 * r) *
      ((asppaPhi A r c α x₀ (k + 1) - asppaPhi A r c α x₀ k - 1) ^ 2 *
        asppaPhi A r c α x₀ k * ‖asppaA A r c α x₀ (k + 1)‖ ^ 2)
  have ha_bdd : BddBelow (a '' Set.Ici 1) := ⟨0, by
    rintro _ ⟨k, -, rfl⟩
    exact asppaAuxG_nonneg hc0 hcr x₀ xStar k⟩
  have hb_nn : ∀ k : ℕ, 1 ≤ k → 0 ≤ b k := fun k hk ↦ by
    have hφ := asppaPhi_pos_of_pos hA hr hc0 hcr hα1 x₀ hk
    dsimp only [b]; positivity
  have hd_nn : ∀ k : ℕ, 1 ≤ k → 0 ≤ d k := fun k hk ↦ by
    have hφ := asppaPhi_pos_of_pos hA hr hc0 hcr hα1 x₀ hk
    dsimp only [d]; positivity
  have hd_sum_all : Summable d :=
    ((asppaBetaSummable_iff A r c α x₀).mp hbeta).mul_left ((1 + r) ^ 4 / (2 * r))
  have hrec : ∀ k : ℕ, 1 ≤ k → a (k + 1) ≤ a k - b k + d k := fun k hk ↦ by
    have hφ_ge : 1 ≤ asppaPhi A r c α x₀ k := by
      have h1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      exact h1.trans (natCast_le_asppaPhi hA hr hc0 hcr hα1 x₀ k)
    have hφ_pos : 0 < asppaPhi A r c α x₀ k := by linarith
    have hφr_pos : 0 < asppaPhi A r c α x₀ k + r := by linarith
    have hmono : 0 ≤ ⟪asppaA A r c α x₀ (k + 1), asppaX A r c α x₀ (k + 1) - xStar⟫_ℝ := by
      have hm := hA.isSetMonotone (asppaA_mem_apply hA r c α x₀ (Nat.succ_pos k))
        (mem_zeroSet_iff.mp hxStar)
      rwa [sub_zero, real_inner_comm] at hm
    have halg := auxG_step_algebra hc0 hcr hφ_ge
      (asppaPhi_add_one_le_succ hA hr hc0 hcr hα1 x₀ k)
      (asppaX_eq_of_halted_eq_false (hactive k) hφ_pos.ne' hφr_pos.ne')
      (asppaZ_succ_eq A r c α x₀ k) hmono
    dsimp only [a, b, d, asppaAuxG]
    linarith
  obtain ⟨hb_sum, lG, hlG⟩ := quasi_fejer_summable_and_tendsto ha_bdd hb_nn hd_nn
    ((summable_nat_add_iff 1).mpr hd_sum_all) hrec
  have hxz_sum : Summable (fun k : ℕ ↦
      ‖asppaX A r c α x₀ (k + 1) - asppaZ A r c α x₀ (k + 1)‖ ^ 2 / asppaPhi A r c α x₀ k) := by
    have hmul := ((summable_nat_add_iff 1).mp hb_sum).mul_left (2 / r)
    refine hmul.congr fun k ↦ ?_
    dsimp only [b]
    have hr0 : r ≠ 0 := by linarith
    field_simp
  exact ⟨hxz_sum, lG, ge_of_tendsto' hlG (asppaAuxG_nonneg hc0 hcr x₀ xStar), hlG⟩

/-- Weighted primal-auxiliary difference summability: for maximally monotone $A$ with nonempty
$\mathrm{zero}(A)$, $r > 1$, $0 < c < r - 1$, $\alpha < 1$, and a non-halting trajectory
satisfying `AsppaBetaSummable`, $\sum_{k=0}^\infty \frac{\|x_{k+1} - z_{k+1}\|^2}{\varphi_k}
< +\infty$. -/
theorem summable_norm_asppaX_sub_asppaZ_sq_div_asppaPhi {A : H → Set H} (hA : IsMaximalMonotone A)
    (hzero : (zeroSet A).Nonempty) {r c α : ℝ} (hr : 1 < r) (hc0 : 0 < c) (hcr : c < r - 1)
    (hα1 : α < 1) (x₀ : H) (hbeta : AsppaBetaSummable A r c α x₀)
    (hactive : ∀ m : ℕ, asppaHalted A r c α x₀ m = false) :
    Summable (fun k : ℕ ↦
      ‖asppaX A r c α x₀ (k + 1) - asppaZ A r c α x₀ (k + 1)‖ ^ 2 /
        asppaPhi A r c α x₀ k) := by
  obtain ⟨xStar, hxStar⟩ := hzero
  exact (step1_asppaAuxG hA hr hc0 hcr hα1 x₀ hxStar hbeta hactive).1

/-- Convergence of $\|z_k - x^*\|^2$: for maximally monotone $A$ with nonempty $\mathrm{zero}(A)$,
$r > 1$, $0 < c < r - 1$, $0 < \alpha < 1$, and a non-halting trajectory satisfying
`AsppaBetaSummable`, $\lim_{k \to \infty} \|z_k - x^*\|^2$ exists for every
$x^* \in \mathrm{zero}(A)$. -/
theorem exists_tendsto_norm_asppaZ_sub_sq {A : H → Set H} (hA : IsMaximalMonotone A)
    (hzero : (zeroSet A).Nonempty) {r c α : ℝ} (hr : 1 < r) (hc0 : 0 < c) (hcr : c < r - 1)
    (hα0 : 0 < α) (hα1 : α < 1) (x₀ : H) (hbeta : AsppaBetaSummable A r c α x₀)
    (hactive : ∀ m : ℕ, asppaHalted A r c α x₀ m = false)
    {xStar : H} (hxStar : xStar ∈ zeroSet A) :
    ∃ lz ≥ 0, Tendsto (fun k : ℕ ↦ ‖asppaZ A r c α x₀ k - xStar‖ ^ 2) atTop (𝓝 lz) := by
  have hxz_sum := summable_norm_asppaX_sub_asppaZ_sq_div_asppaPhi hA hzero hr hc0 hcr hα1 x₀
    hbeta hactive
  have hsum_alpha := summable_sub_asppaPhi_mul_norm_asppaA_succ_sq hA hzero hr hc0 hcr hα0 hα1 x₀
  have hsum_beta := (asppaBetaSummable_iff A r c α x₀).mp hbeta
  have hsum_delta_sq : Summable (fun k ↦
      (asppaPhi A r c α x₀ (k + 1) - asppaPhi A r c α x₀ k) ^ 2 *
        asppaPhi A r c α x₀ k * ‖asppaA A r c α x₀ (k + 1)‖ ^ 2) := by
    refine (hsum_beta.add (hsum_alpha.mul_left 2)).of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_)
    · have hφ := asppaPhi_nonneg hA hr hc0 hcr hα1 x₀ k
      positivity
    · have hφ := asppaPhi_nonneg hA hr hc0 hcr hα1 x₀ k
      have hstep : 1 ≤ asppaPhi A r c α x₀ (k + 1) - asppaPhi A r c α x₀ k := by
        linarith [asppaPhi_add_one_le_succ hA hr hc0 hcr hα1 x₀ k]
      set Δ : ℝ := asppaPhi A r c α x₀ (k + 1) - asppaPhi A r c α x₀ k
      have hΔ : Δ ^ 2 ≤ (Δ - 1) ^ 2 + 2 * Δ := by nlinarith
      have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hΔ hφ)
        (sq_nonneg ‖asppaA A r c α x₀ (k + 1)‖)
      linarith
  let d : ℕ → ℝ := fun k ↦
    c ^ 2 / (2 * r ^ 2) * ((asppaPhi A r c α x₀ (k + 1) - asppaPhi A r c α x₀ k) ^ 2 *
      asppaPhi A r c α x₀ k * ‖asppaA A r c α x₀ (k + 1)‖ ^ 2) +
    1 / 2 * (‖asppaX A r c α x₀ (k + 1) - asppaZ A r c α x₀ (k + 1)‖ ^ 2 /
      asppaPhi A r c α x₀ k)
  have hd_sum : Summable d :=
    (hsum_delta_sq.mul_left (c ^ 2 / (2 * r ^ 2))).add (hxz_sum.mul_left (1 / 2))
  let a : ℕ → ℝ := fun k ↦ 1 / 2 * ‖asppaZ A r c α x₀ k - xStar‖ ^ 2
  have hrec : ∀ k : ℕ, 1 ≤ k → a (k + 1) ≤ a k - 0 + d k := fun k hk ↦ by
    set φk : ℝ := asppaPhi A r c α x₀ k
    set φNext : ℝ := asppaPhi A r c α x₀ (k + 1)
    set xNext : H := asppaX A r c α x₀ (k + 1)
    set zNext : H := asppaZ A r c α x₀ (k + 1)
    set zk : H := asppaZ A r c α x₀ k
    set aNext : H := asppaA A r c α x₀ (k + 1)
    have hφ_pos : 0 < φk := asppaPhi_pos_of_pos hA hr hc0 hcr hα1 x₀ hk
    have hΔ : 1 ≤ φNext - φk := by
      linarith [asppaPhi_add_one_le_succ hA hr hc0 hcr hα1 x₀ k]
    have hz_eq : zk - xStar = zNext - xStar + (c * (φNext - φk) / r) • aNext := by
      dsimp only [zk, zNext, φk, φNext, aNext]
      rw [asppaZ_succ_eq A r c α x₀ k]
      abel
    have hzk_sq : ‖zk - xStar‖ ^ 2 = ‖zNext - xStar‖ ^ 2 +
        2 * (c * (φNext - φk) / r) * ⟪aNext, zNext - xStar⟫_ℝ +
        (c * (φNext - φk) / r) ^ 2 * ‖aNext‖ ^ 2 := by
      rw [hz_eq, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        real_inner_smul_right, real_inner_comm (zNext - xStar)]
      ring
    have hzk_half : 1 / 2 * ‖zk - xStar‖ ^ 2 = 1 / 2 * ‖zNext - xStar‖ ^ 2 +
        c * (φNext - φk) / r * ⟪aNext, zNext - xStar⟫_ℝ +
        1 / 2 * (c * (φNext - φk) / r) ^ 2 * ‖aNext‖ ^ 2 := by
      rw [hzk_sq]; ring
    have hsplit : ⟪aNext, xNext - xStar⟫_ℝ =
        ⟪aNext, xNext - zNext⟫_ℝ + ⟪aNext, zNext - xStar⟫_ℝ := by
      rw [← inner_add_right, sub_add_sub_cancel]
    have hmono : 0 ≤ ⟪aNext, xNext - xStar⟫_ℝ := by
      have hm := hA.isSetMonotone (asppaA_mem_apply hA r c α x₀ (Nat.succ_pos k))
        (mem_zeroSet_iff.mp hxStar)
      rwa [sub_zero, real_inner_comm] at hm
    have hmono_term : 0 ≤ c * (φNext - φk) / r * ⟪aNext, xNext - xStar⟫_ℝ :=
      mul_nonneg (div_nonneg (mul_nonneg hc0.le (by linarith)) (by linarith)) hmono
    have hmono_split : c * (φNext - φk) / r * ⟪aNext, xNext - xStar⟫_ℝ =
        c * (φNext - φk) / r * ⟪aNext, xNext - zNext⟫_ℝ +
          c * (φNext - φk) / r * ⟪aNext, zNext - xStar⟫_ℝ := by
      rw [hsplit]; ring
    have hyoung := inner_le_sq_div_plus_mul
      (v := (c * (φNext - φk) / r) • aNext) (w := xNext - zNext) (p := 1 / (2 * φk)) (by positivity)
    have hv_inner : ⟪(c * (φNext - φk) / r) • aNext, xNext - zNext⟫_ℝ =
        c * (φNext - φk) / r * ⟪aNext, xNext - zNext⟫_ℝ := by
      rw [real_inner_smul_left]
    have hv_norm : ‖(c * (φNext - φk) / r) • aNext‖ ^ 2 / (4 * (1 / (2 * φk))) =
        c ^ 2 / (2 * r ^ 2) * ((φNext - φk) ^ 2 * φk * ‖aNext‖ ^ 2) := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      have h1 : φk ≠ 0 := hφ_pos.ne'
      have h2 : r ≠ 0 := by linarith
      field_simp; ring
    rw [hv_inner, hv_norm] at hyoung
    have hsq_nn : 0 ≤ 1 / 2 * (c * (φNext - φk) / r) ^ 2 * ‖aNext‖ ^ 2 := by positivity
    have hdiv_eq : 1 / (2 * φk) * ‖xNext - zNext‖ ^ 2 = 1 / 2 * (‖xNext - zNext‖ ^ 2 / φk) := by
      ring
    dsimp only [a, d]
    linarith
  obtain ⟨-, l, hl⟩ := quasi_fejer_summable_and_tendsto
    ⟨0, by rintro _ ⟨k, -, rfl⟩; positivity⟩ (fun _ _ ↦ le_rfl)
    (fun k hk ↦ by
      have hφ := asppaPhi_pos_of_pos hA hr hc0 hcr hα1 x₀ hk
      dsimp only [d]; positivity)
    ((summable_nat_add_iff 1).mpr hd_sum) hrec
  refine ⟨2 * l, by linarith [ge_of_tendsto' hl fun k ↦ by dsimp only [a]; positivity], ?_⟩
  exact (hl.const_mul 2).congr fun k ↦ by dsimp only [a]; ring

/-- Convergence of the squared primal-auxiliary difference: for maximally monotone $A$ with
nonempty $\mathrm{zero}(A)$, $r > 1$, $0 < c < r - 1$, $0 < \alpha < 1$, and a non-halting
trajectory satisfying `AsppaBetaSummable`, $\lim_{k \to \infty} \|x_k - z_k\|^2$ exists. -/
theorem exists_tendsto_norm_asppaX_sub_asppaZ_sq {A : H → Set H} (hA : IsMaximalMonotone A)
    (hzero : (zeroSet A).Nonempty) {r c α : ℝ} (hr : 1 < r) (hc0 : 0 < c) (hcr : c < r - 1)
    (hα0 : 0 < α) (hα1 : α < 1) (x₀ : H) (hbeta : AsppaBetaSummable A r c α x₀)
    (hactive : ∀ m : ℕ, asppaHalted A r c α x₀ m = false) :
    ∃ lxz ≥ 0, Tendsto (fun k : ℕ ↦ ‖asppaX A r c α x₀ k - asppaZ A r c α x₀ k‖ ^ 2)
      atTop (𝓝 lxz) := by
  obtain ⟨xStar, hxStar⟩ := hzero
  obtain ⟨lG, -, hlG⟩ := (step1_asppaAuxG hA hr hc0 hcr hα1 x₀ hxStar hbeta hactive).2
  obtain ⟨lz, -, hlz⟩ := exists_tendsto_norm_asppaZ_sub_sq hA ⟨xStar, hxStar⟩ hr hc0 hcr hα0 hα1
    x₀ hbeta hactive hxStar
  have hinv : Tendsto (fun k : ℕ ↦ (asppaPhi A r c α x₀ k)⁻¹) atTop (𝓝 0) :=
    squeeze_zero'
      (eventually_ge_atTop 1 |>.mono fun k hk ↦
        inv_nonneg.mpr (asppaPhi_pos_of_pos hA hr hc0 hcr hα1 x₀ hk).le)
      (eventually_ge_atTop 1 |>.mono fun k hk ↦ by
        have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
        exact inv_anti₀ hk_pos (natCast_le_asppaPhi hA hr hc0 hcr hα1 x₀ k))
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have hratio : Tendsto (fun k : ℕ ↦
      (r - c) * (asppaPhi A r c α x₀ k + r) ^ 2 / (2 * c * asppaPhi A r c α x₀ k ^ 2))
      atTop (𝓝 ((r - c) / (2 * c))) := by
    have hlim_sq : Tendsto (fun k : ℕ ↦ (r - c) / (2 * c) *
        (1 + r * (asppaPhi A r c α x₀ k)⁻¹) ^ 2) atTop
        (𝓝 ((r - c) / (2 * c) * (1 + r * 0) ^ 2)) :=
      tendsto_const_nhds.mul ((tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)).pow 2)
    have hlim_sq' : Tendsto (fun k : ℕ ↦ (r - c) / (2 * c) *
        (1 + r * (asppaPhi A r c α x₀ k)⁻¹) ^ 2) atTop (𝓝 ((r - c) / (2 * c))) := by
      simpa using hlim_sq
    refine hlim_sq'.congr' (eventually_ge_atTop 1 |>.mono fun k hk ↦ ?_)
    have hφ : asppaPhi A r c α x₀ k ≠ 0 := (asppaPhi_pos_of_pos hA hr hc0 hcr hα1 x₀ hk).ne'
    have hc0' : c ≠ 0 := hc0.ne'
    field_simp
  have hxz_lim : Tendsto (fun k : ℕ ↦ ‖asppaX A r c α x₀ k - asppaZ A r c α x₀ k‖ ^ 2)
      atTop (𝓝 (2 * (lG - (r - c) / (2 * c) * lz))) := by
    have hdiff := (hlG.sub (hratio.mul hlz)).const_mul 2
    refine hdiff.congr fun k ↦ ?_
    dsimp only [asppaAuxG]
    ring
  exact ⟨2 * (lG - (r - c) / (2 * c) * lz), ge_of_tendsto' hxz_lim (fun _ ↦ sq_nonneg _), hxz_lim⟩

end Step1Main

end Papers.arxiv_2610_02963
