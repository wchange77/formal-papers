module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filippo Badalamenti, Sampath Kumar
   Mulagaleti, Alberto Bemporad, Boris Houska, Mario Eduardo Villanueva,
   "Configuration-Constrained Tube MPC for Tracking", arXiv:2405.03629,
   https://arxiv.org/abs/2405.03629, DOI: https://doi.org/10.1109/LCSYS.2024.3408750. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Filippo Badalamenti, Sampath Kumar Mulagaleti,
Alberto Bemporad, Boris Houska, Mario Eduardo Villanueva, "Configuration-Constrained Tube MPC for
Tracking", arXiv:2405.03629 (v1), https://arxiv.org/abs/2405.03629, DOI:
10.1109/LCSYS.2024.3408750. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md.
-/

public import Papers.arxiv_2405_03629.ClosedLoop

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Sequences

/-!
# Repaired Corollary 1(ii): Strict Lyapunov Descent and Closed-Loop Asymptotic Convergence

Formalization of the sharp, non-circular repair of Corollary 1(ii) of
Filippo Badalamenti, Sampath Kumar Mulagaleti, Alberto Bemporad, Boris Houska, and Mario Eduardo
Villanueva, *Configuration-Constrained Tube MPC for Tracking* (`arXiv:2405.03629v1`).

As demonstrated in `Counterexample.lean` (`corollary1_part_ii_counterexample`), the unguarded
statement of Corollary 1(ii) fails when a suboptimal RCI tube has zero facet slack. Adding the
minimal strict facet slack hypothesis `HasStrictFacetSlack` across the initial sublevel set yields
both strict Lyapunov descent and full closed-loop convergence using only Assumption 2
(`IsStrictlyConvexRCIStageCost`) and continuity of $\ell(\cdot, \cdot, r)$ on closed convex
constraints $\mathcal{X}, \mathcal{U}$, without assuming value convergence or any extra quadratic
coercivity bound:

1. Strict Lyapunov descent: $\mathcal{L}(x_t, r) \ge 0$ and
   $\mathcal{L}(x_t, r) > 0 \implies \mathcal{L}(x_{t+1}, r) < \mathcal{L}(x_t, r)$ for every
   $t \in \mathbb{N}$.
2. Optimal value convergence:
   $\lim_{t \to \infty} \mathcal{C}^*(x_t, r) = \mathcal{C}_{\mathrm{o}}(r)$ and
   $\lim_{t \to \infty} \mathcal{L}(x_t, r) = 0$.
3. Minimizer convergence: $\lim_{t \to \infty} (y_{\mathrm{s},t}^*, u_{\mathrm{s},t}^*) =
   (y_{\mathrm{o}}, u_{\mathrm{o}})$ and
   $\lim_{t \to \infty} (y_{t,k}^*, u_{t,k}^*) = (y_{\mathrm{o}}, u_{\mathrm{o}})$ for all
   $k \le N$.

## Main declarations

- `Papers.arxiv_2405_03629.HasStrictFacetSlack`,
  `Papers.arxiv_2405_03629.hasStrictFacetSlack_def`,
  `Papers.arxiv_2405_03629.corollary1_part_ii_repaired`.

## Source correspondence

In `cctmpc_t.tex` (`\label{sec:Sect3}`, Section 3.3.2):
- `\label{thm::stability}` (Corollary 1(ii), repaired): `HasStrictFacetSlack`,
  `hasStrictFacetSlack_def`, `corollary1_part_ii_repaired`.

## Formalization Notes

See `README.md#formalization-notes` and `Counterexample.lean` for the exact discrepancy in
Corollary 1(ii) that motivates `HasStrictFacetSlack`.
-/

public section

open Filter
open scoped Matrix Topology

namespace Papers.arxiv_2405_03629

section RepairedCorollary1

variable {p v e m n_x n_u n_z : Type*}
variable [Fintype m] [Fintype n_x] [Fintype n_u] [Fintype v]

/-- Strict facet slack (polytopic strict contraction) condition at an RCI tube parameter
$y_{\mathrm{s}}$: there exists an admissible vertex control vector $u_{\mathrm{in}}$ with
$U_j u_{\mathrm{in}} \in \mathcal{U}$ for all $j$ such that every worst-case next-step facet value
lies strictly inside $y_{\mathrm{s}}$,
$(F (A_i V_j y_{\mathrm{s}} + B_i U_j u_{\mathrm{in}}) + d)_k < y_{\mathrm{s}, k}$. -/
def HasStrictFacetSlack
    (A : p → Matrix n_x n_x ℝ) (B : p → Matrix n_x n_u ℝ)
    (F : Matrix m n_x ℝ) (V : v → Matrix n_x m ℝ) (U : v → Matrix n_u (v × n_u) ℝ)
    (d : m → ℝ) (𝒰 : Set (n_u → ℝ)) (y_s : m → ℝ) : Prop :=
  ∃ u_in : v × n_u → ℝ,
    (∀ j : v, U j *ᵥ u_in ∈ 𝒰) ∧
    ∀ (i : p) (j : v) (k : m),
      (F *ᵥ (A i *ᵥ (V j *ᵥ y_s) + B i *ᵥ (U j *ᵥ u_in)) + d) k < y_s k

/-- Definitional expansion of `HasStrictFacetSlack`. -/
theorem hasStrictFacetSlack_def
    (A : p → Matrix n_x n_x ℝ) (B : p → Matrix n_x n_u ℝ)
    (F : Matrix m n_x ℝ) (V : v → Matrix n_x m ℝ) (U : v → Matrix n_u (v × n_u) ℝ)
    (d : m → ℝ) (𝒰 : Set (n_u → ℝ)) (y_s : m → ℝ) :
    HasStrictFacetSlack A B F V U d 𝒰 y_s =
      (∃ u_in : v × n_u → ℝ,
        (∀ j : v, U j *ᵥ u_in ∈ 𝒰) ∧
        ∀ (i : p) (j : v) (k : m),
          (F *ᵥ (A i *ᵥ (V j *ᵥ y_s) + B i *ᵥ (U j *ᵥ u_in)) + d) k < y_s k) := by
  unfold HasStrictFacetSlack; rfl

private lemma continuous_facetTransition {α β : Type*} [Fintype β] (M : Matrix α β ℝ) :
    Continuous (fun z : β → ℝ ↦ M *ᵥ z) := by
  rw [continuous_pi_iff]
  intro r
  simp only [Matrix.mulVec, dotProduct]
  fun_prop

/-- Core strict perturbation lemma: at any suboptimal RCI pair $(\bar{y}, \bar{u})$ possessing
an inward control $u_{\mathrm{in}}$ with strict facet slack, shifting the control slightly toward
$u_{\mathrm{in}}$ (by $\beta$) and the RCI target slightly toward $(y_{\mathrm{o}}, u_{\mathrm{o}})$
(by $\alpha = c \beta$) maintains strict facet slack while decreasing
$\ell(y_\alpha, u_\alpha, r) + \|(\bar{y} - y_\alpha, u_\beta - u_\alpha)\|_Q^2$ strictly below
$\ell(\bar{y}, \bar{u}, r)$ (since the cost reduction is $O(\beta)$ while the quadratic tracking
penalty is $O(\beta^2)$). -/
private lemma exists_strict_perturbation_lt [Finite p]
    {A : p → Matrix n_x n_x ℝ} {B : p → Matrix n_x n_u ℝ}
    {F : Matrix m n_x ℝ} {E : Matrix e m ℝ}
    {V : v → Matrix n_x m ℝ} {U : v → Matrix n_u (v × n_u) ℝ}
    {d : m → ℝ} {𝒳 : Set (n_x → ℝ)} {𝒰 : Set (n_u → ℝ)}
    {ℓ : (m → ℝ) → (v × n_u → ℝ) → (n_z → ℝ) → ℝ}
    {Q : Matrix (m ⊕ v × n_u) (m ⊕ v × n_u) ℝ}
    (hQ : Q.PosSemidef)
    {r : n_z → ℝ}
    {y_bar y_o : m → ℝ} {u_bar u_o u_in : v × n_u → ℝ}
    (hbar_mem : (y_bar, u_bar) ∈ rciParameterSet A B F E V U d 𝒳 𝒰)
    (ho_mem : (y_o, u_o) ∈ rciParameterSet A B F E V U d 𝒳 𝒰)
    (hℓ_conv : ConvexOn ℝ (rciParameterSet A B F E V U d 𝒳 𝒰) (fun yu ↦ ℓ yu.1 yu.2 r))
    (hℓ_lt : ℓ y_o u_o r < ℓ y_bar u_bar r)
    (hu_in_strict : ∀ (i : p) (j : v) (k : m),
      (F *ᵥ (A i *ᵥ (V j *ᵥ y_bar) + B i *ᵥ (U j *ᵥ u_in)) + d) k < y_bar k) :
    ∃ (α β : ℝ), 0 < α ∧ α ≤ 1 ∧ 0 < β ∧ β ≤ 1 ∧
      (∀ (i : p) (j : v) (k : m),
        (F *ᵥ (A i *ᵥ (V j *ᵥ y_bar) +
          B i *ᵥ (U j *ᵥ ((1 - β) • u_bar + β • u_in))) + d) k <
          ((1 - α) • y_bar + α • y_o) k) ∧
      ℓ ((1 - α) • y_bar + α • y_o) ((1 - α) • u_bar + α • u_o) r +
        trackingStageCost Q y_bar ((1 - β) • u_bar + β • u_in)
          ((1 - α) • y_bar + α • y_o) ((1 - α) • u_bar + α • u_o) <
        ℓ y_bar u_bar r := by
  have hbar_tr' := mem_transitionSet_iff.mp (mem_rciParameterSet_iff.mp hbar_mem)
  have hΔ_pos : 0 < ℓ y_bar u_bar r - ℓ y_o u_o r := sub_pos.mpr hℓ_lt
  have hδ_exists : ∃ δ > 0, ∀ (i : p) (j : v) (k : m),
      (F *ᵥ (A i *ᵥ (V j *ᵥ y_bar) + B i *ᵥ (U j *ᵥ u_in)) + d) k ≤ y_bar k - δ := by
    have : Fintype p := Fintype.ofFinite p
    let S_idx : Finset (p × v × m) := Finset.univ
    by_cases hS_ne : S_idx.Nonempty
    · obtain ⟨⟨i₀, j₀, k₀⟩, _, hmin⟩ := S_idx.exists_min_image
        (fun ijk : p × v × m ↦
          y_bar ijk.2.2 -
            (F *ᵥ (A ijk.1 *ᵥ (V ijk.2.1 *ᵥ y_bar) +
              B ijk.1 *ᵥ (U ijk.2.1 *ᵥ u_in)) + d) ijk.2.2)
        hS_ne
      refine ⟨y_bar k₀ -
          (F *ᵥ (A i₀ *ᵥ (V j₀ *ᵥ y_bar) + B i₀ *ᵥ (U j₀ *ᵥ u_in)) + d) k₀,
        sub_pos.mpr (hu_in_strict i₀ j₀ k₀), fun i j k ↦ ?_⟩
      have hle := hmin (i, j, k) (Finset.mem_univ _)
      dsimp only at hle
      linarith
    · refine ⟨1, zero_lt_one, fun i j k ↦ ?_⟩
      exact absurd ⟨(i, j, k), Finset.mem_univ _⟩ hS_ne
  obtain ⟨δ, hδ_pos, hδ_le⟩ := hδ_exists
  let M_y : ℝ := ∑ k : m, |y_bar k - y_o k|
  have hMy_nonneg : 0 ≤ M_y := Finset.sum_nonneg fun k _ ↦ abs_nonneg _
  let c : ℝ := min 1 (δ / (2 * (M_y + 1)))
  have hc_pos : 0 < c := lt_min zero_lt_one (div_pos hδ_pos (by linarith))
  have hc_le_one : c ≤ 1 := min_le_left _ _
  let K : ℝ := trackingStageCost Q (c • (y_bar - y_o))
    ((u_in - u_bar) - c • (u_o - u_bar)) 0 0
  have hK_nonneg : 0 ≤ K := trackingStageCost_nonneg hQ _ _ 0 0
  let Δ : ℝ := ℓ y_bar u_bar r - ℓ y_o u_o r
  let β : ℝ := min 1 ((c * Δ) / (2 * (K + 1)))
  have hβ_pos : 0 < β :=
    lt_min zero_lt_one (div_pos (mul_pos hc_pos hΔ_pos) (by linarith))
  have hβ_le_one : β ≤ 1 := min_le_left _ _
  let α : ℝ := c * β
  have hα_pos : 0 < α := mul_pos hc_pos hβ_pos
  have hα_le_one : α ≤ 1 := by nlinarith
  refine ⟨α, β, hα_pos, hα_le_one, hβ_pos, hβ_le_one, ?_, ?_⟩
  · intro i j k
    have h1 :
        (F *ᵥ (A i *ᵥ (V j *ᵥ y_bar) + B i *ᵥ (U j *ᵥ u_bar)) + d) k ≤ y_bar k :=
      hbar_tr'.2.1 i j k
    have h2 := hδ_le i j k
    have hlin :
        (F *ᵥ (A i *ᵥ (V j *ᵥ y_bar) +
          B i *ᵥ (U j *ᵥ ((1 - β) • u_bar + β • u_in))) + d) k =
          (1 - β) * (F *ᵥ (A i *ᵥ (V j *ᵥ y_bar) + B i *ᵥ (U j *ᵥ u_bar)) + d) k +
            β * (F *ᵥ (A i *ᵥ (V j *ᵥ y_bar) + B i *ᵥ (U j *ᵥ u_in)) + d) k := by
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      ring
    have hcomb_le :
        (F *ᵥ (A i *ᵥ (V j *ᵥ y_bar) +
          B i *ᵥ (U j *ᵥ ((1 - β) • u_bar + β • u_in))) + d) k ≤ y_bar k - β * δ := by
      rw [hlin]
      have ha := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hβ_le_one)
      have hb := mul_le_mul_of_nonneg_left h2 hβ_pos.le
      linarith
    have hdiff_k : y_bar k - y_o k ≤ M_y :=
      (le_abs_self _).trans
        (Finset.single_le_sum (fun k' _ ↦ abs_nonneg (y_bar k' - y_o k')) (Finset.mem_univ k))
    have hc_diff : c * (y_bar k - y_o k) < δ / 2 := by
      have h1' : c * (y_bar k - y_o k) ≤ c * M_y := mul_le_mul_of_nonneg_left hdiff_k hc_pos.le
      have h2' : c * M_y < c * (M_y + 1) := mul_lt_mul_of_pos_left (by linarith) hc_pos
      have h3' : c ≤ δ / (2 * (M_y + 1)) := min_le_right _ _
      have h4' : c * (M_y + 1) ≤ (δ / (2 * (M_y + 1))) * (M_y + 1) :=
        mul_le_mul_of_nonneg_right h3' (by linarith)
      have h5' : (δ / (2 * (M_y + 1))) * (M_y + 1) = δ / 2 := by
        field_simp [show (M_y + 1 : ℝ) ≠ 0 by linarith]
      linarith
    have hα_diff : α * (y_bar k - y_o k) < β * (δ / 2) := by
      dsimp only [α]
      have hmul := mul_lt_mul_of_pos_left hc_diff hβ_pos
      linarith
    have hrhs_eq : ((1 - α) • y_bar + α • y_o) k = y_bar k - α * (y_bar k - y_o k) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hrhs_eq]
    linarith [mul_pos hβ_pos hδ_pos]
  · have hℓ_conv_le :
        ℓ ((1 - α) • y_bar + α • y_o) ((1 - α) • u_bar + α • u_o) r ≤
          ℓ y_bar u_bar r - α * Δ := by
      have hcv := hℓ_conv.2 hbar_mem ho_mem (sub_nonneg.mpr hα_le_one) hα_pos.le
        (sub_add_cancel 1 α)
      change ℓ ((1 - α) • y_bar + α • y_o) ((1 - α) • u_bar + α • u_o) r ≤
        (1 - α) * ℓ y_bar u_bar r + α * ℓ y_o u_o r at hcv
      dsimp only [Δ]
      linarith
    have hstage_eq :
        trackingStageCost Q y_bar ((1 - β) • u_bar + β • u_in)
          ((1 - α) • y_bar + α • y_o) ((1 - α) • u_bar + α • u_o) = β ^ 2 * K := by
      have hsub_y :
          y_bar - ((1 - α) • y_bar + α • y_o) = β • (c • (y_bar - y_o)) := by
        ext k; simp only [α, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      have hsub_u :
          ((1 - β) • u_bar + β • u_in) - ((1 - α) • u_bar + α • u_o) =
            β • ((u_in - u_bar) - c • (u_o - u_bar)) := by
        ext j; simp only [α, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [trackingStageCost_def, hsub_y, hsub_u, pairVec_smul, quadNormSq_smul]
      simp [K]
    have hβK_lt : β * K < c * Δ := by
      have hβ_le : β ≤ (c * Δ) / (2 * (K + 1)) := min_le_right _ _
      have h1 : β * K ≤ ((c * Δ) / (2 * (K + 1))) * K :=
        mul_le_mul_of_nonneg_right hβ_le hK_nonneg
      have h2 : ((c * Δ) / (2 * (K + 1))) * K < ((c * Δ) / (2 * (K + 1))) * (2 * (K + 1)) :=
        mul_lt_mul_of_pos_left (by linarith) (div_pos (mul_pos hc_pos hΔ_pos) (by linarith))
      have h3 : ((c * Δ) / (2 * (K + 1))) * (2 * (K + 1)) = c * Δ :=
        div_mul_cancel₀ (c * Δ) (by linarith)
      linarith
    have hβ_sq_lt : β ^ 2 * K < α * Δ := by
      dsimp only [α]
      have hmul := mul_lt_mul_of_pos_left hβK_lt hβ_pos
      linarith
    rw [hstage_eq]
    linarith

/-- Non-circular repaired Corollary 1(ii): along any closed-loop optimal CCTMPC trajectory for a
constant reference $r$ with $N \ge 1$, $P \succ 0$, $Q \succ 0$, $Q + \gamma^2 P \preceq P$,
closed convex constraints $\mathcal{X}, \mathcal{U}$, and a continuous RCI stage cost
$\ell(\cdot, \cdot, r)$ satisfying Assumption 2 (`IsStrictlyConvexRCIStageCost`) with minimizer
$(y_{\mathrm{o}}, u_{\mathrm{o}})$, if every RCI pair $(y_{\mathrm{s}}, u_{\mathrm{s}}) \in
\mathrm{rciParameterSet}$ with $\ell(y_{\mathrm{s}}, u_{\mathrm{s}}, r) \le \mathcal{C}^*(x_0, r)$
satisfies `HasStrictFacetSlack`, then without assuming value convergence or quadratic growth:
1. $\mathcal{L}(x_t, r) \ge 0$ and $\mathcal{L}(x_t, r) > 0 \implies
   \mathcal{L}(x_{t+1}, r) < \mathcal{L}(x_t, r)$ for all $t \in \mathbb{N}$ (strict Lyapunov
   descent),
2. $\lim_{t \to \infty} \mathcal{C}^*(x_t, r) = \mathcal{C}_{\mathrm{o}}(r)$,
3. $\lim_{t \to \infty} \mathcal{L}(x_t, r) = 0$,
4. $\lim_{t \to \infty} (y_{\mathrm{s}, t}^*, u_{\mathrm{s}, t}^*) =
   (y_{\mathrm{o}}, u_{\mathrm{o}})$, and
5. $\lim_{t \to \infty} (y_{t, k}^*, u_{t, k}^*) = (y_{\mathrm{o}}, u_{\mathrm{o}})$ for all
   $k \le N$. -/
theorem corollary1_part_ii_repaired [Finite p]
    {A : p → Matrix n_x n_x ℝ} {B : p → Matrix n_x n_u ℝ}
    {F : Matrix m n_x ℝ} {E : Matrix e m ℝ}
    {V : v → Matrix n_x m ℝ} {U : v → Matrix n_u (v × n_u) ℝ}
    {d : m → ℝ} {𝒳 : Set (n_x → ℝ)} {𝒰 : Set (n_u → ℝ)} {𝒲 : Set (n_x → ℝ)}
    {ℓ : (m → ℝ) → (v × n_u → ℝ) → (n_z → ℝ) → ℝ}
    {P Q : Matrix (m ⊕ v × n_u) (m ⊕ v × n_u) ℝ}
    (hP : P.PosDef) (hQ : Q.PosDef)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hPQ : (P - (Q + γ ^ 2 • P)).PosSemidef)
    (hd : IsDisturbanceSupport F 𝒲 d)
    (h𝒳_conv : Convex ℝ 𝒳) (h𝒰_conv : Convex ℝ 𝒰)
    (h𝒳_closed : IsClosed 𝒳) (h𝒰_closed : IsClosed 𝒰)
    {N : ℕ} (hN : 0 < N) {r : n_z → ℝ}
    {y_o : m → ℝ} {u_o : v × n_u → ℝ}
    (hopt_o : IsOptimalRCI A B F E V U d 𝒳 𝒰 ℓ r y_o u_o)
    (hstrict : IsStrictlyConvexRCIStageCost A B F E V U d 𝒳 𝒰 ℓ r)
    (hℓ_cont : Continuous (fun yu : (m → ℝ) × (v × n_u → ℝ) ↦ ℓ yu.1 yu.2 r))
    {x_seq : ℕ → n_x → ℝ} {lam_seq : ℕ → v → ℝ}
    {AB_seq : ℕ → Matrix n_x n_x ℝ × Matrix n_x n_u ℝ}
    {w_seq : ℕ → n_x → ℝ}
    {y_seq : ℕ → ℕ → m → ℝ} {u_seq : ℕ → ℕ → v × n_u → ℝ}
    {y_s_seq : ℕ → m → ℝ} {u_s_seq : ℕ → v × n_u → ℝ}
    (hAB : ∀ t : ℕ, AB_seq t ∈ uncertaintyPolytope A B)
    (hw : ∀ t : ℕ, w_seq t ∈ 𝒲)
    (hdyn : ∀ t : ℕ,
      x_seq (t + 1) =
        closedLoopNextState (AB_seq t).1 (AB_seq t).2 U (x_seq t) (lam_seq t)
          (u_seq t 0) (w_seq t))
    (hopt_seq : ∀ t : ℕ,
      IsOptimalImplementedCCTMPC A B F E V U d 𝒳 𝒰 ℓ P Q γ N (x_seq t) r
        (y_seq t) (u_seq t) (y_s_seq t) (u_s_seq t))
    (hlam_seq : ∀ t : ℕ, IsVertexConvexComb V (y_seq t 0) (x_seq t) (lam_seq t))
    (hslack : ∀ y_s u_s,
      (y_s, u_s) ∈ rciParameterSet A B F E V U d 𝒳 𝒰 →
      ℓ y_s u_s r ≤ implementedCCTMPCValue A B F E V U d 𝒳 𝒰 ℓ P Q γ N (x_seq 0) r →
      HasStrictFacetSlack A B F V U d 𝒰 y_s) :
    (∀ t : ℕ,
      0 ≤ cctmpcLyapunov A B F E V U d 𝒳 𝒰 ℓ P Q γ N (x_seq t) r ∧
        (0 < cctmpcLyapunov A B F E V U d 𝒳 𝒰 ℓ P Q γ N (x_seq t) r →
          cctmpcLyapunov A B F E V U d 𝒳 𝒰 ℓ P Q γ N (x_seq (t + 1)) r <
            cctmpcLyapunov A B F E V U d 𝒳 𝒰 ℓ P Q γ N (x_seq t) r)) ∧
      Tendsto (fun t ↦ implementedCCTMPCValue A B F E V U d 𝒳 𝒰 ℓ P Q γ N (x_seq t) r)
        atTop (𝓝 (optimalRCIValue A B F E V U d 𝒳 𝒰 ℓ r)) ∧
      Tendsto (fun t ↦ cctmpcLyapunov A B F E V U d 𝒳 𝒰 ℓ P Q γ N (x_seq t) r)
        atTop (𝓝 0) ∧
      Tendsto y_s_seq atTop (𝓝 y_o) ∧
      Tendsto u_s_seq atTop (𝓝 u_o) ∧
      ∀ k ≤ N,
        Tendsto (fun t ↦ y_seq t k) atTop (𝓝 y_o) ∧
          Tendsto (fun t ↦ u_seq t k) atTop (𝓝 u_o) := by
  have hopt_o' := (isOptimalRCI_def A B F E V U d 𝒳 𝒰 ℓ r y_o u_o).mp hopt_o
  have hℓ_conv : ConvexOn ℝ (rciParameterSet A B F E V U d 𝒳 𝒰) (fun yu ↦ ℓ yu.1 yu.2 r) :=
    ((isStrictlyConvexRCIStageCost_def A B F E V U d 𝒳 𝒰 ℓ r).mp hstrict).convexOn
  have hCo_eq : optimalRCIValue A B F E V U d 𝒳 𝒰 ℓ r = ℓ y_o u_o r :=
    optimalRCIValue_eq_of_isOptimalRCI hopt_o
  have hbdd : BddBelow ((fun yu : (m → ℝ) × (v × n_u → ℝ) ↦ ℓ yu.1 yu.2 r) ''
      rciParameterSet A B F E V U d 𝒳 𝒰) := by
    refine ⟨ℓ y_o u_o r, ?_⟩
    rintro _ ⟨⟨y', u'⟩, hmem', rfl⟩
    exact hopt_o'.2 y' u' hmem'
  let C : ℕ → ℝ := fun t ↦ implementedCCTMPCValue A B F E V U d 𝒳 𝒰 ℓ P Q γ N (x_seq t) r
  let L : ℕ → ℝ := fun t ↦ cctmpcLyapunov A B F E V U d 𝒳 𝒰 ℓ P Q γ N (x_seq t) r
  have hopt_seq' : ∀ t : ℕ,
      IsFeasibleImplementedCCTMPC A B F E V U d 𝒳 𝒰 γ N (x_seq t)
          (y_seq t) (u_seq t) (y_s_seq t) (u_s_seq t) ∧
        ∀ y' u' y_s' u_s',
          IsFeasibleImplementedCCTMPC A B F E V U d 𝒳 𝒰 γ N (x_seq t) y' u' y_s' u_s' →
            implementedCCTMPCObj ℓ P Q N r (y_seq t) (u_seq t) (y_s_seq t) (u_s_seq t) ≤
              implementedCCTMPCObj ℓ P Q N r y' u' y_s' u_s' :=
    fun t ↦ (isOptimalImplementedCCTMPC_def A B F E V U d 𝒳 𝒰 ℓ P Q γ N (x_seq t) r
      (y_seq t) (u_seq t) (y_s_seq t) (u_s_seq t)).mp (hopt_seq t)
  have hC_ge_Co : ∀ t : ℕ, optimalRCIValue A B F E V U d 𝒳 𝒰 ℓ r ≤ C t := by
    intro t
    have hne : (implementedCCTMPCFeasibleSet A B F E V U d 𝒳 𝒰 γ N (x_seq t)).Nonempty :=
      ⟨(y_seq t, u_seq t, y_s_seq t, u_s_seq t),
        by rw [implementedCCTMPCFeasibleSet_def, Set.mem_ofPred_eq]; exact (hopt_seq' t).1⟩
    exact (optimalRCIValue_le_implementedCCTMPCValue hP.posSemidef hQ.posSemidef hbdd hne).1
  have hL_nonneg : ∀ t : ℕ, 0 ≤ L t := fun t ↦ by
    dsimp only [L]
    rw [cctmpcLyapunov_def]
    exact sub_nonneg.mpr (hC_ge_Co t)
  have hL_step : ∀ t : ℕ,
      L (t + 1) + trackingStageCost Q (y_seq t 0) (u_seq t 0) (y_s_seq t) (u_s_seq t) ≤ L t := by
    intro t
    have hstep := (cctmpcLyapunov_next_le hP.posSemidef hQ.posSemidef hγ₀ hγ₁ hPQ hd
      h𝒳_conv h𝒰_conv hN hbdd (hopt_seq t) (hlam_seq t) (hAB t) (hw t)).2
    dsimp only [L]
    rwa [hdyn t]
  have hC_anti : Antitone C := by
    refine antitone_nat_of_succ_le fun t ↦ ?_
    have hstep := (cctmpcLyapunov_next_le hP.posSemidef hQ.posSemidef hγ₀ hγ₁ hPQ hd
      h𝒳_conv h𝒰_conv hN hbdd (hopt_seq t) (hlam_seq t) (hAB t) (hw t)).1
    have hstage := trackingStageCost_nonneg hQ.posSemidef
      (y_seq t 0) (u_seq t 0) (y_s_seq t) (u_s_seq t)
    dsimp only [C]
    rw [hdyn t]
    linarith
  have h_rci_mem : ∀ t : ℕ, (y_s_seq t, u_s_seq t) ∈ rciParameterSet A B F E V U d 𝒳 𝒰 :=
    fun t ↦ mem_rciParameterSet_iff.mpr (isFeasibleImplementedCCTMPC_iff.mp (hopt_seq' t).1).2.1
  have hℓ_le_C : ∀ t : ℕ, ℓ (y_s_seq t) (u_s_seq t) r ≤ C t := by
    intro t
    have hval := implementedCCTMPCValue_eq_of_isOptimalImplementedCCTMPC (hopt_seq t)
    have hsum : 0 ≤ ∑ k ∈ Finset.range N,
        trackingStageCost Q (y_seq t k) (u_seq t k) (y_s_seq t) (u_s_seq t) :=
      Finset.sum_nonneg fun k _ ↦
        trackingStageCost_nonneg hQ.posSemidef (y_seq t k) (u_seq t k) (y_s_seq t) (u_s_seq t)
    have hterm : 0 ≤ trackingStageCost P (y_seq t N) (u_seq t N) (y_s_seq t) (u_s_seq t) :=
      trackingStageCost_nonneg hP.posSemidef (y_seq t N) (u_seq t N) (y_s_seq t) (u_s_seq t)
    dsimp only [C]
    rw [hval, implementedCCTMPCObj_def]
    linarith
  -- Part A: Strict Lyapunov descent along the closed-loop trajectory.
  have hL_strict_descent :
      ∀ t : ℕ, 0 ≤ L t ∧ (0 < L t → L (t + 1) < L t) := by
    intro t
    refine ⟨hL_nonneg t, fun hLt_pos ↦ ?_⟩
    by_cases hne : y_seq t 0 ≠ y_s_seq t ∨ u_seq t 0 ≠ u_s_seq t
    · have hdec := cctmpcLyapunov_strict_decrease_of_ne hP.posSemidef hQ hγ₀ hγ₁ hPQ hd
        h𝒳_conv h𝒰_conv hN hbdd (hopt_seq t) hne (hlam_seq t) (hAB t) (hw t)
      dsimp only [L]
      rwa [hdyn t]
    · exfalso
      push Not at hne
      obtain ⟨hy0_eq, _⟩ := hne
      have hfeas_t := isFeasibleImplementedCCTMPC_iff.mp (hopt_seq' t).1
      -- Constant trajectory at (y_s_seq t, u_s_seq t) is feasible at x_seq t, so C t ≤ ℓ_t.
      have hfeas_const :
          IsFeasibleImplementedCCTMPC A B F E V U d 𝒳 𝒰 γ N (x_seq t)
            (fun _ ↦ y_s_seq t) (fun _ ↦ u_s_seq t) (y_s_seq t) (u_s_seq t) := by
        rw [isFeasibleImplementedCCTMPC_iff]
        refine ⟨by simpa [hy0_eq] using hfeas_t.1, hfeas_t.2.1, fun _ _ ↦ hfeas_t.2.1, ?_⟩
        rw [contractTarget_self]
        exact hfeas_t.2.1
      have hCt_le_ℓ : C t ≤ ℓ (y_s_seq t) (u_s_seq t) r := by
        have hopt_le := (hopt_seq' t).2 (fun _ ↦ y_s_seq t) (fun _ ↦ u_s_seq t)
          (y_s_seq t) (u_s_seq t) hfeas_const
        have hobj_const :
            implementedCCTMPCObj ℓ P Q N r (fun _ ↦ y_s_seq t) (fun _ ↦ u_s_seq t)
              (y_s_seq t) (u_s_seq t) = ℓ (y_s_seq t) (u_s_seq t) r := by
          rw [implementedCCTMPCObj_def]
          simp
        dsimp only [C]
        rw [implementedCCTMPCValue_eq_of_isOptimalImplementedCCTMPC (hopt_seq t)]
        rwa [hobj_const] at hopt_le
      have hℓ_gt : ℓ y_o u_o r < ℓ (y_s_seq t) (u_s_seq t) r := by
        have hLt_eq : L t = C t - ℓ y_o u_o r := by
          dsimp only [L, C]
          rw [cctmpcLyapunov_def, hCo_eq]
        linarith
      have hslack_t :=
        hslack (y_s_seq t) (u_s_seq t) (h_rci_mem t)
          ((hℓ_le_C t).trans (hC_anti (Nat.zero_le t)))
      rw [hasStrictFacetSlack_def] at hslack_t
      obtain ⟨u_in, hu_in_𝒰, hu_in_strict⟩ := hslack_t
      obtain ⟨α, β, hα_pos, hα_le_one, hβ_pos, hβ_le_one, hstrict_αβ, hobj_lt⟩ :=
        exists_strict_perturbation_lt hQ.posSemidef (h_rci_mem t) hopt_o'.1 hℓ_conv
          hℓ_gt hu_in_strict
      let y_α : m → ℝ := (1 - α) • y_s_seq t + α • y_o
      let u_α : v × n_u → ℝ := (1 - α) • u_s_seq t + α • u_o
      let u_β : v × n_u → ℝ := (1 - β) • u_s_seq t + β • u_in
      have hyu_α_mem : (y_α, u_α) ∈ rciParameterSet A B F E V U d 𝒳 𝒰 := by
        have hconv := convex_rciParameterSet A B F E V U d h𝒳_conv h𝒰_conv
          (h_rci_mem t) hopt_o'.1 (sub_nonneg.mpr hα_le_one) hα_pos.le (sub_add_cancel 1 α)
        simpa [y_α, u_α] using hconv
      have ht_tr' := mem_transitionSet_iff.mp hfeas_t.2.1
      have hu_β_𝒰 : ∀ j : v, U j *ᵥ u_β ∈ 𝒰 := by
        intro j
        have heq : U j *ᵥ u_β = (1 - β) • (U j *ᵥ u_s_seq t) + β • (U j *ᵥ u_in) := by
          simp [u_β, Matrix.mulVec_add, Matrix.mulVec_smul]
        rw [heq]
        exact h𝒰_conv (ht_tr'.2.2.2 j) (hu_in_𝒰 j) (sub_nonneg.mpr hβ_le_one) hβ_pos.le
          (sub_add_cancel 1 β)
      have htr_cand0 : (y_s_seq t, u_β, y_α) ∈ transitionSet A B F E V U d 𝒳 𝒰 := by
        rw [mem_transitionSet_iff]
        exact ⟨ht_tr'.1, fun i j k ↦ (hstrict_αβ i j k).le, ht_tr'.2.2.1, hu_β_𝒰⟩
      let y_cand : ℕ → m → ℝ := fun k ↦ if k = 0 then y_s_seq t else y_α
      let u_cand : ℕ → v × n_u → ℝ := fun k ↦ if k = 0 then u_β else u_α
      have hfeas_cand :
          IsFeasibleImplementedCCTMPC A B F E V U d 𝒳 𝒰 γ N (x_seq t)
            y_cand u_cand y_α u_α := by
        rw [isFeasibleImplementedCCTMPC_iff]
        refine ⟨by simpa [y_cand, hy0_eq] using hfeas_t.1,
          mem_rciParameterSet_iff.mp hyu_α_mem, ?_, ?_⟩
        · intro k _
          by_cases hk0 : k = 0
          · subst hk0
            simpa [y_cand, u_cand] using htr_cand0
          · simp only [y_cand, u_cand, hk0, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero,
              and_false]
            exact mem_rciParameterSet_iff.mp hyu_α_mem
        · have hN_ne : N ≠ 0 := hN.ne'
          simp only [y_cand, u_cand, hN_ne, ↓reduceIte, contractTarget_self]
          exact mem_rciParameterSet_iff.mp hyu_α_mem
      have hC_le_cand : C t ≤ implementedCCTMPCObj ℓ P Q N r y_cand u_cand y_α u_α := by
        dsimp only [C]
        rw [implementedCCTMPCValue_eq_of_isOptimalImplementedCCTMPC (hopt_seq t)]
        exact (hopt_seq' t).2 y_cand u_cand y_α u_α hfeas_cand
      have hsum_cand :
          ∑ k ∈ Finset.range N, trackingStageCost Q (y_cand k) (u_cand k) y_α u_α =
            trackingStageCost Q (y_s_seq t) u_β y_α u_α := by
        obtain ⟨M', hN_eq⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
        rw [hN_eq, Finset.sum_range_succ']
        have htail :
            ∑ k ∈ Finset.range M',
              trackingStageCost Q (y_cand (k + 1)) (u_cand (k + 1)) y_α u_α = 0 :=
          Finset.sum_eq_zero fun k _ ↦ by simp [y_cand, u_cand]
        rw [htail, zero_add]
        simp [y_cand, u_cand]
      have hterm_cand : trackingStageCost P (y_cand N) (u_cand N) y_α u_α = 0 := by
        have hN_ne : N ≠ 0 := hN.ne'
        simp [y_cand, u_cand, hN_ne]
      rw [implementedCCTMPCObj_def, hsum_cand, hterm_cand, add_zero] at hC_le_cand
      linarith [hℓ_le_C t]
  -- Part B: Asymptotic convergence of C_t to C_o(r).
  have hC_bdd : BddBelow (Set.range C) := by
    refine ⟨optimalRCIValue A B F E V U d 𝒳 𝒰 ℓ r, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact hC_ge_Co t
  let C_lim : ℝ := ⨅ t : ℕ, C t
  have hC_tendsto_lim : Tendsto C atTop (𝓝 C_lim) := tendsto_atTop_ciInf hC_anti hC_bdd
  have hCo_le_Clim : optimalRCIValue A B F E V U d 𝒳 𝒰 ℓ r ≤ C_lim := le_ciInf hC_ge_Co
  have hClim_le_C0 : C_lim ≤ C 0 := ciInf_le hC_bdd 0
  have hClim_eq_Co : C_lim = optimalRCIValue A B F E V U d 𝒳 𝒰 ℓ r := by
    by_contra hne_lim
    have hCo_lt_Clim : ℓ y_o u_o r < C_lim := by
      rw [← hCo_eq]
      exact lt_of_le_of_ne hCo_le_Clim (Ne.symm hne_lim)
    -- Step 1: Extract a convergent subsequence via Assumption 2 sublevel-set boundedness.
    obtain ⟨R, hR_ball⟩ :=
      exists_mem_closedBall_of_strictConvexOn h𝒳_closed h𝒰_closed hopt_o hstrict hℓ_cont (C 0)
    have hball_mem : ∀ t : ℕ,
        (y_s_seq t, u_s_seq t) ∈ Metric.closedBall (y_o, u_o) R :=
      fun t ↦ hR_ball (y_s_seq t) (u_s_seq t) (h_rci_mem t)
        ((hℓ_le_C t).trans (hC_anti (Nat.zero_le t)))
    obtain ⟨⟨y_bar, u_bar⟩, _, φ, hφ_mono, hφ_tendsto⟩ :=
      (isCompact_closedBall (y_o, u_o) R).tendsto_subseq hball_mem
    have hy_s_sub : Tendsto (fun n ↦ y_s_seq (φ n)) atTop (𝓝 y_bar) :=
      (continuous_fst.tendsto (y_bar, u_bar)).comp hφ_tendsto
    have hbar_mem : (y_bar, u_bar) ∈ rciParameterSet A B F E V U d 𝒳 𝒰 :=
      (isClosed_rciParameterSet A B F E V U d h𝒳_closed h𝒰_closed).mem_of_tendsto hφ_tendsto
        (Eventually.of_forall fun n ↦ h_rci_mem (φ n))
    have hC_sub : Tendsto (fun n ↦ C (φ n)) atTop (𝓝 C_lim) :=
      hC_tendsto_lim.comp hφ_mono.tendsto_atTop
    have hℓ_sub : Tendsto (fun n ↦ ℓ (y_s_seq (φ n)) (u_s_seq (φ n)) r) atTop
        (𝓝 (ℓ y_bar u_bar r)) :=
      (hℓ_cont.tendsto (y_bar, u_bar)).comp hφ_tendsto
    have hℓ_bar_le_Clim : ℓ y_bar u_bar r ≤ C_lim :=
      le_of_tendsto_of_tendsto hℓ_sub hC_sub (Eventually.of_forall fun n ↦ hℓ_le_C (φ n))
    have hdiff_zero : Tendsto (fun t ↦ y_seq t 0 - y_s_seq t) atTop (𝓝 0) :=
      (tendsto_tube_sub_rci_zero hQ hL_nonneg hL_step).1
    have hy0_sub : Tendsto (fun n ↦ y_seq (φ n) 0) atTop (𝓝 y_bar) := by
      have hsum := (hdiff_zero.comp hφ_mono.tendsto_atTop).add hy_s_sub
      simpa using hsum
    -- Step 2: Obtain strict facet slack u_in at y_bar and build the one-step transition helper.
    have hslack_bar := hslack y_bar u_bar hbar_mem (hℓ_bar_le_Clim.trans hClim_le_C0)
    rw [hasStrictFacetSlack_def] at hslack_bar
    obtain ⟨u_in, hu_in_𝒰, hu_in_strict⟩ := hslack_bar
    have hbar_tr : (y_bar, u_bar, y_bar) ∈ transitionSet A B F E V U d 𝒳 𝒰 :=
      mem_rciParameterSet_iff.mp hbar_mem
    have hbar_tr' := mem_transitionSet_iff.mp hbar_tr
    have hClim_le_pert :
        ∀ (α β : ℝ), 0 ≤ α → α ≤ 1 → 0 ≤ β → β ≤ 1 →
          (∀ (i : p) (j : v) (k : m),
            (F *ᵥ (A i *ᵥ (V j *ᵥ y_bar) +
              B i *ᵥ (U j *ᵥ ((1 - β) • u_bar + β • u_in))) + d) k <
              ((1 - α) • y_bar + α • y_o) k) →
          C_lim ≤
            ℓ ((1 - α) • y_bar + α • y_o) ((1 - α) • u_bar + α • u_o) r +
              trackingStageCost Q y_bar ((1 - β) • u_bar + β • u_in)
                ((1 - α) • y_bar + α • y_o) ((1 - α) • u_bar + α • u_o) := by
      intro α β hα₀ hα₁ hβ₀ hβ₁ hstrict_αβ
      let y_α : m → ℝ := (1 - α) • y_bar + α • y_o
      let u_α : v × n_u → ℝ := (1 - α) • u_bar + α • u_o
      let u_β : v × n_u → ℝ := (1 - β) • u_bar + β • u_in
      have hyu_α_mem : (y_α, u_α) ∈ rciParameterSet A B F E V U d 𝒳 𝒰 := by
        have hconv := convex_rciParameterSet A B F E V U d h𝒳_conv h𝒰_conv
          hbar_mem hopt_o'.1 (sub_nonneg.mpr hα₁) hα₀ (sub_add_cancel 1 α)
        simpa [y_α, u_α] using hconv
      have hu_β_𝒰 : ∀ j : v, U j *ᵥ u_β ∈ 𝒰 := by
        intro j
        have heq : U j *ᵥ u_β = (1 - β) • (U j *ᵥ u_bar) + β • (U j *ᵥ u_in) := by
          simp [u_β, Matrix.mulVec_add, Matrix.mulVec_smul]
        rw [heq]
        exact h𝒰_conv (hbar_tr'.2.2.2 j) (hu_in_𝒰 j) (sub_nonneg.mpr hβ₁) hβ₀
          (sub_add_cancel 1 β)
      have hev_facet :
          ∀ᶠ n in atTop, ∀ (i : p) (j : v) (k : m),
            (F *ᵥ (A i *ᵥ (V j *ᵥ y_seq (φ n) 0) + B i *ᵥ (U j *ᵥ u_β)) + d) k ≤ y_α k := by
        rw [eventually_all]
        intro i
        rw [eventually_all]
        intro j
        rw [eventually_all]
        intro k
        have hcont_ijk :
            Continuous (fun y : m → ℝ ↦
              (F *ᵥ (A i *ᵥ (V j *ᵥ y) + B i *ᵥ (U j *ᵥ u_β)) + d) k) := by
          have h1 : Continuous (fun y : m → ℝ ↦
              F *ᵥ (A i *ᵥ (V j *ᵥ y) + B i *ᵥ (U j *ᵥ u_β)) + d) :=
            ((continuous_facetTransition F).comp
              (((continuous_facetTransition (A i)).comp (continuous_facetTransition (V j))).add
                continuous_const)).add continuous_const
          exact (continuous_apply k).comp h1
        have htend_ijk := (hcont_ijk.tendsto y_bar).comp hy0_sub
        exact (htend_ijk.eventually (gt_mem_nhds (hstrict_αβ i j k))).mono fun _ h ↦ h.le
      have hev_le :
          ∀ᶠ n in atTop,
            C (φ n) ≤ ℓ y_α u_α r + trackingStageCost Q (y_seq (φ n) 0) u_β y_α u_α := by
        refine hev_facet.mono fun n hfac_n ↦ ?_
        have hfeas_n := isFeasibleImplementedCCTMPC_iff.mp (hopt_seq' (φ n)).1
        have htr0_n := mem_transitionSet_iff.mp (hfeas_n.2.2.1 0 hN)
        have htr_cand0 : (y_seq (φ n) 0, u_β, y_α) ∈ transitionSet A B F E V U d 𝒳 𝒰 := by
          rw [mem_transitionSet_iff]
          exact ⟨htr0_n.1, fun i j k ↦ hfac_n i j k, htr0_n.2.2.1, hu_β_𝒰⟩
        let y_cand : ℕ → m → ℝ := fun k ↦ if k = 0 then y_seq (φ n) 0 else y_α
        let u_cand : ℕ → v × n_u → ℝ := fun k ↦ if k = 0 then u_β else u_α
        have hfeas_cand :
            IsFeasibleImplementedCCTMPC A B F E V U d 𝒳 𝒰 γ N (x_seq (φ n))
              y_cand u_cand y_α u_α := by
          rw [isFeasibleImplementedCCTMPC_iff]
          refine ⟨by simpa [y_cand] using hfeas_n.1, mem_rciParameterSet_iff.mp hyu_α_mem, ?_, ?_⟩
          · intro k _
            by_cases hk0 : k = 0
            · subst hk0
              simpa [y_cand, u_cand] using htr_cand0
            · simp only [y_cand, u_cand, hk0, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero,
                and_false]
              exact mem_rciParameterSet_iff.mp hyu_α_mem
          · have hN_ne : N ≠ 0 := hN.ne'
            simp only [y_cand, u_cand, hN_ne, ↓reduceIte, contractTarget_self]
            exact mem_rciParameterSet_iff.mp hyu_α_mem
        have hC_le_cand :
            C (φ n) ≤ implementedCCTMPCObj ℓ P Q N r y_cand u_cand y_α u_α := by
          dsimp only [C]
          rw [implementedCCTMPCValue_eq_of_isOptimalImplementedCCTMPC (hopt_seq (φ n))]
          exact (hopt_seq' (φ n)).2 y_cand u_cand y_α u_α hfeas_cand
        have hsum_cand :
            ∑ k ∈ Finset.range N, trackingStageCost Q (y_cand k) (u_cand k) y_α u_α =
              trackingStageCost Q (y_seq (φ n) 0) u_β y_α u_α := by
          obtain ⟨M', hN_eq⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
          rw [hN_eq, Finset.sum_range_succ']
          have htail :
              ∑ k ∈ Finset.range M',
                trackingStageCost Q (y_cand (k + 1)) (u_cand (k + 1)) y_α u_α = 0 :=
            Finset.sum_eq_zero fun k _ ↦ by simp [y_cand, u_cand]
          rw [htail, zero_add]
          simp [y_cand, u_cand]
        have hterm_cand : trackingStageCost P (y_cand N) (u_cand N) y_α u_α = 0 := by
          have hN_ne : N ≠ 0 := hN.ne'
          simp [y_cand, u_cand, hN_ne]
        rw [implementedCCTMPCObj_def, hsum_cand, hterm_cand, add_zero] at hC_le_cand
        exact hC_le_cand
      have hcont_stage :
          Continuous (fun y : m → ℝ ↦ trackingStageCost Q y u_β y_α u_α) := by
        have hfn :
            (fun y : m → ℝ ↦ trackingStageCost Q y u_β y_α u_α) =
              fun y ↦ quadNormSq Q (pairVec (y - y_α) (u_β - u_α)) :=
          funext fun y ↦ trackingStageCost_def Q y u_β y_α u_α
        rw [hfn]
        refine (continuous_quadNormSq Q).comp ?_
        rw [continuous_pi_iff]
        rintro (i | j)
        · simp only [pairVec_inl, Pi.sub_apply]
          exact (continuous_apply i).sub continuous_const
        · simp only [pairVec_inr]
          exact continuous_const
      have hrhs_tend :
          Tendsto (fun n ↦ ℓ y_α u_α r + trackingStageCost Q (y_seq (φ n) 0) u_β y_α u_α)
            atTop (𝓝 (ℓ y_α u_α r + trackingStageCost Q y_bar u_β y_α u_α)) :=
        tendsto_const_nhds.add ((hcont_stage.tendsto y_bar).comp hy0_sub)
      exact le_of_tendsto_of_tendsto hC_sub hrhs_tend hev_le
    -- Step 3: Deduce C_lim ≤ ℓ y_bar u_bar r (taking α = 0, β → 0+).
    have hClim_le_ℓbar : C_lim ≤ ℓ y_bar u_bar r := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let K₀ : ℝ := trackingStageCost Q 0 (u_in - u_bar) 0 0
      have hK₀_nonneg : 0 ≤ K₀ := trackingStageCost_nonneg hQ.posSemidef 0 (u_in - u_bar) 0 0
      let β : ℝ := min 1 (Real.sqrt (ε / (K₀ + 1)))
      have hβ_pos : 0 < β := lt_min zero_lt_one (Real.sqrt_pos.mpr (div_pos hε (by linarith)))
      have hβ_le_one : β ≤ 1 := min_le_left _ _
      have hstrict_0β :
          ∀ (i : p) (j : v) (k : m),
            (F *ᵥ (A i *ᵥ (V j *ᵥ y_bar) +
              B i *ᵥ (U j *ᵥ ((1 - β) • u_bar + β • u_in))) + d) k <
              ((1 - (0 : ℝ)) • y_bar + (0 : ℝ) • y_o) k := by
        intro i j k
        have h1 :
            (F *ᵥ (A i *ᵥ (V j *ᵥ y_bar) + B i *ᵥ (U j *ᵥ u_bar)) + d) k ≤ y_bar k :=
          hbar_tr'.2.1 i j k
        have h2 :
            (F *ᵥ (A i *ᵥ (V j *ᵥ y_bar) + B i *ᵥ (U j *ᵥ u_in)) + d) k < y_bar k :=
          hu_in_strict i j k
        have hlin :
            (F *ᵥ (A i *ᵥ (V j *ᵥ y_bar) +
              B i *ᵥ (U j *ᵥ ((1 - β) • u_bar + β • u_in))) + d) k =
              (1 - β) * (F *ᵥ (A i *ᵥ (V j *ᵥ y_bar) + B i *ᵥ (U j *ᵥ u_bar)) + d) k +
                β * (F *ᵥ (A i *ᵥ (V j *ᵥ y_bar) + B i *ᵥ (U j *ᵥ u_in)) + d) k := by
          simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul]
          ring
        have hcomb_lt :
            (1 - β) * (F *ᵥ (A i *ᵥ (V j *ᵥ y_bar) + B i *ᵥ (U j *ᵥ u_bar)) + d) k +
              β * (F *ᵥ (A i *ᵥ (V j *ᵥ y_bar) + B i *ᵥ (U j *ᵥ u_in)) + d) k <
              (1 - β) * y_bar k + β * y_bar k :=
          add_lt_add_of_le_of_lt
            (mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hβ_le_one))
            (mul_lt_mul_of_pos_left h2 hβ_pos)
        simp only [sub_zero, one_smul, zero_smul, add_zero]
        linarith
      have hle_pert := hClim_le_pert 0 β le_rfl zero_le_one hβ_pos.le hβ_le_one hstrict_0β
      have hstage_eq :
          trackingStageCost Q y_bar ((1 - β) • u_bar + β • u_in)
            ((1 - (0 : ℝ)) • y_bar + (0 : ℝ) • y_o)
            ((1 - (0 : ℝ)) • u_bar + (0 : ℝ) • u_o) = β ^ 2 * K₀ := by
        have hsub_y : y_bar - ((1 - (0 : ℝ)) • y_bar + (0 : ℝ) • y_o) = β • (0 : m → ℝ) := by
          ext k; simp
        have hsub_u :
            ((1 - β) • u_bar + β • u_in) - ((1 - (0 : ℝ)) • u_bar + (0 : ℝ) • u_o) =
              β • (u_in - u_bar) := by
          ext j; simp [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; ring
        rw [trackingStageCost_def, hsub_y, hsub_u, pairVec_smul, quadNormSq_smul]
        simp [K₀]
      have hβ_sq : β ^ 2 ≤ ε / (K₀ + 1) := by
        have hle_sqrt : β ≤ Real.sqrt (ε / (K₀ + 1)) := min_le_right _ _
        calc
          β ^ 2 ≤ (Real.sqrt (ε / (K₀ + 1))) ^ 2 :=
            pow_le_pow_left₀ hβ_pos.le hle_sqrt 2
          _ = ε / (K₀ + 1) := Real.sq_sqrt (div_nonneg hε.le (by linarith))
      have hmul_le : β ^ 2 * K₀ ≤ ε := by
        have h1 : β ^ 2 * K₀ ≤ (ε / (K₀ + 1)) * K₀ :=
          mul_le_mul_of_nonneg_right hβ_sq hK₀_nonneg
        have h2 : (ε / (K₀ + 1)) * K₀ ≤ (ε / (K₀ + 1)) * (K₀ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hε.le (by linarith))
        have h3 : (ε / (K₀ + 1)) * (K₀ + 1) = ε := div_mul_cancel₀ ε (by linarith)
        linarith
      rw [hstage_eq] at hle_pert
      simp only [sub_zero, one_smul, zero_smul, add_zero] at hle_pert
      linarith
    -- Step 4: Now ℓ y_o u_o r < C_lim = ℓ y_bar u_bar r; contradict via perturbation lemma.
    obtain ⟨α, β, hα_pos, hα_le_one, hβ_pos, hβ_le_one, hstrict_αβ, hobj_lt⟩ :=
      exists_strict_perturbation_lt hQ.posSemidef hbar_mem hopt_o'.1 hℓ_conv
        (lt_of_lt_of_le hCo_lt_Clim hClim_le_ℓbar) hu_in_strict
    have hle_pert :=
      hClim_le_pert α β hα_pos.le hα_le_one hβ_pos.le hβ_le_one hstrict_αβ
    linarith
  have hC_tendsto :
      Tendsto (fun t ↦ implementedCCTMPCValue A B F E V U d 𝒳 𝒰 ℓ P Q γ N (x_seq t) r)
        atTop (𝓝 (optimalRCIValue A B F E V U d 𝒳 𝒰 ℓ r)) := by
    rwa [hClim_eq_Co] at hC_tendsto_lim
  exact ⟨hL_strict_descent, hC_tendsto,
    tendsto_minimizers_of_tendsto_implementedCCTMPCValue hP hQ h𝒳_closed h𝒰_closed hopt_o
      hstrict hℓ_cont hopt_seq hC_tendsto⟩

end RepairedCorollary1

end Papers.arxiv_2405_03629
