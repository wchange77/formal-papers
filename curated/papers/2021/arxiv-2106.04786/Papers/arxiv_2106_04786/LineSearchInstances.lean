module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Orizon P. Ferreira, Max V. Lemes, Leandro
   F. Prudente, "On the inexact scaled gradient projection method", arXiv:2106.04786,
   https://arxiv.org/abs/2106.04786. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_04786.Algorithm

/-!
# Non-Monotone Line-Search Instances for `InexProj-SGM`

Formalization of the three line-search instances in Section 3 (`Sec:SGM`, lines 446–480) of
O. P. Ferreira, M. V. Lemes, and L. F. Prudente, *"On the inexact scaled gradient projection
method"* (`arXiv:2106.04786v1`), showing each satisfies the Step 2–3 conditions
Eq. (19) and Eq. (21) of Algorithm 2:

1. **Monotone Armijo line search** (`armijo_satisfies_nuk`): $\nu_k \equiv 0$,
   $\delta_{k+1} \equiv 1$.
2. **Max-type (Grippo–Lampariello–Lucidi) line search** (`maxTypeRef`,
   `exists_maxTypeIndex`, `maxType_satisfies_nuk`, Eqs. (22)–(23)):
   $\nu_k = \max_{0 \le j \le m_k} f(x^{k-j}) - f(x^k)$, $\delta_{\min} = 0$.
3. **Average-type (Zhang–Hager) line search** (`avgTypeQ`, `avgTypeC`, `avgTypeC_eq_convex`,
   `avgType_satisfies_nuk`, Eqs. (24)–(25)):
   $\nu_k = c_k - f(x^k)$, $\delta_{k+1} = 1 / q_{k+1} \ge \delta_{\min} = 1 - \eta_{\max} > 0$.

## Main declarations

- `Papers.arxiv_2106_04786.armijo_satisfies_nuk`.
- `Papers.arxiv_2106_04786.maxTypeRef`, `Papers.arxiv_2106_04786.exists_maxTypeIndex`,
  `Papers.arxiv_2106_04786.maxType_satisfies_nuk`.
- `Papers.arxiv_2106_04786.avgTypeQ`, `Papers.arxiv_2106_04786.avgTypeC`,
  `Papers.arxiv_2106_04786.avgTypeQ_ge_one`, `Papers.arxiv_2106_04786.avgTypeQ_le_inv_one_sub`,
  `Papers.arxiv_2106_04786.avgTypeC_eq_convex`,
  `Papers.arxiv_2106_04786.avgType_satisfies_nuk`.

## Source correspondence

- `SGPMNonMon4Junho2021.tex` (`arXiv:2106.04786v1`), Section 3:
  - Armijo instance (`SGPMNonMon4Junho2021.tex:451`): `armijo_satisfies_nuk`.
  - Max-type instance, Eqs. (22)–(23) (`SGPMNonMon4Junho2021.tex:455–464`):
    `maxTypeRef`, `le_maxTypeRef`, `self_le_maxTypeRef`, `exists_maxTypeIndex`,
    `maxType_satisfies_nuk`.
  - Average-type instance, Eqs. (24)–(25) (`SGPMNonMon4Junho2021.tex:468–477`):
    `avgTypeQ`, `avgTypeC`, `avgTypeQ_ge_one`, `avgTypeQ_le_inv_one_sub`,
    `avgTypeC_eq_convex`, `avgType_satisfies_nuk`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped BigOperators InnerProductSpace Matrix RealInnerProductSpace

namespace Papers.arxiv_2106_04786

/-! ### Particular Line-Search Instances (`Armijo`, `Max-type`, `Average-type`) -/

section Instances

variable {n : ℕ}

/-- Monotone Armijo instance ($\nu_k \equiv 0$, $\delta_{k+1} \equiv 1$): the non-monotonicity
update inequality holds automatically whenever the Armijo decrease holds, and the objective is
monotone nonincreasing. -/
theorem armijo_satisfies_nuk {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x w : ℕ → EuclideanSpace ℝ (Fin n)} {tau : ℕ → ℝ} {sigma : ℝ} (hsigma : 0 ≤ sigma)
    (htau : ∀ k, 0 ≤ tau k) (hdesc : ∀ k, ⟪gradient f (x k), w k - x k⟫_ℝ ≤ 0)
    (hx_succ : ∀ k, x (k + 1) = x k + tau k • (w k - x k))
    (harmijo : ∀ k, f (x k + tau k • (w k - x k)) ≤
      f (x k) + sigma * tau k * ⟪gradient f (x k), w k - x k⟫_ℝ) (k : ℕ) :
    f (x k + tau k • (w k - x k)) ≤
      f (x k) + sigma * tau k * ⟪gradient f (x k), w k - x k⟫_ℝ + (0 : ℝ) ∧
    (0 : ℝ) ≤ 0 ∧
    (0 : ℝ) ≤ (1 - (1 : ℝ)) * (f (x k) + 0 - f (x (k + 1))) ∧
    f (x (k + 1)) ≤ f (x k) := by
  have hdec : sigma * tau k * ⟪gradient f (x k), w k - x k⟫_ℝ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hsigma (htau k)) (hdesc k)
  have harm := harmijo k
  rw [← hx_succ k] at harm
  refine ⟨by rw [← hx_succ k]; linarith, le_rfl, by simp, by linarith⟩

/-- Window maximum objective value $f(x^{\ell(k)}) = \max_{0 \le j \le m_k} f(x^{k-j})$ for
the Grippo–Lampariello–Lucidi Max-type line search. -/
@[nolint defsWithUnderscore]
noncomputable def maxTypeRef (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (m : ℕ → ℕ) (k : ℕ) : ℝ :=
  (Finset.range (m k + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos (m k))⟩
    (fun j ↦ f (x (k - j)))

theorem maxTypeRef_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (m : ℕ → ℕ) (k : ℕ) :
    maxTypeRef f x m k =
      (Finset.range (m k + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos (m k))⟩
        (fun j ↦ f (x (k - j))) := by rfl

theorem le_maxTypeRef (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n))
    (m : ℕ → ℕ) {k j : ℕ} (hj : j ≤ m k) : f (x (k - j)) ≤ maxTypeRef f x m k :=
  Finset.le_sup' (fun i ↦ f (x (k - i))) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

theorem self_le_maxTypeRef (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n))
    (m : ℕ → ℕ) (k : ℕ) : f (x k) ≤ maxTypeRef f x m k := by
  simpa only [Nat.sub_zero] using le_maxTypeRef f x m (Nat.zero_le (m k))

/-- Existence of a window maximizer index $l \in [k - m_k, k]$ realizing `maxTypeRef`. -/
theorem exists_maxTypeIndex (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n))
    (m : ℕ → ℕ) (hm0 : m 0 = 0) (hm_step : ∀ k, m (k + 1) ≤ m k + 1) (k : ℕ) :
    ∃ l : ℕ, k - m k ≤ l ∧ l ≤ k ∧ maxTypeRef f x m k = f (x l) := by
  have hm_le : ∀ r, m r ≤ r := fun r ↦ by
    induction r with
    | zero => simp [hm0]
    | succ r ih => exact (hm_step r).trans (Nat.add_le_add_right ih 1)
  obtain ⟨j, hj_mem, hj_eq⟩ :=
    Finset.exists_mem_eq_sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos (m k))⟩
      (fun j ↦ f (x (k - j)))
  have hj_le : j ≤ m k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_mem)
  refine ⟨k - j, Nat.sub_le_sub_left hj_le k, Nat.sub_le k j, ?_⟩
  rw [maxTypeRef_def, ← hj_eq]

/-- Validity of the Grippo–Lampariello–Lucidi Max-type line search as a non-monotone line-search
instance with $\delta_{\min} = 0$, $\nu_k = f(x^{\ell(k)}) - f(x^k)$, and
$0 \le \delta_{k+1} \le (f(x^{\ell(k)}) - f(x^{\ell(k+1)}))/(f(x^{\ell(k)}) - f(x^{k+1}))$. -/
theorem maxType_satisfies_nuk {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x w : ℕ → EuclideanSpace ℝ (Fin n)} {tau delta : ℕ → ℝ} {m : ℕ → ℕ} {sigma : ℝ}
    (hsigma : 0 < sigma) (htau : ∀ k, 0 < tau k)
    (hdesc : ∀ k, ⟪gradient f (x k), w k - x k⟫_ℝ < 0)
    (hm_step : ∀ k, m (k + 1) ≤ m k + 1)
    (hx_succ : ∀ k, x (k + 1) = x k + tau k • (w k - x k))
    (hgrippo : ∀ k, f (x k + tau k • (w k - x k)) ≤
      maxTypeRef f x m k + sigma * tau k * ⟪gradient f (x k), w k - x k⟫_ℝ)
    (hdelta_nn : ∀ k, 0 ≤ delta (k + 1))
    (hcasg : ∀ k, delta (k + 1) ≤
      (maxTypeRef f x m k - maxTypeRef f x m (k + 1)) /
        (maxTypeRef f x m k - f (x (k + 1)))) (k : ℕ) :
    let nu : ℕ → ℝ := fun r ↦ maxTypeRef f x m r - f (x r)
    0 ≤ nu k ∧
    0 < maxTypeRef f x m k - f (x (k + 1)) ∧
    0 ≤ delta (k + 1) ∧ delta (k + 1) ≤ 1 ∧
    f (x k + tau k • (w k - x k)) ≤
      f (x k) + sigma * tau k * ⟪gradient f (x k), w k - x k⟫_ℝ + nu k ∧
    0 ≤ nu (k + 1) ∧
    nu (k + 1) ≤ (1 - delta (k + 1)) * (f (x k) + nu k - f (x (k + 1))) := by
  intro nu
  have hnu_k : 0 ≤ nu k := sub_nonneg.mpr (self_le_maxTypeRef f x m k)
  have hnu_succ : 0 ≤ nu (k + 1) := sub_nonneg.mpr (self_le_maxTypeRef f x m (k + 1))
  have hstrict : sigma * tau k * ⟪gradient f (x k), w k - x k⟫_ℝ < 0 :=
    mul_neg_of_pos_of_neg (mul_pos hsigma (htau k)) (hdesc k)
  have hgrippo' : f (x (k + 1)) ≤
      maxTypeRef f x m k + sigma * tau k * ⟪gradient f (x k), w k - x k⟫_ℝ := by
    rw [hx_succ k]; exact hgrippo k
  have hden_pos : 0 < maxTypeRef f x m k - f (x (k + 1)) := by linarith
  have hmax_mono : maxTypeRef f x m (k + 1) ≤ maxTypeRef f x m k := by
    rw [maxTypeRef_def]
    refine Finset.sup'_le ⟨0, Finset.mem_range.mpr (Nat.succ_pos (m (k + 1)))⟩ _ fun j hj ↦ ?_
    have hj_le : j ≤ m (k + 1) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    cases j with
    | zero =>
      simp only [Nat.sub_zero]
      linarith
    | succ j' =>
      have hj'_le : j' ≤ m k := Nat.le_of_succ_le_succ (hj_le.trans (hm_step k))
      simpa only [Nat.succ_sub_succ_eq_sub] using le_maxTypeRef f x m hj'_le
  have hratio_le_one :
      (maxTypeRef f x m k - maxTypeRef f x m (k + 1)) /
        (maxTypeRef f x m k - f (x (k + 1))) ≤ 1 := by
    rw [div_le_one hden_pos]
    linarith [self_le_maxTypeRef f x m (k + 1)]
  have hdelta_le_one : delta (k + 1) ≤ 1 := (hcasg k).trans hratio_le_one
  have hcasg_mul : delta (k + 1) * (maxTypeRef f x m k - f (x (k + 1))) ≤
       maxTypeRef f x m k - maxTypeRef f x m (k + 1) :=
    (le_div_iff₀ hden_pos).mp (hcasg k)
  have hnuk_le : nu (k + 1) ≤ (1 - delta (k + 1)) * (f (x k) + nu k - f (x (k + 1))) := by
    dsimp only [nu]
    linarith
  refine ⟨hnu_k, hden_pos, hdelta_nn k, hdelta_le_one, ?_, hnu_succ, hnuk_le⟩
  dsimp only [nu]
  linarith [hgrippo k]

/-- Denominator weight sequence $q_0 = 1$, $q_{k+1} = \eta_k q_k + 1$ for the Zhang–Hager
Average-type line search. -/
@[nolint defsWithUnderscore]
def avgTypeQ (eta : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => eta k * avgTypeQ eta k + 1

@[simp, grind =]
theorem avgTypeQ_zero (eta : ℕ → ℝ) : avgTypeQ eta 0 = 1 := by rfl

@[simp, grind =]
theorem avgTypeQ_succ (eta : ℕ → ℝ) (k : ℕ) :
    avgTypeQ eta (k + 1) = eta k * avgTypeQ eta k + 1 := by rfl

/-- Reference cost sequence $c_0 = f(x^0)$,
$c_{k+1} = (\eta_k q_k c_k + f(x^{k+1})) / q_{k+1}$ for the Zhang–Hager Average-type line search. -/
@[nolint defsWithUnderscore]
noncomputable def avgTypeC (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (eta : ℕ → ℝ) : ℕ → ℝ
  | 0 => f (x 0)
  | k + 1 =>
    (eta k * avgTypeQ eta k * avgTypeC f x eta k + f (x (k + 1))) / avgTypeQ eta (k + 1)

@[simp, grind =]
theorem avgTypeC_zero (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n))
    (eta : ℕ → ℝ) : avgTypeC f x eta 0 = f (x 0) := by rfl

@[simp, grind =]
theorem avgTypeC_succ (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n))
    (eta : ℕ → ℝ) (k : ℕ) :
    avgTypeC f x eta (k + 1) =
      (eta k * avgTypeQ eta k * avgTypeC f x eta k + f (x (k + 1))) /
        avgTypeQ eta (k + 1) := by rfl

theorem avgTypeQ_ge_one {eta : ℕ → ℝ} (heta_nn : ∀ k, 0 ≤ eta k) (k : ℕ) :
    1 ≤ avgTypeQ eta k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [avgTypeQ_succ]
    linarith [mul_nonneg (heta_nn k) (by linarith : 0 ≤ avgTypeQ eta k)]

theorem avgTypeQ_le_inv_one_sub {eta : ℕ → ℝ} {etaMax : ℝ} (heta_nn : ∀ k, 0 ≤ eta k)
    (heta_le : ∀ k, eta k ≤ etaMax) (hetaMax_lt : etaMax < 1) (k : ℕ) :
    avgTypeQ eta k ≤ 1 / (1 - etaMax) := by
  have h1m : 0 < 1 - etaMax := sub_pos.mpr hetaMax_lt
  induction k with
  | zero =>
    rw [avgTypeQ_zero, one_le_div h1m]
    linarith [heta_nn 0, heta_le 0]
  | succ k ih =>
    rw [avgTypeQ_succ]
    have hq_nn : 0 ≤ avgTypeQ eta k := (zero_le_one.trans (avgTypeQ_ge_one heta_nn k))
    have heta_max_nn : 0 ≤ etaMax := (heta_nn k).trans (heta_le k)
    have h1 : eta k * avgTypeQ eta k + 1 ≤ etaMax * (1 / (1 - etaMax)) + 1 := by
      nlinarith [heta_le k]
    have h2 : etaMax * (1 / (1 - etaMax)) + 1 = 1 / (1 - etaMax) := by
      field_simp [h1m.ne']
      ring
    linarith

/-- Convex-combination identity $c_{k+1} = (1 - 1 / q_{k+1}) c_k + f(x^{k+1}) / q_{k+1}$. -/
theorem avgTypeC_eq_convex (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) {eta : ℕ → ℝ} (heta_nn : ∀ k, 0 ≤ eta k) (k : ℕ) :
    avgTypeC f x eta (k + 1) =
      (1 - 1 / avgTypeQ eta (k + 1)) * avgTypeC f x eta k +
        f (x (k + 1)) / avgTypeQ eta (k + 1) := by
  have hq_pos : 0 < avgTypeQ eta (k + 1) := zero_lt_one.trans_le (avgTypeQ_ge_one heta_nn (k + 1))
  rw [avgTypeC_succ, avgTypeQ_succ]
  have heq : 1 - 1 / (eta k * avgTypeQ eta k + 1) =
      eta k * avgTypeQ eta k / (eta k * avgTypeQ eta k + 1) := by
    have hpos : 0 < eta k * avgTypeQ eta k + 1 := by simpa only [avgTypeQ_succ] using hq_pos
    field_simp [hpos.ne']
    ring
  rw [heq]
  ring

/-- Validity of the Zhang–Hager Average-type line search as a non-monotone line-search instance
with $\delta_{\min} = 1 - \eta_{\max} > 0$, $\delta_{k+1} = 1 / q_{k+1}$, and
$\nu_k = c_k - f(x^k)$. -/
theorem avgType_satisfies_nuk {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x w : ℕ → EuclideanSpace ℝ (Fin n)} {tau eta : ℕ → ℝ} {etaMax sigma : ℝ}
    (hsigma : 0 ≤ sigma) (heta_nn : ∀ k, 0 ≤ eta k) (heta_le : ∀ k, eta k ≤ etaMax)
    (hetaMax_lt : etaMax < 1) (htau : ∀ k, 0 ≤ tau k)
    (hdesc : ∀ k, ⟪gradient f (x k), w k - x k⟫_ℝ ≤ 0)
    (hx_succ : ∀ k, x (k + 1) = x k + tau k • (w k - x k))
    (hzhang : ∀ k, f (x k + tau k • (w k - x k)) ≤
      avgTypeC f x eta k + sigma * tau k * ⟪gradient f (x k), w k - x k⟫_ℝ) (k : ℕ) :
    let nu : ℕ → ℝ := fun r ↦ avgTypeC f x eta r - f (x r)
    let delta : ℕ → ℝ := fun r ↦ 1 / avgTypeQ eta r
    0 < 1 - etaMax ∧
    1 - etaMax ≤ delta (k + 1) ∧ delta (k + 1) ≤ 1 ∧
    0 ≤ nu k ∧
    f (x k + tau k • (w k - x k)) ≤
      f (x k) + sigma * tau k * ⟪gradient f (x k), w k - x k⟫_ℝ + nu k ∧
    0 ≤ nu (k + 1) ∧
    nu (k + 1) = (1 - delta (k + 1)) * (f (x k) + nu k - f (x (k + 1))) := by
  intro nu delta
  have h1m_pos : 0 < 1 - etaMax := sub_pos.mpr hetaMax_lt
  have hq_ge : ∀ r, 1 ≤ avgTypeQ eta r := avgTypeQ_ge_one heta_nn
  have hq_le : avgTypeQ eta (k + 1) ≤ 1 / (1 - etaMax) :=
    avgTypeQ_le_inv_one_sub heta_nn heta_le hetaMax_lt (k + 1)
  have hq_pos : 0 < avgTypeQ eta (k + 1) := zero_lt_one.trans_le (hq_ge (k + 1))
  have hdelta_lo : 1 - etaMax ≤ delta (k + 1) := by
    dsimp only [delta]
    rw [le_div_iff₀ hq_pos]
    have hmul := (mul_le_mul_iff_right₀ h1m_pos).mpr hq_le
    rw [one_div, mul_inv_cancel₀ h1m_pos.ne'] at hmul
    linarith
  have hdelta_hi : delta (k + 1) ≤ 1 := (div_le_one hq_pos).mpr (hq_ge (k + 1))
  have hfx_le_c : ∀ r, f (x r) ≤ avgTypeC f x eta r := fun r ↦ by
    induction r with
    | zero => simp [avgTypeC_zero]
    | succ r ih =>
      have hdesc_r : sigma * tau r * ⟪gradient f (x r), w r - x r⟫_ℝ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hsigma (htau r)) (hdesc r)
      have hz_r : f (x (r + 1)) ≤ avgTypeC f x eta r := by
        rw [hx_succ r]
        linarith [hzhang r]
      rw [avgTypeC_eq_convex f x heta_nn r]
      have hq_r : 1 ≤ avgTypeQ eta (r + 1) := hq_ge (r + 1)
      have hq_r_pos : 0 < avgTypeQ eta (r + 1) := zero_lt_one.trans_le hq_r
      have h1d_nn : 0 ≤ 1 - 1 / avgTypeQ eta (r + 1) :=
        sub_nonneg.mpr ((div_le_one hq_r_pos).mpr hq_r)
      have h1 : (1 - 1 / avgTypeQ eta (r + 1)) * f (x (r + 1)) ≤
          (1 - 1 / avgTypeQ eta (r + 1)) * avgTypeC f x eta r :=
        mul_le_mul_of_nonneg_left hz_r h1d_nn
      have hsplit : f (x (r + 1)) =
          (1 - 1 / avgTypeQ eta (r + 1)) * f (x (r + 1)) +
            f (x (r + 1)) / avgTypeQ eta (r + 1) := by
        ring
      linarith
  have hnu_k : 0 ≤ nu k := sub_nonneg.mpr (hfx_le_c k)
  have hnu_succ : 0 ≤ nu (k + 1) := sub_nonneg.mpr (hfx_le_c (k + 1))
  have hnuk_eq : nu (k + 1) = (1 - delta (k + 1)) * (f (x k) + nu k - f (x (k + 1))) := by
    dsimp only [nu, delta]
    rw [avgTypeC_eq_convex f x heta_nn k]
    ring
  refine ⟨h1m_pos, hdelta_lo, hdelta_hi, hnu_k, ?_, hnu_succ, hnuk_eq⟩
  dsimp only [nu]
  linarith [hzhang k]

end Instances

end Papers.arxiv_2106_04786
