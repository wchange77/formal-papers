module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liuquan Yao, Zhichao Liu, Yuan Li, Huazi
   Zhang, Jun Wang, Guiying Yan, Zhiming Ma, "New Partial Orders of Polar Codes for BMSC",
   arXiv:2404.06736 (v1), https://arxiv.org/abs/2404.06736. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_06736.ZOrder

/-!
# Bit-Error Partial Order $\preceq_P$, Path Extension Rules, and Count-Based Criteria

Formalizes Sections 3.1–3.2 and Appendix E of
`paper-PO-ieee-letters.tex` (`arXiv:2404.06736v1`) under
standard Lean axioms:

* Block bounds on $T(W^{1^m 0^n})$ and $T(W^{0^m 1^n})$ (`eq_twiceErrorProb_block_bounds`,
  Eqs. (511)–(514)) and Theorem 3.2 (`thm_0p1s_in_Pe`, `\label{0p1s in Pe}`).
* General $Z_\alpha$-based bounds (`thm_P1_bounds`, Eq. (595)) and Theorem 3.4
  (`thm_P1`, `\label{P1}`).
* One-step and multi-step $T$-based bounds (Propositions 3.6–3.8:
  `prop_bounds_for_T_one_step`, `prop_general_bounds_for_Pe`, `prop_bounds_for_T`) and
  Theorem 3.5 (`thm_theorem_of_Pe`, `\label{theorem of Pe}`).
* Path extension and insertion rules of Theorem 3.6 (`thm_rule_r1`, `thm_rule_r2`,
  `thm_rule_rule2`, `thm_rule_rule3`, `thm_rule`, `\label{rule}`).
* Count-based BEC sufficiency and base chain (`lemma_BECBSC`, `lemma_BECBSC_base_chain`,
  Lemma E.1 and Eq. (1302)) and Corollary 3.5 (`cor_Co3_5_part1`, `cor_Co3_5_part2`, `cor_Co3_5`,
  `\label{Co3.5}`).
-/

public section

noncomputable section

open scoped BigOperators
open InformationTheory

namespace Papers.arxiv_2404_06736

/-! ### 1. General $Z_\alpha$-based error bounds, Theorem 3.2, and Theorem 3.4 -/

private lemma polarBecPoly_cons_true (α : List Bool) (x : ℝ) :
    polarBecPoly (true :: α) x = polarBecPoly α (x ^ 2) := by
  rw [polarBecPoly_cons, polarBecStep_true]

private lemma polarBecPoly_append_false (α : List Bool) (x : ℝ) :
    polarBecPoly (α ++ [false]) x = 1 - (1 - polarBecPoly α x) ^ 2 := by
  rw [polarBecPoly_append, polarBecPoly_cons, polarBecPoly_nil, polarBecStep_false]

/-- Theorem 3.4 bound (Eq. (595)): for every binary-input discrete channel `W` with $x = Z(W)$
and every path `α : List Bool`,
$$Z_0^{-1}(Z_\alpha(Z_1(x))) = 1 - \sqrt{1 - Z_\alpha(x^2)} \le T(W^\alpha) \le Z_\alpha(x).$$ -/
theorem thm_P1_bounds {Y : Type*} [Fintype Y] (W : DiscreteChannel (ZMod 2) Y)
    (α : List Bool) :
    1 - Real.sqrt (1 - polarBecPoly α (bhattacharyyaCoeff W 0 1 ^ 2)) ≤
        twiceErrorProb (polarChannel W α) ∧
      twiceErrorProb (polarChannel W α) ≤ polarBecPoly α (bhattacharyyaCoeff W 0 1) := by
  have heq := eq_bhatt_and_errorProb (polarChannel W α)
  have hsq := polarBecPoly_sq_le_bhattacharyyaCoeff_sq W α
  have hup := (prop_general_bounds_for_Z W α).2
  refine ⟨?_, heq.2.trans hup⟩
  have hsqrt : Real.sqrt (1 - bhattacharyyaCoeff (polarChannel W α) 0 1 ^ 2) ≤
      Real.sqrt (1 - polarBecPoly α (bhattacharyyaCoeff W 0 1 ^ 2)) :=
    Real.sqrt_le_sqrt (by linarith)
  linarith [heq.1]

/-- Equations (511)–(514): BEC-polynomial upper and lower bounds on $T(W^{1^m 0^n})$ and
$T(W^{0^m 1^n})$ for any binary-input discrete channel `W`. -/
theorem eq_twiceErrorProb_block_bounds {Y : Type*} [Fintype Y]
    (W : DiscreteChannel (ZMod 2) Y) (m n : ℕ) :
    (1 - Real.sqrt (1 - polarBecPoly (List.replicate (m + 1) true ++ List.replicate n false)
          (bhattacharyyaCoeff W 0 1)) ≤
        twiceErrorProb (polarChannel W (List.replicate m true ++ List.replicate n false)) ∧
      twiceErrorProb (polarChannel W (List.replicate m true ++ List.replicate n false)) ≤
        polarBecPoly (List.replicate m true ++ List.replicate n false)
          (bhattacharyyaCoeff W 0 1)) ∧
    (1 - Real.sqrt (1 - polarBecPoly (true :: List.replicate m false ++ List.replicate n true)
          (bhattacharyyaCoeff W 0 1)) ≤
        twiceErrorProb (polarChannel W (List.replicate m false ++ List.replicate n true)) ∧
      twiceErrorProb (polarChannel W (List.replicate m false ++ List.replicate n true)) ≤
        polarBecPoly (List.replicate m false ++ List.replicate n true)
          (bhattacharyyaCoeff W 0 1)) := by
  have h1 := thm_P1_bounds W (List.replicate m true ++ List.replicate n false)
  have h2 := thm_P1_bounds W (List.replicate m false ++ List.replicate n true)
  rw [List.replicate_succ, List.cons_append, polarBecPoly_cons_true]
  rw [List.cons_append, polarBecPoly_cons_true]
  exact ⟨h1, h2⟩

/-- Theorem 3.2 (`\label{0p1s in Pe}`): for $p \ge 1$ and $m, n, q \ge 0$, if
$0^m 1^n \preceq_{\mathrm{BEC}} 1^{p-1} 0^{q+1}$, then $0^m 1^n \preceq_P 1^p 0^q$. -/
theorem thm_0p1s_in_Pe.{u} {p n q m : ℕ} (hp : 1 ≤ p)
    (h : PolarBecLE (List.replicate m false ++ List.replicate n true)
      (List.replicate (p - 1) true ++ List.replicate (q + 1) false)) :
    PolarPLE.{u} (List.replicate m false ++ List.replicate n true)
      (List.replicate p true ++ List.replicate q false) := by
  rw [polarPLE_iff_twiceErrorProb]
  intro Y _ W _
  let x : ℝ := bhattacharyyaCoeff W 0 1
  have hx0 : 0 ≤ x := bhattacharyyaCoeff_nonneg W 0 1
  have hx1 : x ≤ 1 := bhattacharyyaCoeff_le_one W 0 1
  have hxsq0 : 0 ≤ x ^ 2 := sq_nonneg x
  have hxsq1 : x ^ 2 ≤ 1 := by nlinarith
  have hblk := eq_twiceErrorProb_block_bounds W
  let s : ℝ := polarBecPoly (List.replicate m false ++ List.replicate n true) (x ^ 2)
  have hs1 : s ≤ 1 := polarBecPoly_le_one _ hxsq0 hxsq1
  have hlo : 1 - Real.sqrt (1 - s) ≤
      twiceErrorProb (polarChannel W (List.replicate m false ++ List.replicate n true)) := by
    have h01 := (hblk m n).2.1
    rwa [List.cons_append, polarBecPoly_cons_true] at h01
  have hup : twiceErrorProb (polarChannel W (List.replicate p true ++ List.replicate q false)) ≤
      polarBecPoly (List.replicate p true ++ List.replicate q false) x :=
    (hblk p q).1.2
  have hbec : polarBecPoly (List.replicate (p - 1) true ++ List.replicate (q + 1) false) (x ^ 2) ≤
      s := (polarBecLE_def _ _).mp h (x ^ 2) hxsq0 hxsq1
  have hstep_b : 1 - (1 - polarBecPoly (List.replicate p true ++ List.replicate q false) x) ^ 2 =
      polarBecPoly (List.replicate (p - 1) true ++ List.replicate (q + 1) false) (x ^ 2) := by
    conv_lhs => rw [← Nat.sub_add_cancel hp, List.replicate_succ, List.cons_append,
      polarBecPoly_cons_true]
    rw [← polarBecPoly_append_false, List.append_assoc, ← List.replicate_succ']
  have hb1 : polarBecPoly (List.replicate p true ++ List.replicate q false) x ≤ 1 :=
    polarBecPoly_le_one _ hx0 hx1
  have hsq : Real.sqrt (1 - s) ^ 2 ≤
      (1 - polarBecPoly (List.replicate p true ++ List.replicate q false) x) ^ 2 := by
    rw [Real.sq_sqrt (sub_nonneg.mpr hs1)]
    linarith
  have hlin : Real.sqrt (1 - s) ≤
      1 - polarBecPoly (List.replicate p true ++ List.replicate q false) x :=
    le_of_pow_le_pow_left₀ (by norm_num) (sub_nonneg.mpr hb1) hsq
  linarith

/-- Theorem 3.4 (`\label{P1}`): if $\gamma \preceq_{\mathrm{BEC}} \alpha$, then
$\gamma 0 \preceq_P 1 \alpha$. -/
theorem thm_P1.{u} {α γ : List Bool} (h : PolarBecLE γ α) :
    PolarPLE.{u} (γ ++ [false]) (true :: α) := by
  rw [polarPLE_iff_twiceErrorProb]
  intro Y _ W _
  let x : ℝ := bhattacharyyaCoeff W 0 1
  have hxsq0 : 0 ≤ x ^ 2 := sq_nonneg x
  have hxsq1 : x ^ 2 ≤ 1 := by
    have h0 := bhattacharyyaCoeff_nonneg W 0 1
    have h1 := bhattacharyyaCoeff_le_one W 0 1
    nlinarith
  have hup : twiceErrorProb (polarChannel W (true :: α)) ≤ polarBecPoly α (x ^ 2) := by
    have := (thm_P1_bounds W (true :: α)).2
    rwa [polarBecPoly_cons_true] at this
  have hlo : polarBecPoly γ (x ^ 2) ≤ twiceErrorProb (polarChannel W (γ ++ [false])) := by
    have hbd := (thm_P1_bounds W (γ ++ [false])).1
    have hγ1 : polarBecPoly γ (x ^ 2) ≤ 1 := polarBecPoly_le_one γ hxsq0 hxsq1
    have hid : 1 - polarBecPoly (γ ++ [false]) (x ^ 2) = (1 - polarBecPoly γ (x ^ 2)) ^ 2 := by
      rw [polarBecPoly_append_false]
      ring
    rwa [hid, Real.sqrt_sq (sub_nonneg.mpr hγ1), sub_sub_cancel] at hbd
  have hbec : polarBecPoly α (x ^ 2) ≤ polarBecPoly γ (x ^ 2) :=
    (polarBecLE_def _ _).mp h (x ^ 2) hxsq0 hxsq1
  exact hup.trans (hbec.trans hlo)

/-! ### 2. $T$-based bounds, Theorem 3.5, and path extension rules (Theorem 3.6) -/

/-- Proposition 3.6 (`\label{bounds for T for one step}`):
$T(W^0) = Z_0(T(W))$ and $Z_1(T(W)) \le T(W^1) \le Z_0(T(W))$. -/
theorem prop_bounds_for_T_one_step {Y : Type*} [Fintype Y]
    (W : DiscreteChannel (ZMod 2) Y) :
    twiceErrorProb (polarUpChannel W) = polarBecStep false (twiceErrorProb W) ∧
      (polarBecStep true (twiceErrorProb W) ≤ twiceErrorProb (polarDownChannel W) ∧
        twiceErrorProb (polarDownChannel W) ≤ polarBecStep false (twiceErrorProb W)) := by
  refine ⟨twiceErrorProb_polarUpChannel W, twiceErrorProb_polarDownChannel_ge W, ?_⟩
  rw [← twiceErrorProb_polarUpChannel W]
  exact twiceErrorProb_le_of_channelDegraded (polarUpChannel_degraded_polarDownChannel W)

/-- Proposition 3.7 (`\label{general bounds for Pe}`): for every binary-input discrete channel
`W` with $x = T(W)$ and every path `α : List Bool`,
$$Z_\alpha(x) \le T(W^\alpha) \le Z_\alpha(\sqrt{Z_0(x)}).$$ -/
theorem prop_general_bounds_for_Pe {Y : Type*} [Fintype Y]
    (W : DiscreteChannel (ZMod 2) Y) (α : List Bool) :
    polarBecPoly α (twiceErrorProb W) ≤ twiceErrorProb (polarChannel W α) ∧
      twiceErrorProb (polarChannel W α) ≤
        polarBecPoly α (Real.sqrt (polarBecStep false (twiceErrorProb W))) := by
  refine ⟨?_, ?_⟩
  · induction α generalizing Y W with
    | nil => rw [polarBecPoly_nil, polarChannel_nil]; rfl
    | cons b α ih =>
      cases b with
      | false =>
        rw [polarBecPoly_cons, polarChannel_cons_false]
        have h1 := ih (polarUpChannel W)
        rwa [twiceErrorProb_polarUpChannel] at h1
      | true =>
        rw [polarBecPoly_cons, polarChannel_cons_true]
        have hstep := twiceErrorProb_polarDownChannel_ge W
        have hs0 : 0 ≤ polarBecStep true (twiceErrorProb W) :=
          polarBecStep_nonneg true (twiceErrorProb_nonneg W) (twiceErrorProb_le_one W)
        have hmono := polarBecPoly_mono α hs0 hstep (twiceErrorProb_le_one _)
        exact hmono.trans (ih (polarDownChannel W))
  · have hz0 : 0 ≤ bhattacharyyaCoeff W 0 1 := bhattacharyyaCoeff_nonneg W 0 1
    have hz1 : bhattacharyyaCoeff W 0 1 ≤ 1 := bhattacharyyaCoeff_le_one W 0 1
    have ht0 : 0 ≤ twiceErrorProb W := twiceErrorProb_nonneg W
    have ht1 : twiceErrorProb W ≤ 1 := twiceErrorProb_le_one W
    have hsub : 1 - twiceErrorProb W ≤ Real.sqrt (1 - bhattacharyyaCoeff W 0 1 ^ 2) := by
      linarith [(eq_bhatt_and_errorProb W).1]
    have hsq : (1 - twiceErrorProb W) ^ 2 ≤ 1 - bhattacharyyaCoeff W 0 1 ^ 2 := by
      calc
        (1 - twiceErrorProb W) ^ 2
          ≤ Real.sqrt (1 - bhattacharyyaCoeff W 0 1 ^ 2) ^ 2 :=
            pow_le_pow_left₀ (sub_nonneg.mpr ht1) hsub 2
        _ = 1 - bhattacharyyaCoeff W 0 1 ^ 2 := Real.sq_sqrt (by nlinarith)
    have hz_le : bhattacharyyaCoeff W 0 1 ≤
        Real.sqrt (polarBecStep false (twiceErrorProb W)) := by
      rw [← Real.sqrt_sq hz0]
      exact Real.sqrt_le_sqrt (by rw [polarBecStep_false]; linarith)
    have hsqrt1 : Real.sqrt (polarBecStep false (twiceErrorProb W)) ≤ 1 :=
      Real.sqrt_le_iff.mpr ⟨zero_le_one, by simpa using polarBecStep_le_one false ht0 ht1⟩
    exact (thm_P1_bounds W α).2.trans (polarBecPoly_mono α hz0 hz_le hsqrt1)

private lemma twiceErrorProb_polarChannel_append {Y : Type*} [Fintype Y]
    (W : DiscreteChannel (ZMod 2) Y) (α γ : List Bool) :
    twiceErrorProb (polarChannel W (α ++ γ)) =
      twiceErrorProb (polarChannel (polarChannel W α) γ) := by
  rw [twiceErrorProb_def, twiceErrorProb_def, binaryErrorProb_polarChannel_append]

private lemma twiceErrorProb_polarChannel_replicate_false {Y : Type*} [Fintype Y]
    (W : DiscreteChannel (ZMod 2) Y) (p : ℕ) :
    twiceErrorProb (polarChannel W (List.replicate p false)) =
      polarBecPoly (List.replicate p false) (twiceErrorProb W) := by
  induction p generalizing Y W with
  | zero => rw [List.replicate_zero, polarChannel_nil, polarBecPoly_nil]; rfl
  | succ p ih =>
    rw [List.replicate_succ, polarChannel_cons_false, polarBecPoly_cons]
    have h1 := ih (polarUpChannel W)
    rwa [twiceErrorProb_polarUpChannel] at h1

private lemma prop_bounds_for_T_cons {Y : Type*} [Fintype Y]
    (W : DiscreteChannel (ZMod 2) Y) (α : List Bool) :
    polarBecPoly (true :: α) (twiceErrorProb W) ≤ twiceErrorProb (polarChannel W (true :: α)) ∧
      twiceErrorProb (polarChannel W (true :: α)) ≤
        polarBecPoly (false :: α) (twiceErrorProb W) := by
  have hgen := prop_general_bounds_for_Pe W (true :: α)
  have h0 : 0 ≤ polarBecStep false (twiceErrorProb W) :=
    polarBecStep_nonneg false (twiceErrorProb_nonneg W) (twiceErrorProb_le_one W)
  refine ⟨hgen.1, hgen.2.trans_eq ?_⟩
  rw [polarBecPoly_cons_true, Real.sq_sqrt h0, polarBecPoly_cons]

/-- Proposition 3.8 (`\label{bounds for T}`, Eqs. (630) and (634)):
$Z_{1\alpha}(T(W)) \le T(W^{1\alpha}) \le Z_{0\alpha}(T(W))$ for any path `α`, and
$Z_{0^p 1 \gamma}(T(W)) \le T(W^{0^p 1 \gamma}) \le Z_{0^{p+1}\gamma}(T(W))$ for any $p \ge 0$
and path `γ`. -/
theorem prop_bounds_for_T {Y : Type*} [Fintype Y] (W : DiscreteChannel (ZMod 2) Y) :
    (∀ α : List Bool,
      polarBecPoly (true :: α) (twiceErrorProb W) ≤
          twiceErrorProb (polarChannel W (true :: α)) ∧
        twiceErrorProb (polarChannel W (true :: α)) ≤
          polarBecPoly (false :: α) (twiceErrorProb W)) ∧
      (∀ (p : ℕ) (γ : List Bool),
        polarBecPoly (List.replicate p false ++ true :: γ) (twiceErrorProb W) ≤
            twiceErrorProb (polarChannel W (List.replicate p false ++ true :: γ)) ∧
          twiceErrorProb (polarChannel W (List.replicate p false ++ true :: γ)) ≤
            polarBecPoly (List.replicate (p + 1) false ++ γ) (twiceErrorProb W)) := by
  refine ⟨prop_bounds_for_T_cons W, fun p γ ↦ ?_⟩
  have hV := prop_bounds_for_T_cons (polarChannel W (List.replicate p false)) γ
  rw [← twiceErrorProb_polarChannel_append, twiceErrorProb_polarChannel_replicate_false,
    ← polarBecPoly_append, ← polarBecPoly_append] at hV
  rw [List.replicate_succ', List.append_assoc, List.singleton_append]
  exact hV

/-- Theorem 3.5 (`\label{theorem of Pe}`):
if $\alpha \preceq_{\mathrm{BEC}} 0^q 0 \tau$, then $\alpha \preceq_P 0^q 1 \tau$. -/
theorem thm_theorem_of_Pe.{u} {α τ : List Bool} {q : ℕ}
    (h : PolarBecLE α (List.replicate q false ++ false :: τ)) :
    PolarPLE.{u} α (List.replicate q false ++ true :: τ) := by
  rw [polarPLE_iff_twiceErrorProb]
  intro Y _ W _
  have hup := ((prop_bounds_for_T W).2 q τ).2
  rw [List.replicate_succ', List.append_assoc] at hup
  have hbec : polarBecPoly (List.replicate q false ++ false :: τ) (twiceErrorProb W) ≤
      polarBecPoly α (twiceErrorProb W) :=
    (polarBecLE_def _ _).mp h (twiceErrorProb W) (twiceErrorProb_nonneg W) (twiceErrorProb_le_one W)
  exact hup.trans (hbec.trans (prop_general_bounds_for_Pe W α).1)

private lemma polarDegradedLE_intro.{u} {α γ : List Bool}
    (h : ∀ {Y : Type u} (W : DiscreteChannel (ZMod 2) Y),
      IsBMSC W → ChannelDegraded (polarChannel W α) (polarChannel W γ)) :
    PolarDegradedLE.{u} α γ :=
  (polarDegradedLE_def α γ).mpr h

private lemma polarDegradedLE_apply.{u} {α γ : List Bool} (h : PolarDegradedLE.{u} α γ)
    {Y : Type u} (W : DiscreteChannel (ZMod 2) Y) (hW : IsBMSC W) :
    ChannelDegraded (polarChannel W α) (polarChannel W γ) :=
  (polarDegradedLE_def α γ).mp h W hW

private lemma polarDegradedLE_append_right.{u} {α γ : List Bool}
    (h : PolarDegradedLE.{u} α γ) (τ : List Bool) :
    PolarDegradedLE.{u} (α ++ τ) (γ ++ τ) :=
  polarDegradedLE_intro fun W hW ↦
    channelDegraded_trans (channelEquiv_def _ _ ▸ polarChannel_append_equiv W α τ).1
      (channelDegraded_trans (polarChannel_degraded_mono τ (polarDegradedLE_apply h W hW))
        (channelEquiv_def _ _ ▸ polarChannel_append_equiv W γ τ).2)

private lemma polarDegradedLE_append_left.{u} {α γ : List Bool}
    (h : PolarDegradedLE.{u} α γ) (τ : List Bool) :
    PolarDegradedLE.{u} (τ ++ α) (τ ++ γ) :=
  polarDegradedLE_intro fun W hW ↦
    channelDegraded_trans (channelEquiv_def _ _ ▸ polarChannel_append_equiv W τ α).1
      (channelDegraded_trans (polarDegradedLE_apply h (polarChannel W τ)
          (isBMSC_polarChannel hW τ))
        (channelEquiv_def _ _ ▸ polarChannel_append_equiv W τ γ).2)

private lemma bhattacharyyaCoeff_polarChannel_replicate_true {Y : Type*} [Fintype Y]
    (W : DiscreteChannel (ZMod 2) Y) (p : ℕ) :
    bhattacharyyaCoeff (polarChannel W (List.replicate p true)) 0 1 =
      bhattacharyyaCoeff W 0 1 ^ (2 ^ p) := by
  induction p generalizing Y W with
  | zero => rw [List.replicate_zero, polarChannel_nil, pow_zero, pow_one]; rfl
  | succ p ih =>
    rw [List.replicate_succ, polarChannel_cons_true]
    have h1 := ih (polarDownChannel W)
    rwa [bhattacharyyaCoeff_polarDownChannel, ← pow_mul, mul_comm 2 (2 ^ p), ← pow_succ] at h1

/-- Theorem 3.6(1) (`\label{rule}`, Eq. (652)): if $\tau_1 \preceq \tau_2$ and
$\alpha \preceq_Z \gamma$, then $\tau_1 \alpha 1^p \preceq_Z \tau_2 \gamma 1^p$. -/
theorem thm_rule_r1.{u} {τ₁ τ₂ α γ : List Bool} {p : ℕ}
    (hτ : PolarDegradedLE.{u} τ₁ τ₂) (hαγ : PolarZLE.{u} α γ) :
    PolarZLE.{u} (τ₁ ++ α ++ List.replicate p true) (τ₂ ++ γ ++ List.replicate p true) := by
  rw [polarZLE_iff]
  intro Y _ W hW
  have h1 : bhattacharyyaCoeff (polarChannel W (τ₁ ++ γ ++ List.replicate p true)) 0 1 ≤
      bhattacharyyaCoeff (polarChannel W (τ₁ ++ α ++ List.replicate p true)) 0 1 := by
    rw [bhattacharyyaCoeff_polarChannel_append, bhattacharyyaCoeff_polarChannel_replicate_true,
      bhattacharyyaCoeff_polarChannel_append, bhattacharyyaCoeff_polarChannel_append,
      bhattacharyyaCoeff_polarChannel_replicate_true, bhattacharyyaCoeff_polarChannel_append]
    exact pow_le_pow_left₀ (bhattacharyyaCoeff_nonneg _ 0 1)
      ((polarZLE_iff _ _).mp hαγ (polarChannel W τ₁) (isBMSC_polarChannel hW τ₁)) (2 ^ p)
  have h2 : bhattacharyyaCoeff (polarChannel W (τ₂ ++ (γ ++ List.replicate p true))) 0 1 ≤
      bhattacharyyaCoeff (polarChannel W (τ₁ ++ (γ ++ List.replicate p true))) 0 1 :=
    (polarZLE_iff _ _).mp
      (polarZLE_of_polarDegradedLE
        (polarDegradedLE_append_right hτ (γ ++ List.replicate p true))) W hW
  rw [← List.append_assoc, ← List.append_assoc] at h2
  exact h2.trans h1

/-- Theorem 3.6(2) (`\label{rule}`, Eq. (655)): if $\tau_1 \preceq \tau_2$ and
$\alpha \preceq_P \gamma$, then $\tau_1 \alpha 0^p \preceq_P \tau_2 \gamma 0^p$. -/
theorem thm_rule_r2.{u} {τ₁ τ₂ α γ : List Bool} {p : ℕ}
    (hτ : PolarDegradedLE.{u} τ₁ τ₂) (hαγ : PolarPLE.{u} α γ) :
    PolarPLE.{u} (τ₁ ++ α ++ List.replicate p false) (τ₂ ++ γ ++ List.replicate p false) := by
  rw [polarPLE_iff_twiceErrorProb]
  intro Y _ W hW
  have h1 : twiceErrorProb (polarChannel W (τ₁ ++ γ ++ List.replicate p false)) ≤
      twiceErrorProb (polarChannel W (τ₁ ++ α ++ List.replicate p false)) := by
    rw [twiceErrorProb_polarChannel_append, twiceErrorProb_polarChannel_replicate_false,
      twiceErrorProb_polarChannel_append, twiceErrorProb_polarChannel_append,
      twiceErrorProb_polarChannel_replicate_false, twiceErrorProb_polarChannel_append]
    have hle := (polarPLE_iff_twiceErrorProb _ _).mp hαγ (polarChannel W τ₁)
      (isBMSC_polarChannel hW τ₁)
    exact polarBecPoly_mono (List.replicate p false) (twiceErrorProb_nonneg _) hle
      (twiceErrorProb_le_one _)
  have h2 : twiceErrorProb (polarChannel W (τ₂ ++ (γ ++ List.replicate p false))) ≤
      twiceErrorProb (polarChannel W (τ₁ ++ (γ ++ List.replicate p false))) :=
    twiceErrorProb_le_of_channelDegraded
      (polarDegradedLE_apply (polarDegradedLE_append_right hτ (γ ++ List.replicate p false))
        W hW)
  rw [← List.append_assoc, ← List.append_assoc] at h2
  exact h2.trans h1

private lemma count_rep_append_left (a b : ℕ) (x y : Bool) (hxy : x ≠ y) :
    (List.replicate a x ++ List.replicate b y).count x = a := by
  cases x <;> cases y <;> simp_all [List.count_append, List.count_replicate]

private lemma count_rep_append_right (a b : ℕ) (x y : Bool) (hxy : x ≠ y) :
    (List.replicate a x ++ List.replicate b y).count y = b := by
  cases x <;> cases y <;> simp_all [List.count_append, List.count_replicate]

private lemma polarDegradedLE_rep_false_true_swap.{u} (s t : ℕ) :
    PolarDegradedLE.{u} (List.replicate s false ++ List.replicate t true)
      (List.replicate t true ++ List.replicate s false) :=
  polarDegradedLE_intro fun W _ ↦ by
    have h := polarChannel_degraded_count_upper W (List.replicate s false ++ List.replicate t true)
    rwa [count_rep_append_right _ _ false true (by decide),
      count_rep_append_left _ _ false true (by decide)] at h

private lemma polarDegradedLE_rep_true_false_swap.{u} (t r : ℕ) :
    PolarDegradedLE.{u} (List.replicate t false ++ List.replicate r true)
      (List.replicate r true ++ List.replicate t false) :=
  polarDegradedLE_intro fun W _ ↦ by
    have h := polarChannel_degraded_count_lower W (List.replicate r true ++ List.replicate t false)
    rwa [count_rep_append_right _ _ true false (by decide),
      count_rep_append_left _ _ true false (by decide)] at h

private lemma polarDegradedLE_rep_false_append.{u} (p : ℕ) (b : Bool) :
    PolarDegradedLE.{u} (List.replicate p false ++ [b]) ([b] ++ List.replicate p false) :=
  polarDegradedLE_intro fun W _ ↦ by
    cases b with
    | false => rw [← List.replicate_succ', List.singleton_append, ← List.replicate_succ]
    | true => exact polarChannel_degraded_append_true W (List.replicate p false)

private lemma polarDegradedLE_cons_rep_true.{u} (q : ℕ) (b : Bool) :
    PolarDegradedLE.{u} ([b] ++ List.replicate q true) (List.replicate q true ++ [b]) :=
  polarDegradedLE_intro fun W _ ↦ by
    cases b with
    | false => exact polarChannel_degraded_zero_cons W (List.replicate q true)
    | true => rw [List.singleton_append, ← List.replicate_succ, List.replicate_succ']

private lemma polarZLE_insert_bit_rule2.{u} {p q r s : ℕ} {α γ : List Bool} (b : Bool)
    (h : PolarZLE.{u} (List.replicate p false ++ α ++ List.replicate r true)
      (List.replicate q true ++ γ ++ List.replicate s false)) :
    PolarZLE.{u} (List.replicate p false ++ [b] ++ α ++ List.replicate r true)
      (List.replicate q true ++ [b] ++ γ ++ List.replicate s false) := by
  have hr := thm_rule_r1 (τ₁ := [b]) (τ₂ := [b]) (p := 0) (polarDegradedLE_refl [b]) h
  simp only [List.replicate_zero, List.append_nil] at hr
  have hL := polarZLE_of_polarDegradedLE
    (polarDegradedLE_append_right (polarDegradedLE_rep_false_append.{u} p b)
      (α ++ List.replicate r true))
  have hR := polarZLE_of_polarDegradedLE
    (polarDegradedLE_append_right (polarDegradedLE_cons_rep_true.{u} q b)
      (γ ++ List.replicate s false))
  simp only [List.append_assoc] at hL hR hr ⊢
  exact polarZLE_trans hL (polarZLE_trans hr hR)

private lemma polarPLE_insert_bit_rule3.{u} {p q r s : ℕ} {α γ : List Bool} (b : Bool)
    (h : PolarPLE.{u} (List.replicate p false ++ α ++ List.replicate r true)
      (List.replicate q true ++ γ ++ List.replicate s false)) :
    PolarPLE.{u} (List.replicate p false ++ [b] ++ α ++ List.replicate r true)
      (List.replicate q true ++ [b] ++ γ ++ List.replicate s false) := by
  have hr := thm_rule_r2 (τ₁ := [b]) (τ₂ := [b]) (p := 0) (polarDegradedLE_refl [b]) h
  simp only [List.replicate_zero, List.append_nil] at hr
  have hL := polarPLE_of_polarDegradedLE
    (polarDegradedLE_append_right (polarDegradedLE_rep_false_append.{u} p b)
      (α ++ List.replicate r true))
  have hR := polarPLE_of_polarDegradedLE
    (polarDegradedLE_append_right (polarDegradedLE_cons_rep_true.{u} q b)
      (γ ++ List.replicate s false))
  simp only [List.append_assoc] at hL hR hr ⊢
  exact polarPLE_trans hL (polarPLE_trans hr hR)

/-- Theorem 3.6(3) (`\label{rule}`, Eq. (661)):
if $0^p \alpha 1^r \preceq_Z 1^q \gamma 0^s$, then
$0^p \tau \alpha 1^t 1^r \preceq_Z 1^q \tau \gamma 1^t 0^s$. -/
theorem thm_rule_rule2.{u} {p q r s t : ℕ} {α γ τ : List Bool}
    (h : PolarZLE.{u} (List.replicate p false ++ α ++ List.replicate r true)
      (List.replicate q true ++ γ ++ List.replicate s false)) :
    PolarZLE.{u}
      (List.replicate p false ++ τ ++ α ++ List.replicate t true ++ List.replicate r true)
      (List.replicate q true ++ τ ++ γ ++ List.replicate t true ++ List.replicate s false) := by
  have ht0 : PolarZLE.{u} (List.replicate p false ++ (α ++ List.replicate t true) ++
        List.replicate r true)
      (List.replicate q true ++ (γ ++ List.replicate t true) ++ List.replicate s false) := by
    have hr := thm_rule_r1 (τ₁ := []) (τ₂ := []) (p := t) (polarDegradedLE_refl []) h
    have hL : List.replicate p false ++ (α ++ List.replicate t true) ++ List.replicate r true =
        List.replicate p false ++ α ++ List.replicate r true ++ List.replicate t true := by
      simp only [List.append_assoc, ← List.replicate_add, add_comm t r]
    have hR := polarZLE_of_polarDegradedLE
      (polarDegradedLE_append_left (polarDegradedLE_rep_false_true_swap.{u} s t)
        (List.replicate q true ++ γ))
    simp only [List.nil_append, List.append_assoc] at hr hR
    rw [hL]
    simpa only [List.append_assoc] using polarZLE_trans hr hR
  have hrec : ∀ (τ' : List Bool), PolarZLE.{u}
      (List.replicate p false ++ τ' ++ (α ++ List.replicate t true) ++ List.replicate r true)
      (List.replicate q true ++ τ' ++ (γ ++ List.replicate t true) ++ List.replicate s false) := by
    intro τ'
    induction τ' with
    | nil => simpa using ht0
    | cons b τ' ih =>
      simpa only [List.cons_append, List.nil_append, List.append_assoc] using
        polarZLE_insert_bit_rule2 b (α := τ' ++ α ++ List.replicate t true)
          (γ := τ' ++ γ ++ List.replicate t true) (by simpa only [List.append_assoc] using ih)
  simpa only [List.append_assoc] using hrec τ

/-- Theorem 3.6(4) (`\label{rule}`, Eq. (664)):
if $0^p \alpha 1^r \preceq_P 1^q \gamma 0^s$, then
$0^p \tau \alpha 0^t 1^r \preceq_P 1^q \tau \gamma 0^t 0^s$. -/
theorem thm_rule_rule3.{u} {p q r s t : ℕ} {α γ τ : List Bool}
    (h : PolarPLE.{u} (List.replicate p false ++ α ++ List.replicate r true)
      (List.replicate q true ++ γ ++ List.replicate s false)) :
    PolarPLE.{u}
      (List.replicate p false ++ τ ++ α ++ List.replicate t false ++ List.replicate r true)
      (List.replicate q true ++ τ ++ γ ++ List.replicate t false ++ List.replicate s false) := by
  have ht0 : PolarPLE.{u} (List.replicate p false ++ (α ++ List.replicate t false) ++
        List.replicate r true)
      (List.replicate q true ++ (γ ++ List.replicate t false) ++ List.replicate s false) := by
    have hr := thm_rule_r2 (τ₁ := []) (τ₂ := []) (p := t) (polarDegradedLE_refl []) h
    have hL := polarPLE_of_polarDegradedLE
      (polarDegradedLE_append_left (polarDegradedLE_rep_true_false_swap.{u} t r)
        (List.replicate p false ++ α))
    have hR : [] ++ (List.replicate q true ++ γ ++ List.replicate s false) ++
        List.replicate t false =
        List.replicate q true ++ (γ ++ List.replicate t false) ++ List.replicate s false := by
      simp only [List.nil_append, List.append_assoc, ← List.replicate_add, add_comm s t]
    simp only [List.nil_append, List.append_assoc] at hL hr hR
    simp only [List.append_assoc]
    rw [← hR]
    exact polarPLE_trans hL (by simpa only [List.nil_append, List.append_assoc] using hr)
  have hrec : ∀ (τ' : List Bool), PolarPLE.{u}
      (List.replicate p false ++ τ' ++ (α ++ List.replicate t false) ++ List.replicate r true)
      (List.replicate q true ++ τ' ++ (γ ++ List.replicate t false) ++ List.replicate s false) := by
    intro τ'
    induction τ' with
    | nil => simpa using ht0
    | cons b τ' ih =>
      simpa only [List.cons_append, List.nil_append, List.append_assoc] using
        polarPLE_insert_bit_rule3 b (α := τ' ++ α ++ List.replicate t false)
          (γ := τ' ++ γ ++ List.replicate t false) (by simpa only [List.append_assoc] using ih)
  simpa only [List.append_assoc] using hrec τ

/-- Theorem 3.6 (`\label{rule}`): combined path extension and middle-insertion rules for
$\preceq_Z$ and $\preceq_P$. -/
theorem thm_rule.{u} (τ₁ τ₂ α γ τ : List Bool) (p q r s t : ℕ) :
    (PolarDegradedLE.{u} τ₁ τ₂ → PolarZLE.{u} α γ →
      PolarZLE.{u} (τ₁ ++ α ++ List.replicate p true) (τ₂ ++ γ ++ List.replicate p true)) ∧
    (PolarDegradedLE.{u} τ₁ τ₂ → PolarPLE.{u} α γ →
      PolarPLE.{u} (τ₁ ++ α ++ List.replicate p false) (τ₂ ++ γ ++ List.replicate p false)) ∧
    (PolarZLE.{u} (List.replicate p false ++ α ++ List.replicate r true)
        (List.replicate q true ++ γ ++ List.replicate s false) →
      PolarZLE.{u} (List.replicate p false ++ τ ++ α ++ List.replicate t true ++
          List.replicate r true)
        (List.replicate q true ++ τ ++ γ ++ List.replicate t true ++
          List.replicate s false)) ∧
    (PolarPLE.{u} (List.replicate p false ++ α ++ List.replicate r true)
        (List.replicate q true ++ γ ++ List.replicate s false) →
      PolarPLE.{u} (List.replicate p false ++ τ ++ α ++ List.replicate t false ++
          List.replicate r true)
        (List.replicate q true ++ τ ++ γ ++ List.replicate t false ++
          List.replicate s false)) :=
  ⟨fun h1 h2 ↦ thm_rule_r1 h1 h2, fun h1 h2 ↦ thm_rule_r2 h1 h2,
    fun h ↦ thm_rule_rule2 h, fun h ↦ thm_rule_rule3 h⟩

/-! ### 3. Count-based BEC sufficiency (Lemma E.1) and Corollary 3.5 -/

private lemma count_true_add_count_false (α : List Bool) :
    α.count true + α.count false = α.length := by
  induction α with
  | nil => simp
  | cons b α ih => cases b <;> simp <;> omega

private lemma count_bitInv_false (α : List Bool) : (bitInv α).count false = α.count true := by
  induction α with
  | nil => simp
  | cons b α ih => cases b <;> simp [ih]

private lemma count_bitInv_true (α : List Bool) : (bitInv α).count true = α.count false := by
  induction α with
  | nil => simp
  | cons b α ih => cases b <;> simp [ih]

private lemma two_pow_add_le_of_le_logb_sub_logb {k n : ℕ} (hk : 1 ≤ k)
    (hlog : (k : ℝ) ≤ Real.logb 2 ((n : ℝ) - Real.logb 2 n)) :
    2 ^ k + k ≤ n := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp only [CharP.cast_eq_zero, Real.logb_zero, sub_self] at hlog
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hlogn_nn : 0 ≤ Real.logb 2 (n : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hn1)
  have hlogn_lt : Real.logb 2 (n : ℝ) < (n : ℝ) := by
    have hn_lt : (n : ℝ) < (2 : ℝ) ^ (n : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast Nat.lt_two_pow_self
    calc
      Real.logb 2 (n : ℝ)
        < Real.logb 2 ((2 : ℝ) ^ (n : ℝ)) := Real.logb_lt_logb (by norm_num) hn_pos hn_lt
      _ = (n : ℝ) := Real.logb_rpow (by norm_num) (by norm_num)
  have hsub_pos : 0 < (n : ℝ) - Real.logb 2 (n : ℝ) := sub_pos.mpr hlogn_lt
  have hrpow : (2 : ℝ) ^ k ≤ (n : ℝ) - Real.logb 2 (n : ℝ) := by
    have h1 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hlog
    rwa [Real.rpow_logb (by norm_num) (by norm_num) hsub_pos, Real.rpow_natCast] at h1
  have hk_le_logn : (k : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    rw [← Real.logb_rpow (b := 2) (x := (k : ℝ)) (by norm_num) (by norm_num)]
    refine (Real.logb_le_logb (by norm_num) (by positivity) hn_pos).mpr ?_
    rw [Real.rpow_natCast]
    linarith
  have hreal : ((2 ^ k + k : ℕ) : ℝ) ≤ (n : ℝ) := by
    push_cast
    linarith
  exact_mod_cast hreal

/-- Lemma E.1 (`\label{BECBSC}`): if $|\gamma| = |\alpha|$, $n_0(\gamma) \ge n_1(\alpha)$
(equivalently $n_1(\gamma) \le n_0(\alpha)$), and $n_0(\alpha) \le \log_2 n_1(\alpha)$, then
$\gamma \preceq_{\mathrm{BEC}} \alpha$. -/
theorem lemma_BECBSC {α γ : List Bool} (hlen : γ.length = α.length)
    (hzero : α.count true ≤ γ.count false)
    (hlog : (α.count false : ℝ) ≤ Real.logb 2 (α.count true)) :
    PolarBecLE γ α := by
  have hsum := count_true_add_count_false α
  rcases Nat.eq_zero_or_pos (α.count true) with hm0 | hm_pos
  · have hk0 : α.count false = 0 := by
      rw [hm0, Nat.cast_zero, Real.logb_zero] at hlog
      have : α.count false ≤ 0 := by exact_mod_cast hlog
      omega
    have hα0 : α.length = 0 := by omega
    have hγ0 : γ.length = 0 := by omega
    rw [List.length_eq_zero_iff] at hα0 hγ0
    rw [hα0, hγ0]
  · have hm_r : (0 : ℝ) < (α.count true : ℝ) := by exact_mod_cast hm_pos
    have hrpow : (2 : ℝ) ^ α.count false ≤ (α.count true : ℝ) := by
      have h1 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hlog
      rwa [Real.rpow_logb (by norm_num) (by norm_num) hm_r, Real.rpow_natCast] at h1
    have h2k_nat : 2 ^ α.count false ≤ α.count true := by exact_mod_cast hrpow
    have h2k : 2 ^ α.count false + α.count false ≤ α.length := by omega
    have hcount : α.length - α.count false ≤ γ.count false := by omega
    exact polarBecLE_of_count_le hlen.symm h2k hcount

/-- Equation (1302): under $n_0(\alpha) \le \log_2(n - \log_2 n)$ where $n = |\alpha|$,
$$\bar{\alpha} \preceq_{\mathrm{BEC}} 1^{n_0(\alpha)} 0^{n_1(\alpha)} \preceq_{\mathrm{BEC}}
0^{n_0(\alpha)} 1^{n_1(\alpha)} \preceq_{\mathrm{BEC}} \alpha.$$ -/
theorem lemma_BECBSC_base_chain :
    ∀ {α : List Bool},
      (α.count false : ℝ) ≤ Real.logb 2 ((α.length : ℝ) - Real.logb 2 α.length) →
      PolarBecLE (bitInv α)
          (List.replicate (α.count false) true ++ List.replicate (α.count true) false) ∧
        PolarBecLE (List.replicate (α.count false) true ++ List.replicate (α.count true) false)
          (List.replicate (α.count false) false ++ List.replicate (α.count true) true) ∧
        PolarBecLE (List.replicate (α.count false) false ++ List.replicate (α.count true) true)
          α := by
  intro α hlog
  have hsum := count_true_add_count_false α
  have hleft : PolarBecLE (bitInv α)
      (List.replicate (α.count false) true ++ List.replicate (α.count true) false) :=
    polarBecLE_of_channelDegraded fun hε0 hε1 ↦ by
      have h := polarChannel_degraded_count_upper (becChannel _ hε0 hε1) (bitInv α)
      rwa [count_bitInv_true, count_bitInv_false] at h
  have hright : PolarBecLE
      (List.replicate (α.count false) false ++ List.replicate (α.count true) true) α :=
    polarBecLE_of_channelDegraded fun hε0 hε1 ↦
      polarChannel_degraded_count_lower (becChannel _ hε0 hε1) α
  refine ⟨hleft, ?_, hright⟩
  rcases Nat.eq_zero_or_pos (α.count false) with hk0 | hk_pos
  · have hlen_eq : α.count true = α.length := by omega
    simp only [hk0, List.replicate_zero, List.nil_append, hlen_eq]
    exact polarBecLE_of_channelDegraded fun hε0 hε1 ↦ by
      have h := polarChannel_degraded_rep_true_false_of_le (becChannel _ hε0 hε1)
        (a := 0) (b := α.length) (c := α.length) (d := 0) (Nat.add_comm 0 _) (Nat.zero_le _)
      rw [List.replicate_zero, List.replicate_zero, List.nil_append, List.append_nil] at h
      exact h
  · have h2k : 2 ^ α.count false + α.count false ≤ α.length :=
      two_pow_add_le_of_le_logb_sub_logb hk_pos hlog
    refine polarBecLE_of_count_le (by simp) ?_ ?_
    · rw [List.length_append, List.length_replicate, List.length_replicate,
        count_rep_append_left _ _ false true (by decide)]
      omega
    · rw [List.length_append, List.length_replicate, List.length_replicate,
        count_rep_append_left _ _ false true (by decide),
        count_rep_append_right _ _ true false (by decide)]
      omega

private lemma prefix_count_true_le_of_count_true_le {α γ : List Bool} (hlen : γ.length = α.length)
    (hτ : α.count true ≤ (γ.take (γ.length - 1)).count false) :
    (γ.take (γ.length - 1)).count true ≤ α.count false - 1 := by
  have hα := count_true_add_count_false α
  have hτsum := count_true_add_count_false (γ.take (γ.length - 1))
  have hτlen : (γ.take (γ.length - 1)).length = γ.length - 1 := by simp [List.length_take]
  omega

/-- Corollary 3.5(1) (`\label{Co3.5}`, Eq. (686)): if
$n_0(\alpha) \le \log_2(n - \log_2 n)$ and the $(n-1)$-prefix $\tau = \gamma_1\cdots\gamma_{n-1}$
of a length-$n$ path $\gamma$ satisfies $n_0(\tau) \ge n_1(\alpha)$ (whence
$n_1(\tau) \le n_0(\alpha) - 1$), then $\gamma \preceq_Z \alpha$. -/
theorem cor_Co3_5_part1.{u} {α γ : List Bool} (hlen : γ.length = α.length)
    (hlog : (α.count false : ℝ) ≤ Real.logb 2 ((α.length : ℝ) - Real.logb 2 α.length))
    (hτ : α.count true ≤ (γ.take (γ.length - 1)).count false) :
    PolarZLE.{u} γ α := by
  rcases Nat.eq_zero_or_pos α.length with hn0 | hn_pos
  · have hγ0 : γ.length = 0 := by omega
    rw [List.length_eq_zero_iff] at hn0 hγ0
    rw [hn0, hγ0]
  · have hαsum := count_true_add_count_false α
    have hτsum := count_true_add_count_false (γ.take (γ.length - 1))
    have hτlen : (γ.take (γ.length - 1)).length = α.length - 1 := by simp [List.length_take, hlen]
    have hτ_true := prefix_count_true_le_of_count_true_le hlen hτ
    have hk1 : 1 ≤ α.count false := by omega
    have hchain := (lemma_BECBSC_base_chain hlog).2.1
    have hmid_bec : PolarBecLE
        (true :: (List.replicate (α.count false - 1) true ++ List.replicate (α.count true) false ++
          [true]))
        ((List.replicate (α.count false) false ++ List.replicate (α.count true) true) ++
          [true]) := by
      have h1 := polarBecLE_append_right hchain [true]
      conv_lhs => rw [← List.cons_append, ← List.cons_append, ← List.replicate_succ,
        Nat.sub_add_cancel hk1]
      exact h1
    have hmid_z : PolarZLE.{u}
        (List.replicate (α.count false - 1) true ++ List.replicate (α.count true) false ++ [true])
        (List.replicate (α.count false) false ++ List.replicate (α.count true) true) :=
      prop_d_1 hmid_bec
    have hright_z : PolarZLE.{u}
        (List.replicate (α.count false) false ++ List.replicate (α.count true) true) α :=
      polarZLE_of_polarDegradedLE (polarDegradedLE_intro fun W _ ↦
        polarChannel_degraded_count_lower W α)
    have hγ_split : ∃ b : Bool, γ = γ.take (γ.length - 1) ++ [b] := by
      have hdlen : (γ.drop (γ.length - 1)).length = 1 := by simp [hlen]; omega
      rcases hd : γ.drop (γ.length - 1) with _ | ⟨b, _ | _⟩
      · simp [hd] at hdlen
      · refine ⟨b, ?_⟩
        have htd := List.take_append_drop (γ.length - 1) γ
        rw [hd] at htd
        exact htd.symm
      · simp [hd] at hdlen
    obtain ⟨b, hb⟩ := hγ_split
    have hleft_deg : PolarDegradedLE.{u} γ
        (List.replicate (α.count false - 1) true ++ List.replicate (α.count true) false ++
          [true]) :=
      polarDegradedLE_intro fun W _ ↦ by
        rw [hb]
        have hτ_deg : ChannelDegraded (polarChannel W (γ.take (γ.length - 1)))
            (polarChannel W
              (List.replicate (α.count false - 1) true ++ List.replicate (α.count true) false)) :=
          channelDegraded_trans (polarChannel_degraded_count_upper W _)
            (polarChannel_degraded_rep_true_false_of_le W (by omega) hτ_true)
        have hb_deg : ∀ {Y' : Type u} (V : DiscreteChannel (ZMod 2) Y'),
            ChannelDegraded (polarChannel V [b]) (polarChannel V [true]) := fun V ↦ by
          cases b with
          | false =>
            rw [polarChannel_singleton_false, polarChannel_singleton_true]
            exact polarUpChannel_degraded_polarDownChannel V
          | true => exact channelDegraded_refl _
        exact channelDegraded_trans
          (channelEquiv_def _ _ ▸ polarChannel_append_equiv W (γ.take (γ.length - 1)) [b]).1
          (channelDegraded_trans
            (channelDegraded_trans (polarChannel_degraded_mono [b] hτ_deg) (hb_deg _))
            (channelEquiv_def _ _ ▸ polarChannel_append_equiv W _ [true]).2)
    exact polarZLE_trans (polarZLE_of_polarDegradedLE hleft_deg) (polarZLE_trans hmid_z hright_z)

private lemma count_true_le_add_one_of_le_count_false {α γ : List Bool} (hlen : γ.length = α.length)
    (hγ : α.count true - 1 ≤ γ.count false) :
    γ.count true ≤ α.count false + 1 := by
  have hα := count_true_add_count_false α
  have hγsum := count_true_add_count_false γ
  omega

/-- Corollary 3.5(2) (`\label{Co3.5}`, Eq. (696)): if
$n_0(\alpha) \le \log_2(n - \log_2 n) - 1$ and $n_0(\gamma) \ge n_1(\alpha) - 1$ (whence
$n_1(\gamma) \le n_0(\alpha) + 1$) with $|\gamma| = |\alpha|$, then $\gamma \preceq_P \alpha$. -/
theorem cor_Co3_5_part2.{u} {α γ : List Bool} (hlen : γ.length = α.length)
    (hlog : (α.count false : ℝ) ≤ Real.logb 2 ((α.length : ℝ) - Real.logb 2 α.length) - 1)
    (hγ : α.count true - 1 ≤ γ.count false) :
    PolarPLE.{u} γ α := by
  have hαsum := count_true_add_count_false α
  have hγsum := count_true_add_count_false γ
  have hlog' : ((α.count false + 1 : ℕ) : ℝ) ≤
      Real.logb 2 ((α.length : ℝ) - Real.logb 2 α.length) := by
    push_cast
    linarith
  have h2k : 2 ^ (α.count false + 1) + (α.count false + 1) ≤ α.length :=
    two_pow_add_le_of_le_logb_sub_logb (by omega) hlog'
  have hm1 : 1 ≤ α.count true := by
    have hpow : 2 ≤ 2 ^ (α.count false + 1) :=
      Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : 1 ≤ α.count false + 1)
    omega
  have hbec : PolarBecLE
      (List.replicate (α.count false + 1) true ++ List.replicate (α.count true - 1) false)
      (List.replicate (α.count false) false ++
        false :: List.replicate (α.count true - 1) true) := by
    rw [← List.singleton_append, ← List.append_assoc, ← List.replicate_succ']
    refine polarBecLE_of_count_le ?_ ?_ ?_
    · simp only [List.length_append, List.length_replicate]
    · rw [List.length_append, List.length_replicate, List.length_replicate,
        count_rep_append_left _ _ false true (by decide)]
      omega
    · rw [List.length_append, List.length_replicate, List.length_replicate,
        count_rep_append_left _ _ false true (by decide),
        count_rep_append_right _ _ true false (by decide)]
      omega
  have hmid_p : PolarPLE.{u}
      (List.replicate (α.count false + 1) true ++ List.replicate (α.count true - 1) false)
      (List.replicate (α.count false) false ++ List.replicate (α.count true) true) := by
    have hthm := thm_theorem_of_Pe.{u} hbec
    rwa [← List.replicate_succ, Nat.sub_add_cancel hm1] at hthm
  have hγ_true := count_true_le_add_one_of_le_count_false hlen hγ
  have hleft_p : PolarPLE.{u} γ
      (List.replicate (α.count false + 1) true ++ List.replicate (α.count true - 1) false) :=
    polarPLE_of_polarDegradedLE (polarDegradedLE_intro fun W _ ↦
      channelDegraded_trans (polarChannel_degraded_count_upper W γ)
        (polarChannel_degraded_rep_true_false_of_le W (by omega) hγ_true))
  have hright_p : PolarPLE.{u}
      (List.replicate (α.count false) false ++ List.replicate (α.count true) true) α :=
    polarPLE_of_polarDegradedLE (polarDegradedLE_intro fun W _ ↦
      polarChannel_degraded_count_lower W α)
  exact polarPLE_trans hleft_p (polarPLE_trans hmid_p hright_p)

/-- Corollary 3.5 (`\label{Co3.5}`): combined count-based criteria for $\preceq_Z$ and
$\preceq_P$. -/
theorem cor_Co3_5.{u} (α : List Bool) :
    ((α.count false : ℝ) ≤ Real.logb 2 ((α.length : ℝ) - Real.logb 2 α.length) →
      ∀ γ : List Bool, γ.length = α.length →
        α.count true ≤ (γ.take (γ.length - 1)).count false → PolarZLE.{u} γ α) ∧
    ((α.count false : ℝ) ≤ Real.logb 2 ((α.length : ℝ) - Real.logb 2 α.length) - 1 →
      ∀ γ : List Bool, γ.length = α.length →
        α.count true - 1 ≤ γ.count false → PolarPLE.{u} γ α) :=
  ⟨fun hlog _ hlen hτ ↦ cor_Co3_5_part1.{u} hlen hlog hτ,
   fun hlog _ hlen hγ ↦ cor_Co3_5_part2.{u} hlen hlog hγ⟩

end Papers.arxiv_2404_06736

end
