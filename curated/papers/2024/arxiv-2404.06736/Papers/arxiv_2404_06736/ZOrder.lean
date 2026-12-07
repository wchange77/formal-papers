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

public import Papers.arxiv_2404_06736.Defs

/-!
# Bhattacharyya Partial Order $\preceq_Z$ and General Bhattacharyya Bounds

Formalizes Section 3.1 and Appendices A–D of
`paper-PO-ieee-letters.tex` (`arXiv:2404.06736v1`) under
standard Lean axioms:

* Proposition 3.3 (`\label{general bounds for Z}`, Eq. (542)) and its squared inductive step
  `polarBecPoly_sq_le_bhattacharyyaCoeff_sq`.
* Proposition 3.2 (`\label{BMS from BEC}`, Eqs. (491)–(492)) and the iterated $L_0^{(k)}$
  bounds of Appendix A (`\label{pf of main prop}`, Eqs. (1034), (1037)).
* Theorem 3.1 (`\label{0r1s<1p0q}`) and the special case $01 \preceq_Z 10$.
* Theorem 3.3 (`\label{PO Z from cancel 1}`), Proposition 3.4 (`\label{d 1}`),
  Proposition 3.5 (`\label{r<_z1a}`), BEC cancellation equivalences, and the three-way
  equivalence `appendix_D_tfae` of Appendix D (`\label{pf Z}`).
-/

public section

noncomputable section

open scoped BigOperators
open InformationTheory

namespace Papers.arxiv_2404_06736

/-! ### 1. BEC polynomial identities and general Bhattacharyya bounds (Proposition 3.3) -/

private lemma polarBecPoly_cons_true (α : List Bool) (x : ℝ) :
    polarBecPoly (true :: α) x = polarBecPoly α (x ^ 2) := by
  rw [polarBecPoly_cons, polarBecStep_true]

private lemma polarBecPoly_append_true (α : List Bool) (x : ℝ) :
    polarBecPoly (α ++ [true]) x = polarBecPoly α x ^ 2 := by
  rw [polarBecPoly_append, polarBecPoly_cons, polarBecPoly_nil, polarBecStep_true]

private lemma polarBhattacharyyaLower_sq {x : ℝ} (hx1 : x ≤ 1) (hx0 : -1 ≤ x) :
    polarBhattacharyyaLower x ^ 2 = polarBecStep false (x ^ 2) := by
  rw [polarBhattacharyyaLower_def, mul_pow, Real.sq_sqrt (by nlinarith), polarBecStep_false]
  ring

private lemma bhattacharyyaCoeff_polarChannel_replicate_true {Y : Type*} [Fintype Y]
    (W : DiscreteChannel (ZMod 2) Y) (k : ℕ) :
    bhattacharyyaCoeff (polarChannel W (List.replicate k true)) 0 1 =
      polarBecPoly (List.replicate k true) (bhattacharyyaCoeff W 0 1) := by
  induction k generalizing Y W with
  | zero => rw [List.replicate_zero, polarChannel_nil, polarBecPoly_nil]; rfl
  | succ k ih =>
    rw [List.replicate_succ, polarChannel_cons_true, polarBecPoly_cons_true]
    have h1 := ih (polarDownChannel W)
    rwa [bhattacharyyaCoeff_polarDownChannel] at h1

/-- Squared lower BEC bound for the Bhattacharyya parameter along an arbitrary polarization path
`α : List Bool`: $Z_\alpha(Z(W)^2) \le Z(W^\alpha)^2$. -/
theorem polarBecPoly_sq_le_bhattacharyyaCoeff_sq {Y : Type*} [Fintype Y]
    (W : DiscreteChannel (ZMod 2) Y) (α : List Bool) :
    polarBecPoly α (bhattacharyyaCoeff W 0 1 ^ 2) ≤
      bhattacharyyaCoeff (polarChannel W α) 0 1 ^ 2 := by
  induction α generalizing Y W with
  | nil =>
    rw [polarChannel_nil, polarBecPoly_nil]
    exact le_rfl
  | cons b α ih =>
    cases b with
    | false =>
      rw [polarChannel_cons_false, polarBecPoly_cons]
      have hz0 : 0 ≤ bhattacharyyaCoeff W 0 1 := bhattacharyyaCoeff_nonneg W 0 1
      have hz1 : bhattacharyyaCoeff W 0 1 ≤ 1 := bhattacharyyaCoeff_le_one W 0 1
      have hlo : polarBhattacharyyaLower (bhattacharyyaCoeff W 0 1) ≤
          bhattacharyyaCoeff (polarUpChannel W) 0 1 := (prop_bound_functions W).1
      have hsq : polarBecStep false (bhattacharyyaCoeff W 0 1 ^ 2) ≤
          bhattacharyyaCoeff (polarUpChannel W) 0 1 ^ 2 := by
        rw [← polarBhattacharyyaLower_sq hz1 (by linarith)]
        exact pow_le_pow_left₀ (polarBhattacharyyaLower_nonneg hz0) hlo 2
      have hstep0 : 0 ≤ polarBecStep false (bhattacharyyaCoeff W 0 1 ^ 2) :=
        polarBecStep_nonneg false (sq_nonneg _) (by nlinarith)
      have hup1 : bhattacharyyaCoeff (polarUpChannel W) 0 1 ^ 2 ≤ 1 := by
        have h0 := bhattacharyyaCoeff_nonneg (polarUpChannel W) 0 1
        have h1 := bhattacharyyaCoeff_le_one (polarUpChannel W) 0 1
        nlinarith
      exact (polarBecPoly_mono α hstep0 hsq hup1).trans (ih (polarUpChannel W))
    | true =>
      rw [polarChannel_cons_true, polarBecPoly_cons_true]
      have h1 := ih (polarDownChannel W)
      rwa [bhattacharyyaCoeff_polarDownChannel] at h1

/-- Proposition 3.3 (`\label{general bounds for Z}`, Eq. (542)):
for every binary-input discrete channel `W` with $x = Z(W)$ and every polarization path
`α : List Bool`,
$$Z_1^{-1}(Z_\alpha(Z_1(x))) = \sqrt{Z_\alpha(x^2)} \le Z(W^\alpha) \le Z_\alpha(x).$$ -/
theorem prop_general_bounds_for_Z {Y : Type*} [Fintype Y]
    (W : DiscreteChannel (ZMod 2) Y) (α : List Bool) :
    Real.sqrt (polarBecPoly α (bhattacharyyaCoeff W 0 1 ^ 2)) ≤
        bhattacharyyaCoeff (polarChannel W α) 0 1 ∧
      bhattacharyyaCoeff (polarChannel W α) 0 1 ≤
        polarBecPoly α (bhattacharyyaCoeff W 0 1) := by
  refine ⟨?_, bhattacharyyaCoeff_polarChannel_le_polarBecPoly W α⟩
  have hsq := polarBecPoly_sq_le_bhattacharyyaCoeff_sq W α
  have hnn : 0 ≤ bhattacharyyaCoeff (polarChannel W α) 0 1 :=
    bhattacharyyaCoeff_nonneg (polarChannel W α) 0 1
  calc
    Real.sqrt (polarBecPoly α (bhattacharyyaCoeff W 0 1 ^ 2))
      ≤ Real.sqrt (bhattacharyyaCoeff (polarChannel W α) 0 1 ^ 2) := Real.sqrt_le_sqrt hsq
    _ = bhattacharyyaCoeff (polarChannel W α) 0 1 := Real.sqrt_sq hnn

/-! ### 2. Homogeneous block bounds and $0^m 1^n \preceq_Z 1^p 0^q$ (Proposition 3.2,
Theorem 3.1) -/

/-- Proposition 3.2 (`\label{BMS from BEC}`, Eqs. (491)–(492)):
upper and lower BEC-polynomial bounds on $Z(W^{1^m 0^n})$ and (for $n \ge 1$) $Z(W^{0^m 1^n})$. -/
theorem prop_bms_from_bec {Y : Type*} [Fintype Y] (W : DiscreteChannel (ZMod 2) Y)
    (m n : ℕ) :
    (Real.sqrt (polarBecPoly (List.replicate (m + 1) true ++ List.replicate n false)
        (bhattacharyyaCoeff W 0 1)) ≤
      bhattacharyyaCoeff (polarChannel W (List.replicate m true ++ List.replicate n false)) 0 1 ∧
      bhattacharyyaCoeff (polarChannel W (List.replicate m true ++ List.replicate n false)) 0 1 ≤
        polarBecPoly (List.replicate m true ++ List.replicate n false)
          (bhattacharyyaCoeff W 0 1)) ∧
    (1 ≤ n →
      polarBecPoly (true :: List.replicate m false ++ List.replicate (n - 1) true)
          (bhattacharyyaCoeff W 0 1) ≤
        bhattacharyyaCoeff
          (polarChannel W (List.replicate m false ++ List.replicate n true)) 0 1 ∧
        bhattacharyyaCoeff
          (polarChannel W (List.replicate m false ++ List.replicate n true)) 0 1 ≤
          polarBecPoly (List.replicate m false ++ List.replicate n true)
            (bhattacharyyaCoeff W 0 1)) := by
  refine ⟨?_, fun hn ↦ ?_⟩
  · have hgen := prop_general_bounds_for_Z W (List.replicate m true ++ List.replicate n false)
    have hid : polarBecPoly (List.replicate (m + 1) true ++ List.replicate n false)
          (bhattacharyyaCoeff W 0 1) =
        polarBecPoly (List.replicate m true ++ List.replicate n false)
          (bhattacharyyaCoeff W 0 1 ^ 2) := by
      rw [List.replicate_succ, List.cons_append, polarBecPoly_cons_true]
    rwa [hid]
  · have hgen := prop_general_bounds_for_Z W (List.replicate m false ++ List.replicate n true)
    have hlo_id : Real.sqrt (polarBecPoly (List.replicate m false ++ List.replicate n true)
          (bhattacharyyaCoeff W 0 1 ^ 2)) =
        polarBecPoly (true :: List.replicate m false ++ List.replicate (n - 1) true)
          (bhattacharyyaCoeff W 0 1) := by
      have hn_eq : List.replicate n true = List.replicate (n - 1) true ++ [true] := by
        conv_lhs => rw [← Nat.sub_add_cancel hn, List.replicate_succ']
      have hsq : 0 ≤ bhattacharyyaCoeff W 0 1 ^ 2 := sq_nonneg _
      have hsq1 : bhattacharyyaCoeff W 0 1 ^ 2 ≤ 1 := by
        have h0 := bhattacharyyaCoeff_nonneg W 0 1
        have h1 := bhattacharyyaCoeff_le_one W 0 1
        nlinarith
      rw [hn_eq, ← List.append_assoc, polarBecPoly_append_true,
        Real.sqrt_sq (polarBecPoly_nonneg _ hsq hsq1), List.cons_append, polarBecPoly_cons_true]
    rwa [hlo_id] at hgen

/-- Appendix A (`\label{pf of main prop}`, Eqs. (1034) and (1037)): iterated $L_0^{(k)}$ lower
bounds for homogeneous blocks $1^m 0^n$ and $0^m 1^n$, together with their exact identification
with the lower bounds of Proposition 3.2. -/
theorem prop_bms_from_bec_iter_bounds {Y : Type*} [Fintype Y] (W : DiscreteChannel (ZMod 2) Y)
    (m n : ℕ) :
    (polarBhattacharyyaLowerIter n
        (polarBecPoly (List.replicate m true) (bhattacharyyaCoeff W 0 1)) ≤
      bhattacharyyaCoeff (polarChannel W (List.replicate m true ++ List.replicate n false)) 0 1 ∧
      polarBhattacharyyaLowerIter n
          (polarBecPoly (List.replicate m true) (bhattacharyyaCoeff W 0 1)) =
        Real.sqrt (polarBecPoly (List.replicate (m + 1) true ++ List.replicate n false)
          (bhattacharyyaCoeff W 0 1))) ∧
    (polarBecPoly (List.replicate n true)
        (polarBhattacharyyaLowerIter m (bhattacharyyaCoeff W 0 1)) ≤
      bhattacharyyaCoeff (polarChannel W (List.replicate m false ++ List.replicate n true)) 0 1 ∧
      (1 ≤ n →
        polarBecPoly (List.replicate n true)
            (polarBhattacharyyaLowerIter m (bhattacharyyaCoeff W 0 1)) =
          polarBecPoly (true :: List.replicate m false ++ List.replicate (n - 1) true)
            (bhattacharyyaCoeff W 0 1))) := by
  let z := bhattacharyyaCoeff W 0 1
  refine ⟨⟨?_, ?_⟩, ⟨?_, fun hn ↦ ?_⟩⟩
  · rw [bhattacharyyaCoeff_polarChannel_append, ← bhattacharyyaCoeff_polarChannel_replicate_true]
    exact polarBhattacharyyaLowerIter_le_polarChannel_replicate_false _ n
  · rw [polarBhattacharyyaLowerIter_eq_sqrt_polarBecPoly, polarBecPoly_append,
      List.replicate_succ, polarBecPoly_cons_true, polarBecPoly_replicate_true,
      polarBecPoly_replicate_true, ← pow_mul, ← pow_mul, ← pow_succ, ← pow_succ']
  · rw [bhattacharyyaCoeff_polarChannel_append, bhattacharyyaCoeff_polarChannel_replicate_true]
    have hlo := polarBhattacharyyaLowerIter_le_polarChannel_replicate_false W m
    have hiter0 : 0 ≤ polarBhattacharyyaLowerIter m z := by
      rw [polarBhattacharyyaLowerIter_def]; exact Real.sqrt_nonneg _
    exact polarBecPoly_mono (List.replicate n true) hiter0 hlo (bhattacharyyaCoeff_le_one _ 0 1)
  · rw [polarBhattacharyyaLowerIter_eq_sqrt_polarBecPoly, polarBecPoly_replicate_true,
      List.cons_append, polarBecPoly_cons_true, polarBecPoly_append, polarBecPoly_replicate_true]
    have hn_eq : 2 ^ n = 2 * 2 ^ (n - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hn]
    have hnn : 0 ≤ polarBecPoly (List.replicate m false) (z ^ 2) :=
      polarBecPoly_nonneg _ (sq_nonneg _)
        (by have := bhattacharyyaCoeff_nonneg W 0 1
            have := bhattacharyyaCoeff_le_one W 0 1
            nlinarith)
    rw [hn_eq, pow_mul, Real.sq_sqrt hnn]

/-- Theorem 3.1 (`\label{0r1s<1p0q}`):
for any $p, n \ge 1$ and $q, m \ge 0$, if $0^m 1^{n-1} \preceq_{\mathrm{BEC}} 1^{p-1} 0^q$,
then $0^m 1^n \preceq_Z 1^p 0^q$. -/
theorem thm_0r1s_lt_1p0q.{u} {p n q m : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n)
    (h : PolarBecLE (List.replicate m false ++ List.replicate (n - 1) true)
      (List.replicate (p - 1) true ++ List.replicate q false)) :
    PolarZLE.{u} (List.replicate m false ++ List.replicate n true)
      (List.replicate p true ++ List.replicate q false) := by
  rw [polarZLE_iff]
  intro Y _ W _
  have hx0 : 0 ≤ bhattacharyyaCoeff W 0 1 := bhattacharyyaCoeff_nonneg W 0 1
  have hx1 : bhattacharyyaCoeff W 0 1 ≤ 1 := bhattacharyyaCoeff_le_one W 0 1
  have hbec := (polarBecLE_def _ _).mp h (bhattacharyyaCoeff W 0 1 ^ 2)
    (sq_nonneg _) (by nlinarith)
  have hL : polarBecPoly (List.replicate p true ++ List.replicate q false)
        (bhattacharyyaCoeff W 0 1) =
      polarBecPoly (List.replicate (p - 1) true ++ List.replicate q false)
        (bhattacharyyaCoeff W 0 1 ^ 2) := by
    conv_lhs => rw [← Nat.sub_add_cancel hp, List.replicate_succ]
    rw [List.cons_append, polarBecPoly_cons_true]
  have hR : polarBecPoly (true :: List.replicate m false ++ List.replicate (n - 1) true)
        (bhattacharyyaCoeff W 0 1) =
      polarBecPoly (List.replicate m false ++ List.replicate (n - 1) true)
        (bhattacharyyaCoeff W 0 1 ^ 2) := by
    rw [List.cons_append, polarBecPoly_cons_true]
  exact (prop_bms_from_bec W p q).1.2.trans
    (hL ▸ hbec.trans (hR ▸ ((prop_bms_from_bec W m n).2 hn).1))

/-- Remark (Section 3.1): the classical ordering $01 \preceq_Z 10$ follows immediately from
Theorem 3.1 (`thm_0r1s_lt_1p0q`) with $p = n = q = m = 1$. -/
theorem remark_polarZLE_zero_one.{u} :
    PolarZLE.{u} [false, true] [true, false] := by
  have hbec : PolarBecLE (List.replicate 1 false ++ List.replicate (1 - 1) true)
      (List.replicate (1 - 1) true ++ List.replicate 1 false) :=
    polarBecLE_refl [false]
  simpa using thm_0r1s_lt_1p0q.{u} (p := 1) (n := 1) (q := 1) (m := 1)
    (le_refl 1) (le_refl 1) hbec

/-! ### 3. General path rules for $\preceq_Z$ (Theorem 3.3, Propositions 3.4–3.5) -/

/-- Left cancellation of a leading `true` (`1`) in `PolarBecLE`:
$1\gamma \preceq_{\mathrm{BEC}} 1\alpha \iff \gamma \preceq_{\mathrm{BEC}} \alpha$. -/
theorem polarBecLE_cancel_one_iff_append_left {α γ : List Bool} :
    PolarBecLE (true :: γ) (true :: α) ↔ PolarBecLE γ α := by
  constructor
  · intro h
    rw [polarBecLE_def] at h ⊢
    intro y hy0 hy1
    have hx := h (Real.sqrt y) (Real.sqrt_nonneg y)
      (Real.sqrt_le_iff.mpr ⟨zero_le_one, by linarith⟩)
    rwa [polarBecPoly_cons_true, polarBecPoly_cons_true, Real.sq_sqrt hy0] at hx
  · intro h
    exact polarBecLE_append_left h [true]

/-- Appendix D (Eq. (1092)): equivalence between $1\gamma \preceq_{\mathrm{BEC}} \alpha 1$
and the square-root inequality $Z_\alpha(x) \le Z_1^{-1}(Z_{1\gamma}(x))$ on $[0, 1]$. -/
theorem polarBecLE_cancel_one_iff_sqrt {α γ : List Bool} :
    PolarBecLE (true :: γ) (α ++ [true]) ↔
      ∀ x : ℝ, 0 ≤ x → x ≤ 1 → polarBecPoly α x ≤ Real.sqrt (polarBecPoly (true :: γ) x) := by
  rw [polarBecLE_def]
  constructor
  · intro h x hx0 hx1
    have hx := h x hx0 hx1
    rw [polarBecPoly_append_true] at hx
    exact Real.le_sqrt_of_sq_le hx
  · intro h x hx0 hx1
    rw [polarBecPoly_append_true]
    have hα0 : 0 ≤ polarBecPoly α x := polarBecPoly_nonneg α hx0 hx1
    have hγ0 : 0 ≤ polarBecPoly (true :: γ) x := polarBecPoly_nonneg (true :: γ) hx0 hx1
    have hsq := pow_le_pow_left₀ hα0 (h x hx0 hx1) 2
    rwa [Real.sq_sqrt hγ0] at hsq

private lemma polarZLE_of_polarBecPoly_le_sqrt_sq.{u} {α γ : List Bool}
    (h : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → polarBecPoly α x ≤ Real.sqrt (polarBecPoly γ (x ^ 2))) :
    PolarZLE.{u} γ α := by
  rw [polarZLE_iff]
  intro Y _ W _
  have hup := (prop_general_bounds_for_Z W α).2
  have hlo := (prop_general_bounds_for_Z W γ).1
  have hmid := h (bhattacharyyaCoeff W 0 1)
    (bhattacharyyaCoeff_nonneg W 0 1) (bhattacharyyaCoeff_le_one W 0 1)
  exact hup.trans (hmid.trans hlo)

/-- Theorem 3.3 (`\label{PO Z from cancel 1}`):
if $\gamma \preceq_{\mathrm{BEC}} \alpha$, then $\gamma 1 \preceq_Z 1\alpha$. -/
theorem thm_PO_Z_from_cancel_1.{u} {α γ : List Bool} (h : PolarBecLE γ α) :
    PolarZLE.{u} (γ ++ [true]) (true :: α) := by
  refine polarZLE_of_polarBecPoly_le_sqrt_sq fun x hx0 hx1 ↦ ?_
  have hbec : polarBecPoly (true :: α) x ≤ polarBecPoly (true :: γ) x :=
    (polarBecLE_def _ _).mp (polarBecLE_append_left h [true]) x hx0 hx1
  rwa [polarBecPoly_append_true, ← polarBecPoly_cons_true,
    Real.sqrt_sq (polarBecPoly_nonneg (true :: γ) hx0 hx1)]

/-- Proposition 3.4 (`\label{d 1}`):
if $1\gamma \preceq_{\mathrm{BEC}} \alpha 1$, then $\gamma \preceq_Z \alpha$. -/
theorem prop_d_1.{u} {α γ : List Bool} (h : PolarBecLE (true :: γ) (α ++ [true])) :
    PolarZLE.{u} γ α := by
  refine polarZLE_of_polarBecPoly_le_sqrt_sq fun x hx0 hx1 ↦ ?_
  simpa [polarBecPoly_cons_true] using polarBecLE_cancel_one_iff_sqrt.mp h x hx0 hx1

/-- Proposition 3.5 (`\label{r<_z1a}`):
if $\gamma \preceq_{\mathrm{BEC}} \alpha 1$, then $\gamma \preceq_Z 1\alpha$. -/
theorem prop_r_lt_z1a.{u} {α γ : List Bool} (h : PolarBecLE γ (α ++ [true])) :
    PolarZLE.{u} γ (true :: α) :=
  prop_d_1 (polarBecLE_append_left h [true])

/-! ### 4. Equivalence of the $\preceq_Z$ cancellation rules (Appendix D) -/

/-- Appendix D (`\label{pf Z}`): Proposition 3.4 implies Proposition 3.5. -/
theorem prop_d1_imp_prop_r_z1a.{u}
    (h : ∀ α γ : List Bool, PolarBecLE (true :: γ) (α ++ [true]) → PolarZLE.{u} γ α) :
    ∀ α γ : List Bool, PolarBecLE γ (α ++ [true]) → PolarZLE.{u} γ (true :: α) :=
  fun α γ hbec ↦ h (true :: α) γ (polarBecLE_append_left hbec [true])

/-- Appendix D (`\label{pf Z}`): Proposition 3.5 implies Theorem 3.3. -/
theorem prop_r_z1a_imp_thm_PO_Z.{u}
    (h : ∀ α γ : List Bool, PolarBecLE γ (α ++ [true]) → PolarZLE.{u} γ (true :: α)) :
    ∀ α γ : List Bool, PolarBecLE γ α → PolarZLE.{u} (γ ++ [true]) (true :: α) :=
  fun α γ hbec ↦ h α (γ ++ [true]) (polarBecLE_append_right hbec [true])

/-- Appendix D (`\label{pf Z}`): three-way equivalence between Theorem 3.3
(`thm_PO_Z_from_cancel_1`), Proposition 3.4 (`prop_d_1`), and Proposition 3.5
(`prop_r_lt_z1a`). -/
theorem appendix_D_tfae.{u} :
    List.TFAE
      [∀ α γ : List Bool, PolarBecLE γ α → PolarZLE.{u} (γ ++ [true]) (true :: α),
       ∀ α γ : List Bool, PolarBecLE (true :: γ) (α ++ [true]) → PolarZLE.{u} γ α,
       ∀ α γ : List Bool, PolarBecLE γ (α ++ [true]) → PolarZLE.{u} γ (true :: α)] := by
  tfae_have 1 → 2 := fun _ _ _ h ↦ prop_d_1.{u} h
  tfae_have 2 → 3 := prop_d1_imp_prop_r_z1a.{u}
  tfae_have 3 → 1 := prop_r_z1a_imp_thm_PO_Z.{u}
  tfae_finish

end Papers.arxiv_2404_06736

end
