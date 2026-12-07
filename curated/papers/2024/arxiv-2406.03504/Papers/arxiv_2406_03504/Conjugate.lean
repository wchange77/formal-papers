module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Theo Guyard, Cédric Herzet, Clément Elvira,
   Ayşe-Nur Arslan, "A New Branch-and-Bound Pruning Framework for $\ell_0$-Regularized
   Problems", arXiv:2406.03504 (v1), https://arxiv.org/abs/2406.03504v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_03504.Relaxation

import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Punctured Infima, Separable Node Conjugates, and Biconjugate Decomposition

Punctured-domain infimum equality at an accumulation point (Lemma 2), separable Legendre–Fenchel
conjugate $(g^\nu)^\star$ of the node regularizer (Proposition 1), and general coordinatewise
biconjugate decomposition $(g^\nu)^{\star\star}$
(`\label{eq:supp_numerics:implementation:1:1}`–`\label{eq:supp_numerics:implementation:1:3}`,
`supp_numerics.tex:174–197`) for Theo Guyard, Cédric Herzet, Clément Elvira, and Ayşe-Nur Arslan,
*"A New Branch-and-Bound Pruning Framework for $\ell_0$-Regularized Problems"*
(`arXiv:2406.03504v1`, Sections 3.1, A.2, and B.3).

## Main declarations

* `Papers.arxiv_2406_03504.iInf_ne_eq_iInf`,
  `Papers.arxiv_2406_03504.biInf_compl_singleton_eq_iInf`:
  equality of punctured and unpunctured infima at an accumulation point of the effective domain
  (Lemma 2, `lemma:infima=`).
* `Papers.arxiv_2406_03504.nodeScalarDualReg`,
  `Papers.arxiv_2406_03504.isProper_nodeScalarReg`,
  `Papers.arxiv_2406_03504.isProper_nodeRegFunc`,
  `Papers.arxiv_2406_03504.fenchelConjugate_nodeScalarReg`,
  `Papers.arxiv_2406_03504.fenchelConjugate_sum_coord`,
  `Papers.arxiv_2406_03504.fenchelConjugate_nodeRegFunc`:
  coordinatewise and separable Legendre–Fenchel conjugate $(g^\nu)^\star$ of the node regularizer
  (Proposition 1, `prop:dual-relaxregfunc`).
* `Papers.arxiv_2406_03504.nodeScalarBiconjReg`,
  `Papers.arxiv_2406_03504.isProper_nodeScalarDualReg`,
  `Papers.arxiv_2406_03504.fenchelConjugate_nodeScalarDualReg`,
  `Papers.arxiv_2406_03504.nodeBiconjRegFunc_eq_sum_nodeScalarBiconjReg`:
  general coordinatewise decomposition of the node biconjugate $(g^\nu)^{\star\star}$
  (`supp_numerics.tex:174–197`).

## Source correspondence

Read against `sections/{screening,proofs,supp_numerics}.tex`
(`arXiv:2406.03504v1`):

* `\label{lemma:infima=}` (`proofs.tex:97–192`): `iInf_ne_eq_iInf`,
  `biInf_compl_singleton_eq_iInf`.
* `\label{prop:dual-relaxregfunc}`, `\label{eq:dual-relaxregfunc}` (`screening.tex:63–77`,
  `proofs.tex:196–260`): `nodeScalarDualReg`, `fenchelConjugate_nodeScalarReg`,
  `fenchelConjugate_sum_coord`, `fenchelConjugate_nodeRegFunc`.
* `\label{eq:supp_numerics:implementation:1:1}`–`\label{eq:supp_numerics:implementation:1:3}`
  (`supp_numerics.tex:172–200`): `nodeScalarBiconjReg`, `fenchelConjugate_nodeScalarDualReg`,
  `nodeBiconjRegFunc_eq_sum_nodeScalarBiconjReg`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Filter Matrix Set Topology VariationalAnalysis
open scoped BigOperators InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2406_03504

/-! ### Private `EReal` and `Finset` helpers -/

section PrivateHelpers

private lemma ereal_add_ne_bot {a b : EReal} (ha : a ≠ ⊥) (hb : b ≠ ⊥) : a + b ≠ ⊥ := by
  simp [EReal.add_eq_bot_iff, ha, hb]

private lemma ereal_sum_ne_bot {ι : Type*} (s : Finset ι) {φ : ι → EReal}
    (hφ : ∀ i ∈ s, φ i ≠ ⊥) : (∑ i ∈ s, φ i) ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact EReal.zero_ne_bot
  | insert j t hjt ih =>
    rw [Finset.sum_insert hjt]
    exact ereal_add_ne_bot (hφ j (Finset.mem_insert_self j t))
      (ih fun i hi ↦ hφ i (Finset.mem_insert_of_mem hi))

private lemma ereal_sum_ne_top {ι : Type*} (s : Finset ι) {φ : ι → EReal}
    (hφ : ∀ i ∈ s, φ i ≠ ⊤) : (∑ i ∈ s, φ i) ≠ ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact EReal.zero_ne_top
  | insert j t hjt ih =>
    rw [Finset.sum_insert hjt]
    exact EReal.add_ne_top (hφ j (Finset.mem_insert_self j t))
      (ih fun i hi ↦ hφ i (Finset.mem_insert_of_mem hi))

private lemma coe_add_sub_add_of_ne_bot {a b : ℝ} {u v : EReal} (hu : u ≠ ⊥) (hv : v ≠ ⊥) :
    ((a + b : ℝ) : EReal) - (u + v) = ((a : EReal) - u) + ((b : EReal) - v) := by
  induction u with
  | bot => exact absurd rfl hu
  | coe r =>
    induction v with
    | bot => exact absurd rfl hv
    | coe s =>
      norm_cast
      ring
    | top => simp
  | top => rw [EReal.top_add_of_ne_bot hv, EReal.sub_top, EReal.sub_top, EReal.bot_add]

private lemma coe_sum_sub_sum_of_ne_bot {ι : Type*} (s : Finset ι) (a : ι → ℝ) {b : ι → EReal}
    (hb : ∀ i ∈ s, b i ≠ ⊥) :
    ((∑ i ∈ s, a i : ℝ) : EReal) - (∑ i ∈ s, b i) = ∑ i ∈ s, ((a i : EReal) - b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j t hjt ih =>
    have hbt : ∀ i ∈ t, b i ≠ ⊥ := fun i hi ↦ hb i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert hjt, Finset.sum_insert hjt, Finset.sum_insert hjt,
      coe_add_sub_add_of_ne_bot (hb j (Finset.mem_insert_self j t)) (ereal_sum_ne_bot t hbt),
      ih hbt]

private lemma iSup_add_iSup_ereal {ι κ : Sort*} (u : ι → EReal) (v : κ → EReal) :
    (⨆ i, ⨆ j, (u i + v j)) = (⨆ i, u i) + (⨆ j, v j) := by
  refine le_antisymm (iSup_le fun i ↦ iSup_le fun j ↦ add_le_add (le_iSup u i) (le_iSup v j))
    (EReal.add_le_of_forall_lt fun a ha b hb ↦ ?_)
  obtain ⟨i, hi⟩ := lt_iSup_iff.1 ha
  obtain ⟨j, hj⟩ := lt_iSup_iff.1 hb
  exact (add_le_add hi.le hj.le).trans
    ((le_iSup _ j).trans (le_iSup (fun i' ↦ ⨆ j', (u i' + v j')) i))

private lemma neg_iInf_ereal {ι : Sort*} (u : ι → EReal) : -(⨅ i, u i) = ⨆ i, -u i := by
  refine le_antisymm ?_ (iSup_le fun i ↦ EReal.neg_le_neg_iff.mpr (iInf_le u i))
  have hle : -(⨆ i, -u i) ≤ ⨅ i, u i :=
    le_iInf fun i ↦ (EReal.neg_le_neg_iff.mpr (le_iSup (fun j ↦ -u j) i)).trans_eq (neg_neg (u i))
  exact (EReal.neg_le_neg_iff.mpr hle).trans_eq (neg_neg (⨆ i, -u i))

private lemma finset_sum_iSup_ereal {ι : Type*} (s : Finset ι) (ψ : ι → ℝ → EReal) :
    (∑ i ∈ s, ⨆ t : ℝ, ψ i t) = ⨆ f : ι → ℝ, ∑ i ∈ s, ψ i (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j t hjt ih =>
    rw [Finset.sum_insert hjt, ih, ← iSup_add_iSup_ereal]
    refine le_antisymm (iSup_le fun r ↦ iSup_le fun f ↦ ?_) (iSup_le fun g ↦ ?_)
    · refine le_trans ?_ (le_iSup (fun g : ι → ℝ ↦ ∑ i ∈ insert j t, ψ i (g i))
        (Function.update f j r))
      rw [Finset.sum_insert hjt, Function.update_self]
      refine le_of_eq (congrArg (ψ j r + ·) (Finset.sum_congr rfl fun i hi ↦ ?_))
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hjt)]
    · rw [Finset.sum_insert hjt]
      exact (le_iSup (fun f : ι → ℝ ↦ ψ j (g j) + ∑ i ∈ t, ψ i (f i)) g).trans
        (le_iSup (fun r : ℝ ↦ ⨆ f : ι → ℝ, (ψ j r + ∑ i ∈ t, ψ i (f i))) (g j))

private lemma exists_ne_zero_ne_top_of_accPt {h : ℝ → EReal}
    (hacc : AccPt (0 : ℝ) (𝓟 {t : ℝ | h t ≠ ⊤})) :
    ∃ t₁ : ℝ, t₁ ≠ 0 ∧ h t₁ ≠ ⊤ := by
  rw [accPt_iff_nhds] at hacc
  obtain ⟨t₁, ⟨-, ht₁_dom⟩, ht₁_ne⟩ := hacc Set.univ Filter.univ_mem
  exact ⟨t₁, ht₁_ne, ht₁_dom⟩

end PrivateHelpers

/-! ### 1. Punctured infimum equality at an accumulation point -/

section PuncturedInfimum

/-- For a proper, closed, convex function
$\omega : \mathbb{R} \to \overline{\mathbb{R}}$ (`InGamma0 ω`) and $x_0 \in \mathrm{dom}(\omega)$
that is an accumulation point of $\mathrm{dom}(\omega)$,
$\inf_{x \in \mathbb{R} \setminus \{x_0\}} \omega(x) = \inf_{x \in \mathbb{R}} \omega(x)$. -/
theorem iInf_ne_eq_iInf {ω : ℝ → EReal} (hω : InGamma0 ω) {x₀ : ℝ}
    (hx₀_dom : ω x₀ ≠ ⊤) (hx₀_acc : AccPt x₀ (𝓟 {x : ℝ | ω x ≠ ⊤})) :
    (⨅ x : {x : ℝ // x ≠ x₀}, ω x.1) = ⨅ x : ℝ, ω x := by
  refine le_antisymm (le_iInf fun x ↦ ?_) (le_iInf fun x ↦ iInf_le ω x.1)
  by_cases hx : x ≠ x₀
  · exact iInf_le (fun z : {x : ℝ // x ≠ x₀} ↦ ω z.1) ⟨x, hx⟩
  push Not at hx
  subst x
  rw [accPt_iff_nhds] at hx₀_acc
  obtain ⟨x₁, ⟨-, hx₁_dom⟩, hx₁_ne⟩ := hx₀_acc Set.univ Filter.univ_mem
  set r₀ := (ω x₀).toReal
  set r₁ := (ω x₁).toReal
  have hr₀ : ω x₀ = (r₀ : EReal) := (EReal.coe_toReal hx₀_dom (hω.ne_bot x₀)).symm
  rw [hr₀]
  refine EReal.le_of_forall_lt_iff_le.1 fun z hz ↦ ?_
  have hz' : r₀ < z := EReal.coe_lt_coe_iff.1 hz
  set t : ℝ := min (2⁻¹ : ℝ) ((z - r₀) / (|r₁ - r₀| + 1))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos (sub_pos.2 hz') (by positivity))
  have h1t : 0 ≤ 1 - t := sub_nonneg.2 ((min_le_left _ _).trans (by norm_num))
  set y : ℝ := (1 - t) • x₀ + t • x₁
  have hy_ne : y ≠ x₀ := by
    intro hy
    have hdiff : y - x₀ = t * (x₁ - x₀) := by
      simp only [y, smul_eq_mul]
      ring
    rw [hy, sub_self] at hdiff
    exact (mul_ne_zero ht_pos.ne' (sub_ne_zero.mpr hx₁_ne)) hdiff.symm
  have hepi := TauCeti.le_coe_of_convex_epigraph hω.convex_epigraph hx₀_dom hx₁_dom h1t
    ht_pos.le (by ring)
  have ht_bound : t * (|r₁ - r₀| + 1) ≤ z - r₀ :=
    (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have hcomb_le : (1 - t) * r₀ + t * r₁ ≤ z := by
    have habs : r₁ - r₀ ≤ |r₁ - r₀| + 1 := (le_abs_self _).trans (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left habs ht_pos.le]
  exact (iInf_le (fun u : {x : ℝ // x ≠ x₀} ↦ ω u.1) ⟨y, hy_ne⟩).trans
    (hepi.trans (EReal.coe_le_coe_iff.2 hcomb_le))

/-- Set-indexed punctured infimum equality at an accumulation point $x_0$ of
$\mathrm{dom}(\omega)$: $\inf_{x \in \{x_0\}^\mathrm{c}} \omega(x) = \inf_{x \in \mathbb{R}}
\omega(x)$. -/
theorem biInf_compl_singleton_eq_iInf {ω : ℝ → EReal} (hω : InGamma0 ω) {x₀ : ℝ}
    (hx₀_dom : ω x₀ ≠ ⊤) (hx₀_acc : AccPt x₀ (𝓟 {x : ℝ | ω x ≠ ⊤})) :
    (⨅ x ∈ ({x₀}ᶜ : Set ℝ), ω x) = ⨅ x : ℝ, ω x := by
  refine le_antisymm ?_ (le_iInf fun x ↦ le_iInf fun _ ↦ iInf_le ω x)
  rw [← iInf_ne_eq_iInf hω hx₀_dom hx₀_acc]
  exact le_iInf fun x ↦ iInf₂_le x.1 x.2

end PuncturedInfimum

/-! ### 2. Coordinatewise and separable conjugate of the node regularizer -/

section NodeConjugate

variable {n : ℕ}

/-- Coordinatewise component $(g_i^\nu)^\star : \mathbb{R} \to \overline{\mathbb{R}}$ of the
conjugate node regularizer $(g^\nu)^\star$:
$0$ on $\mathcal{S}_0$, $h^\star(v) - \lambda$ on $\mathcal{S}_1$, and
$[h^\star(v) - \lambda]_+$ on $\mathcal{S}_\bullet$. -/
def nodeScalarDualReg (lam : ℝ) (h : ℝ → EReal) (ν : BnBNode n) (i : Fin n) (v : ℝ) : EReal :=
  if i ∈ ν.sZero then 0
  else if i ∈ ν.sOne then TauCeti.fenchelConjugate (innerₗ ℝ) h v - (lam : EReal)
  else max 0 (TauCeti.fenchelConjugate (innerₗ ℝ) h v - (lam : EReal))

/-- Defining formula of `nodeScalarDualReg`. -/
theorem nodeScalarDualReg_def (lam : ℝ) (h : ℝ → EReal) (ν : BnBNode n) (i : Fin n) (v : ℝ) :
    nodeScalarDualReg lam h ν i v =
      if i ∈ ν.sZero then 0
      else if i ∈ ν.sOne then TauCeti.fenchelConjugate (innerₗ ℝ) h v - (lam : EReal)
      else max 0 (TauCeti.fenchelConjugate (innerₗ ℝ) h v - (lam : EReal)) := by rfl

/-- Evaluation of `nodeScalarDualReg` on `sZero`. -/
@[simp, grind =]
theorem nodeScalarDualReg_of_mem_sZero (lam : ℝ) (h : ℝ → EReal) {ν : BnBNode n} {i : Fin n}
    (hi : i ∈ ν.sZero) (v : ℝ) :
    nodeScalarDualReg lam h ν i v = 0 := by
  simp [nodeScalarDualReg_def, hi]

/-- Evaluation of `nodeScalarDualReg` on `sOne`. -/
@[simp, grind =]
theorem nodeScalarDualReg_of_mem_sOne (lam : ℝ) (h : ℝ → EReal) {ν : BnBNode n} {i : Fin n}
    (hi : i ∈ ν.sOne) (v : ℝ) :
    nodeScalarDualReg lam h ν i v = TauCeti.fenchelConjugate (innerₗ ℝ) h v - (lam : EReal) := by
  simp [nodeScalarDualReg_def, hi, ν.notMem_sZero_of_mem_sOne hi]

/-- Evaluation of `nodeScalarDualReg` on `sFree`. -/
@[simp, grind =]
theorem nodeScalarDualReg_of_mem_sFree (lam : ℝ) (h : ℝ → EReal) {ν : BnBNode n} {i : Fin n}
    (hi : i ∈ ν.sFree) (v : ℝ) :
    nodeScalarDualReg lam h ν i v =
      max 0 (TauCeti.fenchelConjugate (innerₗ ℝ) h v - (lam : EReal)) := by
  simp [nodeScalarDualReg_def, ν.notMem_sZero_of_mem_sFree hi, ν.notMem_sOne_of_mem_sFree hi]

/-- When $h \in \Gamma_0(\mathbb{R})$, $0$ is an accumulation point of $\mathrm{dom}(h)$, and
$h(0) = 0$, every coordinate regularizer $g_i^\nu$ is proper. -/
theorem isProper_nodeScalarReg (lam : ℝ) {h : ℝ → EReal} (hh : InGamma0 h)
    (hacc : AccPt (0 : ℝ) (𝓟 {t : ℝ | h t ≠ ⊤})) (hh0 : h 0 = 0) (ν : BnBNode n)
    (i : Fin n) :
    TauCeti.IsProper (nodeScalarReg lam h ν i) := by
  rw [TauCeti.isProper_iff]
  refine ⟨fun t ↦ ?_, ?_⟩
  · rcases ν.mem_sZero_or_mem_sOne_or_mem_sFree i with hi | hi | hi
    · simp [hi]
    · rw [nodeScalarReg_of_mem_sOne lam h hi]
      exact ereal_add_ne_bot (ereal_add_ne_bot (EReal.coe_ne_bot lam) (hh.ne_bot t))
        (TauCeti.erealIndicator_ne_bot _ _)
    · rw [nodeScalarReg_of_mem_sFree lam h hi, l0ScalarReg_def]
      exact ereal_add_ne_bot (by split_ifs <;> simp) (hh.ne_bot t)
  · rcases ν.mem_sZero_or_mem_sOne_or_mem_sFree i with hi | hi | hi
    · exact ⟨0, by simp [hi]⟩
    · obtain ⟨t₁, ht₁_ne, ht₁_dom⟩ := exists_ne_zero_ne_top_of_accPt hacc
      refine ⟨t₁, ?_⟩
      have hmem : t₁ ∈ ({(0 : ℝ)}ᶜ : Set ℝ) := ht₁_ne
      rw [nodeScalarReg_of_mem_sOne lam h hi, TauCeti.erealIndicator_of_mem hmem, add_zero]
      exact EReal.add_ne_top (EReal.coe_ne_top lam) ht₁_dom
    · refine ⟨0, ?_⟩
      rw [nodeScalarReg_of_mem_sFree lam h hi, l0ScalarReg_zero, hh0]
      exact EReal.zero_ne_top

/-- When $h \in \Gamma_0(\mathbb{R})$, $0$ is an accumulation point of $\mathrm{dom}(h)$, and
$h(0) = 0$, the node regularizer $g^\nu$ is proper. -/
theorem isProper_nodeRegFunc (lam : ℝ) {h : ℝ → EReal} (hh : InGamma0 h)
    (hacc : AccPt (0 : ℝ) (𝓟 {t : ℝ | h t ≠ ⊤})) (hh0 : h 0 = 0) (ν : BnBNode n) :
    TauCeti.IsProper (nodeRegFunc lam h ν) := by
  have hprop := isProper_nodeScalarReg lam hh hacc hh0 ν
  rw [TauCeti.isProper_iff]
  refine ⟨fun x ↦ ?_, ?_⟩
  · rw [nodeRegFunc_eq_sum_nodeScalarReg lam hh.ne_bot hh0 ν x]
    exact ereal_sum_ne_bot Finset.univ fun i _ ↦ (hprop i).ne_bot (x i)
  · choose t₀ ht₀ using fun i ↦ (hprop i).exists_ne_top
    refine ⟨WithLp.toLp 2 t₀, ?_⟩
    rw [nodeRegFunc_eq_sum_nodeScalarReg lam hh.ne_bot hh0 ν]
    exact ereal_sum_ne_top Finset.univ fun i _ ↦ ht₀ i

private lemma iSup_ne_zero_sub_lam_add (lam : ℝ) {h : ℝ → EReal} (hh : InGamma0 h)
    (hacc : AccPt (0 : ℝ) (𝓟 {t : ℝ | h t ≠ ⊤})) (hh0 : h 0 = 0) (v : ℝ) :
    (⨆ t : {t : ℝ // t ≠ 0}, ((innerₗ ℝ t.1 v : EReal) - ((lam : EReal) + h t.1))) =
      TauCeti.fenchelConjugate (innerₗ ℝ) h v - (lam : EReal) := by
  let ω : ℝ → EReal := fun t ↦ h t + ((⟪t, -v⟫_ℝ + lam : ℝ) : EReal)
  have hω_prop : InGamma0 ω := hh.add_affine (-v) lam
  have hneg : ∀ t : ℝ, -ω t = (innerₗ ℝ t v : EReal) - ((lam : EReal) + h t) := fun t ↦ by
    have hinner : ⟪t, -v⟫_ℝ = -innerₗ ℝ t v := by rw [inner_neg_right, innerₗ_apply_apply]
    simp only [ω, hinner]
    set u := innerₗ ℝ t v
    induction h t with
    | bot => rw [EReal.bot_add, EReal.neg_bot, EReal.add_bot, EReal.coe_sub_bot]
    | coe s =>
      norm_cast
      ring
    | top => rw [EReal.top_add_coe, EReal.neg_top, EReal.coe_add_top, EReal.sub_top]
  have hω0 : ω 0 ≠ ⊤ := by
    simp [ω, hh0]
  have hdom : {t : ℝ | ω t ≠ ⊤} = {t : ℝ | h t ≠ ⊤} := by
    ext t
    simp only [Set.mem_ofPred_eq, ω]
    induction h t <;> simp [← EReal.coe_add]
  have hsup := congrArg Neg.neg (iInf_ne_eq_iInf hω_prop hω0 (hdom ▸ hacc))
  rw [neg_iInf_ereal, neg_iInf_ereal] at hsup
  simp only [hneg] at hsup
  rw [hsup, ← TauCeti.fenchelConjugate_add_const (innerₗ ℝ) h lam v,
    TauCeti.fenchelConjugate_apply]
  exact iSup_congr fun t ↦ by rw [add_comm (lam : EReal) (h t)]

/-- Coordinatewise Legendre–Fenchel conjugate $(g_i^\nu)^\star = \mathtt{nodeScalarDualReg}$ when
$h \in \Gamma_0(\mathbb{R})$, $0$ is an accumulation point of $\mathrm{dom}(h)$, and
$h(0) = 0$. -/
theorem fenchelConjugate_nodeScalarReg (lam : ℝ) {h : ℝ → EReal}
    (hh : InGamma0 h) (hacc : AccPt (0 : ℝ) (𝓟 {t : ℝ | h t ≠ ⊤}))
    (hh0 : h 0 = 0) (ν : BnBNode n) (i : Fin n) (v : ℝ) :
    TauCeti.fenchelConjugate (innerₗ ℝ) (nodeScalarReg lam h ν i) v =
      nodeScalarDualReg lam h ν i v := by
  rcases ν.mem_sZero_or_mem_sOne_or_mem_sFree i with hi | hi | hi
  · rw [nodeScalarDualReg_of_mem_sZero lam h hi,
      show nodeScalarReg lam h ν i = TauCeti.erealIndicator {(0 : ℝ)} from
        funext (nodeScalarReg_of_mem_sZero lam h hi)]
    exact TauCeti.fenchelConjugate_erealIndicator_zero (innerₗ ℝ) v
  · rw [nodeScalarDualReg_of_mem_sOne lam h hi, TauCeti.fenchelConjugate_apply,
      ← iSup_ne_zero_sub_lam_add lam hh hacc hh0 v]
    refine le_antisymm (iSup_le fun t ↦ ?_) (iSup_le fun t ↦ ?_)
    · by_cases ht : t = 0
      · subst ht
        have hnotmem : (0 : ℝ) ∉ ({(0 : ℝ)}ᶜ : Set ℝ) := by simp
        rw [nodeScalarReg_of_mem_sOne lam h hi, hh0, add_zero,
          TauCeti.erealIndicator_of_notMem hnotmem, EReal.add_top_of_ne_bot (EReal.coe_ne_bot lam),
          EReal.sub_top]
        exact bot_le
      · have hmem : t ∈ ({(0 : ℝ)}ᶜ : Set ℝ) := ht
        rw [nodeScalarReg_of_mem_sOne lam h hi, TauCeti.erealIndicator_of_mem hmem, add_zero]
        exact le_iSup (fun z : {t : ℝ // t ≠ 0} ↦
          (innerₗ ℝ z.1 v : EReal) - ((lam : EReal) + h z.1)) ⟨t, ht⟩
    · have hmem : t.1 ∈ ({(0 : ℝ)}ᶜ : Set ℝ) := t.2
      have heq : nodeScalarReg lam h ν i t.1 = (lam : EReal) + h t.1 := by
        rw [nodeScalarReg_of_mem_sOne lam h hi, TauCeti.erealIndicator_of_mem hmem, add_zero]
      exact heq ▸ le_iSup (fun z : ℝ ↦ (innerₗ ℝ z v : EReal) - nodeScalarReg lam h ν i z) t.1
  · rw [nodeScalarDualReg_of_mem_sFree lam h hi, TauCeti.fenchelConjugate_apply,
      ← iSup_ne_zero_sub_lam_add lam hh hacc hh0 v]
    refine le_antisymm (iSup_le fun t ↦ ?_) (max_le ?_ (iSup_le fun t ↦ ?_))
    · rw [nodeScalarReg_of_mem_sFree lam h hi]
      by_cases ht : t = 0
      · subst ht
        simp [l0ScalarReg_zero, hh0]
      · rw [l0ScalarReg_of_ne_zero lam h ht]
        exact (le_iSup (fun z : {t : ℝ // t ≠ 0} ↦
          (innerₗ ℝ z.1 v : EReal) - ((lam : EReal) + h z.1)) ⟨t, ht⟩).trans (le_max_right _ _)
    · simpa [nodeScalarReg_of_mem_sFree lam h hi, l0ScalarReg_zero, hh0] using
        le_iSup (fun z : ℝ ↦ (innerₗ ℝ z v : EReal) - nodeScalarReg lam h ν i z) 0
    · have heq : nodeScalarReg lam h ν i t.1 = (lam : EReal) + h t.1 := by
        rw [nodeScalarReg_of_mem_sFree lam h hi, l0ScalarReg_of_ne_zero lam h t.2]
      exact heq ▸ le_iSup (fun z : ℝ ↦ (innerₗ ℝ z v : EReal) - nodeScalarReg lam h ν i z) t.1

/-- **Separable Legendre–Fenchel conjugation on `EuclideanSpace ℝ (Fin n)`**: if every coordinate
function $\varphi_i : \mathbb{R} \to \overline{\mathbb{R}}$ is proper, then the conjugate of
$\mathbf{x} \mapsto \sum_{i=1}^n \varphi_i(x_i)$ is
$\mathbf{v} \mapsto \sum_{i=1}^n \varphi_i^\star(v_i)$. -/
theorem fenchelConjugate_sum_coord {φ : Fin n → ℝ → EReal}
    (hφ : ∀ i, TauCeti.IsProper (φ i)) (v : EuclideanSpace ℝ (Fin n)) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) (fun x ↦ ∑ i, φ i (x i)) v =
      ∑ i, TauCeti.fenchelConjugate (innerₗ ℝ) (φ i) (v i) := by
  simp only [TauCeti.fenchelConjugate_apply]
  have hterm : ∀ x : EuclideanSpace ℝ (Fin n),
      (innerₗ (EuclideanSpace ℝ (Fin n)) x v : EReal) - (∑ i : Fin n, φ i (x i)) =
        ∑ i : Fin n, ((innerₗ ℝ (x i) (v i) : EReal) - φ i (x i)) := fun x ↦ by
    have hinner : innerₗ (EuclideanSpace ℝ (Fin n)) x v =
        ∑ i : Fin n, innerₗ ℝ (x i) (v i) := by
      rw [innerₗ_apply_apply, PiLp.inner_apply]
      rfl
    rw [hinner]
    exact coe_sum_sub_sum_of_ne_bot Finset.univ (fun i ↦ innerₗ ℝ (x i) (v i))
      fun i _ ↦ (hφ i).ne_bot (x i)
  simp_rw [hterm]
  rw [finset_sum_iSup_ereal Finset.univ (fun i t ↦ (innerₗ ℝ t (v i) : EReal) - φ i t),
    ← (WithLp.equiv 2 (Fin n → ℝ)).symm.iSup_comp]
  rfl

/-- Separable closed-form convex conjugate $(g^\nu)^\star(\mathbf{v}) =
\sum_{i=1}^n (g_i^\nu)^\star(v_i)$ of the node regularizer when $h \in \Gamma_0(\mathbb{R})$,
$0$ is an accumulation point of $\mathrm{dom}(h)$, and $h(0) = 0$. -/
theorem fenchelConjugate_nodeRegFunc (lam : ℝ) {h : ℝ → EReal}
    (hh : InGamma0 h) (hacc : AccPt (0 : ℝ) (𝓟 {t : ℝ | h t ≠ ⊤}))
    (hh0 : h 0 = 0) (ν : BnBNode n) (v : EuclideanSpace ℝ (Fin n)) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) (nodeRegFunc lam h ν) v =
      ∑ i : Fin n, nodeScalarDualReg lam h ν i (v i) := by
  have hdecomp : nodeRegFunc lam h ν = fun x ↦ ∑ i : Fin n, nodeScalarReg lam h ν i (x i) :=
    funext (nodeRegFunc_eq_sum_nodeScalarReg lam hh.ne_bot hh0 ν)
  rw [hdecomp, fenchelConjugate_sum_coord (isProper_nodeScalarReg lam hh hacc hh0 ν) v]
  exact Finset.sum_congr rfl fun i _ ↦ fenchelConjugate_nodeScalarReg lam hh hacc hh0 ν i (v i)

end NodeConjugate

/-! ### 3. General coordinatewise node biconjugate decomposition (Section B.3) -/

section NodeBiconjugate

variable {n : ℕ}

/-- Coordinatewise component $(g_i^\nu)^{\star\star} : \mathbb{R} \to \overline{\mathbb{R}}$ of the
biconjugate node regularizer $(g^\nu)^{\star\star}$:
$\eta(t = 0)$ on $\mathcal{S}_0$, $h(t) + \lambda$ on $\mathcal{S}_1$, and the conjugate of
$v \mapsto [h^\star(v) - \lambda]_+$ on $\mathcal{S}_\bullet$. -/
def nodeScalarBiconjReg (lam : ℝ) (h : ℝ → EReal) (ν : BnBNode n) (i : Fin n) (t : ℝ) : EReal :=
  if i ∈ ν.sZero then TauCeti.erealIndicator {(0 : ℝ)} t
  else if i ∈ ν.sOne then h t + (lam : EReal)
  else TauCeti.fenchelConjugate (innerₗ ℝ)
    (fun v ↦ max 0 (TauCeti.fenchelConjugate (innerₗ ℝ) h v - (lam : EReal))) t

/-- Defining formula of `nodeScalarBiconjReg`. -/
theorem nodeScalarBiconjReg_def (lam : ℝ) (h : ℝ → EReal) (ν : BnBNode n) (i : Fin n) (t : ℝ) :
    nodeScalarBiconjReg lam h ν i t =
      if i ∈ ν.sZero then TauCeti.erealIndicator {(0 : ℝ)} t
      else if i ∈ ν.sOne then h t + (lam : EReal)
      else TauCeti.fenchelConjugate (innerₗ ℝ)
        (fun v ↦ max 0 (TauCeti.fenchelConjugate (innerₗ ℝ) h v - (lam : EReal))) t := by rfl

/-- Evaluation of `nodeScalarBiconjReg` on `sZero`. -/
@[simp, grind =]
theorem nodeScalarBiconjReg_of_mem_sZero (lam : ℝ) (h : ℝ → EReal) {ν : BnBNode n} {i : Fin n}
    (hi : i ∈ ν.sZero) (t : ℝ) :
    nodeScalarBiconjReg lam h ν i t = TauCeti.erealIndicator {(0 : ℝ)} t := by
  simp [nodeScalarBiconjReg_def, hi]

/-- Evaluation of `nodeScalarBiconjReg` on `sOne`. -/
@[simp, grind =]
theorem nodeScalarBiconjReg_of_mem_sOne (lam : ℝ) (h : ℝ → EReal) {ν : BnBNode n} {i : Fin n}
    (hi : i ∈ ν.sOne) (t : ℝ) :
    nodeScalarBiconjReg lam h ν i t = h t + (lam : EReal) := by
  simp [nodeScalarBiconjReg_def, hi, ν.notMem_sZero_of_mem_sOne hi]

/-- Evaluation of `nodeScalarBiconjReg` on `sFree`. -/
@[simp, grind =]
theorem nodeScalarBiconjReg_of_mem_sFree (lam : ℝ) (h : ℝ → EReal) {ν : BnBNode n} {i : Fin n}
    (hi : i ∈ ν.sFree) (t : ℝ) :
    nodeScalarBiconjReg lam h ν i t =
      TauCeti.fenchelConjugate (innerₗ ℝ)
        (fun v ↦ max 0 (TauCeti.fenchelConjugate (innerₗ ℝ) h v - (lam : EReal))) t := by
  simp [nodeScalarBiconjReg_def, ν.notMem_sZero_of_mem_sFree hi, ν.notMem_sOne_of_mem_sFree hi]

/-- When $h \in \Gamma_0(\mathbb{R})$, every dual coordinate regularizer
`nodeScalarDualReg lam h ν i` is proper. -/
theorem isProper_nodeScalarDualReg (lam : ℝ) {h : ℝ → EReal} (hh : InGamma0 h)
    (ν : BnBNode n) (i : Fin n) :
    TauCeti.IsProper (nodeScalarDualReg lam h ν i) := by
  have hh_conj := hh.fenchelConjugate
  obtain ⟨v₀, hv₀⟩ := hh_conj.exists_ne_top
  have hsub_ne_top : TauCeti.fenchelConjugate (innerₗ ℝ) h v₀ - (lam : EReal) ≠ ⊤ := by
    rw [sub_eq_add_neg, ← EReal.coe_neg]
    exact EReal.add_ne_top hv₀ (EReal.coe_ne_top _)
  rw [TauCeti.isProper_iff]
  rcases ν.mem_sZero_or_mem_sOne_or_mem_sFree i with hi | hi | hi
  · exact ⟨fun v ↦ by simp [hi], 0, by simp [hi]⟩
  · refine ⟨fun v ↦ ?_, v₀, ?_⟩
    · rw [nodeScalarDualReg_of_mem_sOne lam h hi, sub_eq_add_neg, ← EReal.coe_neg]
      exact ereal_add_ne_bot (hh_conj.ne_bot v) (EReal.coe_ne_bot _)
    · rw [nodeScalarDualReg_of_mem_sOne lam h hi]
      exact hsub_ne_top
  · refine ⟨fun v ↦ ?_, v₀, ?_⟩
    · rw [nodeScalarDualReg_of_mem_sFree lam h hi]
      exact ne_bot_of_le_ne_bot EReal.zero_ne_bot (le_max_left 0 _)
    · rw [nodeScalarDualReg_of_mem_sFree lam h hi]
      exact (max_lt (lt_top_iff_ne_top.mpr EReal.zero_ne_top)
        (lt_top_iff_ne_top.mpr hsub_ne_top)).ne

/-- Coordinatewise conjugate of `nodeScalarDualReg` when $h \in \Gamma_0(\mathbb{R})$. -/
theorem fenchelConjugate_nodeScalarDualReg (lam : ℝ) {h : ℝ → EReal}
    (hh : InGamma0 h) (ν : BnBNode n) (i : Fin n) (t : ℝ) :
    TauCeti.fenchelConjugate (innerₗ ℝ) (nodeScalarDualReg lam h ν i) t =
      nodeScalarBiconjReg lam h ν i t := by
  rcases ν.mem_sZero_or_mem_sOne_or_mem_sFree i with hi | hi | hi
  · rw [nodeScalarBiconjReg_of_mem_sZero lam h hi,
      show nodeScalarDualReg lam h ν i =
          TauCeti.fenchelConjugate (innerₗ ℝ) (TauCeti.erealIndicator {(0 : ℝ)}) from
        funext fun v ↦ (nodeScalarDualReg_of_mem_sZero lam h hi v).trans
          (TauCeti.fenchelConjugate_erealIndicator_zero (innerₗ ℝ) v).symm]
    exact congrFun (TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ
      (TauCeti.convex_epigraph_erealIndicator_iff.2 (convex_singleton (0 : ℝ)))
      (TauCeti.lowerSemicontinuous_erealIndicator_iff.2 isClosed_singleton)
      (TauCeti.erealIndicator_ne_bot {(0 : ℝ)})) t
  · rw [nodeScalarBiconjReg_of_mem_sOne lam h hi]
    have hfun : nodeScalarDualReg lam h ν i =
        fun v ↦ TauCeti.fenchelConjugate (innerₗ ℝ) h v + ((-lam : ℝ) : EReal) :=
      funext fun v ↦ by
        rw [nodeScalarDualReg_of_mem_sOne lam h hi, EReal.coe_neg, sub_eq_add_neg]
    rw [hfun, TauCeti.fenchelConjugate_add_const (innerₗ ℝ), EReal.coe_neg, sub_eq_add_neg, neg_neg,
      congrFun hh.biconjugate_eq t]
  · rw [nodeScalarBiconjReg_of_mem_sFree lam h hi,
      show nodeScalarDualReg lam h ν i =
          fun v ↦ max 0 (TauCeti.fenchelConjugate (innerₗ ℝ) h v - (lam : EReal)) from
        funext (nodeScalarDualReg_of_mem_sFree lam h hi)]

/-- Separable biconjugate decomposition
$(g^\nu)^{\star\star}(\mathbf{x}) = \sum_{i=1}^n (g_i^\nu)^{\star\star}(x_i)$ when
$h \in \Gamma_0(\mathbb{R})$, $0$ is an accumulation point of $\mathrm{dom}(h)$, and $h(0) = 0$. -/
theorem nodeBiconjRegFunc_eq_sum_nodeScalarBiconjReg (lam : ℝ) {h : ℝ → EReal}
    (hh : InGamma0 h) (hacc : AccPt (0 : ℝ) (𝓟 {t : ℝ | h t ≠ ⊤}))
    (hh0 : h 0 = 0) (ν : BnBNode n) (x : EuclideanSpace ℝ (Fin n)) :
    nodeBiconjRegFunc lam h ν x = ∑ i : Fin n, nodeScalarBiconjReg lam h ν i (x i) := by
  rw [nodeBiconjRegFunc_def, funext (fenchelConjugate_nodeRegFunc lam hh hacc hh0 ν),
    fenchelConjugate_sum_coord (isProper_nodeScalarDualReg lam hh ν) x]
  exact Finset.sum_congr rfl fun i _ ↦ fenchelConjugate_nodeScalarDualReg lam hh ν i (x i)

end NodeBiconjugate

end Papers.arxiv_2406_03504

end
