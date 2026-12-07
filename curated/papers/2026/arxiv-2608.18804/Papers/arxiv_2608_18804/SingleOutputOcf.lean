module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu Haotian, Xinquan Shao, Liu Shuai,
   "Simple Verification and Implementation of Observer Error Dynamics Linearization: A Pascal's
   Triangle--Hessian Matrix Criterion", arXiv:2608.18804 (v1), https://arxiv.org/abs/2608.18804.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18804.SingleOutputMain
public import Mathlib.Topology.OpenPartialHomeomorph.Defs
import Mathlib.Topology.Homeomorph.Defs

/-!
# Single-Output FMS-to-OCF Diffeomorphism and Vector-Field Pushforward

Constructs the explicit inverse coordinate transformation `x = Ψ'⁻¹(z)` by recursive
back-substitution, establishes both global (`Homeomorph` / `OpenPartialHomeomorph` on `ℝⁿ`) and
local (`exists_fmsToOcfLocalHomeomorph` on open regions) smooth diffeomorphism properties for
`fmsToOcfCoord`, and verifies the pushforward of `observerVectorField n p` into Observer
Canonical Form (`ocfVectorField`) for `arXiv:2608.18804v1`.

## Main declarations

- `Papers.arxiv_2608_18804.fmsToOcfInvCoord`,
  `Papers.arxiv_2608_18804.fmsToOcf_leftInverse`,
  `Papers.arxiv_2608_18804.fmsToOcf_rightInverse`,
  `Papers.arxiv_2608_18804.fmsToOcfHomeomorph`: global smooth inverse and diffeomorphism for
  `fmsToOcfCoord` (`(268)`--`(270)`).
- `Papers.arxiv_2608_18804.fmsToOcf_pushforward_eq`,
  `Papers.arxiv_2608_18804.fmsToOcf_pushforward_eq_on`,
  `Papers.arxiv_2608_18804.exists_fmsToOcfLocalHomeomorph`: global and local pushforwards of
  `observerVectorField n p` to `ocfVectorField n (fun y r ↦ B r y)` and output readout `x₁ = C z`
  (`(993)`--`(1015)`).

## Source correspondence

- `FMCF_arXiv.tex` §2.3 (`fms`, `transform1`--`transform2`) and Appendix B (`eq:p_sum`--`eq:fp_s`).
-/

public section

namespace Papers.arxiv_2608_18804

open scoped Matrix Topology

/-! ### Explicit Inverse and Global Diffeomorphism for FMS-to-OCF (`(268)`--`(270)`) -/

private noncomputable def fmsToOcfInvStep (n : ℕ) (B : Fin n → ℝ → ℝ) (z : Fin n → ℝ)
    (m : ℕ) (rec : ∀ k < m, ℝ) : ℝ :=
  if hm : m < n then
    if hm0 : m = 0 then
      z ⟨n - 1, by omega⟩
    else
      let prev : Fin n → ℝ := fun j ↦ if hj : j.val < m then rec j.val hj else 0
      z ⟨n - 1 - m, by omega⟩ +
        ∑ r ∈ (Finset.Ico (n - m) n).attach,
          iterTotalDeriv n (r.val - (n - m))
            (fun y ↦ B ⟨r.val, (Finset.mem_Ico.mp r.property).2⟩ (y ⟨0, by omega⟩)) prev
  else 0

private noncomputable def fmsToOcfInvAux (n : ℕ) (B : Fin n → ℝ → ℝ) (z : Fin n → ℝ) :
    ℕ → ℝ :=
  WellFounded.fix Nat.lt_wfRel.wf (fmsToOcfInvStep n B z)

private lemma fmsToOcfInvAux_eq (n : ℕ) (B : Fin n → ℝ → ℝ) (z : Fin n → ℝ) (m : ℕ) :
    fmsToOcfInvAux n B z m =
      fmsToOcfInvStep n B z m (fun k _ ↦ fmsToOcfInvAux n B z k) :=
  WellFounded.fix_eq Nat.lt_wfRel.wf (fmsToOcfInvStep n B z) m

/-- Explicit inverse coordinate transformation `x = Ψ'⁻¹(z)` reconstructing `x_0, ..., x_{n-1}`
recursively by back-substitution from `z = fmsToOcfCoord n B x`. -/
noncomputable def fmsToOcfInvCoord (n : ℕ) (B : Fin n → ℝ → ℝ) (z : Fin n → ℝ)
    (m : Fin n) : ℝ :=
  fmsToOcfInvAux n B z m.val

theorem fmsToOcfInvCoord_zero {n : ℕ} (hn : 0 < n) (B : Fin n → ℝ → ℝ) (z : Fin n → ℝ) :
    fmsToOcfInvCoord n B z ⟨0, hn⟩ = z ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
  unfold fmsToOcfInvCoord
  rw [fmsToOcfInvAux_eq]
  simp [fmsToOcfInvStep, hn]

theorem fmsToOcfInvCoord_pos {n : ℕ} (B : Fin n → ℝ → ℝ) (z : Fin n → ℝ)
    (m : Fin n) (hm : 0 < m.val) :
    fmsToOcfInvCoord n B z m =
      z ⟨n - 1 - m.val, by omega⟩ +
        ∑ r ∈ (Finset.Ico (n - m.val) n).attach,
          iterTotalDeriv n (r.val - (n - m.val))
            (fun y ↦ B ⟨r.val, (Finset.mem_Ico.mp r.property).2⟩ (y ⟨0, by omega⟩))
            (fun j : Fin n ↦ if j.val < m.val then fmsToOcfInvCoord n B z j else 0) := by
  have hm_ne : m.val ≠ 0 := Nat.ne_of_gt hm
  have hm_lt : m.val < n := m.isLt
  have h1 : fmsToOcfInvCoord n B z m =
      fmsToOcfInvStep n B z m.val (fun k _ ↦ fmsToOcfInvAux n B z k) := by
    unfold fmsToOcfInvCoord
    exact fmsToOcfInvAux_eq n B z m.val
  rw [h1]
  unfold fmsToOcfInvStep
  simp only [hm_lt, hm_ne, ↓reduceDIte]
  rfl

/-- The forward FMS-to-OCF coordinate map `fmsToOcfCoord n B` is smooth for smooth `B`. -/
theorem contDiff_fmsToOcfCoord {n : ℕ} {B : Fin n → ℝ → ℝ}
    (hB : ∀ r, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (B r)) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fmsToOcfCoord n B) := by
  refine contDiff_pi' fun k ↦ ?_
  by_cases hk : k.val + 1 = n
  · have hk_eq : k = ⟨n - 1, Nat.sub_lt k.pos Nat.one_pos⟩ := by
      ext
      simp
      omega
    have hfun : (fun x : Fin n → ℝ ↦ fmsToOcfCoord n B x k) =
        fun x ↦ x ⟨0, by omega⟩ := by
      funext x
      rw [congrArg (fmsToOcfCoord n B x) hk_eq, fmsToOcfCoord_last k.pos]
    rw [hfun]
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) ⟨0, by omega⟩).contDiff
  · have hk_lt : k.val + 1 < n := by omega
    have hfun : (fun x : Fin n → ℝ ↦ fmsToOcfCoord n B x k) =
        fun x ↦ x ⟨n - 1 - k.val, by omega⟩ -
          ∑ r ∈ (Finset.Ico (k.val + 1) n).attach,
            iterTotalDeriv n (r.val - (k.val + 1))
              (fun y ↦ B ⟨r.val, (Finset.mem_Ico.mp r.property).2⟩ (y ⟨0, by omega⟩)) x :=
      funext fun x ↦ fmsToOcfCoord_lt B x k hk_lt
    rw [hfun]
    refine (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ)
      ⟨n - 1 - k.val, by omega⟩).contDiff.sub ?_
    refine ContDiff.sum fun r _ ↦ contDiff_iterTotalDeriv _ ?_
    exact (hB _).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) ⟨0, by omega⟩).contDiff

/-- The inverse OCF-to-FMS coordinate map `fmsToOcfInvCoord n B` is smooth for smooth `B`. -/
theorem contDiff_fmsToOcfInvCoord {n : ℕ} {B : Fin n → ℝ → ℝ}
    (hB : ∀ r, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (B r)) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fmsToOcfInvCoord n B) := by
  have hcoord : ∀ (k : ℕ) (m : Fin n), m.val ≤ k →
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : Fin n → ℝ ↦ fmsToOcfInvCoord n B z m) := by
    intro k
    induction k with
    | zero =>
      intro m hm0
      have hm_eq : m = ⟨0, m.pos⟩ := Fin.ext (Nat.eq_zero_of_le_zero hm0)
      have hfun : (fun z : Fin n → ℝ ↦ fmsToOcfInvCoord n B z m) =
          fun z ↦ z ⟨n - 1, Nat.sub_lt m.pos Nat.one_pos⟩ := by
        funext z
        rw [hm_eq, fmsToOcfInvCoord_zero m.pos]
      rw [hfun]
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ)
        ⟨n - 1, Nat.sub_lt m.pos Nat.one_pos⟩).contDiff
    | succ k ih =>
      intro m hm_le
      rcases Nat.eq_zero_or_pos m.val with hm0 | hm_pos
      · exact ih m (by omega)
      · have hfun : (fun z : Fin n → ℝ ↦ fmsToOcfInvCoord n B z m) =
            fun z ↦ z ⟨n - 1 - m.val, by omega⟩ +
              ∑ r ∈ (Finset.Ico (n - m.val) n).attach,
                iterTotalDeriv n (r.val - (n - m.val))
                  (fun y ↦ B ⟨r.val, (Finset.mem_Ico.mp r.property).2⟩ (y ⟨0, by omega⟩))
                  (fun j : Fin n ↦ if j.val < m.val then fmsToOcfInvCoord n B z j else 0) :=
          funext fun z ↦ fmsToOcfInvCoord_pos B z m hm_pos
        rw [hfun]
        have hprev : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
            (fun z : Fin n → ℝ ↦ fun j : Fin n ↦
              if j.val < m.val then fmsToOcfInvCoord n B z j else 0) := by
          refine contDiff_pi' fun j ↦ ?_
          by_cases hjm : j.val < m.val
          · simp only [hjm, ↓reduceIte]
            exact ih j (by omega)
          · simp only [hjm, ↓reduceIte]
            exact contDiff_const
        refine (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ)
          ⟨n - 1 - m.val, by omega⟩).contDiff.add ?_
        refine ContDiff.sum fun r _ ↦ ?_
        have hterm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
            (iterTotalDeriv n (r.val - (n - m.val))
              (fun y ↦ B ⟨r.val, (Finset.mem_Ico.mp r.property).2⟩ (y ⟨0, by omega⟩))) :=
          contDiff_iterTotalDeriv _ ((hB _).comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) ⟨0, by omega⟩).contDiff)
        exact hterm.comp hprev
  exact contDiff_pi' fun m ↦ hcoord m.val m (le_refl _)

/-- `fmsToOcfInvCoord n B` is a left inverse to `fmsToOcfCoord n B`. -/
theorem fmsToOcf_leftInverse {n : ℕ} {B : Fin n → ℝ → ℝ}
    (hB : ∀ r, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (B r)) (x : Fin n → ℝ) :
    fmsToOcfInvCoord n B (fmsToOcfCoord n B x) = x := by
  ext m
  have hstrong : ∀ (k : ℕ) (m : Fin n), m.val ≤ k →
      fmsToOcfInvCoord n B (fmsToOcfCoord n B x) m = x m := by
    intro k
    induction k with
    | zero =>
      intro m hm0
      have hm_eq : m = ⟨0, m.pos⟩ := Fin.ext (Nat.eq_zero_of_le_zero hm0)
      rw [hm_eq, fmsToOcfInvCoord_zero m.pos, fmsToOcfCoord_last m.pos]
    | succ k ih =>
      intro m hm_le
      rcases Nat.eq_zero_or_pos m.val with hm0 | hm_pos
      · exact ih m (by omega)
      · rw [fmsToOcfInvCoord_pos B (fmsToOcfCoord n B x) m hm_pos]
        let k' : Fin n := ⟨n - 1 - m.val, by omega⟩
        have hk'_lt : k'.val + 1 < n := by dsimp [k']; omega
        rw [fmsToOcfCoord_lt B x k' hk'_lt]
        have hm_idx : (⟨n - 1 - k'.val, by omega⟩ : Fin n) = m := by
          ext
          dsimp [k']
          omega
        rw [hm_idx]
        have hsum_eq : ∑ r ∈ (Finset.Ico (n - m.val) n).attach,
            iterTotalDeriv n (r.val - (n - m.val))
              (fun y ↦ B ⟨r.val, (Finset.mem_Ico.mp r.property).2⟩ (y ⟨0, by omega⟩))
              (fun j : Fin n ↦
                if j.val < m.val then fmsToOcfInvCoord n B (fmsToOcfCoord n B x) j else 0) =
            ∑ r ∈ (Finset.Ico (k'.val + 1) n).attach,
              iterTotalDeriv n (r.val - (k'.val + 1))
                (fun y ↦ B ⟨r.val, (Finset.mem_Ico.mp r.property).2⟩ (y ⟨0, by omega⟩)) x := by
          refine Finset.sum_bij
            (fun r _ ↦ (⟨r.val, by
              have hb := Finset.mem_Ico.mp r.property
              exact Finset.mem_Ico.mpr ⟨by dsimp [k']; omega, hb.2⟩⟩ :
                {a // a ∈ Finset.Ico (k'.val + 1) n}))
            (fun _ _ ↦ Finset.mem_attach _ _)
            (fun r₁ _ r₂ _ h ↦ Subtype.ext
              (congrArg (Subtype.val : {a // a ∈ Finset.Ico (k'.val + 1) n} → ℕ) h))
            (fun r _ ↦ ⟨⟨r.val, by
              have hb := Finset.mem_Ico.mp r.property
              exact Finset.mem_Ico.mpr ⟨by dsimp [k'] at hb; omega, hb.2⟩⟩,
              Finset.mem_attach _ _, Subtype.ext rfl⟩)
            (fun r _ ↦ ?_)
          have hsub : r.val - (n - m.val) = r.val - (k'.val + 1) := by
            dsimp [k']
            omega
          rw [hsub]
          refine iterTotalDeriv_depends_on_prefix m.pos (hB _) _ _ x fun j hj ↦ ?_
          have hr_lt : r.val < n := (Finset.mem_Ico.mp r.property).2
          have hjm : j.val < m.val := by dsimp [k'] at hj; omega
          simp only [hjm, ↓reduceIte]
          exact ih j (by omega)
        rw [hsum_eq, sub_add_cancel]
  exact hstrong m.val m (le_refl _)

/-- `fmsToOcfInvCoord n B` is a right inverse to `fmsToOcfCoord n B`. -/
theorem fmsToOcf_rightInverse {n : ℕ} {B : Fin n → ℝ → ℝ}
    (hB : ∀ r, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (B r)) (z : Fin n → ℝ) :
    fmsToOcfCoord n B (fmsToOcfInvCoord n B z) = z := by
  ext k
  by_cases hk : k.val + 1 = n
  · have hk_eq : k = ⟨n - 1, Nat.sub_lt k.pos Nat.one_pos⟩ := by
      ext
      simp
      omega
    rw [congrArg (fmsToOcfCoord n B (fmsToOcfInvCoord n B z)) hk_eq,
      congrArg z hk_eq, fmsToOcfCoord_last k.pos, fmsToOcfInvCoord_zero k.pos]
  · have hk_lt : k.val + 1 < n := by omega
    rw [fmsToOcfCoord_lt B (fmsToOcfInvCoord n B z) k hk_lt]
    let m : Fin n := ⟨n - 1 - k.val, by omega⟩
    have hm_pos : 0 < m.val := by dsimp [m]; omega
    change fmsToOcfInvCoord n B z m - _ = z k
    rw [fmsToOcfInvCoord_pos B z m hm_pos]
    have hk_idx : (⟨n - 1 - m.val, by omega⟩ : Fin n) = k := by
      ext
      dsimp [m]
      omega
    rw [hk_idx]
    have hsum_eq : ∑ r ∈ (Finset.Ico (n - m.val) n).attach,
        iterTotalDeriv n (r.val - (n - m.val))
          (fun y ↦ B ⟨r.val, (Finset.mem_Ico.mp r.property).2⟩ (y ⟨0, by omega⟩))
          (fun j : Fin n ↦ if j.val < m.val then fmsToOcfInvCoord n B z j else 0) =
        ∑ r ∈ (Finset.Ico (k.val + 1) n).attach,
          iterTotalDeriv n (r.val - (k.val + 1))
            (fun y ↦ B ⟨r.val, (Finset.mem_Ico.mp r.property).2⟩ (y ⟨0, by omega⟩))
            (fmsToOcfInvCoord n B z) := by
      refine Finset.sum_bij
        (fun r _ ↦ (⟨r.val, by
          have hb := Finset.mem_Ico.mp r.property
          exact Finset.mem_Ico.mpr ⟨by dsimp [m] at hb; omega, hb.2⟩⟩ :
            {a // a ∈ Finset.Ico (k.val + 1) n}))
        (fun _ _ ↦ Finset.mem_attach _ _)
        (fun r₁ _ r₂ _ h ↦ Subtype.ext
          (congrArg (Subtype.val : {a // a ∈ Finset.Ico (k.val + 1) n} → ℕ) h))
        (fun r _ ↦ ⟨⟨r.val, by
          have hb := Finset.mem_Ico.mp r.property
          exact Finset.mem_Ico.mpr ⟨by dsimp [m]; omega, hb.2⟩⟩,
          Finset.mem_attach _ _, Subtype.ext rfl⟩)
        (fun r _ ↦ ?_)
      have hsub : r.val - (n - m.val) = r.val - (k.val + 1) := by
        dsimp [m]
        omega
      rw [hsub]
      refine iterTotalDeriv_depends_on_prefix k.pos (hB _) _ _ _ fun j hj ↦ ?_
      have hr_lt : r.val < n := (Finset.mem_Ico.mp r.property).2
      have hjm : j.val < m.val := by dsimp [m]; omega
      simp [hjm]
    rw [hsum_eq, add_sub_cancel_right]

/-- Global smooth diffeomorphism `z = Ψ'(x)` (`(268)`--`(270)`) from observer coordinates `x ∈ ℝⁿ`
to Observer Canonical Form coordinates `z ∈ ℝⁿ`. -/
noncomputable def fmsToOcfHomeomorph (n : ℕ) (B : Fin n → ℝ → ℝ)
    (hB : ∀ r, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (B r)) :
    OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ) :=
  (Homeomorph.mk
    { toFun := fmsToOcfCoord n B
      invFun := fmsToOcfInvCoord n B
      left_inv := fmsToOcf_leftInverse hB
      right_inv := fmsToOcf_rightInverse hB }
    (contDiff_fmsToOcfCoord hB).continuous
    (contDiff_fmsToOcfInvCoord hB).continuous).toOpenPartialHomeomorph

@[simp]
theorem fmsToOcfHomeomorph_apply (n : ℕ) (B : Fin n → ℝ → ℝ)
    (hB : ∀ r, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (B r)) (x : Fin n → ℝ) :
    fmsToOcfHomeomorph n B hB x = fmsToOcfCoord n B x := by
  unfold fmsToOcfHomeomorph
  rfl

@[simp]
theorem fmsToOcfHomeomorph_symm_apply (n : ℕ) (B : Fin n → ℝ → ℝ)
    (hB : ∀ r, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (B r)) (z : Fin n → ℝ) :
    (fmsToOcfHomeomorph n B hB).symm z = fmsToOcfInvCoord n B z := by
  unfold fmsToOcfHomeomorph
  rfl

@[simp]
theorem fmsToOcfHomeomorph_source (n : ℕ) (B : Fin n → ℝ → ℝ)
    (hB : ∀ r, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (B r)) :
    (fmsToOcfHomeomorph n B hB).source = Set.univ := by
  unfold fmsToOcfHomeomorph
  rfl

@[simp]
theorem fmsToOcfHomeomorph_target (n : ℕ) (B : Fin n → ℝ → ℝ)
    (hB : ∀ r, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (B r)) :
    (fmsToOcfHomeomorph n B hB).target = Set.univ := by
  unfold fmsToOcfHomeomorph
  rfl

/-- Smoothness of `fmsToOcfHomeomorph n B hB` on its source `Set.univ`. -/
theorem contDiffOn_fmsToOcfHomeomorph (n : ℕ) (B : Fin n → ℝ → ℝ)
    (hB : ∀ r, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (B r)) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fmsToOcfHomeomorph n B hB) (fmsToOcfHomeomorph n B hB).source := by
  rw [fmsToOcfHomeomorph_source]
  exact (contDiff_fmsToOcfCoord hB).contDiffOn

/-- Smoothness of `(fmsToOcfHomeomorph n B hB).symm` on its target `Set.univ`. -/
theorem contDiffOn_fmsToOcfHomeomorph_symm (n : ℕ) (B : Fin n → ℝ → ℝ)
    (hB : ∀ r, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (B r)) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fmsToOcfHomeomorph n B hB).symm (fmsToOcfHomeomorph n B hB).target := by
  rw [fmsToOcfHomeomorph_target]
  exact (contDiff_fmsToOcfInvCoord hB).contDiffOn

/-! ### Pushforward of the Observer Vector Field to OCF (`(993)`--`(1015)`) -/

private lemma fderiv_observerVectorField_apply {n : ℕ} (hn : 0 < n)
    (p : (Fin n → ℝ) → ℝ) (g : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    fderiv ℝ g x (observerVectorField n p x) =
      totalDerivOp n g x + p x * partialCoord ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ g x := by
  have hsum : observerVectorField n p x =
      ∑ i : Fin n, observerVectorField n p x i • Pi.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hsum, map_sum]
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  have hsplit : ∑ i : Fin n,
      (fderiv ℝ g x) (observerVectorField n p x i • Pi.single i (1 : ℝ)) =
      (fderiv ℝ g x) (observerVectorField n p x last • Pi.single last (1 : ℝ)) +
      ∑ i ∈ Finset.univ.erase last,
        (fderiv ℝ g x) (observerVectorField n p x i • Pi.single i (1 : ℝ)) :=
    (Finset.add_sum_erase Finset.univ
      (fun i : Fin n ↦ (fderiv ℝ g x) (observerVectorField n p x i • Pi.single i (1 : ℝ)))
      (Finset.mem_univ last)).symm
  rw [hsplit]
  have hlast : (fderiv ℝ g x) (observerVectorField n p x last • Pi.single last (1 : ℝ)) =
      p x * partialCoord last g x := by
    rw [map_smul, smul_eq_mul, ← partialCoord_def, observerVectorField_apply_last hn p x]
  rw [hlast, add_comm]
  congr 1
  rw [totalDerivOp_def]
  refine Finset.sum_bij
    (fun (i : Fin n) (hi : i ∈ Finset.univ.erase last) ↦
      (⟨i.val, by
        have hne : i ≠ last := (Finset.mem_erase.mp hi).1
        have hval : i.val ≠ n - 1 := fun h ↦ hne (Fin.ext h)
        omega⟩ : Fin (n - 1)))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin (n - 1) → ℕ) h))
    (fun l _ ↦ ⟨⟨l.val, by omega⟩,
      Finset.mem_erase.mpr ⟨fun h ↦ by
        have := congrArg Fin.val h
        dsimp [last] at this
        omega, Finset.mem_univ _⟩, rfl⟩)
    (fun i hi ↦ ?_)
  have hne : i ≠ last := (Finset.mem_erase.mp hi).1
  have hlt : i.val + 1 < n := by
    have hval : i.val ≠ n - 1 := fun h ↦ hne (Fin.ext h)
    omega
  rw [map_smul, smul_eq_mul, ← partialCoord_def, observerVectorField_apply_lt p x i hlt]

private lemma fderiv_coordProj_observerVectorField {n : ℕ}
    (p : (Fin n → ℝ) → ℝ) (m : Fin n) (x : Fin n → ℝ) :
    fderiv ℝ (fun y : Fin n → ℝ ↦ y m) x (observerVectorField n p x) =
      observerVectorField n p x m := by
  let proj : (Fin n → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) m
  have hp : (fun y : Fin n → ℝ ↦ y m) = proj := rfl
  rw [hp, proj.fderiv]
  rfl

private lemma fderiv_iterTotalDeriv_univariate_observerVectorField {n : ℕ} (hn : 0 < n)
    (p : (Fin n → ℝ) → ℝ) {F : ℝ → ℝ} (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F)
    {m : ℕ} (hm : m + 1 < n) (x : Fin n → ℝ) :
    fderiv ℝ (iterTotalDeriv n m (fun y ↦ F (y ⟨0, hn⟩))) x (observerVectorField n p x) =
      iterTotalDeriv n (m + 1) (fun y ↦ F (y ⟨0, hn⟩)) x := by
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  have hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (iterTotalDeriv n m (fun y ↦ F (y ⟨0, hn⟩))) :=
    contDiff_iterTotalDeriv m (hF.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) ⟨0, hn⟩).contDiff)
  rw [fderiv_observerVectorField_apply hn p _ x, iterTotalDeriv_succ]
  have hlast_zero : partialCoord last
      (iterTotalDeriv n m (fun y ↦ F (y ⟨0, hn⟩))) x = 0 := by
    have hline : (fun t : ℝ ↦ iterTotalDeriv n m (fun y ↦ F (y ⟨0, hn⟩))
        (x + t • Pi.single last 1)) =
        fun _ : ℝ ↦ iterTotalDeriv n m (fun y ↦ F (y ⟨0, hn⟩)) x := by
      funext t
      refine iterTotalDeriv_depends_on_prefix hn hF m _ x fun j hj ↦ ?_
      have hne : j ≠ last := by
        intro h
        have := congrArg Fin.val h
        dsimp [last] at this
        omega
      simp [Pi.single_eq_of_ne hne]
    have hd1 : HasDerivAt (fun t : ℝ ↦ iterTotalDeriv n m (fun y ↦ F (y ⟨0, hn⟩))
        (x + t • Pi.single last 1))
        (partialCoord last (iterTotalDeriv n m (fun y ↦ F (y ⟨0, hn⟩))) x) 0 := by
      have hl : HasDerivAt (fun t : ℝ ↦ x + t • Pi.single last 1)
          (Pi.single last (1 : ℝ)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
          (Pi.single last (1 : ℝ))).const_add x
      have hg0 : HasFDerivAt (iterTotalDeriv n m (fun y ↦ F (y ⟨0, hn⟩)))
          (fderiv ℝ (iterTotalDeriv n m (fun y ↦ F (y ⟨0, hn⟩)))
            (x + (0 : ℝ) • Pi.single last 1))
          (x + (0 : ℝ) • Pi.single last 1) :=
        ((contDiff_infty_iff_fderiv.mp hg).1 _).hasFDerivAt
      have hpt : (fderiv ℝ (iterTotalDeriv n m (fun y ↦ F (y ⟨0, hn⟩)))
          (x + (0 : ℝ) • Pi.single last 1)) (Pi.single last 1) =
          partialCoord last (iterTotalDeriv n m (fun y ↦ F (y ⟨0, hn⟩))) x := by
        simp [partialCoord_def]
      rw [← hpt]
      exact hg0.comp_hasDerivAt 0 hl
    have hd2 : HasDerivAt (fun t : ℝ ↦ iterTotalDeriv n m (fun y ↦ F (y ⟨0, hn⟩))
        (x + t • Pi.single last 1)) 0 0 := by
      rw [hline]
      exact hasDerivAt_const 0 _
    exact hd1.unique hd2
  rw [hlast_zero, mul_zero, add_zero]

/-- **FMS-to-OCF Pushforward (`(993)`--`(1015)`)**: when `p(x) = ∑_{r=0}^{n-1} D^r B_r(x₁)` for
smooth `B_r`, the global diffeomorphism `z = fmsToOcfCoord n B x` pushes `observerVectorField n p`
forward to `ocfVectorField n (fun y r ↦ B r y)` and satisfies `x₁ = C z`. -/
theorem fmsToOcf_pushforward_eq {n : ℕ} (hn : 0 < n) {B : Fin n → ℝ → ℝ}
    (hB : ∀ r, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (B r))
    {p : (Fin n → ℝ) → ℝ}
    (hp_eq : ∀ x : Fin n → ℝ, p x = ∑ r : Fin n,
      iterTotalDeriv n r.val (fun y ↦ B r (y ⟨0, hn⟩)) x)
    (x : Fin n → ℝ) :
    fderiv ℝ (fmsToOcfCoord n B) x (observerVectorField n p x) =
      ocfVectorField n (fun y r ↦ B r y) (fmsToOcfCoord n B x) ∧
    x ⟨0, hn⟩ = ocfRowC n ⬝ᵥ fmsToOcfCoord n B x := by
  have hout : x ⟨0, hn⟩ = ocfRowC n ⬝ᵥ fmsToOcfCoord n B x := by
    rw [dotProduct, Finset.sum_eq_single ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩]
    · simp [ocfRowC_apply, Nat.sub_add_cancel hn, fmsToOcfCoord_last hn]
    · intro j _ hne
      have hne' : j.val + 1 ≠ n := by
        intro h
        apply hne
        ext
        dsimp
        omega
      simp [ocfRowC_apply, hne']
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  refine ⟨?_, hout⟩
  ext k
  have hdiff : DifferentiableAt ℝ (fmsToOcfCoord n B) x :=
    ((contDiff_infty_iff_fderiv.mp (contDiff_fmsToOcfCoord hB)).1 x)
  have hcomp_k : fderiv ℝ (fmsToOcfCoord n B) x (observerVectorField n p x) k =
      fderiv ℝ (fun y : Fin n → ℝ ↦ fmsToOcfCoord n B y k) x (observerVectorField n p x) := by
    let proj : (Fin n → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k
    have hc := (proj.hasFDerivAt.comp x hdiff.hasFDerivAt).fderiv
    exact (DFunLike.congr_fun hc (observerVectorField n p x)).symm
  rw [hcomp_k, ocfVectorField_def, Pi.add_apply, Matrix.mulVec, dotProduct, ← hout]
  have hA_row : ∑ j : Fin n, ocfMatrixA n k j * fmsToOcfCoord n B x j =
      if hk0 : k.val = 0 then 0 else fmsToOcfCoord n B x ⟨k.val - 1, by omega⟩ := by
    split_ifs with hk0
    · refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [ocfMatrixA_apply]
      have hne : k.val ≠ j.val + 1 := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, zero_mul]
    · rw [Finset.sum_eq_single ⟨k.val - 1, by omega⟩]
      · rw [ocfMatrixA_apply]
        have hidx : k.val = k.val - 1 + 1 := by omega
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hidx h, one_mul]
      · intro j _ hne
        rw [ocfMatrixA_apply]
        have hne' : k.val ≠ j.val + 1 := by
          intro h
          apply hne
          ext
          dsimp
          omega
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne', zero_mul]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
  rw [hA_row]
  rcases Nat.eq_zero_or_pos k.val with hk0 | hk_pos
  · simp only [hk0, ↓reduceDIte, zero_add]
    have hk_eq : k = ⟨0, hn⟩ := Fin.ext hk0
    subst hk_eq
    by_cases hn1 : n = 1
    · subst hn1
      have h0 : (⟨0, Nat.one_pos⟩ : Fin 1) = ⟨1 - 1, Nat.sub_lt Nat.one_pos Nat.one_pos⟩ := rfl
      have hfun : (fun y : Fin 1 → ℝ ↦ fmsToOcfCoord 1 B y ⟨0, Nat.one_pos⟩) =
          fun y ↦ y ⟨0, Nat.one_pos⟩ :=
        funext fun y ↦ fmsToOcfCoord_last Nat.one_pos B y
      rw [hfun, fderiv_coordProj_observerVectorField p ⟨0, Nat.one_pos⟩ x,
        h0, observerVectorField_apply_last Nat.one_pos p x, hp_eq x]
      have huniv : (Finset.univ : Finset (Fin 1)) = {⟨0, Nat.one_pos⟩} := by
        ext i
        fin_cases i
        simp
      rw [huniv, Finset.sum_singleton, iterTotalDeriv_zero]
    · have hk_lt : (0 : ℕ) + 1 < n := by omega
      let projLast : (Fin n → ℝ) → ℝ := fun y ↦ y ⟨n - 1 - 0, by omega⟩
      let tailSum : (Fin n → ℝ) → ℝ := fun y ↦
        ∑ r ∈ (Finset.Ico 1 n).attach,
          iterTotalDeriv n (r.val - 1)
            (fun z ↦ B ⟨r.val, (Finset.mem_Ico.mp r.property).2⟩ (z ⟨0, by omega⟩)) y
      have hfun : (fun y : Fin n → ℝ ↦ fmsToOcfCoord n B y ⟨0, hn⟩) = projLast - tailSum :=
        funext fun y ↦ fmsToOcfCoord_lt B y ⟨0, hn⟩ hk_lt
      rw [hfun]
      have hproj_diff : DifferentiableAt ℝ projLast x :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ)
          ⟨n - 1 - 0, by omega⟩).differentiableAt
      have hterm_diff : ∀ r ∈ (Finset.Ico 1 n).attach, DifferentiableAt ℝ
          (iterTotalDeriv n (r.val - 1)
            (fun z ↦ B ⟨r.val, (Finset.mem_Ico.mp r.property).2⟩ (z ⟨0, by omega⟩))) x := by
        intro r _
        exact ((contDiff_infty_iff_fderiv.mp
          (contDiff_iterTotalDeriv (r.val - 1) ((hB _).comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ)
              ⟨0, by omega⟩).contDiff))).1 x)
      have hsum_diff : DifferentiableAt ℝ tailSum x :=
        DifferentiableAt.fun_sum hterm_diff
      rw [fderiv_sub hproj_diff hsum_diff, sub_apply]
      have hproj_val : fderiv ℝ projLast x (observerVectorField n p x) = p x := by
        rw [fderiv_coordProj_observerVectorField p _ x]
        have hlast_idx : (⟨n - 1 - 0, by omega⟩ : Fin n) =
            ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by ext; simp
        rw [hlast_idx, observerVectorField_apply_last hn p x]
      rw [hproj_val, hp_eq x]
      have hfsum : fderiv ℝ tailSum x =
          ∑ r ∈ (Finset.Ico 1 n).attach, fderiv ℝ
            (iterTotalDeriv n (r.val - 1)
              (fun z ↦ B ⟨r.val, (Finset.mem_Ico.mp r.property).2⟩ (z ⟨0, by omega⟩))) x :=
        fderiv_fun_sum hterm_diff
      rw [hfsum, sum_apply]
      have hsplit : ∑ r : Fin n, iterTotalDeriv n r.val (fun y ↦ B r (y ⟨0, hn⟩)) x =
          B ⟨0, hn⟩ (x ⟨0, hn⟩) +
          ∑ r ∈ Finset.univ.erase ⟨0, hn⟩,
            iterTotalDeriv n r.val (fun y ↦ B r (y ⟨0, hn⟩)) x := by
        rw [← Finset.add_sum_erase Finset.univ
          (fun r : Fin n ↦ iterTotalDeriv n r.val (fun y ↦ B r (y ⟨0, hn⟩)) x)
          (Finset.mem_univ ⟨0, hn⟩), iterTotalDeriv_zero]
      rw [hsplit]
      have htail_eq : ∑ r ∈ (Finset.Ico 1 n).attach,
          fderiv ℝ (iterTotalDeriv n (r.val - 1)
            (fun z ↦ B ⟨r.val, (Finset.mem_Ico.mp r.property).2⟩ (z ⟨0, by omega⟩))) x
            (observerVectorField n p x) =
          ∑ r ∈ Finset.univ.erase ⟨0, hn⟩,
            iterTotalDeriv n r.val (fun y ↦ B r (y ⟨0, hn⟩)) x := by
        refine Finset.sum_bij
          (fun r _ ↦ (⟨r.val, (Finset.mem_Ico.mp r.property).2⟩ : Fin n))
          (fun r _ ↦ Finset.mem_erase.mpr ⟨fun h ↦ by
            have := congrArg Fin.val h
            have h1 := (Finset.mem_Ico.mp r.property).1
            dsimp at this
            omega, Finset.mem_univ _⟩)
          (fun _ _ _ _ h ↦ Subtype.ext (congrArg (Fin.val : Fin n → ℕ) h))
          (fun r hr ↦ by
            have hne : r ≠ ⟨0, hn⟩ := (Finset.mem_erase.mp hr).1
            have hr1 : 1 ≤ r.val := by
              have : r.val ≠ 0 := fun h0 ↦ hne (Fin.ext h0)
              omega
            exact ⟨⟨r.val, Finset.mem_Ico.mpr ⟨hr1, r.isLt⟩⟩, Finset.mem_attach _ _,
              Fin.ext rfl⟩)
          (fun r _ ↦ ?_)
        have hr_bounds := Finset.mem_Ico.mp r.property
        rw [fderiv_iterTotalDeriv_univariate_observerVectorField hn p (hB _) (by omega) x]
        have hsub : r.val - 1 + 1 = r.val := by omega
        simp [hsub]
      rw [htail_eq, add_sub_cancel_right]
  · have hk_ne0 : k.val ≠ 0 := Nat.ne_of_gt hk_pos
    simp only [hk_ne0, ↓reduceDIte]
    let km1 : Fin n := ⟨k.val - 1, by omega⟩
    have hkm1_lt : km1.val + 1 < n := by dsimp [km1]; omega
    rw [fmsToOcfCoord_lt B x km1 hkm1_lt]
    have hk_mem_ico : k.val ∈ Finset.Ico (km1.val + 1) n := by
      simp only [Finset.mem_Ico]
      dsimp [km1]
      omega
    have hsum_km1 : ∑ r ∈ (Finset.Ico (km1.val + 1) n).attach,
        iterTotalDeriv n (r.val - (km1.val + 1))
          (fun y ↦ B ⟨r.val, (Finset.mem_Ico.mp r.property).2⟩ (y ⟨0, by omega⟩)) x =
        B k (x ⟨0, hn⟩) +
        ∑ r ∈ (Finset.Ico (k.val + 1) n).attach,
          iterTotalDeriv n (r.val - k.val)
            (fun y ↦ B ⟨r.val, (Finset.mem_Ico.mp r.property).2⟩ (y ⟨0, by omega⟩)) x := by
      let ksub : {a // a ∈ Finset.Ico (km1.val + 1) n} := ⟨k.val, hk_mem_ico⟩
      rw [← Finset.add_sum_erase _
        (fun r : {a // a ∈ Finset.Ico (km1.val + 1) n} ↦
          iterTotalDeriv n (r.val - (km1.val + 1))
            (fun y ↦ B ⟨r.val, (Finset.mem_Ico.mp r.property).2⟩ (y ⟨0, by omega⟩)) x)
        (Finset.mem_attach _ ksub)]
      congr 1
      · have hsub0 : ksub.val - (km1.val + 1) = 0 := by dsimp [ksub, km1]; omega
        rw [hsub0, iterTotalDeriv_zero]
      · refine Finset.sum_bij
          (fun r hr ↦ (⟨r.val, by
            have hne : r ≠ ksub := (Finset.mem_erase.mp hr).1
            have hb := Finset.mem_Ico.mp r.property
            have hval_ne : r.val ≠ k.val := fun h ↦ hne (Subtype.ext h)
            exact Finset.mem_Ico.mpr ⟨by dsimp [km1] at hb; omega, hb.2⟩⟩ :
              {a // a ∈ Finset.Ico (k.val + 1) n}))
          (fun _ _ ↦ Finset.mem_attach _ _)
          (fun _ _ _ _ h ↦ Subtype.ext
            (congrArg (Subtype.val : {a // a ∈ Finset.Ico (k.val + 1) n} → ℕ) h))
          (fun r _ ↦ ⟨⟨r.val, by
            have hb := Finset.mem_Ico.mp r.property
            exact Finset.mem_Ico.mpr ⟨by dsimp [km1]; omega, hb.2⟩⟩,
            Finset.mem_erase.mpr ⟨fun h ↦ by
              have := congrArg Subtype.val h
              have hb := (Finset.mem_Ico.mp r.property).1
              dsimp [ksub] at this
              omega, Finset.mem_attach _ _⟩, Subtype.ext rfl⟩)
          (fun r _ ↦ ?_)
        have hsub : r.val - (km1.val + 1) = r.val - k.val := by dsimp [km1]; omega
        simp [hsub]
    rw [hsum_km1]
    by_cases hk_last : k.val + 1 = n
    · have hk_eq : k = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
        ext
        simp
        omega
      have hfun : (fun y : Fin n → ℝ ↦ fmsToOcfCoord n B y k) =
          fun y ↦ y ⟨0, hn⟩ := by
        funext y
        rw [congrArg (fmsToOcfCoord n B y) hk_eq, fmsToOcfCoord_last hn]
      rw [hfun, fderiv_coordProj_observerVectorField p ⟨0, hn⟩ x]
      have h0_lt : (0 : ℕ) + 1 < n := by omega
      rw [observerVectorField_apply_lt p x ⟨0, hn⟩ h0_lt]
      have hsum0 : ∑ r ∈ (Finset.Ico (k.val + 1) n).attach,
          iterTotalDeriv n (r.val - k.val)
            (fun y ↦ B ⟨r.val, (Finset.mem_Ico.mp r.property).2⟩ (y ⟨0, by omega⟩)) x = 0 := by
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        have hr := Finset.mem_Ico.mp r.property
        omega
      have hidx1 : (⟨n - 1 - km1.val, by omega⟩ : Fin n) = ⟨1, h0_lt⟩ := by
        ext
        dsimp [km1]
        omega
      rw [hsum0, hidx1]
      ring
    · have hk_lt : k.val + 1 < n := by omega
      let projMid : (Fin n → ℝ) → ℝ := fun y ↦ y ⟨n - 1 - k.val, by omega⟩
      let tailMid : (Fin n → ℝ) → ℝ := fun y ↦
        ∑ r ∈ (Finset.Ico (k.val + 1) n).attach,
          iterTotalDeriv n (r.val - (k.val + 1))
            (fun z ↦ B ⟨r.val, (Finset.mem_Ico.mp r.property).2⟩ (z ⟨0, by omega⟩)) y
      have hfun : (fun y : Fin n → ℝ ↦ fmsToOcfCoord n B y k) = projMid - tailMid :=
        funext fun y ↦ fmsToOcfCoord_lt B y k hk_lt
      rw [hfun]
      have hproj_diff : DifferentiableAt ℝ projMid x :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ)
          ⟨n - 1 - k.val, by omega⟩).differentiableAt
      have hterm_diff : ∀ r ∈ (Finset.Ico (k.val + 1) n).attach, DifferentiableAt ℝ
          (iterTotalDeriv n (r.val - (k.val + 1))
            (fun z ↦ B ⟨r.val, (Finset.mem_Ico.mp r.property).2⟩ (z ⟨0, by omega⟩))) x := by
        intro r _
        exact ((contDiff_infty_iff_fderiv.mp
          (contDiff_iterTotalDeriv (r.val - (k.val + 1)) ((hB _).comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ)
              ⟨0, by omega⟩).contDiff))).1 x)
      have hsum_diff : DifferentiableAt ℝ tailMid x :=
        DifferentiableAt.fun_sum hterm_diff
      rw [fderiv_sub hproj_diff hsum_diff, sub_apply]
      have hproj_val : fderiv ℝ projMid x (observerVectorField n p x) =
          x ⟨n - 1 - km1.val, by omega⟩ := by
        rw [fderiv_coordProj_observerVectorField p _ x,
          observerVectorField_apply_lt p x _ (by dsimp; omega)]
        have hidx_eq : (⟨(n - 1 - k.val) + 1, by omega⟩ : Fin n) =
            ⟨n - 1 - km1.val, by omega⟩ := by
          ext
          dsimp [km1]
          omega
        rw [hidx_eq]
      rw [hproj_val]
      have hfsum : fderiv ℝ tailMid x =
          ∑ r ∈ (Finset.Ico (k.val + 1) n).attach, fderiv ℝ
            (iterTotalDeriv n (r.val - (k.val + 1))
              (fun z ↦ B ⟨r.val, (Finset.mem_Ico.mp r.property).2⟩ (z ⟨0, by omega⟩))) x :=
        fderiv_fun_sum hterm_diff
      rw [hfsum, sum_apply]
      have hsum_deriv : ∑ r ∈ (Finset.Ico (k.val + 1) n).attach,
          fderiv ℝ (iterTotalDeriv n (r.val - (k.val + 1))
            (fun z ↦ B ⟨r.val, (Finset.mem_Ico.mp r.property).2⟩ (z ⟨0, by omega⟩))) x
            (observerVectorField n p x) =
          ∑ r ∈ (Finset.Ico (k.val + 1) n).attach,
            iterTotalDeriv n (r.val - k.val)
              (fun y ↦ B ⟨r.val, (Finset.mem_Ico.mp r.property).2⟩ (y ⟨0, by omega⟩)) x := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hr_bounds := Finset.mem_Ico.mp r.property
        rw [fderiv_iterTotalDeriv_univariate_observerVectorField hn p (hB _) (by omega) x]
        have hsub : r.val - (k.val + 1) + 1 = r.val - k.val := by omega
        simp [hsub]
      rw [hsum_deriv]
      ring

private lemma fmsToOcfCoord_depends_on_prefix {n : ℕ} (hn : 0 < n) {B₁ B₂ : Fin n → ℝ → ℝ}
    {x : Fin n → ℝ}
    (hB_nhds : ∀ r : Fin n, ∀ᶠ y in nhds (x ⟨0, hn⟩), B₁ r y = B₂ r y)
    (k : Fin n) :
    fmsToOcfCoord n B₁ x k = fmsToOcfCoord n B₂ x k := by
  by_cases hk : k.val + 1 = n
  · have hk_eq : k = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by ext; simp; omega
    rw [hk_eq, fmsToOcfCoord_last hn, fmsToOcfCoord_last hn]
  · have hk_lt : k.val + 1 < n := by omega
    rw [fmsToOcfCoord_lt B₁ x k hk_lt, fmsToOcfCoord_lt B₂ x k hk_lt]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hpre : (fun w : Fin n → ℝ ↦ w ⟨0, hn⟩) ⁻¹'
        {y : ℝ | B₁ ⟨r.val, (Finset.mem_Ico.mp r.property).2⟩ y =
          B₂ ⟨r.val, (Finset.mem_Ico.mp r.property).2⟩ y} ∈ nhds x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) ⟨0, hn⟩).continuous.continuousAt
        |>.preimage_mem_nhds (hB_nhds ⟨r.val, (Finset.mem_Ico.mp r.property).2⟩)
    exact (iterTotalDeriv_congr_eventuallyEq (r.val - (k.val + 1)) hpre).self_of_nhds

/-- **Local FMS-to-OCF Diffeomorphism and Pushforward on Open Regions**: if `B` is smooth on an
open set `U₁ ⊆ ℝ` with `x₀ ⟨0, hn⟩ ∈ U₁` and `p(x) = ∑ D^r B_r(x₁)` on an open neighborhood `Ω`
of `x₀`, then restricting `fmsToOcfCoord n B` around `x₀` yields a smooth local diffeomorphism
(`OpenPartialHomeomorph`) pushing `observerVectorField n p` forward to
`ocfVectorField n (fun y r ↦ B r y)` with `x ⟨0, hn⟩ = ocfRowC n ⬝ᵥ Φ x`. -/
theorem exists_fmsToOcfLocalHomeomorph {n : ℕ} (hn : 0 < n)
    {Ω : Set (Fin n → ℝ)} (hΩ_open : IsOpen Ω)
    {U₁ : Set ℝ} (hU₁_open : IsOpen U₁)
    {B : Fin n → ℝ → ℝ}
    (hB : ∀ r, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (B r) U₁)
    {p : (Fin n → ℝ) → ℝ}
    (hp_eq : ∀ x ∈ Ω, p x = ∑ r : Fin n,
      iterTotalDeriv n r.val (fun y ↦ B r (y ⟨0, hn⟩)) x)
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ Ω) (hx₀_U₁ : x₀ ⟨0, hn⟩ ∈ U₁) :
    ∃ Φ : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ),
      x₀ ∈ Φ.source ∧
      Φ.source ⊆ Ω ∧
      (∀ x ∈ Φ.source, x ⟨0, hn⟩ ∈ U₁) ∧
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ Φ.source ∧
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ.symm Φ.target ∧
      (∀ x ∈ Φ.source, Φ x = fmsToOcfCoord n B x) ∧
      (∀ x ∈ Φ.source, fderiv ℝ Φ x (observerVectorField n p x) =
        ocfVectorField n (fun y r ↦ B r y) (Φ x)) ∧
      (∀ x ∈ Φ.source, x ⟨0, hn⟩ = ocfRowC n ⬝ᵥ Φ x) := by
  obtain ⟨ρ, hρ, hball_U₁⟩ := Metric.nhds_basis_ball.mem_iff.mp (hU₁_open.mem_nhds hx₀_U₁)
  choose B_ext hB_ext_smooth hB_ext_eq using fun r : Fin n ↦
    exists_smooth_extension_from_ball_1d (x₀ ⟨0, hn⟩) hρ ((hB r).mono hball_U₁)
  let φ_glob := fmsToOcfHomeomorph n B_ext hB_ext_smooth
  let V : Set (Fin n → ℝ) :=
    Ω ∩ (fun x : Fin n → ℝ ↦ x ⟨0, hn⟩) ⁻¹' Metric.ball (x₀ ⟨0, hn⟩) (ρ / 4)
  have hV_open : IsOpen V := hΩ_open.inter (Metric.isOpen_ball.preimage
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) ⟨0, hn⟩).continuous)
  have hx₀_V : x₀ ∈ V := ⟨hx₀, Metric.mem_ball_self (by positivity)⟩
  let Φ : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ) := φ_glob.restrOpen V hV_open
  have hΦ_src : Φ.source = V := by
    ext x
    simp [Φ, φ_glob]
  have hΦ_eq_B : ∀ x ∈ Φ.source, Φ x = fmsToOcfCoord n B x := by
    intro x hx
    rw [hΦ_src] at hx
    change fmsToOcfCoord n B_ext x = fmsToOcfCoord n B x
    ext k
    refine fmsToOcfCoord_depends_on_prefix hn (fun r ↦ ?_) k
    filter_upwards [Metric.isOpen_ball.mem_nhds hx.2] with y hy
    exact hB_ext_eq r y hy
  have hp_ext_eq : ∀ x ∈ Φ.source, p x = ∑ r : Fin n,
      iterTotalDeriv n r.val (fun y ↦ B_ext r (y ⟨0, hn⟩)) x := by
    intro x hx
    rw [hΦ_src] at hx
    rw [hp_eq x hx.1]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hB_nhds : (fun w : Fin n → ℝ ↦ B r (w ⟨0, hn⟩)) =ᶠ[nhds x]
        fun w ↦ B_ext r (w ⟨0, hn⟩) := by
      have hpre : (fun w : Fin n → ℝ ↦ w ⟨0, hn⟩) ⁻¹' Metric.ball (x₀ ⟨0, hn⟩) (ρ / 4) ∈
          nhds x :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) ⟨0, hn⟩).continuous
          |>.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hx.2)
      filter_upwards [hpre] with w hw
      exact (hB_ext_eq r (w ⟨0, hn⟩) hw).symm
    exact (iterTotalDeriv_congr_eventuallyEq r.val hB_nhds).self_of_nhds
  refine ⟨Φ, ?_, ?_, ?_, ?_, ?_, hΦ_eq_B, ?_, ?_⟩
  · rw [hΦ_src]; exact hx₀_V
  · intro x hx; rw [hΦ_src] at hx; exact hx.1
  · intro x hx; rw [hΦ_src] at hx
    exact hball_U₁ (Metric.mem_ball.mpr (by have := Metric.mem_ball.mp hx.2; linarith))
  · exact (contDiffOn_fmsToOcfHomeomorph n B_ext hB_ext_smooth).mono (by simp [Φ, φ_glob])
  · intro z hz
    have hz_tgt : z ∈ φ_glob.target := by simp [φ_glob]
    exact (contDiffOn_fmsToOcfHomeomorph_symm n B_ext hB_ext_smooth z hz_tgt).mono
      (by simp [Φ, φ_glob])
  · intro x hx
    have hev : (Φ : (Fin n → ℝ) → (Fin n → ℝ)) =ᶠ[nhds x] fmsToOcfCoord n B_ext := by
      filter_upwards [Φ.open_source.mem_nhds hx] with y _
      rfl
    rw [hev.fderiv_eq]
    have hpush := fmsToOcf_pushforward_eq hn hB_ext_smooth (fun z ↦ rfl) x
    have hφ_x : Φ x = fmsToOcfCoord n B_ext x := rfl
    have hx_V : x ∈ V := hΦ_src ▸ hx
    have hobs_eq : observerVectorField n p x =
        observerVectorField n (fun z ↦ ∑ r : Fin n,
          iterTotalDeriv n r.val (fun y ↦ B_ext r (y ⟨0, hn⟩)) z) x := by
      ext i
      by_cases hi : i.val + 1 < n
      · rw [observerVectorField_apply_lt _ _ i hi, observerVectorField_apply_lt _ _ i hi]
      · have hi_eq : i = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by ext; simp; omega
        rw [hi_eq, observerVectorField_apply_last hn, observerVectorField_apply_last hn,
          hp_ext_eq x hx]
    rw [hobs_eq, hpush.1, ← hφ_x, ocfVectorField_def, ocfVectorField_def]
    congr 1
    rw [hφ_x, ← hpush.2]
    ext r
    exact hB_ext_eq r (x ⟨0, hn⟩) hx_V.2
  · intro x hx
    change x ⟨0, hn⟩ = ocfRowC n ⬝ᵥ fmsToOcfCoord n B_ext x
    exact (fmsToOcf_pushforward_eq hn hB_ext_smooth (fun z ↦ rfl) x).2

end Papers.arxiv_2608_18804
