module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vatsal Pramod Jha, Udaya Parampalli, Abhay
   Kumar Singh, "A Symbol-Pair Decoder for CSS Codes", arXiv:2409.10979 (v1),
   https://arxiv.org/abs/2409.10979. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumCode.PauliStabilizer
public import Papers.arxiv_2409_10979.SymbolPairMetric

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Binary Symplectic Duality and Stabilizer Codes (Theorem 1)

This module formalizes the symplectic stabilizer framework and Theorem 1 (`introduction.tex:50–52`)
of V. P. Jha, U. Parampalli, and A. K. Singh, *"A Symbol-Pair Decoder for CSS Codes"*
(`arXiv:2409.10979v1`), on the canonical Hilbert-space Pauli group `Matrix.pauliGroup` and
stabilizer codespace `QuantumCode.stabilizerCodespace`, under standard Lean axioms:

1. **Symplectic phase space and Hermitian Pauli unitaries**: canonical `symplecticInner`
   (`QuantumCode.symplecticPairing`), `symplecticDual` (`TauCeti.symplecticDual`),
   `IsSymplecticSelfOrthogonal`, `symplecticCodeDist`, `finrank_add_finrank_symplecticDual`, and
   `pauliHermUnitary` (the involutive Hermitian unitary realization of `Matrix.pauliHermOp a b` in
   `Matrix.pauliGroup (Fin n)`).
2. **Stabilizer subgroup lift**: `symplecticStabilizerSubgroup` lifts every symplectic
   self-orthogonal subspace $S \subseteq (\mathbb{F}_2^n)^2$ to a genuine Hilbert-space stabilizer
   subgroup $G \le \mathcal{P}_n$ satisfying `QuantumCode.IsStabilizerSubgroup G`,
   $|G| = 2^{\dim S}$, $\dim_{\mathbb{C}} C(G) = 2^{n - \dim S}$, normalizer correspondence
   `mem_normalizer_symplecticStabilizerSubgroup_iff`, and trivial-error correspondence
   `mem_center_sup_symplecticStabilizerSubgroup_iff`.
3. **Theorem 1 (`introduction.tex:50–52`)**: `stabilizer_code_parameters` proves that every
   symplectic self-orthogonal subspace $S \subseteq (\mathbb{F}_2^n)^2$ of dimension $n - k$
   ($k \le n$) with $\mathrm{wt}_{\mathrm{symp}}(x) \ge d$ on $S^{\perp_{\mathrm{symp}}} \setminus
   S$ yields a genuine $[[n, k, \ge d]]$ Hilbert-space stabilizer code.

## Main declarations

* `Papers.arxiv_2409_10979.symplecticInner`, `Papers.arxiv_2409_10979.symplecticDual`,
  `Papers.arxiv_2409_10979.IsSymplecticSelfOrthogonal`,
  `Papers.arxiv_2409_10979.symplecticCodeDist`,
  `Papers.arxiv_2409_10979.finrank_add_finrank_symplecticDual`,
  `Papers.arxiv_2409_10979.pauliHermUnitary`.
* `Papers.arxiv_2409_10979.symplecticStabilizerSubgroup`,
  `Papers.arxiv_2409_10979.isStabilizerSubgroup_symplecticStabilizerSubgroup`,
  `Papers.arxiv_2409_10979.natCard_symplecticStabilizerSubgroup`,
  `Papers.arxiv_2409_10979.finrank_stabilizerCodespace_symplecticStabilizerSubgroup`,
  `Papers.arxiv_2409_10979.mem_normalizer_symplecticStabilizerSubgroup_iff`,
  `Papers.arxiv_2409_10979.mem_center_sup_symplecticStabilizerSubgroup_iff`,
  `Papers.arxiv_2409_10979.stabilizer_code_parameters`.
-/

namespace Papers.arxiv_2409_10979

open scoped Matrix

public section

/-! ### 1. Symplectic phase space, duality, and Hermitian Pauli unitaries -/

/-- The binary symplectic inner product $(a \mid b) \odot (a' \mid b') = a \cdot b' + b \cdot a'$,
realized via `QuantumCode.symplecticPairing`. -/
abbrev symplecticInner {n : ℕ} (x y : (Fin n → ZMod 2) × (Fin n → ZMod 2)) : ZMod 2 :=
  QuantumCode.symplecticPairing x.1 x.2 y.1 y.2

/-- The symplectic dual $S^{\perp_{\mathrm{symp}}}$ of a subspace
$S \subseteq (\mathbb{F}_2^n)^2$, realized as `TauCeti.symplecticDual S`. -/
abbrev symplecticDual {n : ℕ}
    (S : Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2))) :
    Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2)) :=
  TauCeti.symplecticDual S

/-- Definitional expansion of `symplecticDual`. -/
theorem symplecticDual_def {n : ℕ}
    (S : Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2))) :
    symplecticDual S = TauCeti.symplecticDual S := by rfl

/-- Over `ZMod 2`, `TauCeti.symplecticForm` coincides with `QuantumCode.symplecticPairing`. -/
theorem symplecticForm_eq_symplecticInner {n : ℕ}
    (x y : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    TauCeti.symplecticForm x y = symplecticInner x y := by
  dsimp only [symplecticInner]
  rw [TauCeti.symplecticForm_apply, QuantumCode.symplecticPairing_def]
  exact (sub_eq_add_neg _ _).trans (by rw [CharTwo.neg_eq])

/-- Membership in `symplecticDual S` expressed via `symplecticInner`. -/
theorem mem_symplecticDual_iff {n : ℕ}
    {S : Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2))}
    {v : (Fin n → ZMod 2) × (Fin n → ZMod 2)} :
    v ∈ symplecticDual S ↔ ∀ u ∈ S, symplecticInner u v = 0 := by
  rw [symplecticDual_def, TauCeti.mem_symplecticDual]
  simp only [symplecticForm_eq_symplecticInner]

/-- A binary symplectic subspace $S \subseteq (\mathbb{F}_2^n)^2$ is self-orthogonal when
$S \subseteq S^{\perp_{\mathrm{symp}}}$. -/
def IsSymplecticSelfOrthogonal {n : ℕ}
    (S : Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2))) : Prop :=
  S ≤ symplecticDual S

/-- Definitional expansion of `IsSymplecticSelfOrthogonal`. -/
theorem isSymplecticSelfOrthogonal_def {n : ℕ}
    (S : Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2))) :
    IsSymplecticSelfOrthogonal S ↔ S ≤ symplecticDual S := Iff.rfl

/-- Elementwise characterization of `IsSymplecticSelfOrthogonal`. -/
theorem isSymplecticSelfOrthogonal_iff {n : ℕ}
    {S : Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2))} :
    IsSymplecticSelfOrthogonal S ↔ ∀ u ∈ S, ∀ v ∈ S, symplecticInner u v = 0 := by
  rw [isSymplecticSelfOrthogonal_def]
  constructor
  · intro h u hu v hv
    exact (mem_symplecticDual_iff.mp (h hv)) u hu
  · intro h v hv
    exact mem_symplecticDual_iff.mpr fun u hu ↦ h u hu v hv

/-- The symplectic minimum distance
$d(S) = \inf \{ \mathrm{wt}_{\mathrm{symp}}(x) : x \in S^{\perp_{\mathrm{symp}}} \setminus S \}$
of a binary symplectic subspace $S \subseteq (\mathbb{F}_2^n)^2$. -/
noncomputable def symplecticCodeDist {n : ℕ}
    (S : Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2))) : ℕ :=
  sInf (symplecticWeight '' ((symplecticDual S : Set ((Fin n → ZMod 2) × (Fin n → ZMod 2))) \
    (S : Set ((Fin n → ZMod 2) × (Fin n → ZMod 2)))))

/-- Definitional expansion of `symplecticCodeDist`. -/
theorem symplecticCodeDist_def {n : ℕ}
    (S : Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2))) :
    symplecticCodeDist S =
      sInf (symplecticWeight '' ((symplecticDual S : Set ((Fin n → ZMod 2) × (Fin n → ZMod 2))) \
        (S : Set ((Fin n → ZMod 2) × (Fin n → ZMod 2))))) := by rfl

/-- Dimension identity for the symplectic dual in $(\mathbb{F}_2^n)^2$:
$\dim S + \dim S^{\perp_{\mathrm{symp}}} = 2 n$. -/
theorem finrank_add_finrank_symplecticDual {n : ℕ}
    (S : Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2))) :
    Module.finrank (ZMod 2) S + Module.finrank (ZMod 2) (symplecticDual S) = 2 * n := by
  let V := (Fin n → ZMod 2) × (Fin n → ZMod 2)
  let φ : V →ₗ[ZMod 2] Module.Dual (ZMod 2) V := TauCeti.symplecticForm
  have hker : LinearMap.ker φ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro u hu
    exact TauCeti.nondegenerate_symplecticForm.1 u fun v ↦ congrArg (fun f ↦ f v) hu
  have hφ_inj : Function.Injective φ := LinearMap.ker_eq_bot.mp hker
  let hφ_equiv : V ≃ₗ[ZMod 2] Module.Dual (ZMod 2) V :=
    LinearEquiv.ofBijective φ
      ⟨hφ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (Subspace.dual_finrank_eq (K := ZMod 2) (V := V)).symm).mp hφ_inj⟩
  have hφ_apply : ∀ x y : V, hφ_equiv x y = TauCeti.symplecticForm x y := fun _ _ ↦ rfl
  have hmap : (symplecticDual S).map (hφ_equiv : V →ₗ[ZMod 2] Module.Dual (ZMod 2) V) =
      S.dualAnnihilator := by
    ext f
    simp only [Submodule.mem_map, LinearEquiv.coe_coe, Submodule.mem_dualAnnihilator]
    constructor
    · rintro ⟨v, hv, rfl⟩ u hu
      have h0 : TauCeti.symplecticForm u v = 0 := TauCeti.mem_symplecticDual.mp hv u hu
      rw [hφ_apply]
      exact TauCeti.isRefl_symplecticForm u v h0
    · intro hf
      refine ⟨hφ_equiv.symm f, ?_, hφ_equiv.apply_symm_apply f⟩
      rw [symplecticDual_def, TauCeti.mem_symplecticDual]
      intro u hu
      have happly : TauCeti.symplecticForm (hφ_equiv.symm f) u = 0 := by
        rw [← hφ_apply, hφ_equiv.apply_symm_apply]
        exact hf u hu
      exact TauCeti.isRefl_symplecticForm (hφ_equiv.symm f) u happly
  have hfin_dual : Module.finrank (ZMod 2) (symplecticDual S) =
      Module.finrank (ZMod 2) S.dualAnnihilator := by
    rw [← hmap]
    exact (LinearEquiv.finrank_map_eq hφ_equiv (symplecticDual S)).symm
  have hsum := Subspace.finrank_add_finrank_dualAnnihilator_eq S
  rw [← hfin_dual] at hsum
  have hdimV : Module.finrank (ZMod 2) V = 2 * n := by
    rw [Module.finrank_prod, Module.finrank_pi, Fintype.card_fin, two_mul]
  rw [hdimV] at hsum
  exact hsum

/-- The Hermitian Pauli unitary operator $i^{a \cdot b} P(a, b) \in \mathcal{P}_n$ with underlying
matrix `Matrix.pauliHermOp a b`, satisfying `pauliHermUnitary a b * pauliHermUnitary a b = 1`. -/
noncomputable def pauliHermUnitary {n : ℕ} (a b : Fin n → ZMod 2) :
    Matrix.unitaryGroup (Fin n → ZMod 2) ℂ :=
  Matrix.pauliPhaseUnitary (Fin n) ((∑ i : Fin n, (a i * b i).val : ℕ) : ZMod 4) *
    Matrix.pauliOpUnitary a b

private lemma complex_I_pow_zmod4_natCast (k : ℕ) :
    (Complex.I : ℂ) ^ (((k : ZMod 4)).val) = Complex.I ^ k := by
  have hp4 : (Complex.I : ℂ) ^ 4 = 1 := by
    calc (Complex.I : ℂ) ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [Complex.I_sq]
      _ = 1 := by norm_num
  have hmod : Complex.I ^ (k % 4) = Complex.I ^ k := by
    conv_rhs => rw [← Nat.div_add_mod k 4, pow_add, pow_mul, hp4, one_pow, one_mul]
  rw [ZMod.val_natCast, hmod]

/-- The underlying matrix of `pauliHermUnitary a b` is `Matrix.pauliHermOp a b`. -/
theorem coe_pauliHermUnitary {n : ℕ} (a b : Fin n → ZMod 2) :
    (pauliHermUnitary a b : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) =
      Matrix.pauliHermOp a b := by
  rw [pauliHermUnitary, Submonoid.coe_mul, Matrix.pauliHermOp_eq_smul_pauliOp]
  change ((Complex.I ^ (((∑ i : Fin n, (a i * b i).val : ℕ) : ZMod 4)).val) • (1 : Matrix _ _ ℂ)) *
    Matrix.pauliOp a b = _
  rw [Matrix.smul_mul, Matrix.one_mul, complex_I_pow_zmod4_natCast]

/-- Every `pauliHermUnitary a b` lies in the canonical `n`-qubit Pauli group `Matrix.pauliGroup`. -/
theorem pauliHermUnitary_mem_pauliGroup {n : ℕ} (a b : Fin n → ZMod 2) :
    pauliHermUnitary a b ∈ Matrix.pauliGroup (Fin n) :=
  (Matrix.pauliGroup (Fin n)).mul_mem
    (Matrix.pauliPhaseUnitary_mem_pauliGroup _)
    (Matrix.pauliOpUnitary_mem_pauliGroup a b)

/-- `pauliHermUnitary a b` is involutive: `(pauliHermUnitary a b) * (pauliHermUnitary a b) = 1`. -/
@[simp]
theorem pauliHermUnitary_mul_self {n : ℕ} (a b : Fin n → ZMod 2) :
    pauliHermUnitary a b * pauliHermUnitary a b = 1 := by
  apply Subtype.ext
  rw [Submonoid.coe_mul, Submonoid.coe_one, coe_pauliHermUnitary, Matrix.pauliHermOp_mul_self]

/-- The symplectic representation of `pauliHermUnitary a b` is `(a, b)`. -/
@[simp]
theorem pauliSymplecticRepr_pauliHermUnitary {n : ℕ} (a b : Fin n → ZMod 2) :
    Matrix.pauliSymplecticRepr ⟨pauliHermUnitary a b, pauliHermUnitary_mem_pauliGroup a b⟩ =
      (a, b) := by
  rw [Matrix.pauliSymplecticRepr_eq_iff]
  refine ⟨((∑ i : Fin n, (a i * b i).val : ℕ) : ZMod 4), ?_⟩
  change (pauliHermUnitary a b).1 = _
  rw [coe_pauliHermUnitary, Matrix.pauliHermOp_eq_smul_pauliOp, complex_I_pow_zmod4_natCast]

/-- Over `Fin n → ZMod 2`, `QuantumCode.pauliSymplecticWeight a b` equals `symplecticWeight (a, b)`.
-/
theorem pauliSymplecticWeight_eq_symplecticWeight {n : ℕ} (a b : Fin n → ZMod 2) :
    QuantumCode.pauliSymplecticWeight a b = symplecticWeight (a, b) := by
  rw [QuantumCode.pauliSymplecticWeight_def, symplecticWeight_eq_card_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Prod.mk.injEq]
  tauto

/-! ### 2. Theorem 1 (`introduction.tex:50–52`): Stabilizer subgroup lift -/

private noncomputable def symplecticBasisGenPG {n : ℕ}
    (S : Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2)))
    (j : Fin (Module.finrank (ZMod 2) S)) : Matrix.pauliGroup (Fin n) :=
  let B := Module.finBasis (ZMod 2) S
  ⟨pauliHermUnitary (B j).1.1 (B j).1.2, pauliHermUnitary_mem_pauliGroup _ _⟩

private lemma symplecticBasisGenPG_mul_self {n : ℕ}
    (S : Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2)))
    (j : Fin (Module.finrank (ZMod 2) S)) :
    symplecticBasisGenPG S j * symplecticBasisGenPG S j = 1 :=
  Subtype.ext (pauliHermUnitary_mul_self _ _)

private lemma symplecticBasisGenPG_commute {n : ℕ}
    {S : Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2))}
    (hS : IsSymplecticSelfOrthogonal S)
    (j₁ j₂ : Fin (Module.finrank (ZMod 2) S)) :
    Commute (symplecticBasisGenPG S j₁) (symplecticBasisGenPG S j₂) := by
  rw [Matrix.mem_pauliGroup_comm_iff]
  change symplecticInner (Matrix.pauliSymplecticRepr (symplecticBasisGenPG S j₁))
      (Matrix.pauliSymplecticRepr (symplecticBasisGenPG S j₂)) = 0
  have hr₁ : Matrix.pauliSymplecticRepr (symplecticBasisGenPG S j₁) =
      (Module.finBasis (ZMod 2) S j₁).1 :=
    pauliSymplecticRepr_pauliHermUnitary _ _
  have hr₂ : Matrix.pauliSymplecticRepr (symplecticBasisGenPG S j₂) =
      (Module.finBasis (ZMod 2) S j₂).1 :=
    pauliSymplecticRepr_pauliHermUnitary _ _
  rw [hr₁, hr₂]
  exact isSymplecticSelfOrthogonal_iff.mp hS _ (Module.finBasis (ZMod 2) S j₁).2
    _ (Module.finBasis (ZMod 2) S j₂).2

private noncomputable def symplecticStabilizerMapPG {n : ℕ}
    (S : Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2)))
    (c : Fin (Module.finrank (ZMod 2) S) → ZMod 2) :
    Matrix.pauliGroup (Fin n) :=
  (List.finRange (Module.finrank (ZMod 2) S)).foldl
    (fun acc j ↦ acc * if c j = 0 then 1 else symplecticBasisGenPG S j) 1

private lemma foldl_mul_comm_aux {G : Type*} [Group G] {α : Type*}
    (f₁ f₂ : α → G)
    (hcomm : ∀ a b, Commute (f₁ a) (f₂ b))
    (l : List α) (x y : G)
    (hxy : ∀ a ∈ l, Commute x (f₂ a) ∧ Commute y (f₁ a)) :
    l.foldl (fun acc a ↦ acc * (f₁ a * f₂ a)) (x * y) =
      l.foldl (fun acc a ↦ acc * f₁ a) x * l.foldl (fun acc a ↦ acc * f₂ a) y := by
  induction l generalizing x y with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons]
    have hy1 : Commute y (f₁ a) := (hxy a (by simp)).2
    have hstep : x * y * (f₁ a * f₂ a) = (x * f₁ a) * (y * f₂ a) := by
      calc x * y * (f₁ a * f₂ a) = x * (y * f₁ a) * f₂ a := by group
        _ = x * (f₁ a * y) * f₂ a := by rw [hy1.eq]
        _ = (x * f₁ a) * (y * f₂ a) := by group
    rw [hstep]
    refine ih (x * f₁ a) (y * f₂ a) fun b hb ↦ ?_
    have hprev := hxy b (by simp [hb])
    exact ⟨hprev.1.mul_left (hcomm a b), hprev.2.mul_left (hcomm b a).symm⟩

private lemma symplecticBasisGenPG_factor_commute {n : ℕ}
    {S : Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2))}
    (hS : IsSymplecticSelfOrthogonal S) (c₁ c₂ : Fin (Module.finrank (ZMod 2) S) → ZMod 2)
    (j₁ j₂ : Fin (Module.finrank (ZMod 2) S)) :
    Commute (if c₁ j₁ = 0 then (1 : Matrix.pauliGroup (Fin n)) else symplecticBasisGenPG S j₁)
      (if c₂ j₂ = 0 then 1 else symplecticBasisGenPG S j₂) := by
  split_ifs
  · exact Commute.one_left _
  · exact Commute.one_left _
  · exact Commute.one_right _
  · exact symplecticBasisGenPG_commute hS j₁ j₂

private lemma symplecticStabilizerMapPG_zero {n : ℕ}
    (S : Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2))) :
    symplecticStabilizerMapPG S 0 = 1 := by
  unfold symplecticStabilizerMapPG
  suffices ∀ l : List (Fin (Module.finrank (ZMod 2) S)),
      l.foldl (fun acc j ↦
        acc * if (0 : Fin _ → ZMod 2) j = 0 then (1 : Matrix.pauliGroup (Fin n))
          else symplecticBasisGenPG S j) 1 = 1 from this _
  intro l
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.foldl_cons]
    have h1 : (1 : Matrix.pauliGroup (Fin n)) *
        (if (0 : Fin _ → ZMod 2) a = 0 then 1 else symplecticBasisGenPG S a) = 1 := by simp
    rw [h1]
    exact ih

private lemma symplecticStabilizerMapPG_add {n : ℕ}
    {S : Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2))}
    (hS : IsSymplecticSelfOrthogonal S)
    (c₁ c₂ : Fin (Module.finrank (ZMod 2) S) → ZMod 2) :
    symplecticStabilizerMapPG S (c₁ + c₂) =
      symplecticStabilizerMapPG S c₁ * symplecticStabilizerMapPG S c₂ := by
  unfold symplecticStabilizerMapPG
  have hpoint : ∀ j : Fin (Module.finrank (ZMod 2) S),
      (if (c₁ + c₂) j = 0 then (1 : Matrix.pauliGroup (Fin n)) else symplecticBasisGenPG S j) =
        (if c₁ j = 0 then 1 else symplecticBasisGenPG S j) *
          (if c₂ j = 0 then 1 else symplecticBasisGenPG S j) := fun j ↦ by
    have h1 : c₁ j = 0 ∨ c₁ j = 1 := by
      generalize c₁ j = x
      fin_cases x
      · exact Or.inl rfl
      · exact Or.inr rfl
    have h2 : c₂ j = 0 ∨ c₂ j = 1 := by
      generalize c₂ j = x
      fin_cases x
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
    · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      simp [h1, h2, h11, symplecticBasisGenPG_mul_self]
  have hrew : (fun acc j ↦ acc * if (c₁ + c₂) j = 0 then 1 else symplecticBasisGenPG S j) =
      (fun acc j ↦ acc * ((if c₁ j = 0 then 1 else symplecticBasisGenPG S j) *
        (if c₂ j = 0 then 1 else symplecticBasisGenPG S j))) := by
    funext acc j
    rw [hpoint j]
  rw [hrew]
  have h := foldl_mul_comm_aux
    (fun j ↦ if c₁ j = 0 then (1 : Matrix.pauliGroup (Fin n)) else symplecticBasisGenPG S j)
    (fun j ↦ if c₂ j = 0 then 1 else symplecticBasisGenPG S j)
    (fun a b ↦ symplecticBasisGenPG_factor_commute hS c₁ c₂ a b)
    (List.finRange (Module.finrank (ZMod 2) S)) 1 1
    (fun a _ ↦ ⟨Commute.one_left _, Commute.one_left _⟩)
  simpa only [one_mul] using h

private lemma pauliSymplecticRepr_symplecticStabilizerMapPG {n : ℕ}
    (S : Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2)))
    (c : Fin (Module.finrank (ZMod 2) S) → ZMod 2) :
    Matrix.pauliSymplecticRepr (symplecticStabilizerMapPG S c) =
      ∑ j : Fin (Module.finrank (ZMod 2) S), c j • (Module.finBasis (ZMod 2) S j).1 := by
  have hfold : ∀ (l : List (Fin (Module.finrank (ZMod 2) S)))
      (acc : Matrix.pauliGroup (Fin n)),
      Matrix.pauliSymplecticRepr
          (l.foldl (fun a j ↦ a * if c j = 0 then 1 else symplecticBasisGenPG S j) acc) =
        Matrix.pauliSymplecticRepr acc +
          (l.map fun j ↦ c j • (Module.finBasis (ZMod 2) S j).1).sum := by
    intro l
    induction l with
    | nil =>
      intro acc
      simp
    | cons a t ih =>
      intro acc
      have hfac_repr :
          Matrix.pauliSymplecticRepr
              (if c a = 0 then (1 : Matrix.pauliGroup (Fin n)) else symplecticBasisGenPG S a) =
            c a • (Module.finBasis (ZMod 2) S a).1 := by
        by_cases hca : c a = 0
        · simp [hca, Matrix.pauliSymplecticRepr_one]
        · have hca1 : c a = 1 := by
            generalize c a = x at hca ⊢
            fin_cases x
            · exact absurd rfl hca
            · rfl
          simp only [hca1, one_ne_zero, ↓reduceIte, one_smul]
          exact pauliSymplecticRepr_pauliHermUnitary _ _
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih, Matrix.pauliSymplecticRepr_mul, hfac_repr, add_assoc]
  unfold symplecticStabilizerMapPG
  rw [hfold, Matrix.pauliSymplecticRepr_one, ← Fin.sum_univ_def]
  exact zero_add _

private noncomputable def symplecticStabilizerMap {n : ℕ}
    (S : Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2)))
    (c : Fin (Module.finrank (ZMod 2) S) → ZMod 2) :
    Matrix.unitaryGroup (Fin n → ZMod 2) ℂ :=
  (symplecticStabilizerMapPG S c).1

private lemma symplecticStabilizerMap_mem_pauliGroup {n : ℕ}
    (S : Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2)))
    (c : Fin (Module.finrank (ZMod 2) S) → ZMod 2) :
    symplecticStabilizerMap S c ∈ Matrix.pauliGroup (Fin n) :=
  (symplecticStabilizerMapPG S c).2

private lemma symplecticStabilizerMap_zero {n : ℕ}
    (S : Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2))) :
    symplecticStabilizerMap S 0 = 1 :=
  congrArg Subtype.val (symplecticStabilizerMapPG_zero S)

private lemma symplecticStabilizerMap_add {n : ℕ}
    {S : Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2))}
    (hS : IsSymplecticSelfOrthogonal S)
    (c₁ c₂ : Fin (Module.finrank (ZMod 2) S) → ZMod 2) :
    symplecticStabilizerMap S (c₁ + c₂) =
      symplecticStabilizerMap S c₁ * symplecticStabilizerMap S c₂ :=
  congrArg Subtype.val (symplecticStabilizerMapPG_add hS c₁ c₂)

private lemma pauliSymplecticRepr_symplecticStabilizerMap {n : ℕ}
    (S : Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2)))
    (c : Fin (Module.finrank (ZMod 2) S) → ZMod 2) :
    Matrix.pauliSymplecticRepr
        ⟨symplecticStabilizerMap S c, symplecticStabilizerMap_mem_pauliGroup S c⟩ =
      ∑ j : Fin (Module.finrank (ZMod 2) S), c j • (Module.finBasis (ZMod 2) S j).1 :=
  pauliSymplecticRepr_symplecticStabilizerMapPG S c

/-- The genuine Hilbert-space stabilizer subgroup $G \le \mathcal{P}_n$ constructed from a
symplectic self-orthogonal subspace $S \subseteq (\mathbb{F}_2^n)^2$ by lifting a basis of $S$
to commuting Hermitian Pauli unitaries. -/
noncomputable def symplecticStabilizerSubgroup {n : ℕ}
    (S : Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2)))
    (hS : IsSymplecticSelfOrthogonal S) :
    Subgroup (Matrix.unitaryGroup (Fin n → ZMod 2) ℂ) where
  carrier := Set.range (symplecticStabilizerMap S)
  one_mem' := ⟨0, symplecticStabilizerMap_zero S⟩
  mul_mem' := by
    rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
    exact ⟨c₁ + c₂, symplecticStabilizerMap_add hS c₁ c₂⟩
  inv_mem' := by
    rintro _ ⟨c, rfl⟩
    refine ⟨c, ?_⟩
    symm
    rw [inv_eq_iff_mul_eq_one, ← symplecticStabilizerMap_add hS c c]
    have hcc : c + c = 0 := by
      ext j
      exact CharTwo.add_self_eq_zero (c j)
    rw [hcc, symplecticStabilizerMap_zero]

private lemma symplecticStabilizerMap_injective {n : ℕ}
    (S : Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2))) :
    Function.Injective (symplecticStabilizerMap S) := by
  intro c₁ c₂ h
  have hrepr :
      Matrix.pauliSymplecticRepr
          ⟨symplecticStabilizerMap S c₁, symplecticStabilizerMap_mem_pauliGroup S c₁⟩ =
        Matrix.pauliSymplecticRepr
          ⟨symplecticStabilizerMap S c₂, symplecticStabilizerMap_mem_pauliGroup S c₂⟩ := by
    congr 1
    exact Subtype.ext h
  rw [pauliSymplecticRepr_symplecticStabilizerMap,
    pauliSymplecticRepr_symplecticStabilizerMap] at hrepr
  have hsub : ∑ j, (c₁ j - c₂ j) • (Module.finBasis (ZMod 2) S j).1 = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, sub_eq_zero]
    exact hrepr
  have hsubS : ∑ j, (c₁ j - c₂ j) • Module.finBasis (ZMod 2) S j = 0 := by
    apply Subtype.ext
    simpa [Submodule.coe_sum, Submodule.coe_smul] using hsub
  have hcoeff := Fintype.linearIndependent_iff.mp (Module.finBasis (ZMod 2) S).linearIndependent
    (fun j ↦ c₁ j - c₂ j) hsubS
  ext j
  exact sub_eq_zero.mp (hcoeff j)

/-- `symplecticStabilizerSubgroup S hS` is a genuine Hilbert-space stabilizer subgroup
(`QuantumCode.IsStabilizerSubgroup`). -/
theorem isStabilizerSubgroup_symplecticStabilizerSubgroup {n : ℕ}
    {S : Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2))}
    (hS : IsSymplecticSelfOrthogonal S) :
    QuantumCode.IsStabilizerSubgroup (symplecticStabilizerSubgroup S hS) := by
  rw [QuantumCode.isStabilizerSubgroup_def]
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨c, rfl⟩
    exact symplecticStabilizerMap_mem_pauliGroup S c
  · rintro _ ⟨c₁, rfl⟩ _ ⟨c₂, rfl⟩
    rw [← symplecticStabilizerMap_add hS c₁ c₂, ← symplecticStabilizerMap_add hS c₂ c₁, add_comm]
  · rintro ⟨c, hc⟩
    have hrepr :
        Matrix.pauliSymplecticRepr
            ⟨symplecticStabilizerMap S c, symplecticStabilizerMap_mem_pauliGroup S c⟩ = 0 := by
      change Matrix.pauliSymplecticRepr _ = (0, 0)
      rw [Matrix.pauliSymplecticRepr_eq_iff]
      refine ⟨2, ?_⟩
      change (symplecticStabilizerMap S c).1 = _
      rw [hc, QuantumCode.coe_negOneUnitary, Matrix.pauliOp_zero_zero]
      have h2 : (2 : ZMod 4).val = 2 := by decide
      rw [h2, Complex.I_sq, neg_one_smul]
    have hc0 : c = 0 := by
      rw [pauliSymplecticRepr_symplecticStabilizerMap] at hrepr
      have hlin : ∑ j, c j • Module.finBasis (ZMod 2) S j = 0 := by
        apply Subtype.ext
        simpa [Submodule.coe_sum, Submodule.coe_smul] using hrepr
      ext j
      exact Fintype.linearIndependent_iff.mp (Module.finBasis (ZMod 2) S).linearIndependent c hlin j
    rw [hc0, symplecticStabilizerMap_zero] at hc
    have hmat : (1 : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) = -1 := by
      have h := congrArg Subtype.val hc
      simpa [QuantumCode.coe_negOneUnitary] using h
    have hentry := congrFun (congrFun hmat 0) 0
    simp only [Matrix.one_apply_eq, Matrix.neg_apply] at hentry
    norm_num at hentry

/-- Cardinality of `symplecticStabilizerSubgroup S hS`: $|G| = 2^{\dim S}$. -/
theorem natCard_symplecticStabilizerSubgroup {n : ℕ}
    {S : Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2))}
    (hS : IsSymplecticSelfOrthogonal S) :
    Nat.card (symplecticStabilizerSubgroup S hS) = 2 ^ Module.finrank (ZMod 2) S := by
  let e : (Fin (Module.finrank (ZMod 2) S) → ZMod 2) ≃ symplecticStabilizerSubgroup S hS :=
    Equiv.ofBijective
      (fun c ↦ ⟨symplecticStabilizerMap S c, ⟨c, rfl⟩⟩)
      ⟨fun c₁ c₂ h ↦ symplecticStabilizerMap_injective S
          (congrArg (fun x : symplecticStabilizerSubgroup S hS ↦ x.1) h),
       fun ⟨U, ⟨c, hc⟩⟩ ↦ ⟨c, Subtype.ext hc⟩⟩
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
    ZMod.card]

/-- Codespace dimension of `symplecticStabilizerSubgroup S hS`:
$\dim_{\mathbb{C}} C(G) = 2^{n - \dim S}$. -/
theorem finrank_stabilizerCodespace_symplecticStabilizerSubgroup {n : ℕ}
    {S : Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2))}
    (hS : IsSymplecticSelfOrthogonal S) :
    Module.finrank ℂ (QuantumCode.stabilizerCodespace (symplecticStabilizerSubgroup S hS)) =
      2 ^ (n - Module.finrank (ZMod 2) S) := by
  have hmul := QuantumCode.natCard_mul_finrank_stabilizerCodespace
    (isStabilizerSubgroup_symplecticStabilizerSubgroup hS)
  rw [natCard_symplecticStabilizerSubgroup hS, Fintype.card_fin] at hmul
  have hle : Module.finrank (ZMod 2) S ≤ n := by
    have hsum := finrank_add_finrank_symplecticDual S
    have hmono := Submodule.finrank_mono hS
    omega
  have hpow : 2 ^ Module.finrank (ZMod 2) S * 2 ^ (n - Module.finrank (ZMod 2) S) = 2 ^ n := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  exact Nat.eq_of_mul_eq_mul_left (by positivity) (hmul.trans hpow.symm)

/-- Normalizer membership for `symplecticStabilizerSubgroup S hS` corresponds precisely to
membership in the symplectic dual $S^{\perp_{\mathrm{symp}}}$. -/
theorem mem_normalizer_symplecticStabilizerSubgroup_iff {n : ℕ}
    {S : Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2))}
    (hS : IsSymplecticSelfOrthogonal S) (U : Matrix.pauliGroup (Fin n)) :
    U ∈ Subgroup.normalizer
        ((symplecticStabilizerSubgroup S hS).subgroupOf (Matrix.pauliGroup (Fin n)) :
          Set (Matrix.pauliGroup (Fin n))) ↔
      Matrix.pauliSymplecticRepr U ∈ symplecticDual S := by
  rw [(isStabilizerSubgroup_symplecticStabilizerSubgroup hS).mem_normalizer_iff_commute,
    mem_symplecticDual_iff]
  constructor
  · intro h u hu
    let B := Module.finBasis (ZMod 2) S
    let c : Fin (Module.finrank (ZMod 2) S) → ZMod 2 := fun j ↦ B.repr ⟨u, hu⟩ j
    let V : Matrix.pauliGroup (Fin n) :=
      ⟨symplecticStabilizerMap S c, symplecticStabilizerMap_mem_pauliGroup S c⟩
    have hV_repr : Matrix.pauliSymplecticRepr V = u := by
      rw [pauliSymplecticRepr_symplecticStabilizerMap]
      have hsum : ∑ j, c j • B j = ⟨u, hu⟩ := B.sum_repr ⟨u, hu⟩
      simpa [Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val hsum
    have hcomm : Commute U V := Subtype.ext (h V.1 ⟨c, rfl⟩)
    have hpair := (Matrix.mem_pauliGroup_comm_iff U V).mp hcomm
    rw [hV_repr] at hpair
    change QuantumCode.symplecticPairing (Matrix.pauliSymplecticRepr U).1
        (Matrix.pauliSymplecticRepr U).2 u.1 u.2 = 0 at hpair
    rwa [QuantumCode.symplecticPairing_comm] at hpair
  · intro h V ⟨c, hc⟩
    let Vp : Matrix.pauliGroup (Fin n) := ⟨V, hc ▸ symplecticStabilizerMap_mem_pauliGroup S c⟩
    have hVp_mem : Matrix.pauliSymplecticRepr Vp ∈ S := by
      have hVp_eq : Vp = ⟨symplecticStabilizerMap S c,
          symplecticStabilizerMap_mem_pauliGroup S c⟩ := Subtype.ext hc.symm
      rw [hVp_eq, pauliSymplecticRepr_symplecticStabilizerMap]
      exact Submodule.sum_mem S fun j _ ↦ S.smul_mem (c j) (Module.finBasis (ZMod 2) S j).2
    have hcomm : Commute U Vp := by
      rw [Matrix.mem_pauliGroup_comm_iff]
      rw [QuantumCode.symplecticPairing_comm]
      exact h _ hVp_mem
    exact congrArg Subtype.val hcomm

/-- Membership in $Z(\mathcal{P}_n) \sqcup G$ for `G = symplecticStabilizerSubgroup S hS`
corresponds precisely to membership in $S$. -/
theorem mem_center_sup_symplecticStabilizerSubgroup_iff {n : ℕ}
    {S : Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2))}
    (hS : IsSymplecticSelfOrthogonal S) (U : Matrix.pauliGroup (Fin n)) :
    U ∈ Subgroup.center (Matrix.pauliGroup (Fin n)) ⊔
        (symplecticStabilizerSubgroup S hS).subgroupOf (Matrix.pauliGroup (Fin n)) ↔
      Matrix.pauliSymplecticRepr U ∈ S := by
  rw [QuantumCode.mem_center_sup_subgroupOf_iff]
  constructor
  · rintro ⟨r, V, ⟨c, rfl⟩, hU⟩
    have hrepr : Matrix.pauliSymplecticRepr U =
        Matrix.pauliSymplecticRepr
          ⟨symplecticStabilizerMap S c, symplecticStabilizerMap_mem_pauliGroup S c⟩ := by
      let Vp : Matrix.pauliGroup (Fin n) :=
        ⟨symplecticStabilizerMap S c, symplecticStabilizerMap_mem_pauliGroup S c⟩
      have hVeq := Matrix.pauliGroup_coe_eq_phase_smul_pauliOp Vp
      rw [Matrix.pauliSymplecticRepr_eq_iff]
      refine ⟨r + Matrix.pauliPhase Vp, ?_⟩
      rw [hU, hVeq, smul_smul]
      have hpow : Complex.I ^ r.val * Complex.I ^ (Matrix.pauliPhase Vp).val =
          Complex.I ^ (r + Matrix.pauliPhase Vp).val := by
        rw [← pow_add, ← complex_I_pow_zmod4_natCast, Nat.cast_add, ZMod.natCast_zmod_val,
          ZMod.natCast_zmod_val]
      rw [hpow]
    rw [hrepr, pauliSymplecticRepr_symplecticStabilizerMap]
    exact Submodule.sum_mem S fun j _ ↦ S.smul_mem (c j) (Module.finBasis (ZMod 2) S j).2
  · intro hU
    let B := Module.finBasis (ZMod 2) S
    let c : Fin (Module.finrank (ZMod 2) S) → ZMod 2 := fun j ↦ B.repr ⟨_, hU⟩ j
    let Vp : Matrix.pauliGroup (Fin n) :=
      ⟨symplecticStabilizerMap S c, symplecticStabilizerMap_mem_pauliGroup S c⟩
    have hVp_repr : Matrix.pauliSymplecticRepr Vp = Matrix.pauliSymplecticRepr U := by
      rw [pauliSymplecticRepr_symplecticStabilizerMap]
      have hsum : ∑ j, c j • B j = ⟨_, hU⟩ := B.sum_repr ⟨_, hU⟩
      simpa [Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val hsum
    refine ⟨Matrix.pauliPhase U - Matrix.pauliPhase Vp, Vp.1, ⟨c, rfl⟩, ?_⟩
    rw [Matrix.pauliGroup_coe_eq_phase_smul_pauliOp U,
      Matrix.pauliGroup_coe_eq_phase_smul_pauliOp Vp, hVp_repr, smul_smul]
    have hpow : Complex.I ^ (Matrix.pauliPhase U - Matrix.pauliPhase Vp).val *
        Complex.I ^ (Matrix.pauliPhase Vp).val = Complex.I ^ (Matrix.pauliPhase U).val := by
      rw [← pow_add, ← complex_I_pow_zmod4_natCast, Nat.cast_add, ZMod.natCast_zmod_val,
        ZMod.natCast_zmod_val, sub_add_cancel]
    rw [hpow]

/-- **Theorem 1 (`introduction.tex:50–52`, genuine Hilbert-space stabilizer code)**:
let $S \subseteq (\mathbb{F}_2^n)^2$ be a symplectic self-orthogonal subspace of dimension $n - k$
($k \le n$) such that every $x \in S^{\perp_{\mathrm{symp}}} \setminus S$ has
$\mathrm{wt}_{\mathrm{symp}}(x) \ge d$. Then $G =$ `symplecticStabilizerSubgroup S hS` is a
stabilizer subgroup of the $n$-qubit Pauli group $\mathcal{P}_n$ with $|G| = 2^{n - k}$,
codespace dimension $\dim_{\mathbb{C}} C(G) = 2^k$, every undetected nontrivial error
$U \in N(G) \setminus (Z(\mathcal{P}_n) \sqcup G)$ has Pauli weight at least $d$, and whenever
$0 < k$, the quantum minimum distance satisfies $d \le \mathrm{stabilizerMinDist}(G)$. -/
theorem stabilizer_code_parameters {n k d : ℕ}
    {S : Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2))}
    (hS : IsSymplecticSelfOrthogonal S)
    (hdim : Module.finrank (ZMod 2) S = n - k) (hk : k ≤ n)
    (hdist : ∀ x ∈ (symplecticDual S : Set ((Fin n → ZMod 2) × (Fin n → ZMod 2))) \
      (S : Set ((Fin n → ZMod 2) × (Fin n → ZMod 2))), d ≤ symplecticWeight x) :
    let G := symplecticStabilizerSubgroup S hS
    QuantumCode.IsStabilizerSubgroup G ∧
      Nat.card G = 2 ^ (n - k) ∧
      Module.finrank ℂ (QuantumCode.stabilizerCodespace G) = 2 ^ k ∧
      (∀ U : Matrix.pauliGroup (Fin n),
        U ∈ Subgroup.normalizer (G.subgroupOf (Matrix.pauliGroup (Fin n)) :
            Set (Matrix.pauliGroup (Fin n))) →
        U ∉ Subgroup.center (Matrix.pauliGroup (Fin n)) ⊔
            G.subgroupOf (Matrix.pauliGroup (Fin n)) →
        d ≤ QuantumCode.pauliWeight U) ∧
      (0 < k → d ≤ QuantumCode.stabilizerMinDist G) := by
  dsimp only
  set G := symplecticStabilizerSubgroup S hS
  have hstab : QuantumCode.IsStabilizerSubgroup G :=
    isStabilizerSubgroup_symplecticStabilizerSubgroup hS
  have hcard : Nat.card G = 2 ^ (n - k) := by
    rw [natCard_symplecticStabilizerSubgroup hS, hdim]
  have hcodespace : Module.finrank ℂ (QuantumCode.stabilizerCodespace G) = 2 ^ k := by
    rw [finrank_stabilizerCodespace_symplecticStabilizerSubgroup hS, hdim, Nat.sub_sub_self hk]
  have hwt : ∀ U : Matrix.pauliGroup (Fin n),
      U ∈ Subgroup.normalizer (G.subgroupOf (Matrix.pauliGroup (Fin n)) :
          Set (Matrix.pauliGroup (Fin n))) →
      U ∉ Subgroup.center (Matrix.pauliGroup (Fin n)) ⊔
          G.subgroupOf (Matrix.pauliGroup (Fin n)) →
      d ≤ QuantumCode.pauliWeight U := by
    intro U hnorm hnot
    rw [mem_normalizer_symplecticStabilizerSubgroup_iff hS] at hnorm
    rw [mem_center_sup_symplecticStabilizerSubgroup_iff hS] at hnot
    rw [QuantumCode.pauliWeight_def, pauliSymplecticWeight_eq_symplecticWeight]
    exact hdist (Matrix.pauliSymplecticRepr U) ⟨hnorm, hnot⟩
  refine ⟨hstab, hcard, hcodespace, hwt, ?_⟩
  intro hk_pos
  have hlt : S < symplecticDual S := by
    refine lt_of_le_of_ne hS fun heq ↦ ?_
    have hsum := finrank_add_finrank_symplecticDual S
    rw [← heq, hdim] at hsum
    omega
  obtain ⟨x, hx_dual, hx_not⟩ := IsConcreteLE.exists_of_lt hlt
  let U : Matrix.pauliGroup (Fin n) :=
    ⟨pauliHermUnitary x.1 x.2, pauliHermUnitary_mem_pauliGroup x.1 x.2⟩
  have hU_repr : Matrix.pauliSymplecticRepr U = x := pauliSymplecticRepr_pauliHermUnitary x.1 x.2
  have hne : ∃ V : Matrix.pauliGroup (Fin n),
      V ∈ Subgroup.normalizer (G.subgroupOf (Matrix.pauliGroup (Fin n)) :
          Set (Matrix.pauliGroup (Fin n))) ∧
      V ∉ Subgroup.center (Matrix.pauliGroup (Fin n)) ⊔
          G.subgroupOf (Matrix.pauliGroup (Fin n)) :=
    ⟨U, (mem_normalizer_symplecticStabilizerSubgroup_iff hS U).mpr (hU_repr.symm ▸ hx_dual),
      fun h ↦ hx_not (hU_repr ▸ (mem_center_sup_symplecticStabilizerSubgroup_iff hS U).mp h)⟩
  rw [QuantumCode.le_stabilizerMinDist_iff hne]
  exact hwt

end

end Papers.arxiv_2409_10979
