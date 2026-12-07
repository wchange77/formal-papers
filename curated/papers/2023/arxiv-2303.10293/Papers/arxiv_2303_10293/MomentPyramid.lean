module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Knaup, Panagiotis Tsiotras,
   "Covariance Steering for Systems Subject to Unknown Parameters", arXiv:2303.10293 (v1),
   https://arxiv.org/abs/2303.10293. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2303_10293.MomentOperators

/-!
# Moment Pyramid Indexing and Deterministic Covariance Steering Problem

Defines the stage-indexed parameter-monomial pyramid `MomentPyramid N nx np`, its Euclidean inner
product space `PyramidVec N nx np`, recursive moment evaluation `propagateMoments`, deterministic
objective `deterministicCost`, Cantelli chance-constraint functions `stateChanceCon` and
`inputChanceCon`, and reduced/full-space deterministic feasibility predicates.

## Main declarations

- `Papers.arxiv_2303_10293.WordUpTo`,
  `Papers.arxiv_2303_10293.MomentPyramid`,
  `Papers.arxiv_2303_10293.PyramidCoord`,
  `Papers.arxiv_2303_10293.PyramidVec`,
  `Papers.arxiv_2303_10293.pyramidEquivEuclidean`: moment pyramid carrier and Euclidean space.
- `Papers.arxiv_2303_10293.StageMoments`,
  `Papers.arxiv_2303_10293.stepStageMoments`,
  `Papers.arxiv_2303_10293.initStageMoments`,
  `Papers.arxiv_2303_10293.propagateStages`,
  `Papers.arxiv_2303_10293.propagateMoments`: recursive moment-pyramid evaluator.
- `Papers.arxiv_2303_10293.deterministicCost`,
  `Papers.arxiv_2303_10293.stateChanceCon`,
  `Papers.arxiv_2303_10293.inputChanceCon`,
  `Papers.arxiv_2303_10293.IsDeterministicFeasible`,
  `Papers.arxiv_2303_10293.IsFullDeterministicFeasible`,
  `Papers.arxiv_2303_10293.isFullDeterministicFeasible_iff`,
  `Papers.arxiv_2303_10293.IsDeterministicFeasibleRelaxed`: deterministic problem formulation.

## Source correspondence

Formalizes `single_column.tex` (`arXiv:2303.10293v1`):
- Problem (16) (Equations (16a)–(16j)): `MomentPyramid`,
  `propagateMoments`, `deterministicCost`, `stateChanceCon`, `inputChanceCon`,
  `IsDeterministicFeasible`, `IsFullDeterministicFeasible`.
- Section 4.1 (line 535): `IsDeterministicFeasibleRelaxed` for relaxed terminal covariance
  $\Sigma[x_N, x_N] \preceq \Sigma_F$.

## Formalization Notes

None in this module.
-/

public section

open MeasureTheory PaperLib ProbabilityTheory
open scoped BigOperators Matrix MatrixOrder

namespace Papers.arxiv_2303_10293

/-- Parameter words of length at most $k$ over alphabet `Fin np`. -/
@[ext]
structure WordUpTo (np k : ℕ) : Type where
  /-- Underlying parameter index list. -/
  val : List (Fin np)
  /-- Word length bound $\le k$. -/
  length_le : val.length ≤ k

instance instCoeOutWordUpToList (np k : ℕ) : CoeOut (WordUpTo np k) (List (Fin np)) :=
  ⟨WordUpTo.val⟩

/-- Empty parameter word as an element of `WordUpTo np k`. -/
def nilWordUpTo (np k : ℕ) : WordUpTo np k :=
  ⟨[], Nat.zero_le k⟩

@[simp, grind =]
theorem coe_nilWordUpTo (np k : ℕ) : (nilWordUpTo np k : List (Fin np)) = [] := by rfl

/-- Appends one parameter index $j \in \mathrm{Fin}\, n_p$ when stepping backward in horizon
remaining from $k + 1$ to $k$. -/
def snocWordUpTo {np k : ℕ} (α : WordUpTo np k) (j : Fin np) : WordUpTo np (k + 1) :=
  ⟨α.val ++ [j], by simp [α.length_le]⟩

@[simp, grind =]
theorem coe_snocWordUpTo {np k : ℕ} (α : WordUpTo np k) (j : Fin np) :
    (snocWordUpTo α j : List (Fin np)) = α.val ++ [j] := by rfl

/-- Casts a word of length $\le k$ to length $\le k + 1$. -/
def castSuccWordUpTo {np k : ℕ} (α : WordUpTo np k) : WordUpTo np (k + 1) :=
  ⟨α.val, Nat.le_succ_of_le α.length_le⟩

@[simp, grind =]
theorem coe_castSuccWordUpTo {np k : ℕ} (α : WordUpTo np k) :
    (castSuccWordUpTo α : List (Fin np)) = α.val := by rfl

/-- Equivalence `(Σ r : Fin (k + 1), Fin r → Fin np) ≃ WordUpTo np k` witnessing finiteness. -/
def sigmaFinFunEquivWordUpTo (np k : ℕ) :
    (Σ r : Fin (k + 1), Fin r → Fin np) ≃ WordUpTo np k where
  toFun s := ⟨List.ofFn s.2, by simpa using Nat.lt_succ_iff.mp s.1.isLt⟩
  invFun α := ⟨⟨α.val.length, Nat.lt_succ_of_le α.length_le⟩, fun i ↦ α.val.get i⟩
  left_inv s := by
    rcases s with ⟨⟨r, hr⟩, f⟩
    refine Sigma.ext (Fin.ext List.length_ofFn) ?_
    rw [Fin.heq_fun_iff List.length_ofFn]
    intro i
    simp
  right_inv α := by
    rcases α with ⟨l, hl⟩
    ext1
    exact List.ofFn_get l

instance instFintypeWordUpTo (np k : ℕ) : Fintype (WordUpTo np k) :=
  Fintype.ofEquiv (Σ r : Fin (k + 1), Fin r → Fin np) (sigmaFinFunEquivWordUpTo np k)

/-- Pyramid of deterministic moments $(\chi, \xi)$ across stages $t = 0, \dots, N$, where stage $t$
tracks parameter words of length at most $N - t$. -/
structure MomentPyramid (N nx np : ℕ) where
  /-- Cross-moments $\mu[x_t P_\alpha] \in \mathbb{R}^{n_x}$ for $|\alpha| \le N - t$. -/
  mean : (t : Fin (N + 1)) → WordUpTo np (N - t.val) → (Fin nx → ℝ)
  /-- State-product covariances $\Sigma[x_t P_\alpha, x_t P_\beta] \in \mathbb{R}^{n_x \times n_x}$
  for $|\alpha|, |\beta| \le N - t$. -/
  stateCov : (t : Fin (N + 1)) → WordUpTo np (N - t.val) → WordUpTo np (N - t.val) →
    Matrix (Fin nx) (Fin nx) ℝ
  /-- State-parameter cross-covariances $\Sigma[x_t P_\alpha, P_\beta] \in \mathbb{R}^{n_x}$
  for $|\alpha|, |\beta| \le N - t$. -/
  paramCov : (t : Fin (N + 1)) → WordUpTo np (N - t.val) → WordUpTo np (N - t.val) →
    (Fin nx → ℝ)

namespace MomentPyramid

variable {N nx np : ℕ}

/-- Entrywise extensionality for `MomentPyramid`. -/
@[ext]
theorem ext_entry {a b : MomentPyramid N nx np}
    (hmean : ∀ t α i, a.mean t α i = b.mean t α i)
    (hstate : ∀ t α β i j, a.stateCov t α β i j = b.stateCov t α β i j)
    (hparam : ∀ t α β i, a.paramCov t α β i = b.paramCov t α β i) : a = b := by
  rcases a with ⟨m1, s1, p1⟩
  rcases b with ⟨m2, s2, p2⟩
  have hm : m1 = m2 := funext fun t ↦ funext fun α ↦ funext (hmean t α)
  have hs : s1 = s2 := funext fun t ↦ funext fun α ↦ funext fun β ↦ Matrix.ext (hstate t α β)
  have hp : p1 = p2 := funext fun t ↦ funext fun α ↦ funext fun β ↦ funext (hparam t α β)
  subst hm hs hp
  rfl

/-- Fieldwise extensionality for `MomentPyramid`. -/
theorem ext {a b : MomentPyramid N nx np}
    (hmean : ∀ t α, a.mean t α = b.mean t α)
    (hstate : ∀ t α β, a.stateCov t α β = b.stateCov t α β)
    (hparam : ∀ t α β, a.paramCov t α β = b.paramCov t α β) : a = b :=
  ext_entry (fun t α i ↦ congr_fun (hmean t α) i)
    (fun t α β i j ↦ congr_fun (congr_fun (hstate t α β) i) j)
    (fun t α β i ↦ congr_fun (hparam t α β) i)

instance : Zero (MomentPyramid N nx np) := ⟨⟨0, 0, 0⟩⟩
instance : Add (MomentPyramid N nx np) :=
  ⟨fun a b ↦ ⟨a.mean + b.mean, a.stateCov + b.stateCov, a.paramCov + b.paramCov⟩⟩
instance : Sub (MomentPyramid N nx np) :=
  ⟨fun a b ↦ ⟨a.mean - b.mean, a.stateCov - b.stateCov, a.paramCov - b.paramCov⟩⟩
instance : Neg (MomentPyramid N nx np) := ⟨fun a ↦ ⟨-a.mean, -a.stateCov, -a.paramCov⟩⟩
instance : SMul ℝ (MomentPyramid N nx np) :=
  ⟨fun c a ↦ ⟨c • a.mean, c • a.stateCov, c • a.paramCov⟩⟩

@[simp] theorem zero_mean (t : Fin (N + 1)) (α : WordUpTo np (N - t.val)) :
    (0 : MomentPyramid N nx np).mean t α = 0 := by rfl
@[simp] theorem zero_stateCov (t : Fin (N + 1)) (α β : WordUpTo np (N - t.val)) :
    (0 : MomentPyramid N nx np).stateCov t α β = 0 := by rfl
@[simp] theorem zero_paramCov (t : Fin (N + 1)) (α β : WordUpTo np (N - t.val)) :
    (0 : MomentPyramid N nx np).paramCov t α β = 0 := by rfl
@[simp] theorem add_mean (a b : MomentPyramid N nx np) (t : Fin (N + 1))
    (α : WordUpTo np (N - t.val)) : (a + b).mean t α = a.mean t α + b.mean t α := by rfl
@[simp] theorem add_stateCov (a b : MomentPyramid N nx np) (t : Fin (N + 1))
    (α β : WordUpTo np (N - t.val)) :
    (a + b).stateCov t α β = a.stateCov t α β + b.stateCov t α β := by rfl
@[simp] theorem add_paramCov (a b : MomentPyramid N nx np) (t : Fin (N + 1))
    (α β : WordUpTo np (N - t.val)) :
    (a + b).paramCov t α β = a.paramCov t α β + b.paramCov t α β := by rfl
@[simp] theorem sub_mean (a b : MomentPyramid N nx np) (t : Fin (N + 1))
    (α : WordUpTo np (N - t.val)) : (a - b).mean t α = a.mean t α - b.mean t α := by rfl
@[simp] theorem sub_stateCov (a b : MomentPyramid N nx np) (t : Fin (N + 1))
    (α β : WordUpTo np (N - t.val)) :
    (a - b).stateCov t α β = a.stateCov t α β - b.stateCov t α β := by rfl
@[simp] theorem sub_paramCov (a b : MomentPyramid N nx np) (t : Fin (N + 1))
    (α β : WordUpTo np (N - t.val)) :
    (a - b).paramCov t α β = a.paramCov t α β - b.paramCov t α β := by rfl
@[simp] theorem neg_mean (a : MomentPyramid N nx np) (t : Fin (N + 1))
    (α : WordUpTo np (N - t.val)) : (-a).mean t α = -a.mean t α := by rfl
@[simp] theorem neg_stateCov (a : MomentPyramid N nx np) (t : Fin (N + 1))
    (α β : WordUpTo np (N - t.val)) : (-a).stateCov t α β = -a.stateCov t α β := by rfl
@[simp] theorem neg_paramCov (a : MomentPyramid N nx np) (t : Fin (N + 1))
    (α β : WordUpTo np (N - t.val)) : (-a).paramCov t α β = -a.paramCov t α β := by rfl
@[simp] theorem smul_mean (c : ℝ) (a : MomentPyramid N nx np) (t : Fin (N + 1))
    (α : WordUpTo np (N - t.val)) : (c • a).mean t α = c • a.mean t α := by rfl
@[simp] theorem smul_stateCov (c : ℝ) (a : MomentPyramid N nx np) (t : Fin (N + 1))
    (α β : WordUpTo np (N - t.val)) :
    (c • a).stateCov t α β = c • a.stateCov t α β := by rfl
@[simp] theorem smul_paramCov (c : ℝ) (a : MomentPyramid N nx np) (t : Fin (N + 1))
    (α β : WordUpTo np (N - t.val)) :
    (c • a).paramCov t α β = c • a.paramCov t α β := by rfl

/-- Raw fieldwise extensionality for `MomentPyramid`. -/
theorem ext_fields {a b : MomentPyramid N nx np}
    (hmean : a.mean = b.mean) (hstate : a.stateCov = b.stateCov)
    (hparam : a.paramCov = b.paramCov) : a = b := by
  cases a; cases b; subst hmean hstate hparam; rfl

instance : AddCommGroup (MomentPyramid N nx np) where
  add_assoc _ _ _ := ext_fields (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := ext_fields (zero_add _) (zero_add _) (zero_add _)
  add_zero _ := ext_fields (add_zero _) (add_zero _) (add_zero _)
  neg_add_cancel _ := ext_fields (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := ext_fields (add_comm _ _) (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg _ _ := ext_fields (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  nsmul n a := ⟨n • a.mean, n • a.stateCov, n • a.paramCov⟩
  nsmul_zero _ := ext_fields (zero_smul _ _) (zero_smul _ _) (zero_smul _ _)
  nsmul_succ _ _ := ext_fields (succ_nsmul _ _) (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul z a := ⟨z • a.mean, z • a.stateCov, z • a.paramCov⟩
  zsmul_zero' _ := ext_fields (zero_zsmul _) (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n a := ext_fields (SubNegMonoid.zsmul_succ' n a.mean)
    (SubNegMonoid.zsmul_succ' n a.stateCov) (SubNegMonoid.zsmul_succ' n a.paramCov)
  zsmul_neg' n a := ext_fields (SubNegMonoid.zsmul_neg' n a.mean)
    (SubNegMonoid.zsmul_neg' n a.stateCov) (SubNegMonoid.zsmul_neg' n a.paramCov)

instance : Module ℝ (MomentPyramid N nx np) where
  one_smul _ := ext_fields (one_smul ℝ _) (one_smul ℝ _) (one_smul ℝ _)
  mul_smul _ _ _ := ext_fields (mul_smul _ _ _) (mul_smul _ _ _) (mul_smul _ _ _)
  smul_zero _ := ext_fields (smul_zero _) (smul_zero _) (smul_zero _)
  smul_add _ _ _ := ext_fields (smul_add _ _ _) (smul_add _ _ _) (smul_add _ _ _)
  add_smul _ _ _ := ext_fields (add_smul _ _ _) (add_smul _ _ _) (add_smul _ _ _)
  zero_smul _ := ext_fields (zero_smul _ _) (zero_smul _ _) (zero_smul _ _)

/-- Extracts $\mu[x_k]$ at stage $k \in \mathrm{Fin}\, N$ from a moment pyramid. -/
def stageMean (pyr : MomentPyramid N nx np) (k : Fin N) : Fin nx → ℝ :=
  pyr.mean k.castSucc (nilWordUpTo np (N - k.val))

/-- Definitional unfolding of `MomentPyramid.stageMean`. -/
theorem stageMean_def (pyr : MomentPyramid N nx np) (k : Fin N) :
    pyr.stageMean k = pyr.mean k.castSucc (nilWordUpTo np (N - k.val)) := by rfl

/-- Extracts $\Sigma[x_k, x_k]$ at stage $k \in \mathrm{Fin}\, N$ from a moment pyramid. -/
def stageCov (pyr : MomentPyramid N nx np) (k : Fin N) : Matrix (Fin nx) (Fin nx) ℝ :=
  pyr.stateCov k.castSucc (nilWordUpTo np (N - k.val)) (nilWordUpTo np (N - k.val))

/-- Definitional unfolding of `MomentPyramid.stageCov`. -/
theorem stageCov_def (pyr : MomentPyramid N nx np) (k : Fin N) :
    pyr.stageCov k =
      pyr.stateCov k.castSucc (nilWordUpTo np (N - k.val)) (nilWordUpTo np (N - k.val)) := by rfl

/-- Extracts terminal mean $\mu[x_N]$ from a moment pyramid. -/
def terminalMean (pyr : MomentPyramid N nx np) : Fin nx → ℝ :=
  pyr.mean (Fin.last N) (nilWordUpTo np (N - N))

/-- Definitional unfolding of `MomentPyramid.terminalMean`. -/
theorem terminalMean_def (pyr : MomentPyramid N nx np) :
    pyr.terminalMean = pyr.mean (Fin.last N) (nilWordUpTo np (N - N)) := by rfl

/-- Extracts terminal covariance $\Sigma[x_N, x_N]$ from a moment pyramid. -/
def terminalCov (pyr : MomentPyramid N nx np) : Matrix (Fin nx) (Fin nx) ℝ :=
  pyr.stateCov (Fin.last N) (nilWordUpTo np (N - N)) (nilWordUpTo np (N - N))

/-- Definitional unfolding of `MomentPyramid.terminalCov`. -/
theorem terminalCov_def (pyr : MomentPyramid N nx np) :
    pyr.terminalCov =
      pyr.stateCov (Fin.last N) (nilWordUpTo np (N - N)) (nilWordUpTo np (N - N)) := by rfl

end MomentPyramid

/-- Flat coordinate index type for moment pyramid variables $(\chi, \xi)$. -/
abbrev PyramidCoord (N nx np : ℕ) : Type :=
  (t : Fin (N + 1)) ×
    ((WordUpTo np (N - t.val) × Fin nx) ⊕
     (WordUpTo np (N - t.val) × WordUpTo np (N - t.val) × Fin nx × Fin nx) ⊕
     (WordUpTo np (N - t.val) × WordUpTo np (N - t.val) × Fin nx))

/-- Canonical finite-dimensional real inner product space for moment pyramids. -/
abbrev PyramidVec (N nx np : ℕ) : Type :=
  EuclideanSpace ℝ (PyramidCoord N nx np)

/-- Linear equivalence identifying `MomentPyramid N nx np` with `PyramidVec N nx np`. -/
def pyramidEquivEuclidean (N nx np : ℕ) :
    MomentPyramid N nx np ≃ₗ[ℝ] PyramidVec N nx np where
  toFun pyr := (WithLp.equiv 2 (PyramidCoord N nx np → ℝ)).symm fun ⟨t, s⟩ ↦
    match s with
    | Sum.inl (α, i) => pyr.mean t α i
    | Sum.inr (Sum.inl (α, β, i, j)) => pyr.stateCov t α β i j
    | Sum.inr (Sum.inr (α, β, i)) => pyr.paramCov t α β i
  invFun z :=
    { mean := fun t α i ↦ z ⟨t, Sum.inl (α, i)⟩
      stateCov := fun t α β i j ↦ z ⟨t, Sum.inr (Sum.inl (α, β, i, j))⟩
      paramCov := fun t α β i ↦ z ⟨t, Sum.inr (Sum.inr (α, β, i))⟩ }
  left_inv pyr := by ext <;> rfl
  right_inv z := by ext ⟨t, s⟩; rcases s with ⟨α, i⟩ | ⟨α, β, i, j⟩ | ⟨α, β, i⟩ <;> rfl
  map_add' a b := by ext ⟨t, s⟩; rcases s with ⟨α, i⟩ | ⟨α, β, i, j⟩ | ⟨α, β, i⟩ <;> simp
  map_smul' c a := by ext ⟨t, s⟩; rcases s with ⟨α, i⟩ | ⟨α, β, i, j⟩ | ⟨α, β, i⟩ <;> simp

@[simp, grind =]
theorem pyramidEquivEuclidean_apply_mean (N nx np : ℕ) (pyr : MomentPyramid N nx np)
    (t : Fin (N + 1)) (α : WordUpTo np (N - t.val)) (i : Fin nx) :
    pyramidEquivEuclidean N nx np pyr ⟨t, Sum.inl (α, i)⟩ = pyr.mean t α i := by rfl

@[simp, grind =]
theorem pyramidEquivEuclidean_apply_stateCov (N nx np : ℕ) (pyr : MomentPyramid N nx np)
    (t : Fin (N + 1)) (α β : WordUpTo np (N - t.val)) (i j : Fin nx) :
    pyramidEquivEuclidean N nx np pyr ⟨t, Sum.inr (Sum.inl (α, β, i, j))⟩ =
      pyr.stateCov t α β i j := by rfl

@[simp, grind =]
theorem pyramidEquivEuclidean_apply_paramCov (N nx np : ℕ) (pyr : MomentPyramid N nx np)
    (t : Fin (N + 1)) (α β : WordUpTo np (N - t.val)) (i : Fin nx) :
    pyramidEquivEuclidean N nx np pyr ⟨t, Sum.inr (Sum.inr (α, β, i))⟩ =
      pyr.paramCov t α β i := by rfl

@[simp, grind =]
theorem pyramidEquivEuclidean_symm_mean (N nx np : ℕ) (z : PyramidVec N nx np) (t : Fin (N + 1)) :
    ((pyramidEquivEuclidean N nx np).symm z).mean t = fun α i ↦ z ⟨t, Sum.inl (α, i)⟩ := by rfl

@[simp, grind =]
theorem pyramidEquivEuclidean_symm_stateCov (N nx np : ℕ) (z : PyramidVec N nx np)
    (t : Fin (N + 1)) :
    ((pyramidEquivEuclidean N nx np).symm z).stateCov t =
      fun α β i j ↦ z ⟨t, Sum.inr (Sum.inl (α, β, i, j))⟩ := by rfl

@[simp, grind =]
theorem pyramidEquivEuclidean_symm_paramCov (N nx np : ℕ) (z : PyramidVec N nx np)
    (t : Fin (N + 1)) :
    ((pyramidEquivEuclidean N nx np).symm z).paramCov t =
      fun α β i ↦ z ⟨t, Sum.inr (Sum.inr (α, β, i))⟩ := by rfl

/-- Single-stage moment level $(\chi_t, \xi_t)$ at step $t \in \mathrm{Fin}\,(N + 1)$. -/
structure StageMoments (N nx np : ℕ) (t : Fin (N + 1)) where
  /-- Cross-moments $\mu[x_t P_\alpha]$ at step $t$. -/
  mean : WordUpTo np (N - t.val) → (Fin nx → ℝ)
  /-- State-product covariances $\Sigma[x_t P_\alpha, x_t P_\beta]$ at step $t$. -/
  stateCov : WordUpTo np (N - t.val) → WordUpTo np (N - t.val) → Matrix (Fin nx) (Fin nx) ℝ
  /-- State-parameter cross-covariances $\Sigma[x_t P_\alpha, P_\beta]$ at step $t$. -/
  paramCov : WordUpTo np (N - t.val) → WordUpTo np (N - t.val) → (Fin nx → ℝ)

@[ext]
theorem StageMoments.ext {N nx np : ℕ} {t : Fin (N + 1)} {a b : StageMoments N nx np t}
    (hmean : ∀ α, a.mean α = b.mean α) (hstate : ∀ α β, a.stateCov α β = b.stateCov α β)
    (hparam : ∀ α β, a.paramCov α β = b.paramCov α β) : a = b := by
  rcases a with ⟨m1, s1, p1⟩
  rcases b with ⟨m2, s2, p2⟩
  have hm : m1 = m2 := funext hmean
  have hs : s1 = s2 := funext fun α ↦ funext (hstate α)
  have hp : p1 = p2 := funext fun α ↦ funext (hparam α)
  subst hm hs hp
  rfl

/-- Extracts the stage-$t$ slice of a `MomentPyramid`. -/
def MomentPyramid.stage {N nx np : ℕ} (pyr : MomentPyramid N nx np) (t : Fin (N + 1)) :
    StageMoments N nx np t where
  mean := pyr.mean t
  stateCov := pyr.stateCov t
  paramCov := pyr.paramCov t

@[simp, grind =]
theorem MomentPyramid.stage_mean {N nx np : ℕ} (pyr : MomentPyramid N nx np) (t : Fin (N + 1))
    (α : WordUpTo np (N - t.val)) : (pyr.stage t).mean α = pyr.mean t α := by rfl

@[simp, grind =]
theorem MomentPyramid.stage_stateCov {N nx np : ℕ} (pyr : MomentPyramid N nx np) (t : Fin (N + 1))
    (α β : WordUpTo np (N - t.val)) :
    (pyr.stage t).stateCov α β = pyr.stateCov t α β := by rfl

@[simp, grind =]
theorem MomentPyramid.stage_paramCov {N nx np : ℕ} (pyr : MomentPyramid N nx np) (t : Fin (N + 1))
    (α β : WordUpTo np (N - t.val)) :
    (pyr.stage t).paramCov α β = pyr.paramCov t α β := by rfl

/-- Casts a parameter word from horizon remaining `N - k.succ` to `N - k.castSucc`. -/
def castSuccWord {N np : ℕ} (k : Fin N) (α : WordUpTo np (N - k.succ.val)) :
    WordUpTo np (N - k.castSucc.val) :=
  ⟨α.val, by
    have hlen := α.length_le
    simp only [Fin.val_succ, Fin.val_castSucc] at hlen ⊢
    omega⟩

@[simp, grind =]
theorem coe_castSuccWord {N np : ℕ} (k : Fin N) (α : WordUpTo np (N - k.succ.val)) :
    (castSuccWord k α : List (Fin np)) = α.val := by rfl

/-- Appends one parameter index when stepping from `N - k.succ` to `N - k.castSucc`. -/
def snocWord {N np : ℕ} (k : Fin N) (α : WordUpTo np (N - k.succ.val)) (j : Fin np) :
    WordUpTo np (N - k.castSucc.val) :=
  ⟨α.val ++ [j], by
    have hlen := α.length_le
    simp only [List.length_append, List.length_singleton, Fin.val_succ, Fin.val_castSucc]
      at hlen ⊢
    omega⟩

@[simp, grind =]
theorem coe_snocWord {N np : ℕ} (k : Fin N) (α : WordUpTo np (N - k.succ.val)) (j : Fin np) :
    (snocWord k α j : List (Fin np)) = α.val ++ [j] := by rfl

/-- Advances stage moments from `k.castSucc` to `k.succ` using the exact nonlinear moment maps
`(meanStep, stateCovStep, paramCovStep)`. -/
noncomputable def stepStageMoments {Ω : Type*} [MeasurableSpace Ω] {N nx nu nw np : ℕ}
    (dyn : LinearParametricDynamics nx nu nw np) (ens : StochasticSteeringEnsemble Ω N nx nw np)
    (L : Matrix (Fin nu) (Fin nx) ℝ) (v : Fin nu → ℝ) (k : Fin N)
    (prev : StageMoments N nx np k.castSucc) : StageMoments N nx np k.succ where
  mean α :=
    meanStep dyn L v (prev.mean (castSuccWord k α)) (fun j' ↦ prev.mean (snocWord k α j'))
      (paramRawMoment ens α.1) (fun j' ↦ paramRawMoment ens (α.1 ++ [j']))
  stateCov α β :=
    stateCovStep dyn L v (prev.stateCov (castSuccWord k α) (castSuccWord k β))
      (fun j' ↦ prev.stateCov (castSuccWord k α) (snocWord k β j'))
      (fun i' ↦ prev.stateCov (snocWord k α i') (castSuccWord k β))
      (fun i' j' ↦ prev.stateCov (snocWord k α i') (snocWord k β j'))
      (prev.paramCov (castSuccWord k α) (castSuccWord k β))
      (fun j' ↦ prev.paramCov (castSuccWord k α) (snocWord k β j'))
      (fun i' ↦ prev.paramCov (snocWord k α i') (castSuccWord k β))
      (fun i' j' ↦ prev.paramCov (snocWord k α i') (snocWord k β j'))
      (prev.paramCov (castSuccWord k β) (castSuccWord k α))
      (fun j' ↦ prev.paramCov (snocWord k β j') (castSuccWord k α))
      (fun i' ↦ prev.paramCov (castSuccWord k β) (snocWord k α i'))
      (fun i' j' ↦ prev.paramCov (snocWord k β j') (snocWord k α i'))
      (paramCrossCov ens α.1 β.1) (fun j' ↦ paramCrossCov ens α.1 (β.1 ++ [j']))
      (fun i' ↦ paramCrossCov ens (α.1 ++ [i']) β.1)
      (fun i' j' ↦ paramCrossCov ens (α.1 ++ [i']) (β.1 ++ [j']))
      (paramRawMoment ens (α.1 ++ β.1)) (fun j' ↦ paramRawMoment ens (α.1 ++ (β.1 ++ [j'])))
      (fun i' ↦ paramRawMoment ens ((α.1 ++ [i']) ++ β.1))
      (fun i' j' ↦ paramRawMoment ens ((α.1 ++ [i']) ++ (β.1 ++ [j'])))
  paramCov α β :=
    paramCovStep dyn L v (prev.paramCov (castSuccWord k α) (castSuccWord k β))
      (fun i' ↦ prev.paramCov (snocWord k α i') (castSuccWord k β))
      (paramCrossCov ens α.1 β.1) (fun i' ↦ paramCrossCov ens (α.1 ++ [i']) β.1)

/-- Definitional fieldwise unfolding of `stepStageMoments`. -/
theorem stepStageMoments_def {Ω : Type*} [MeasurableSpace Ω] {N nx nu nw np : ℕ}
    (dyn : LinearParametricDynamics nx nu nw np) (ens : StochasticSteeringEnsemble Ω N nx nw np)
    (L : Matrix (Fin nu) (Fin nx) ℝ) (v : Fin nu → ℝ) (k : Fin N)
    (prev : StageMoments N nx np k.castSucc) :
    stepStageMoments dyn ens L v k prev =
      { mean := fun α ↦
          meanStep dyn L v (prev.mean (castSuccWord k α))
            (fun j' ↦ prev.mean (snocWord k α j'))
            (paramRawMoment ens α.1) (fun j' ↦ paramRawMoment ens (α.1 ++ [j']))
        stateCov := fun α β ↦
          stateCovStep dyn L v (prev.stateCov (castSuccWord k α) (castSuccWord k β))
            (fun j' ↦ prev.stateCov (castSuccWord k α) (snocWord k β j'))
            (fun i' ↦ prev.stateCov (snocWord k α i') (castSuccWord k β))
            (fun i' j' ↦ prev.stateCov (snocWord k α i') (snocWord k β j'))
            (prev.paramCov (castSuccWord k α) (castSuccWord k β))
            (fun j' ↦ prev.paramCov (castSuccWord k α) (snocWord k β j'))
            (fun i' ↦ prev.paramCov (snocWord k α i') (castSuccWord k β))
            (fun i' j' ↦ prev.paramCov (snocWord k α i') (snocWord k β j'))
            (prev.paramCov (castSuccWord k β) (castSuccWord k α))
            (fun j' ↦ prev.paramCov (snocWord k β j') (castSuccWord k α))
            (fun i' ↦ prev.paramCov (castSuccWord k β) (snocWord k α i'))
            (fun i' j' ↦ prev.paramCov (snocWord k β j') (snocWord k α i'))
            (paramCrossCov ens α.1 β.1) (fun j' ↦ paramCrossCov ens α.1 (β.1 ++ [j']))
            (fun i' ↦ paramCrossCov ens (α.1 ++ [i']) β.1)
            (fun i' j' ↦ paramCrossCov ens (α.1 ++ [i']) (β.1 ++ [j']))
            (paramRawMoment ens (α.1 ++ β.1))
            (fun j' ↦ paramRawMoment ens (α.1 ++ (β.1 ++ [j'])))
            (fun i' ↦ paramRawMoment ens ((α.1 ++ [i']) ++ β.1))
            (fun i' j' ↦ paramRawMoment ens ((α.1 ++ [i']) ++ (β.1 ++ [j'])))
        paramCov := fun α β ↦
          paramCovStep dyn L v (prev.paramCov (castSuccWord k α) (castSuccWord k β))
            (fun i' ↦ prev.paramCov (snocWord k α i') (castSuccWord k β))
            (paramCrossCov ens α.1 β.1) (fun i' ↦ paramCrossCov ens (α.1 ++ [i']) β.1) } :=
  by rfl

@[simp, grind =]
theorem stepStageMoments_mean {Ω : Type*} [MeasurableSpace Ω] {N nx nu nw np : ℕ}
    (dyn : LinearParametricDynamics nx nu nw np) (ens : StochasticSteeringEnsemble Ω N nx nw np)
    (L : Matrix (Fin nu) (Fin nx) ℝ) (v : Fin nu → ℝ) (k : Fin N)
    (prev : StageMoments N nx np k.castSucc) (α : WordUpTo np (N - k.succ.val)) :
    (stepStageMoments dyn ens L v k prev).mean α =
      meanStep dyn L v (prev.mean (castSuccWord k α)) (fun j' ↦ prev.mean (snocWord k α j'))
        (paramRawMoment ens α.1) (fun j' ↦ paramRawMoment ens (α.1 ++ [j'])) := by rfl

@[simp, grind =]
theorem stepStageMoments_stateCov {Ω : Type*} [MeasurableSpace Ω] {N nx nu nw np : ℕ}
    (dyn : LinearParametricDynamics nx nu nw np) (ens : StochasticSteeringEnsemble Ω N nx nw np)
    (L : Matrix (Fin nu) (Fin nx) ℝ) (v : Fin nu → ℝ) (k : Fin N)
    (prev : StageMoments N nx np k.castSucc) (α β : WordUpTo np (N - k.succ.val)) :
    (stepStageMoments dyn ens L v k prev).stateCov α β =
      stateCovStep dyn L v (prev.stateCov (castSuccWord k α) (castSuccWord k β))
        (fun j' ↦ prev.stateCov (castSuccWord k α) (snocWord k β j'))
        (fun i' ↦ prev.stateCov (snocWord k α i') (castSuccWord k β))
        (fun i' j' ↦ prev.stateCov (snocWord k α i') (snocWord k β j'))
        (prev.paramCov (castSuccWord k α) (castSuccWord k β))
        (fun j' ↦ prev.paramCov (castSuccWord k α) (snocWord k β j'))
        (fun i' ↦ prev.paramCov (snocWord k α i') (castSuccWord k β))
        (fun i' j' ↦ prev.paramCov (snocWord k α i') (snocWord k β j'))
        (prev.paramCov (castSuccWord k β) (castSuccWord k α))
        (fun j' ↦ prev.paramCov (snocWord k β j') (castSuccWord k α))
        (fun i' ↦ prev.paramCov (castSuccWord k β) (snocWord k α i'))
        (fun i' j' ↦ prev.paramCov (snocWord k β j') (snocWord k α i'))
        (paramCrossCov ens α.1 β.1) (fun j' ↦ paramCrossCov ens α.1 (β.1 ++ [j']))
        (fun i' ↦ paramCrossCov ens (α.1 ++ [i']) β.1)
        (fun i' j' ↦ paramCrossCov ens (α.1 ++ [i']) (β.1 ++ [j']))
        (paramRawMoment ens (α.1 ++ β.1)) (fun j' ↦ paramRawMoment ens (α.1 ++ (β.1 ++ [j'])))
        (fun i' ↦ paramRawMoment ens ((α.1 ++ [i']) ++ β.1))
        (fun i' j' ↦ paramRawMoment ens ((α.1 ++ [i']) ++ (β.1 ++ [j']))) := by rfl

@[simp, grind =]
theorem stepStageMoments_paramCov {Ω : Type*} [MeasurableSpace Ω] {N nx nu nw np : ℕ}
    (dyn : LinearParametricDynamics nx nu nw np) (ens : StochasticSteeringEnsemble Ω N nx nw np)
    (L : Matrix (Fin nu) (Fin nx) ℝ) (v : Fin nu → ℝ) (k : Fin N)
    (prev : StageMoments N nx np k.castSucc) (α β : WordUpTo np (N - k.succ.val)) :
    (stepStageMoments dyn ens L v k prev).paramCov α β =
      paramCovStep dyn L v (prev.paramCov (castSuccWord k α) (castSuccWord k β))
        (fun i' ↦ prev.paramCov (snocWord k α i') (castSuccWord k β))
        (paramCrossCov ens α.1 β.1) (fun i' ↦ paramCrossCov ens (α.1 ++ [i']) β.1) := by rfl

/-- Initial stage moments at $t = 0$ determined by $(\mu_0, \Sigma_0)$ and parameter moments. -/
noncomputable def initStageMoments {Ω : Type*} [MeasurableSpace Ω] {N nx nw np : ℕ}
    (ens : StochasticSteeringEnsemble Ω N nx nw np) (mu0 : Fin nx → ℝ)
    (sigma0 : Matrix (Fin nx) (Fin nx) ℝ) : StageMoments N nx np 0 where
  mean α := initStateParamMean ens mu0 α.1
  stateCov α β := initStateParamCov ens mu0 sigma0 α.1 β.1
  paramCov α β := initStateParamCrossCov ens mu0 α.1 β.1

@[simp, grind =]
theorem initStageMoments_mean {Ω : Type*} [MeasurableSpace Ω] {N nx nw np : ℕ}
    (ens : StochasticSteeringEnsemble Ω N nx nw np) (mu0 : Fin nx → ℝ)
    (sigma0 : Matrix (Fin nx) (Fin nx) ℝ) (α : WordUpTo np (N - (0 : Fin (N + 1)).val)) :
    (initStageMoments ens mu0 sigma0).mean α = initStateParamMean ens mu0 α.1 := by rfl

@[simp, grind =]
theorem initStageMoments_stateCov {Ω : Type*} [MeasurableSpace Ω] {N nx nw np : ℕ}
    (ens : StochasticSteeringEnsemble Ω N nx nw np) (mu0 : Fin nx → ℝ)
    (sigma0 : Matrix (Fin nx) (Fin nx) ℝ) (α β : WordUpTo np (N - (0 : Fin (N + 1)).val)) :
    (initStageMoments ens mu0 sigma0).stateCov α β =
      initStateParamCov ens mu0 sigma0 α.1 β.1 := by rfl

@[simp, grind =]
theorem initStageMoments_paramCov {Ω : Type*} [MeasurableSpace Ω] {N nx nw np : ℕ}
    (ens : StochasticSteeringEnsemble Ω N nx nw np) (mu0 : Fin nx → ℝ)
    (sigma0 : Matrix (Fin nx) (Fin nx) ℝ) (α β : WordUpTo np (N - (0 : Fin (N + 1)).val)) :
    (initStageMoments ens mu0 sigma0).paramCov α β =
      initStateParamCrossCov ens mu0 α.1 β.1 := by rfl

/-- Recursive stage-level moment evaluator across $t = 0, \dots, N$. -/
noncomputable def propagateStages {Ω : Type*} [MeasurableSpace Ω] {N nx nu nw np Nx Nu : ℕ}
    (cs : CovarianceSteeringProblem N nx nu nw np Nx Nu)
    (ens : StochasticSteeringEnsemble Ω N nx nw np)
    (pol : AffineFeedbackPolicy N nx nu) : (t : Fin (N + 1)) → StageMoments N nx np t :=
  Fin.induction (initStageMoments ens cs.mu0 cs.sigma0)
    (fun k prev ↦ stepStageMoments cs.dyn ens (pol.gain k) (pol.feedforward k) k prev)

@[simp, grind =]
theorem propagateStages_zero {Ω : Type*} [MeasurableSpace Ω] {N nx nu nw np Nx Nu : ℕ}
    (cs : CovarianceSteeringProblem N nx nu nw np Nx Nu)
    (ens : StochasticSteeringEnsemble Ω N nx nw np) (pol : AffineFeedbackPolicy N nx nu) :
    propagateStages cs ens pol 0 = initStageMoments ens cs.mu0 cs.sigma0 :=
  show Fin.induction (initStageMoments ens cs.mu0 cs.sigma0)
      (fun k prev ↦ stepStageMoments cs.dyn ens (pol.gain k) (pol.feedforward k) k prev) 0 =
      initStageMoments ens cs.mu0 cs.sigma0 by simp

@[simp, grind =]
theorem propagateStages_succ {Ω : Type*} [MeasurableSpace Ω] {N nx nu nw np Nx Nu : ℕ}
    (cs : CovarianceSteeringProblem N nx nu nw np Nx Nu)
    (ens : StochasticSteeringEnsemble Ω N nx nw np) (pol : AffineFeedbackPolicy N nx nu)
    (k : Fin N) :
    propagateStages cs ens pol k.succ =
      stepStageMoments cs.dyn ens (pol.gain k) (pol.feedforward k) k
        (propagateStages cs ens pol k.castSucc) :=
  show Fin.induction (initStageMoments ens cs.mu0 cs.sigma0)
      (fun k prev ↦ stepStageMoments cs.dyn ens (pol.gain k) (pol.feedforward k) k prev) k.succ =
      stepStageMoments cs.dyn ens (pol.gain k) (pol.feedforward k) k
        (propagateStages cs ens pol k.castSucc) by simp [propagateStages]

/-- Evaluates the exact nonlinear moment pyramid $(\chi, \xi)$ across $t = 0, \dots, N$ for
policy `pol`. -/
noncomputable def propagateMoments {Ω : Type*} [MeasurableSpace Ω] {N nx nu nw np Nx Nu : ℕ}
    (cs : CovarianceSteeringProblem N nx nu nw np Nx Nu)
    (ens : StochasticSteeringEnsemble Ω N nx nw np)
    (pol : AffineFeedbackPolicy N nx nu) : MomentPyramid N nx np where
  mean t α := (propagateStages cs ens pol t).mean α
  stateCov t α β := (propagateStages cs ens pol t).stateCov α β
  paramCov t α β := (propagateStages cs ens pol t).paramCov α β

@[simp, grind =]
theorem propagateMoments_mean {Ω : Type*} [MeasurableSpace Ω] {N nx nu nw np Nx Nu : ℕ}
    (cs : CovarianceSteeringProblem N nx nu nw np Nx Nu)
    (ens : StochasticSteeringEnsemble Ω N nx nw np) (pol : AffineFeedbackPolicy N nx nu)
    (t : Fin (N + 1)) (α : WordUpTo np (N - t.val)) :
    (propagateMoments cs ens pol).mean t α = (propagateStages cs ens pol t).mean α := by rfl

@[simp, grind =]
theorem propagateMoments_stateCov {Ω : Type*} [MeasurableSpace Ω] {N nx nu nw np Nx Nu : ℕ}
    (cs : CovarianceSteeringProblem N nx nu nw np Nx Nu)
    (ens : StochasticSteeringEnsemble Ω N nx nw np) (pol : AffineFeedbackPolicy N nx nu)
    (t : Fin (N + 1)) (α β : WordUpTo np (N - t.val)) :
    (propagateMoments cs ens pol).stateCov t α β =
      (propagateStages cs ens pol t).stateCov α β := by rfl

@[simp, grind =]
theorem propagateMoments_paramCov {Ω : Type*} [MeasurableSpace Ω] {N nx nu nw np Nx Nu : ℕ}
    (cs : CovarianceSteeringProblem N nx nu nw np Nx Nu)
    (ens : StochasticSteeringEnsemble Ω N nx nw np) (pol : AffineFeedbackPolicy N nx nu)
    (t : Fin (N + 1)) (α β : WordUpTo np (N - t.val)) :
    (propagateMoments cs ens pol).paramCov t α β =
      (propagateStages cs ens pol t).paramCov α β := by rfl

private lemma propagateMoments_stage_eq {Ω : Type*} [MeasurableSpace Ω]
    {N nx nu nw np Nx Nu : ℕ} (cs : CovarianceSteeringProblem N nx nu nw np Nx Nu)
    (ens : StochasticSteeringEnsemble Ω N nx nw np) (pol : AffineFeedbackPolicy N nx nu)
    (t : Fin (N + 1)) :
    (propagateMoments cs ens pol).stage t = propagateStages cs ens pol t :=
  StageMoments.ext (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

@[simp, grind =]
theorem propagateMoments_stage_zero {Ω : Type*} [MeasurableSpace Ω] {N nx nu nw np Nx Nu : ℕ}
    (cs : CovarianceSteeringProblem N nx nu nw np Nx Nu)
    (ens : StochasticSteeringEnsemble Ω N nx nw np) (pol : AffineFeedbackPolicy N nx nu) :
    (propagateMoments cs ens pol).stage 0 = initStageMoments ens cs.mu0 cs.sigma0 := by
  rw [propagateMoments_stage_eq cs ens pol 0, propagateStages_zero cs ens pol]

@[simp, grind =]
theorem propagateMoments_stage_succ {Ω : Type*} [MeasurableSpace Ω] {N nx nu nw np Nx Nu : ℕ}
    (cs : CovarianceSteeringProblem N nx nu nw np Nx Nu)
    (ens : StochasticSteeringEnsemble Ω N nx nw np) (pol : AffineFeedbackPolicy N nx nu)
    (k : Fin N) :
    (propagateMoments cs ens pol).stage k.succ =
      stepStageMoments cs.dyn ens (pol.gain k) (pol.feedforward k) k
        ((propagateMoments cs ens pol).stage k.castSucc) := by
  rw [propagateMoments_stage_eq cs ens pol, propagateMoments_stage_eq cs ens pol,
    propagateStages_succ cs ens pol]

/-- Deterministic quadratic objective function evaluated on policy `pol` and moment pyramid
`pyr`. -/
def deterministicCost {N nx nu np : ℕ} (cost : QuadraticStageCost nx nu)
    (pol : AffineFeedbackPolicy N nx nu) (pyr : MomentPyramid N nx np) : ℝ :=
  ∑ k : Fin N,
    let mu := pyr.stageMean k
    let sig := pyr.stageCov k
    let uNom := pol.feedforward k + pol.gain k *ᵥ mu
    mu ⬝ᵥ (cost.stateWeight *ᵥ mu) + uNom ⬝ᵥ (cost.controlWeight *ᵥ uNom) +
      (sig * cost.stateWeight).trace +
      (pol.gain k * sig * (pol.gain k)ᵀ * cost.controlWeight).trace

/-- Definitional unfolding of `deterministicCost`. -/
theorem deterministicCost_def {N nx nu np : ℕ} (cost : QuadraticStageCost nx nu)
    (pol : AffineFeedbackPolicy N nx nu) (pyr : MomentPyramid N nx np) :
    deterministicCost cost pol pyr = ∑ k : Fin N,
      let mu := pyr.stageMean k
      let sig := pyr.stageCov k
      let uNom := pol.feedforward k + pol.gain k *ᵥ mu
      mu ⬝ᵥ (cost.stateWeight *ᵥ mu) + uNom ⬝ᵥ (cost.controlWeight *ᵥ uNom) +
        (sig * cost.stateWeight).trace +
        (pol.gain k * sig * (pol.gain k)ᵀ * cost.controlWeight).trace := by rfl

/-- Deterministic Cantelli-tightened state chance constraint value (feasible when $\le 0$). -/
noncomputable def stateChanceCon {N nx nu np Nx Nu : ℕ}
    (chance : LinearChanceConstraints nx nu Nx Nu) (pyr : MomentPyramid N nx np)
    (ix : Fin Nx) (k : Fin N) : ℝ :=
  let a := chance.alphaX ix
  a ⬝ᵥ pyr.stageMean k +
    √(a ⬝ᵥ (pyr.stageCov k *ᵥ a)) * ChanceConstrained.cantelliReliabilityIndex (chance.deltaX ix) -
    chance.betaX ix

/-- Definitional unfolding of `stateChanceCon`. -/
theorem stateChanceCon_def {N nx nu np Nx Nu : ℕ}
    (chance : LinearChanceConstraints nx nu Nx Nu) (pyr : MomentPyramid N nx np)
    (ix : Fin Nx) (k : Fin N) :
    stateChanceCon chance pyr ix k =
      let a := chance.alphaX ix
      a ⬝ᵥ pyr.stageMean k +
        √(a ⬝ᵥ (pyr.stageCov k *ᵥ a)) *
          ChanceConstrained.cantelliReliabilityIndex (chance.deltaX ix) -
        chance.betaX ix := by rfl

/-- Deterministic Cantelli-tightened input chance constraint value (feasible when $\le 0$). -/
noncomputable def inputChanceCon {N nx nu np Nx Nu : ℕ}
    (chance : LinearChanceConstraints nx nu Nx Nu) (pol : AffineFeedbackPolicy N nx nu)
    (pyr : MomentPyramid N nx np) (iu : Fin Nu) (k : Fin N) : ℝ :=
  let a := chance.alphaU iu
  let L := pol.gain k
  let mu := pyr.stageMean k
  let sig := pyr.stageCov k
  a ⬝ᵥ (pol.feedforward k + L *ᵥ mu) +
    √(a ⬝ᵥ ((L * sig * Lᵀ) *ᵥ a)) * ChanceConstrained.cantelliReliabilityIndex (chance.deltaU iu) -
    chance.betaU iu

/-- Definitional unfolding of `inputChanceCon`. -/
theorem inputChanceCon_def {N nx nu np Nx Nu : ℕ}
    (chance : LinearChanceConstraints nx nu Nx Nu) (pol : AffineFeedbackPolicy N nx nu)
    (pyr : MomentPyramid N nx np) (iu : Fin Nu) (k : Fin N) :
    inputChanceCon chance pol pyr iu k =
      let a := chance.alphaU iu
      let L := pol.gain k
      let mu := pyr.stageMean k
      let sig := pyr.stageCov k
      a ⬝ᵥ (pol.feedforward k + L *ᵥ mu) +
        √(a ⬝ᵥ ((L * sig * Lᵀ) *ᵥ a)) *
          ChanceConstrained.cantelliReliabilityIndex (chance.deltaU iu) -
        chance.betaU iu := by rfl

/-- Reduced-space feasibility predicate for the deterministic moment problem: policy `pol`
generates moment pyramid `propagateMoments cs ens pol` satisfying all deterministic Cantelli
chance constraints and exact terminal mean/covariance equality. -/
def IsDeterministicFeasible {Ω : Type*} [MeasurableSpace Ω] {N nx nu nw np Nx Nu : ℕ}
    (cs : CovarianceSteeringProblem N nx nu nw np Nx Nu)
    (ens : StochasticSteeringEnsemble Ω N nx nw np)
    (pol : AffineFeedbackPolicy N nx nu) : Prop :=
  let pyr := propagateMoments cs ens pol
  (∀ ix k, stateChanceCon cs.chance pyr ix k ≤ 0) ∧
  (∀ iu k, inputChanceCon cs.chance pol pyr iu k ≤ 0) ∧
  pyr.terminalMean = cs.muF ∧ pyr.terminalCov = cs.sigmaF

/-- Definitional unfolding of `IsDeterministicFeasible`. -/
theorem isDeterministicFeasible_def {Ω : Type*} [MeasurableSpace Ω] {N nx nu nw np Nx Nu : ℕ}
    (cs : CovarianceSteeringProblem N nx nu nw np Nx Nu)
    (ens : StochasticSteeringEnsemble Ω N nx nw np)
    (pol : AffineFeedbackPolicy N nx nu) :
    IsDeterministicFeasible cs ens pol =
      ((∀ ix k, stateChanceCon cs.chance (propagateMoments cs ens pol) ix k ≤ 0) ∧
      (∀ iu k, inputChanceCon cs.chance pol (propagateMoments cs ens pol) iu k ≤ 0) ∧
      (propagateMoments cs ens pol).terminalMean = cs.muF ∧
      (propagateMoments cs ens pol).terminalCov = cs.sigmaF) := by rfl

/-- Relaxed reduced-space deterministic feasibility replacing exact terminal covariance equality
by the Loewner upper bound $\Sigma[x_N, x_N] \preceq \Sigma_F$. -/
def IsDeterministicFeasibleRelaxed {Ω : Type*} [MeasurableSpace Ω] {N nx nu nw np Nx Nu : ℕ}
    (cs : CovarianceSteeringProblem N nx nu nw np Nx Nu)
    (ens : StochasticSteeringEnsemble Ω N nx nw np)
    (pol : AffineFeedbackPolicy N nx nu) : Prop :=
  let pyr := propagateMoments cs ens pol
  (∀ ix k, stateChanceCon cs.chance pyr ix k ≤ 0) ∧
  (∀ iu k, inputChanceCon cs.chance pol pyr iu k ≤ 0) ∧
  pyr.terminalMean = cs.muF ∧ pyr.terminalCov ≤ cs.sigmaF

/-- Definitional unfolding of `IsDeterministicFeasibleRelaxed`. -/
theorem isDeterministicFeasibleRelaxed_def {Ω : Type*} [MeasurableSpace Ω]
    {N nx nu nw np Nx Nu : ℕ} (cs : CovarianceSteeringProblem N nx nu nw np Nx Nu)
    (ens : StochasticSteeringEnsemble Ω N nx nw np)
    (pol : AffineFeedbackPolicy N nx nu) :
    IsDeterministicFeasibleRelaxed cs ens pol =
      ((∀ ix k, stateChanceCon cs.chance (propagateMoments cs ens pol) ix k ≤ 0) ∧
      (∀ iu k, inputChanceCon cs.chance pol (propagateMoments cs ens pol) iu k ≤ 0) ∧
      (propagateMoments cs ens pol).terminalMean = cs.muF ∧
      (propagateMoments cs ens pol).terminalCov ≤ cs.sigmaF) := by rfl

/-- Full-space feasibility predicate for the deterministic moment problem in decision variables
`(pol, pyr)`: `pyr` satisfies the initial and propagation moment equations together with
chance and terminal constraints. -/
def IsFullDeterministicFeasible {Ω : Type*} [MeasurableSpace Ω] {N nx nu nw np Nx Nu : ℕ}
    (cs : CovarianceSteeringProblem N nx nu nw np Nx Nu)
    (ens : StochasticSteeringEnsemble Ω N nx nw np)
    (pol : AffineFeedbackPolicy N nx nu) (pyr : MomentPyramid N nx np) : Prop :=
  pyr.stage 0 = initStageMoments ens cs.mu0 cs.sigma0 ∧
  (∀ k : Fin N, pyr.stage k.succ =
    stepStageMoments cs.dyn ens (pol.gain k) (pol.feedforward k) k (pyr.stage k.castSucc)) ∧
  (∀ ix k, stateChanceCon cs.chance pyr ix k ≤ 0) ∧
  (∀ iu k, inputChanceCon cs.chance pol pyr iu k ≤ 0) ∧
  pyr.terminalMean = cs.muF ∧ pyr.terminalCov = cs.sigmaF

/-- Definitional unfolding of `IsFullDeterministicFeasible`. -/
theorem isFullDeterministicFeasible_def {Ω : Type*} [MeasurableSpace Ω]
    {N nx nu nw np Nx Nu : ℕ} (cs : CovarianceSteeringProblem N nx nu nw np Nx Nu)
    (ens : StochasticSteeringEnsemble Ω N nx nw np)
    (pol : AffineFeedbackPolicy N nx nu) (pyr : MomentPyramid N nx np) :
    IsFullDeterministicFeasible cs ens pol pyr =
      (pyr.stage 0 = initStageMoments ens cs.mu0 cs.sigma0 ∧
      (∀ k : Fin N, pyr.stage k.succ =
        stepStageMoments cs.dyn ens (pol.gain k) (pol.feedforward k) k (pyr.stage k.castSucc)) ∧
      (∀ ix k, stateChanceCon cs.chance pyr ix k ≤ 0) ∧
      (∀ iu k, inputChanceCon cs.chance pol pyr iu k ≤ 0) ∧
      pyr.terminalMean = cs.muF ∧ pyr.terminalCov = cs.sigmaF) := by rfl

/-- Full-space deterministic feasibility is equivalent to `pyr = propagateMoments cs ens pol`
together with reduced-space deterministic feasibility. -/
theorem isFullDeterministicFeasible_iff {Ω : Type*} [MeasurableSpace Ω]
    {N nx nu nw np Nx Nu : ℕ} (cs : CovarianceSteeringProblem N nx nu nw np Nx Nu)
    (ens : StochasticSteeringEnsemble Ω N nx nw np)
    (pol : AffineFeedbackPolicy N nx nu) (pyr : MomentPyramid N nx np) :
    IsFullDeterministicFeasible cs ens pol pyr ↔
      pyr = propagateMoments cs ens pol ∧ IsDeterministicFeasible cs ens pol := by
  constructor
  · rintro ⟨h0, hs, hcx, hcu, htm, htc⟩
    have hst : ∀ t : Fin (N + 1), pyr.stage t = (propagateMoments cs ens pol).stage t :=
      Fin.induction (by simpa using h0) fun k ih ↦ by
        rw [hs k, ih, propagateMoments_stage_succ]
    have hpyr : pyr = propagateMoments cs ens pol :=
      MomentPyramid.ext
        (fun t α ↦ congr_fun (congr_arg StageMoments.mean (hst t)) α)
        (fun t α β ↦ congr_fun (congr_fun (congr_arg StageMoments.stateCov (hst t)) α) β)
        (fun t α β ↦ congr_fun (congr_fun (congr_arg StageMoments.paramCov (hst t)) α) β)
    subst hpyr
    exact ⟨rfl, hcx, hcu, htm, htc⟩
  · rintro ⟨rfl, hcx, hcu, htm, htc⟩
    exact ⟨propagateMoments_stage_zero cs ens pol,
      propagateMoments_stage_succ cs ens pol, hcx, hcu, htm, htc⟩

end Papers.arxiv_2303_10293
