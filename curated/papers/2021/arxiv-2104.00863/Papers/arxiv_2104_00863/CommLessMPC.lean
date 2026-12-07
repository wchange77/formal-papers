module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Derbeko, Shlomi Dolev, "PolyDNN:
   Polynomial Representation of NN for Communication-less SMPC Inference", arXiv:2104.00863,
   https://arxiv.org/abs/2104.00863. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Crypto.Protocols.SecretSharing.Shamir
public import CslibFrontier.Crypto.Protocols.MPC.BGW
public import CslibFrontier.Crypto.Protocols.MPC.Basic
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Additive
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Privacy
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Shamir
public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Linear
public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Product
public import Papers.arxiv_2104_00863.MultiLayer
import CslibFrontier.Languages.Probabilistic.Sharing
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring

/-!
# Sections 5 & 6: Communication-less SMPC for Polynomial & PolyDNN Inference

This module formalizes Sections 5 and 6 (`\label{sec:efficient MPC}`, `main.tex:301-358`) and
the query-extraction remark
of Section 1 (`main.tex:37`) of Philip Derbeko and Shlomi Dolev, *"PolyDNN: Polynomial
Representation of NN for Communication-less SMPC Inference"* (`arXiv:2104.00863`).

It builds directly on `Cslib.Crypto.Protocols.SecretSharing.Shamir`,
`CslibFrontier.Crypto.Protocols.SecretSharing.{AccessStructure,Shamir}`, and
`CslibFrontier.Crypto.Protocols.MPC.{Basic,BGW}`.

## Main definitions

* `Papers.arxiv_2104_00863.BoundedExp`, `polyOfCoeffs`, `coeffsOfPoly`, and `monomialEval`:
  computable finite indexing of multivariate monomials of total degree at most `D` and lossless
  coefficient/polynomial conversion.
* `Papers.arxiv_2104_00863.sharePolyAdditive`, `additiveClearTextProtocol`, and
  `additivePolyAccessScheme`: `(m + 1)`-party additive secret sharing of polynomial coefficients
  and its zero-communication (`sc = []`) MPC evaluation protocol on clear-text inputs
  (`main.tex:40, 323-330`).
* `Papers.arxiv_2104_00863.sharePolyShamir`, `shamirClearTextProtocol`, and
  `shamirPolyAccessScheme`: `k`-party threshold-`t` Shamir secret sharing of polynomial
  coefficients and its zero-communication (`sc = []`) MPC protocol (`main.tex:86, 312-320, 327`).
* `Papers.arxiv_2104_00863.secretInputLocalEval` and `secretInputProtocol`: zero-communication
  (`sc = []`) Shamir/BGW inner-product evaluation when both model coefficients and input monomial
  powers `[x, x^2, ...]` are secret-shared across `k > 2t` servers with a degree-`2t` zero-sharing
  output mask (`main.tex:333-341`).

## Main results

* `Papers.arxiv_2104_00863.sum_eval_sharePolyAdditive`, `eval_sharePolyAdditive_two`,
  `polyNet_additive_correct`, and `additiveShareCoeffs_viewDist_eq_uniform`: exact zero-round
  correctness (`p(x) = p₁(x) + p₂(x)` and general `m + 1` parties), end-to-end PolyDNN evaluation,
  and perfect information-theoretic privacy (uniform views and zero mutual information) against
  any proper coalition (`main.tex:329-330, 351-357`).
* `Papers.arxiv_2104_00863.reconstruct_eval_sharePolyShamir`, `polyNet_shamir_correct`, and
  `shamirShareCoeffs_viewDist_eq_uniform`: exact zero-round threshold reconstruction for any
  authorized coalition `|S| ≥ t + 1` and perfect information-theoretic privacy against any
  coalition of size `≤ t` (`main.tex:312-320, 351-357`).
* `Papers.arxiv_2104_00863.reconstruct_secretInputLocalEval`, `polyNet_secretInput_correct`,
  `secretInput_server_view_uniform`, and `secretInput_output_privacy`: exact zero-round
  reconstruction for secret-shared inputs when `2t < k`, perfect server privacy hiding both the
  model and the input from coalitions of size `≤ t`, and output-vector privacy via degree-`2t`
  zero masking (`main.tex:333-341, 351-354`).
* `Papers.arxiv_2104_00863.univariate_eq_of_eval_eq_on_finset` and
  `mvPolynomial_eq_of_eval_eq_on_grid`: sufficiently many query points uniquely determine the
  underlying polynomial model (`main.tex:37`).
-/

public section

namespace Papers.arxiv_2104_00863

open MvPolynomial
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.Protocols.MPC
open Cslib.Probability

/-! ### Bounded-Degree Multivariate Monomial Indexing -/

section MonomialIndexing

/-- Exponent vectors in `n` variables of total degree at most `D`, carrying a computable
`Fintype` and `DecidableEq` structure. -/
@[ext]
structure BoundedExp (n D : ℕ) where
  /-- Coordinate exponents bounded by `D`. -/
  exp : Fin n → Fin (D + 1)
  /-- Total degree bound `∑ i, exp i ≤ D`. -/
  degree_le : ∑ i : Fin n, (exp i : ℕ) ≤ D
  deriving DecidableEq

/-- Equivalence between `BoundedExp n D` and the corresponding subtype of functions. -/
def BoundedExp.equivSubtype (n D : ℕ) :
    BoundedExp n D ≃ { e : Fin n → Fin (D + 1) // ∑ i : Fin n, (e i : ℕ) ≤ D } where
  toFun b := ⟨b.exp, b.degree_le⟩
  invFun s := ⟨s.1, s.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeBoundedExp (n D : ℕ) : Fintype (BoundedExp n D) :=
  Fintype.ofEquiv _ (BoundedExp.equivSubtype n D).symm

instance instInhabitedBoundedExp (n D : ℕ) : Inhabited (BoundedExp n D) :=
  ⟨⟨fun _ => 0, by simp⟩⟩

/-- Convert a bounded exponent vector to a `Finsupp` exponent `Fin n →₀ ℕ`. -/
noncomputable def BoundedExp.toFinsupp {n D : ℕ} (e : BoundedExp n D) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (e.exp i : ℕ)

/-- Coordinate evaluation of `BoundedExp.toFinsupp`. -/
@[simp]
theorem BoundedExp.toFinsupp_apply {n D : ℕ} (e : BoundedExp n D) (i : Fin n) :
    e.toFinsupp i = (e.exp i : ℕ) := by
  simp [BoundedExp.toFinsupp]

/-- `BoundedExp.toFinsupp` is injective. -/
theorem BoundedExp.toFinsupp_injective (n D : ℕ) :
    Function.Injective (BoundedExp.toFinsupp (n := n) (D := D)) := by
  intro e₁ e₂ h
  ext i
  have hi := congrFun (congrArg DFunLike.coe h) i
  simpa only [BoundedExp.toFinsupp_apply] using hi

/-- The total degree of `e.toFinsupp` is at most `D`. -/
theorem BoundedExp.toFinsupp_sum_le {n D : ℕ} (e : BoundedExp n D) :
    e.toFinsupp.sum (fun _ k => k) ≤ D := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  exact e.degree_le

/-- Evaluate the monomial `X^e` at an input vector `x : Fin n → R`. -/
def monomialEval {R : Type*} [CommSemiring R] {n D : ℕ} (x : Fin n → R) (e : BoundedExp n D) : R :=
  ∏ i : Fin n, x i ^ (e.exp i : ℕ)

/-- Reassemble a multivariate polynomial of total degree `≤ D` from its finite coefficient vector
`c : BoundedExp n D → R`. -/
noncomputable def polyOfCoeffs {R : Type*} [CommSemiring R] {n D : ℕ}
    (c : BoundedExp n D → R) : MvPolynomial (Fin n) R :=
  ∑ e : BoundedExp n D, MvPolynomial.monomial e.toFinsupp (c e)

/-- Extract the bounded-degree coefficient vector of a multivariate polynomial `P`. -/
noncomputable def coeffsOfPoly {R : Type*} [CommSemiring R] {n : ℕ} (D : ℕ)
    (P : MvPolynomial (Fin n) R) : BoundedExp n D → R :=
  fun e => P.coeff e.toFinsupp

/-- Evaluating `polyOfCoeffs c` at `x` equals the dot product `∑ e, c e * monomialEval x e`. -/
theorem eval_polyOfCoeffs {R : Type*} [CommSemiring R] {n D : ℕ}
    (c : BoundedExp n D → R) (x : Fin n → R) :
    MvPolynomial.eval x (polyOfCoeffs c) = ∑ e : BoundedExp n D, c e * monomialEval x e := by
  rw [polyOfCoeffs, map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [eval_monomial, monomialEval]
  congr 1
  simpa only [BoundedExp.toFinsupp_apply] using
    Finsupp.prod_fintype e.toFinsupp (fun i k => x i ^ k) (fun _ => pow_zero _)

/-- Any multivariate polynomial of total degree at most `D` is reconstructed losslessly from
`coeffsOfPoly D P`. -/
theorem polyOfCoeffs_coeffsOfPoly {R : Type*} [CommSemiring R] {n D : ℕ}
    {P : MvPolynomial (Fin n) R} (hdeg : P.totalDegree ≤ D) :
    polyOfCoeffs (coeffsOfPoly D P) = P := by
  ext α
  rw [polyOfCoeffs, coeff_sum]
  by_cases hα : α.sum (fun _ k => k) ≤ D
  · have hsum_eq : ∑ i : Fin n, α i ≤ D := by
      rwa [Finsupp.sum_fintype α (fun _ k => k) (fun _ => rfl)] at hα
    have hi_lt : ∀ i : Fin n, α i < D + 1 := fun i => by
      have hle : α i ≤ ∑ j : Fin n, α j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    let e₀ : BoundedExp n D := ⟨fun i => ⟨α i, hi_lt i⟩, hsum_eq⟩
    have he₀ : e₀.toFinsupp = α := by
      ext i; simp [e₀]
    rw [Finset.sum_eq_single e₀]
    · simp [coeff_monomial, he₀, coeffsOfPoly]
    · intro e _ hne
      rw [coeff_monomial, ite_eq_right_iff]
      intro heq
      exact absurd (BoundedExp.toFinsupp_injective n D (heq.trans he₀.symm)) hne
    · intro hmem
      exact absurd (Finset.mem_univ e₀) hmem
  · push Not at hα
    have hP0 : P.coeff α = 0 :=
      coeff_eq_zero_of_totalDegree_lt (lt_of_le_of_lt hdeg hα)
    rw [hP0]
    refine Finset.sum_eq_zero fun e _ => ?_
    rw [coeff_monomial, ite_eq_right_iff]
    intro heq
    have hle := e.toFinsupp_sum_le
    rw [heq] at hle
    omega

end MonomialIndexing

/-! ### Part A: Additive-Sharing Communication-less MPC on Clear-Text Inputs (`main.tex:323-330`) -/

section AdditiveMPC

variable {R : Type*} [CommRing R] {n D m : ℕ}

/-- Party `j`'s additive share of every polynomial coefficient (`main.tex:40, 329-330`),
delegating each coordinate to `Cslib.Crypto.Protocols.SecretSharing.additiveShare`. -/
def shareCoeffsAdditive (r : BoundedExp n D → Fin m → R) (c : BoundedExp n D → R)
    (j : Fin (m + 1)) : BoundedExp n D → R :=
  fun e => additiveShare (r e) (c e) j

/-- Party `j`'s local share polynomial `p_j(x)` under additive secret sharing of coefficients
(`main.tex:329-330`). -/
noncomputable def sharePolyAdditive (r : BoundedExp n D → Fin m → R) (c : BoundedExp n D → R)
    (j : Fin (m + 1)) : MvPolynomial (Fin n) R :=
  polyOfCoeffs (shareCoeffsAdditive r c j)

/-- **Clear-Text Additive Correctness (`main.tex:329-330, 351-352`)**: summing all `m + 1`
parties' local polynomial evaluations recovers `eval x (polyOfCoeffs c)` with zero communication
rounds. -/
theorem sum_eval_sharePolyAdditive (r : BoundedExp n D → Fin m → R) (c : BoundedExp n D → R)
    (x : Fin n → R) :
    ∑ j : Fin (m + 1), MvPolynomial.eval x (sharePolyAdditive r c j) =
      MvPolynomial.eval x (polyOfCoeffs c) := by
  simp only [sharePolyAdditive, eval_polyOfCoeffs]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Finset.sum_mul]
  congr 1
  exact Cslib.ProbComp.sum_completeShares (m + 1) (c e) (r e)

/-- **Two-Party Formula (`main.tex:330`)**: `p(x) = p₁(x) + p₂(x)` for 2-party additive shares. -/
theorem eval_sharePolyAdditive_two (r : BoundedExp n D → Fin 1 → R) (c : BoundedExp n D → R)
    (x : Fin n → R) :
    MvPolynomial.eval x (polyOfCoeffs c) =
      MvPolynomial.eval x (sharePolyAdditive r c 0) +
        MvPolynomial.eval x (sharePolyAdditive r c 1) := by
  rw [← sum_eval_sharePolyAdditive r c x, Fin.sum_univ_two]

/-- **End-to-End PolyDNN Communication-less Additive Correctness (`main.tex:351-357`)**:
for any `PolyNet` of depth `L` whose activations have degree at most `d`, additively sharing the
expanded polynomial `net.polyRealize o` of degree `≤ d ^ L` lets `m + 1` servers locally evaluate
their share polynomials on clear-text `x` with zero inter-server communication so their sum equals
`net.eval x o`. -/
theorem polyNet_additive_correct {L d : ℕ} {width : Fin (L + 1) → ℕ} (net : PolyNet R width)
    (hdeg : ∀ k : Fin L, ∀ o : Fin (width k.succ), (net.act k o).natDegree ≤ d)
    (o : Fin (width (Fin.last L)))
    (r : BoundedExp (width 0) (d ^ L) → Fin m → R) (x : Fin (width 0) → R) :
    ∑ j : Fin (m + 1),
        MvPolynomial.eval x
          (sharePolyAdditive r (coeffsOfPoly (d ^ L) (net.polyRealize o)) j) =
      net.eval x o := by
  rw [sum_eval_sharePolyAdditive,
    polyOfCoeffs_coeffsOfPoly (net.totalDegree_polyRealize_le_pow hdeg o),
    net.eval_polyRealize]

end AdditiveMPC

section AdditiveMPCProtocol

/-- Explicit zero-communication (`sc = []`, 0 rounds) `Cslib.Crypto.Protocols.MPC.Protocol` for
additive clear-text polynomial evaluation across `m + 1` parties (`main.tex:327-330`). -/
noncomputable def additiveClearTextProtocol (n D m : ℕ) (R : Type) [CommRing R] (x : Fin n → R) :
    Protocol (m + 1) noOracleSpec []
      (fun _ => BoundedExp n D → R) (fun _ => Unit) (fun _ => R) where
  sampleCoins _ := pure ()
  steps := Steps.done fun _ st => MvPolynomial.eval x (polyOfCoeffs st.1)

/-- `additiveClearTextProtocol` executes in literally `0` inter-party communication rounds
(`sc = []`), and summing the resulting outputs equals `eval x (polyOfCoeffs c)`. -/
theorem additiveClearTextProtocol_output_sum {n D m : ℕ} {R : Type} [CommRing R]
    (x : Fin n → R) (r : BoundedExp n D → Fin m → R) (c : BoundedExp n D → R)
    {res : ((i : Fin (m + 1)) →
        PartyView (fun _ => BoundedExp n D → R) (fun _ => Unit)
          ([] : Schedule (m + 1) noOracleSpec) i) × (Fin (m + 1) → R)}
    (hres : res ∈ ((additiveClearTextProtocol n D m R x).evalWith noOracleWorld
        (shareCoeffsAdditive r c)).support) :
    ∑ j : Fin (m + 1), res.2 j = MvPolynomial.eval x (polyOfCoeffs c) := by
  simp only [Protocol.evalWith_eq, additiveClearTextProtocol, Steps.evalWith_done,
    PMF.mem_support_bind_iff, PMF.mem_support_map_iff, PMF.support_pure,
    Set.mem_singleton_iff] at hres
  rcases hres with ⟨_, _, _, _, rfl⟩
  exact sum_eval_sharePolyAdditive r c x

/-- **Perfect Information-Theoretic Privacy of Additive Polynomial Sharing (`main.tex:45, 313`)**:
over any finite commutative ring `R`, under independent uniform additive pads for each monomial,
any proper coalition `I ≠ Finset.univ` observes a uniform joint distribution of share polynomials
on `I → BoundedExp n D → R`, completely independent of the secret model `c`. -/
theorem additiveShareCoeffs_viewDist_eq_uniform {R : Type*} [CommRing R] [Fintype R]
    {n D m : ℕ} (I : Finset (Fin (m + 1))) (hI : I ≠ Finset.univ) (c : BoundedExp n D → R) :
    (PMF.uniformOfFintype (BoundedExp n D → Fin m → R)).map
        (fun r (i : I) e => shareCoeffsAdditive r c i.1 e) =
      PMF.uniformOfFintype (I → BoundedExp n D → R) := by
  have hpi :
      (PMF.uniformOfFintype (BoundedExp n D → Fin m → R)).map
          (fun r e (i : I) => shareCoeffsAdditive r c i.1 e) =
        PMF.uniformOfFintype (BoundedExp n D → I → R) := by
    simp only [shareCoeffsAdditive]
    rw [← PMF.pi_uniformOfFintype,
      ← PMF.pi_map _ (fun e r_e (i : I) => additiveShare r_e (c e) i.1)]
    have hcoord : ∀ e : BoundedExp n D,
        (PMF.uniformOfFintype (Fin m → R)).map (fun r_e (i : I) => additiveShare r_e (c e) i.1) =
          PMF.uniformOfFintype (I → R) := fun e =>
      Cslib.ProbComp.uniformOfFintype_map_restrict_completeShares I hI (c e)
    simp only [hcoord, PMF.pi_uniformOfFintype]
  exact (PMF.map_comp _ _ _).symm.trans
    ((congrArg _ hpi).trans
      (PMF.uniformOfFintype_map_equiv (Equiv.piComm fun (_ : BoundedExp n D) (_ : I) => R)))

/-- Full `Cslib.Crypto.Protocols.SecretSharing.AccessScheme` instance for
`(m + 1)`-out-of-`(m + 1)` uniform additive sharing of a bounded-degree polynomial coefficient
vector over a finite ring `R`. -/
noncomputable def additivePolyAccessScheme (n D m : ℕ) (R : Type*) [CommRing R] [Fintype R] :
    AccessScheme (BoundedExp n D → R) (BoundedExp n D → Fin m → R)
      (Fin (m + 1)) (fun _ => BoundedExp n D → R) where
  access := additiveAccessStructure m
  sources := SourceClass.singleton (PMF.uniformOfFintype (BoundedExp n D → Fin m → R))
  share := shareCoeffsAdditive
  reconstruct s v e := additiveReconstruct s (fun j => v j e)
  correct r c _ hs := by
    funext e
    exact additiveReconstruct_share (r e) (c e) hs
  view_indist P hP s hs c₀ c₁ := by
    have hPu : P = PMF.uniformOfFintype (BoundedExp n D → Fin m → R) := Set.mem_singleton_iff.mp hP
    subst hPu
    have hne : s ≠ Finset.univ := mt (additiveAccessStructure_authorized_iff m s).mpr hs
    change (PMF.uniformOfFintype (BoundedExp n D → Fin m → R)).map
        (fun r (i : s) => shareCoeffsAdditive r c₀ i.1) =
      (PMF.uniformOfFintype (BoundedExp n D → Fin m → R)).map
        (fun r (i : s) => shareCoeffsAdditive r c₁ i.1)
    rw [additiveShareCoeffs_viewDist_eq_uniform s hne c₀,
      additiveShareCoeffs_viewDist_eq_uniform s hne c₁]

/-- Vanishing mutual information for any proper coalition under uniform additive sharing of the
PolyDNN polynomial coefficients (`main.tex:45, 313`). -/
theorem additivePolyAccessScheme_mutualInfo_eq_zero {R : Type*} [CommRing R] [Fintype R]
    {n D m : ℕ} {s : Finset (Fin (m + 1))} (hs : ¬ (additiveAccessStructure m).authorized s)
    (secretDist : PMF (BoundedExp n D → R)) :
    PMF.mutualInfo (jointSecretView (PMF.uniformOfFintype (BoundedExp n D → Fin m → R))
      (additivePolyAccessScheme n D m R).share s secretDist) = 0 :=
  (additivePolyAccessScheme n D m R).mutualInfo_view_eq_zero (Set.mem_singleton _) hs secretDist

end AdditiveMPCProtocol

/-! ### Part B: Shamir-Sharing Communication-less MPC on Clear-Text Inputs (`main.tex:312-327`) -/

section ShamirMPC

variable {F Party : Type*} [Field F] [Fintype Party] {n D : ℕ}

/-- Party `i`'s Shamir share of every polynomial coefficient (`main.tex:312-320`). -/
noncomputable def shareCoeffsShamir (params : Shamir.Params F Party)
    (r : BoundedExp n D → Shamir.Randomness params) (c : BoundedExp n D → F)
    (i : Party) : BoundedExp n D → F :=
  fun e => Shamir.share params (r e) (c e) i

/-- Party `i`'s local share polynomial `p_i(x)` under Shamir secret sharing of coefficients. -/
noncomputable def sharePolyShamir (params : Shamir.Params F Party)
    (r : BoundedExp n D → Shamir.Randomness params) (c : BoundedExp n D → F)
    (i : Party) : MvPolynomial (Fin n) F :=
  polyOfCoeffs (shareCoeffsShamir params r c i)

/-- **Threshold Clear-Text Shamir Correctness (`main.tex:86, 312-320, 327`)**: for any number of
parties `Party`, any threshold `params.threshold < Fintype.card Party`, and any authorized subset
`S` (`params.threshold + 1 ≤ S.card`), reconstructing the local evaluations
`eval x (sharePolyShamir params r c i)` recovers `eval x (polyOfCoeffs c)` with zero
inter-server communication. -/
theorem reconstruct_eval_sharePolyShamir (params : Shamir.Params F Party)
    (r : BoundedExp n D → Shamir.Randomness params) (c : BoundedExp n D → F)
    (x : Fin n → F) {S : Finset Party} (hS : Shamir.authorized params S) :
    Shamir.reconstruct params S
        (fun i : S => MvPolynomial.eval x (sharePolyShamir params r c i.1)) =
      MvPolynomial.eval x (polyOfCoeffs c) := by
  have hfun :
      (fun i : S => MvPolynomial.eval x (sharePolyShamir params r c i.1)) =
        ∑ e : BoundedExp n D,
          (monomialEval x e) • (fun i : S => Shamir.share params (r e) (c e) i.1) := by
    funext i
    rw [sharePolyShamir, eval_polyOfCoeffs, Finset.sum_apply]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp [shareCoeffsShamir, mul_comm]
  rw [hfun, Shamir.reconstruct_sum, eval_polyOfCoeffs]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Shamir.reconstruct_smul, Shamir.reconstruct_share_eq_secret params (r e) (c e) hS, mul_comm]

/-- **End-to-End PolyDNN Communication-less Shamir Correctness (`main.tex:312-320, 351-357`)**:
for any `PolyNet` over a field `F` with activation degrees at most `d`, any authorized coalition
`S` reconstructs `net.eval x o` from the servers' 0-round local evaluations. -/
theorem polyNet_shamir_correct {L d : ℕ} {width : Fin (L + 1) → ℕ}
    (params : Shamir.Params F Party) (net : PolyNet F width)
    (hdeg : ∀ k : Fin L, ∀ o : Fin (width k.succ), (net.act k o).natDegree ≤ d)
    (o : Fin (width (Fin.last L)))
    (r : BoundedExp (width 0) (d ^ L) → Shamir.Randomness params) (x : Fin (width 0) → F)
    {S : Finset Party} (hS : Shamir.authorized params S) :
    Shamir.reconstruct params S
        (fun i : S =>
          MvPolynomial.eval x
            (sharePolyShamir params r (coeffsOfPoly (d ^ L) (net.polyRealize o)) i.1)) =
      net.eval x o := by
  rw [reconstruct_eval_sharePolyShamir params r _ x hS,
    polyOfCoeffs_coeffsOfPoly (net.totalDegree_polyRealize_le_pow hdeg o),
    net.eval_polyRealize]

end ShamirMPC

section ShamirMPCProtocol

/-- Explicit zero-communication (`sc = []`, 0 rounds) `Cslib.Crypto.Protocols.MPC.Protocol` for
`k`-party Shamir clear-text polynomial evaluation (`main.tex:312-327`). -/
noncomputable def shamirClearTextProtocol (n D k : ℕ) (F : Type) [Field F] (x : Fin n → F) :
    Protocol k noOracleSpec []
      (fun _ => BoundedExp n D → F) (fun _ => Unit) (fun _ => F) where
  sampleCoins _ := pure ()
  steps := Steps.done fun _ st => MvPolynomial.eval x (polyOfCoeffs st.1)

/-- `shamirClearTextProtocol` executes in `0` inter-party rounds (`sc = []`), and Shamir
reconstruction over any authorized coalition `S` recovers `eval x (polyOfCoeffs c)`. -/
theorem shamirClearTextProtocol_reconstruct {n D k : ℕ} {F : Type} [Field F]
    (params : Shamir.Params F (Fin k)) (x : Fin n → F)
    (r : BoundedExp n D → Shamir.Randomness params) (c : BoundedExp n D → F)
    {S : Finset (Fin k)} (hS : Shamir.authorized params S)
    {res : ((i : Fin k) →
        PartyView (fun _ => BoundedExp n D → F) (fun _ => Unit)
          ([] : Schedule k noOracleSpec) i) × (Fin k → F)}
    (hres : res ∈ ((shamirClearTextProtocol n D k F x).evalWith noOracleWorld
        (shareCoeffsShamir params r c)).support) :
    Shamir.reconstruct params S (fun i : S => res.2 i.1) =
      MvPolynomial.eval x (polyOfCoeffs c) := by
  simp only [Protocol.evalWith_eq, shamirClearTextProtocol, Steps.evalWith_done,
    PMF.mem_support_bind_iff, PMF.mem_support_map_iff, PMF.support_pure,
    Set.mem_singleton_iff] at hres
  rcases hres with ⟨_, _, _, _, rfl⟩
  exact reconstruct_eval_sharePolyShamir params r c x hS

end ShamirMPCProtocol

section ShamirMPCPrivacy

variable {F Party : Type*} [Field F] [Fintype Party] {n D : ℕ}

/-- **Perfect Information-Theoretic Privacy of Shamir Polynomial Sharing (`main.tex:313, 318`)**:
over any finite field `F`, directly invoking
`Cslib.Crypto.Protocols.SecretSharing.Shamir.uniformOfFintype_map_restrict_share_pi`, any
coalition `I` of at most `params.threshold` servers sees a uniform distribution on
`I → BoundedExp n D → F`, independent of the secret polynomial `c`. -/
theorem shamirShareCoeffs_viewDist_eq_uniform [Fintype F] [DecidableEq Party]
    (params : Shamir.Params F Party) (I : Finset Party) (hI : I.card ≤ params.threshold)
    (c : BoundedExp n D → F) :
    (PMF.uniformOfFintype (BoundedExp n D → Shamir.Randomness params)).map
        (fun r (i : I) e => shareCoeffsShamir params r c i.1 e) =
      PMF.uniformOfFintype (I → BoundedExp n D → F) :=
  Shamir.uniformOfFintype_map_restrict_share_pi params I hI c

/-- Full `Cslib.Crypto.Protocols.SecretSharing.AccessScheme` instance for threshold Shamir sharing
of a bounded-degree polynomial coefficient vector over a finite field `F`. -/
noncomputable def shamirPolyAccessScheme (n D : ℕ) [Fintype F] [DecidableEq Party]
    (params : Shamir.Params F Party) :
    AccessScheme (BoundedExp n D → F) (BoundedExp n D → Shamir.Randomness params)
      Party (fun _ => BoundedExp n D → F) where
  access := shamirAccessStructure params
  sources := SourceClass.singleton
    (PMF.uniformOfFintype (BoundedExp n D → Shamir.Randomness params))
  share := shareCoeffsShamir params
  reconstruct s v e := Shamir.reconstruct params s (fun i => v i e)
  correct r c _ hs := by
    funext e
    exact Shamir.reconstruct_share_eq_secret params (r e) (c e) hs
  view_indist P hP s hs c₀ c₁ := by
    have hPu : P = PMF.uniformOfFintype (BoundedExp n D → Shamir.Randomness params) :=
      Set.mem_singleton_iff.mp hP
    subst hPu
    have hcard : s.card ≤ params.threshold := Nat.lt_succ_iff.mp (not_le.mp hs)
    change (PMF.uniformOfFintype (BoundedExp n D → Shamir.Randomness params)).map
        (fun r (i : s) => shareCoeffsShamir params r c₀ i.1) =
      (PMF.uniformOfFintype (BoundedExp n D → Shamir.Randomness params)).map
        (fun r (i : s) => shareCoeffsShamir params r c₁ i.1)
    rw [shamirShareCoeffs_viewDist_eq_uniform params s hcard c₀,
      shamirShareCoeffs_viewDist_eq_uniform params s hcard c₁]

/-- Vanishing mutual information for any coalition of size at most `params.threshold` under
uniform Shamir sharing of the PolyDNN polynomial coefficients (`main.tex:313, 318`). -/
theorem shamirPolyAccessScheme_mutualInfo_eq_zero [Fintype F] [DecidableEq Party]
    (params : Shamir.Params F Party) {s : Finset Party}
    (hs : ¬ (shamirAccessStructure params).authorized s)
    (secretDist : PMF (BoundedExp n D → F)) :
    PMF.mutualInfo
      (jointSecretView (PMF.uniformOfFintype (BoundedExp n D → Shamir.Randomness params))
        (shamirPolyAccessScheme n D params).share s secretDist) = 0 :=
  (shamirPolyAccessScheme n D params).mutualInfo_view_eq_zero (Set.mem_singleton _) hs secretDist

end ShamirMPCPrivacy

/-! ### Part C: Secret-Shared Inputs via Pre-Shared Monomial Powers (`main.tex:333-341`) -/

section SecretSharedInputs

variable {F Party : Type*} [Field F] [Fintype Party] {n D : ℕ}

/-- Local zero-communication (`sc = []`) server computation when **both** the polynomial
coefficients `c` and the input monomial powers `monomialEval x` (`[x, x^2, ..., x^k]`,
`main.tex:336`) are degree-`t` Shamir secret-shared, combined with a pre-shared degree-`2t`
zero-sharing mask `r_z` (extending `Cslib.Crypto.Protocols.MPC.BGW.bgwMulStep` to inner products).
-/
noncomputable def secretInputLocalEval (params : Shamir.Params F Party)
    (r_c : BoundedExp n D → Shamir.Randomness params) (c : BoundedExp n D → F)
    (r_x : BoundedExp n D → Shamir.Randomness params) (x : Fin n → F)
    (r_z : Fin (2 * params.threshold) → F) (i : Party) : F :=
  (∑ e : BoundedExp n D,
    Shamir.share params (r_c e) (c e) i *
      Shamir.share params (r_x e) (monomialEval x e) i) +
    (Shamir.Polynomial.sharingPolynomial 0
      (Shamir.Polynomial.tailPolynomial (2 * params.threshold) r_z)).eval (params.point i)

/-- Combined degree-`< 2t` tail vector of the unmasked inner product of Shamir-shared coefficients
and Shamir-shared input monomial powers. -/
noncomputable def secretInputBaseTail (params : Shamir.Params F Party)
    (r_c : BoundedExp n D → Shamir.Randomness params) (c : BoundedExp n D → F)
    (r_x : BoundedExp n D → Shamir.Randomness params) (x : Fin n → F) :
    Fin (2 * params.threshold) → F :=
  ∑ e : BoundedExp n D,
    Shamir.mulTailCoeffs (c e) (r_c e) (monomialEval x e) (r_x e)

/-- `secretInputLocalEval` evaluates the degree-`≤ 2t` Shamir sharing polynomial of
`MvPolynomial.eval x (polyOfCoeffs c)` with tail `secretInputBaseTail + r_z`. -/
theorem secretInputLocalEval_eq_eval_sharingPolynomial (params : Shamir.Params F Party)
    (r_c : BoundedExp n D → Shamir.Randomness params) (c : BoundedExp n D → F)
    (r_x : BoundedExp n D → Shamir.Randomness params) (x : Fin n → F)
    (r_z : Fin (2 * params.threshold) → F) (i : Party) :
    secretInputLocalEval params r_c c r_x x r_z i =
      (Shamir.Polynomial.sharingPolynomial (MvPolynomial.eval x (polyOfCoeffs c))
        (Shamir.Polynomial.tailPolynomial (2 * params.threshold)
          (secretInputBaseTail params r_c c r_x x + r_z))).eval (params.point i) := by
  rw [secretInputLocalEval, secretInputBaseTail, eval_polyOfCoeffs]
  have hprod : ∀ e : BoundedExp n D,
      Shamir.share params (r_c e) (c e) i *
          Shamir.share params (r_x e) (monomialEval x e) i =
        (Shamir.Polynomial.sharingPolynomial (c e * monomialEval x e)
          (Shamir.Polynomial.tailPolynomial (2 * params.threshold)
            (Shamir.mulTailCoeffs (c e) (r_c e) (monomialEval x e) (r_x e)))).eval
          (params.point i) := fun e =>
    (Shamir.eval_sharingPolynomial_mul params (r_c e) (r_x e) (c e) (monomialEval x e) i).symm
  simp_rw [hprod]
  have hsum_eval :
      (∑ e : BoundedExp n D,
        (Shamir.Polynomial.sharingPolynomial (c e * monomialEval x e)
          (Shamir.Polynomial.tailPolynomial (2 * params.threshold)
            (Shamir.mulTailCoeffs (c e) (r_c e) (monomialEval x e) (r_x e)))).eval
          (params.point i)) =
        (∑ e : BoundedExp n D,
          Shamir.Polynomial.sharingPolynomial (c e * monomialEval x e)
            (Shamir.Polynomial.tailPolynomial (2 * params.threshold)
              (Shamir.mulTailCoeffs (c e) (r_c e) (monomialEval x e) (r_x e)))).eval
          (params.point i) :=
    (map_sum (Polynomial.evalRingHom (params.point i)) _ _).symm
  rw [hsum_eval,
    ← Shamir.Polynomial.sharingPolynomial_sum,
    ← Shamir.Polynomial.tailPolynomial_sum,
    ← Polynomial.eval_add,
    ← Shamir.Polynomial.sharingPolynomial_add,
    add_zero,
    ← Shamir.Polynomial.tailPolynomial_add]

/-- **Communication-less Secret-Shared Input Correctness (`main.tex:333-338`)**: under an honest
majority `2 * params.threshold < Fintype.card Party` (`t < k / 2`), Lagrange reconstruction across
the servers' zero-round local outputs `secretInputLocalEval` recovers
`MvPolynomial.eval x (polyOfCoeffs c)` exactly. -/
theorem reconstruct_secretInputLocalEval (params : Shamir.Params F Party)
    (h2t : 2 * params.threshold < Fintype.card Party)
    (r_c : BoundedExp n D → Shamir.Randomness params) (c : BoundedExp n D → F)
    (r_x : BoundedExp n D → Shamir.Randomness params) (x : Fin n → F)
    (r_z : Fin (2 * params.threshold) → F) :
    Shamir.Polynomial.reconstruct params.point
        (secretInputLocalEval params r_c c r_x x r_z) =
      MvPolynomial.eval x (polyOfCoeffs c) := by
  have hcongr :
      secretInputLocalEval params r_c c r_x x r_z =
        fun i =>
          (Shamir.Polynomial.sharingPolynomial (MvPolynomial.eval x (polyOfCoeffs c))
            (Shamir.Polynomial.tailPolynomial (2 * params.threshold)
              (secretInputBaseTail params r_c c r_x x + r_z))).eval (params.point i) :=
    funext (secretInputLocalEval_eq_eval_sharingPolynomial params r_c c r_x x r_z)
  rw [hcongr]
  refine Shamir.Polynomial.reconstruct_sharingPolynomial_eq_secret params.point_injective ?_
  refine lt_of_lt_of_le
    (Shamir.Polynomial.degree_sharingPolynomial_tailPolynomial_lt_succ
      (MvPolynomial.eval x (polyOfCoeffs c)) (2 * params.threshold)
      (secretInputBaseTail params r_c c r_x x + r_z)) ?_
  exact_mod_cast Nat.succ_le_of_lt h2t

/-- **End-to-End PolyDNN Secret-Shared Input Correctness (`main.tex:333-341, 351-357`)**:
when `2 * params.threshold < Fintype.card Party`, both the PolyDNN weights and the query input
powers can be secret-shared and evaluated with zero inter-server rounds to recover `net.eval x o`.
-/
theorem polyNet_secretInput_correct {L d : ℕ} {width : Fin (L + 1) → ℕ}
    (params : Shamir.Params F Party) (h2t : 2 * params.threshold < Fintype.card Party)
    (net : PolyNet F width)
    (hdeg : ∀ k : Fin L, ∀ o : Fin (width k.succ), (net.act k o).natDegree ≤ d)
    (o : Fin (width (Fin.last L)))
    (r_c r_x : BoundedExp (width 0) (d ^ L) → Shamir.Randomness params)
    (x : Fin (width 0) → F) (r_z : Fin (2 * params.threshold) → F) :
    Shamir.Polynomial.reconstruct params.point
        (secretInputLocalEval params r_c (coeffsOfPoly (d ^ L) (net.polyRealize o)) r_x x r_z) =
      net.eval x o := by
  rw [reconstruct_secretInputLocalEval params h2t,
    polyOfCoeffs_coeffsOfPoly (net.totalDegree_polyRealize_le_pow hdeg o),
    net.eval_polyRealize]

end SecretSharedInputs

section SecretSharedInputsProtocol

/-- Explicit zero-communication (`sc = []`, 0 rounds) `Cslib.Crypto.Protocols.MPC.Protocol` for
secret-shared model and secret-shared input monomial powers (`main.tex:333-338`). -/
noncomputable def secretInputProtocol (n D k : ℕ) (F : Type) [Field F] :
    Protocol k noOracleSpec []
      (fun _ => (BoundedExp n D → F) × (BoundedExp n D → F) × F) (fun _ => Unit) (fun _ => F) where
  sampleCoins _ := pure ()
  steps := Steps.done fun _ st =>
    (∑ e : BoundedExp n D, st.1.1 e * st.1.2.1 e) + st.1.2.2

end SecretSharedInputsProtocol

section SecretSharedInputsPrivacy

variable {F Party : Type*} [Field F] [Fintype Party] {n D : ℕ}

private theorem uniformOfFintype_prod_eq_bind {α β : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] :
    PMF.uniformOfFintype (α × β) =
      (PMF.uniformOfFintype α).bind fun a => (PMF.uniformOfFintype β).map fun b => (a, b) := by
  classical
  ext ⟨a, b⟩
  simp only [PMF.uniformOfFintype_apply, PMF.bind_apply, PMF.map_apply, tsum_fintype,
    Fintype.card_prod, Nat.cast_mul]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp [ENNReal.mul_inv]
    · intro b' _ hb'; simp [hb'.symm]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  · intro a' _ ha'
    have h0 : (∑ b' : β, if (a, b) = (a', b') then ((Fintype.card β : ENNReal))⁻¹ else 0) = 0 :=
      Finset.sum_eq_zero fun b' _ =>
        ite_eq_right_iff.mpr fun heq => absurd (congrArg Prod.fst heq).symm ha'
    rw [h0, mul_zero]
  · intro ha; exact absurd (Finset.mem_univ a) ha

/-- **Perfect Server-Side Privacy for Both Model & Input (`main.tex:313, 335-338`)**:
under independent uniform degree-`t` Shamir sharings of `c` and `monomialEval x`, any coalition
`I` of at most `params.threshold` servers receives a uniform joint view completely independent of
both the secret polynomial `c` and the secret input `x`. -/
theorem secretInput_server_view_uniform [Fintype F] [DecidableEq Party]
    (params : Shamir.Params F Party) (I : Finset Party) (hI : I.card ≤ params.threshold)
    (c : BoundedExp n D → F) (x : Fin n → F) :
    (PMF.uniformOfFintype
        ((BoundedExp n D → Shamir.Randomness params) ×
          (BoundedExp n D → Shamir.Randomness params))).map
        (fun r =>
          (fun (i : I) e => Shamir.share params (r.1 e) (c e) i.1,
           fun (i : I) e => Shamir.share params (r.2 e) (monomialEval x e) i.1)) =
      PMF.uniformOfFintype ((I → BoundedExp n D → F) × (I → BoundedExp n D → F)) := by
  have h1 := Shamir.uniformOfFintype_map_restrict_share_pi params I hI c
  have h2 := Shamir.uniformOfFintype_map_restrict_share_pi params I hI (monomialEval (D := D) x)
  rw [uniformOfFintype_prod_eq_bind, PMF.map_bind]
  have hstep :
      ((PMF.uniformOfFintype (BoundedExp n D → Shamir.Randomness params)).bind fun r₁ =>
          ((PMF.uniformOfFintype (BoundedExp n D → Shamir.Randomness params)).map
              fun r₂ => (r₁, r₂)).map
            fun r =>
              (fun (i : I) e => Shamir.share params (r.1 e) (c e) i.1,
               fun (i : I) e => Shamir.share params (r.2 e) (monomialEval x e) i.1)) =
        ((PMF.uniformOfFintype (BoundedExp n D → Shamir.Randomness params)).map
            fun r₁ (i : I) e => Shamir.share params (r₁ e) (c e) i.1).bind fun v₁ =>
          ((PMF.uniformOfFintype (BoundedExp n D → Shamir.Randomness params)).map
            fun r₂ (i : I) e => Shamir.share params (r₂ e) (monomialEval x e) i.1).map fun v₂ =>
              (v₁, v₂) := by
    rw [PMF.bind_map]
    congr 1
    funext r₁
    dsimp only [Function.comp_def]
    rw [PMF.map_comp, PMF.map_comp]
    rfl
  rw [hstep, h1, h2, ← uniformOfFintype_prod_eq_bind]

/-- **Output-Collector Privacy via Degree-`2t` Zero Masking (`main.tex:319, 337-338`)**:
with a uniform degree-`2t` zero-sharing mask `r_z`, the entire vector of server outputs
`secretInputLocalEval` has the exact same distribution as a fresh uniform degree-`2t` Shamir
sharing of the scalar output `eval x (polyOfCoeffs c)` — revealing nothing beyond the output value.
-/
theorem secretInput_output_privacy [Fintype F] (params : Shamir.Params F Party)
    (r_c : BoundedExp n D → Shamir.Randomness params) (c : BoundedExp n D → F)
    (r_x : BoundedExp n D → Shamir.Randomness params) (x : Fin n → F) :
    (PMF.uniformOfFintype (Fin (2 * params.threshold) → F)).map
        (fun r_z => secretInputLocalEval params r_c c r_x x r_z) =
      (PMF.uniformOfFintype (Fin (2 * params.threshold) → F)).map
        (fun r_z i =>
          (Shamir.Polynomial.sharingPolynomial (MvPolynomial.eval x (polyOfCoeffs c))
            (Shamir.Polynomial.tailPolynomial (2 * params.threshold) r_z)).eval
            (params.point i)) := by
  have hfun :
      (fun r_z => secretInputLocalEval params r_c c r_x x r_z) =
        (fun r_z i =>
          (Shamir.Polynomial.sharingPolynomial (MvPolynomial.eval x (polyOfCoeffs c))
            (Shamir.Polynomial.tailPolynomial (2 * params.threshold) r_z)).eval (params.point i)) ∘
          (Equiv.addLeft (secretInputBaseTail params r_c c r_x x)) := by
    funext r_z i
    exact secretInputLocalEval_eq_eval_sharingPolynomial params r_c c r_x x r_z i
  rw [hfun, ← PMF.map_comp,
    PMF.uniformOfFintype_map_equiv (Equiv.addLeft (secretInputBaseTail params r_c c r_x x))]

end SecretSharedInputsPrivacy

section BGWRecall

/-- Upstream recall (`BGW.reconstruct_output_bgwDegreeReductionProtocol_eq_mul`):
in contrast to the zero-round pre-shared-monomial protocol above, general BGW multiplication of
two degree-`t` Shamir shares with degree reduction back to degree `t` uses an all-to-all
communication round (`main.tex:319, 337`). -/
theorem bgw_interactive_mul_recall {m : ℕ} {F : Type} [Field F] [Fintype F]
    (params : Shamir.Params F (Fin m)) (h2t : 2 * params.threshold < m)
    (r₁ r₂ : Shamir.Randomness params) (a b : F)
    {res : ((i : Fin m) →
        PartyView (fun _ => F × F) (fun _ => Shamir.Randomness params)
          (allToAllSchedule m (spec := noOracleSpec) F) i) × (Fin m → F)}
    (hres : res ∈ ((BGW.bgwDegreeReductionProtocol params).evalWith noOracleWorld
        (fun i => (Shamir.share params r₁ a i, Shamir.share params r₂ b i))).support)
    {s : Finset (Fin m)} (hs : Shamir.authorized params s) :
    Shamir.reconstruct params s (fun i : s => res.2 i.1) = a * b :=
  BGW.reconstruct_output_bgwDegreeReductionProtocol_eq_mul params h2t r₁ r₂ a b hres hs

end BGWRecall

/-! ### Part D: Query-Limit Model Recovery Remark (`main.tex:37`) -/

section QueryExtraction

variable {F : Type*} [CommRing F] [IsDomain F]

/-- **Univariate Query-Extraction Uniqueness (`main.tex:37`)**: any two univariate polynomials of
degree at most `d` over an integral domain that agree on `d + 1` distinct query points are
identical. -/
theorem univariate_eq_of_eval_eq_on_finset {d : ℕ} {p q : Polynomial F}
    (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d)
    {S : Finset F} (hS : d + 1 ≤ S.card) (heq : ∀ x ∈ S, p.eval x = q.eval x) :
    p = q := by
  classical
  by_contra hne
  have hsub_ne : p - q ≠ 0 := sub_ne_zero.mpr hne
  have hdeg : (p - q).natDegree ≤ d :=
    (Polynomial.natDegree_sub_le p q).trans (max_le hp hq)
  have hsub_roots : S ⊆ (p - q).roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub_ne, Polynomial.IsRoot.def,
      Polynomial.eval_sub, heq x hx, sub_self]
  have hcard1 : S.card ≤ (p - q).roots.card :=
    (Finset.card_le_card hsub_roots).trans (Multiset.toFinset_card_le _)
  have hcard2 : (p - q).roots.card ≤ (p - q).natDegree := Polynomial.card_roots' (p - q)
  omega

/-- **Multivariate Query-Extraction Uniqueness (`main.tex:37`)**: any two `n`-variable
polynomials over an integral domain of per-variable degree at most `d` that agree on every point
of a product query grid `∏ i, S i` with `|S i| ≥ d + 1` are identical, formalizing the paper's
observation that sufficiently many inference queries uniquely reveal the polynomial DNN. -/
theorem mvPolynomial_eq_of_eval_eq_on_grid :
    ∀ {n d : ℕ} {P Q : MvPolynomial (Fin n) F}
      (_hP : ∀ i : Fin n, P.degreeOf i ≤ d) (_hQ : ∀ i : Fin n, Q.degreeOf i ≤ d)
      {S : Fin n → Finset F} (_hS : ∀ i : Fin n, d + 1 ≤ (S i).card)
      (_heq : ∀ x : Fin n → F, (∀ i, x i ∈ S i) → MvPolynomial.eval x P = MvPolynomial.eval x Q),
      P = Q
  | 0, _d, P, Q, _hP, _hQ, _S, _hS, heq => by
    have h0 := heq Fin.elim0 (fun i => Fin.elim0 i)
    have hP_eq : P = C (MvPolynomial.eval Fin.elim0 P) := by
      have hC : P = C ((MvPolynomial.isEmptyAlgEquiv F (Fin 0)) P) := by
        simpa only [MvPolynomial.isEmptyAlgEquiv_symm_apply] using
          ((MvPolynomial.isEmptyAlgEquiv F (Fin 0)).symm_apply_apply P).symm
      rw [hC, eval_C]
    have hQ_eq : Q = C (MvPolynomial.eval Fin.elim0 Q) := by
      have hC : Q = C ((MvPolynomial.isEmptyAlgEquiv F (Fin 0)) Q) := by
        simpa only [MvPolynomial.isEmptyAlgEquiv_symm_apply] using
          ((MvPolynomial.isEmptyAlgEquiv F (Fin 0)).symm_apply_apply Q).symm
      rw [hC, eval_C]
    rw [hP_eq, hQ_eq, h0]
  | n + 1, d, P, Q, hP, hQ, S, hS, heq => by
    let e := MvPolynomial.finSuccEquiv F n
    suffices h : e P = e Q from e.injective h
    have hdegP : (e P).natDegree ≤ d := by
      simpa [e, MvPolynomial.natDegree_finSuccEquiv] using hP 0
    have hdegQ : (e Q).natDegree ≤ d := by
      simpa [e, MvPolynomial.natDegree_finSuccEquiv] using hQ 0
    refine AddMonoidAlgebra.ext (Finsupp.ext fun k => ?_)
    refine mvPolynomial_eq_of_eval_eq_on_grid (d := d)
      (P := (e P).coeff k) (Q := (e Q).coeff k)
      (S := fun i : Fin n => S i.succ) ?_ ?_ (fun i => hS i.succ) ?_
    · intro i
      exact (MvPolynomial.degreeOf_coeff_finSuccEquiv P i k).trans (hP i.succ)
    · intro i
      exact (MvPolynomial.degreeOf_coeff_finSuccEquiv Q i k).trans (hQ i.succ)
    · intro y hy
      let p_y : Polynomial F := (e P).map (MvPolynomial.eval y)
      let q_y : Polynomial F := (e Q).map (MvPolynomial.eval y)
      have hp_deg : p_y.natDegree ≤ d := Polynomial.natDegree_map_le.trans hdegP
      have hq_deg : q_y.natDegree ≤ d := Polynomial.natDegree_map_le.trans hdegQ
      have hpq : p_y = q_y := by
        refine univariate_eq_of_eval_eq_on_finset hp_deg hq_deg (hS 0) fun t ht => ?_
        have hgrid : ∀ i : Fin (n + 1), (Fin.cons t y : Fin (n + 1) → F) i ∈ S i :=
          Fin.cases ht hy
        have heval := heq (Fin.cons t y) hgrid
        simpa only [p_y, q_y, e, MvPolynomial.eval_eq_eval_mv_eval'] using heval
      simpa only [p_y, q_y, Polynomial.coeff_map] using congrArg (fun r => r.coeff k) hpq

end QueryExtraction

end Papers.arxiv_2104_00863
