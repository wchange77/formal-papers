module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas H. Barbara, Ruigang Wang, Ian R.
   Manchester, "Learning Over Contracting and Lipschitz Closed-Loops for Partially-Observed
   Nonlinear Systems (Extended Version)", arXiv:2304.06193 (v1),
   https://arxiv.org/abs/2304.06193. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_06193.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Nonlinear Youla Architecture, Assumptions A1–A5, and Closed-Loop Systems (`arXiv:2304.06193v1`)

Formalizes Sections II, III-A–III-C, IV-A, and the Appendix representation setup of Barbara,
Wang, and Manchester (`arXiv:2304.06193v1`, 2023) under standard Lean axioms: plant and cost
objectives, base/Youla/general dynamic controllers, closed-loop systems, Assumptions A1–A5,
innovation-injection properties, `ControllerRepresents`, zero-disturbance coordinate equivalence,
and `assumptionA5_implies_assumptionA1`.
-/

public section

namespace Papers.arxiv_2304_06193

/-! ## Section II & IV-A: Plant Dynamics and Cost Objectives -/

/-- Discrete-time nonlinear plant `𝒢` (`eqn:system-G`): `x_{t+1} = f(x_t, ū_t)`,
`y_t = c(x_t)`, where `ū_t = u_t + r_t`. -/
structure Plant (n m p : ℕ) where
  /-- State transition function `f : ℝ^n → ℝ^m → ℝ^n`. -/
  f : Euc n → Euc m → Euc n
  /-- Output measurement function `c : ℝ^n → ℝ^p`. -/
  c : Euc n → Euc p

/-- Finite-horizon cost `∑_{t=0}^{T-1} g(x_t, u_t) + g_T(x_T)` (`eqn:general-cost-func`). -/
def finiteHorizonCost {n m : ℕ} (g : Euc n → Euc m → ℝ) (g_T : Euc n → ℝ)
    (T : ℕ) (x : Signal n) (u : Signal m) : ℝ :=
  (∑ t ∈ Finset.range T, g (x t) (u t)) + g_T (x T)

theorem finiteHorizonCost_def {n m : ℕ} (g : Euc n → Euc m → ℝ) (g_T : Euc n → ℝ)
    (T : ℕ) (x : Signal n) (u : Signal m) :
    finiteHorizonCost g g_T T x u = (∑ t ∈ Finset.range T, g (x t) (u t)) + g_T (x T) := by rfl

/-- Quadratic tracking cost `∑_{t=0}^{T-1} (|p(x_t) - z_ref|_Q^2 + |u_t - u_ref|_R^2)`
(`eqn:cost-func`, Section IV-A). -/
noncomputable def quadraticTrackingCost {n m d : ℕ}
    (perf : Euc n → Euc d) (Q : Euc d →ₗ[ℝ] Euc d) (R : Euc m →ₗ[ℝ] Euc m)
    (z_ref : Euc d) (u_ref : Euc m) (T : ℕ) (x : Signal n) (u : Signal m) : ℝ :=
  ∑ t ∈ Finset.range T,
    (@inner ℝ (Euc d) _ (perf (x t) - z_ref) (Q (perf (x t) - z_ref)) +
      @inner ℝ (Euc m) _ (u t - u_ref) (R (u t - u_ref)))

theorem quadraticTrackingCost_def {n m d : ℕ}
    (perf : Euc n → Euc d) (Q : Euc d →ₗ[ℝ] Euc d) (R : Euc m →ₗ[ℝ] Euc m)
    (z_ref : Euc d) (u_ref : Euc m) (T : ℕ) (x : Signal n) (u : Signal m) :
    quadraticTrackingCost perf Q R z_ref u_ref T x u = ∑ t ∈ Finset.range T,
      (@inner ℝ (Euc d) _ (perf (x t) - z_ref) (Q (perf (x t) - z_ref)) +
        @inner ℝ (Euc m) _ (u t - u_ref) (R (u t - u_ref))) := by rfl

/-- When `Q` and `R` are positive semidefinite, `quadraticTrackingCost` is nonnegative. -/
theorem quadraticTrackingCost_nonneg {n m d : ℕ}
    (perf : Euc n → Euc d) (Q : Euc d →ₗ[ℝ] Euc d) (R : Euc m →ₗ[ℝ] Euc m)
    (hQ : ∀ v : Euc d, 0 ≤ @inner ℝ (Euc d) _ v (Q v))
    (hR : ∀ w : Euc m, 0 ≤ @inner ℝ (Euc m) _ w (R w))
    (z_ref : Euc d) (u_ref : Euc m) (T : ℕ) (x : Signal n) (u : Signal m) :
    0 ≤ quadraticTrackingCost perf Q R z_ref u_ref T x u := by
  rw [quadraticTrackingCost_def]
  exact Finset.sum_nonneg (fun t _ => add_nonneg (hQ _) (hR _))

/-! ## Section III-A & Appendix: Controllers, Observers, Youla Parameter, and Closed Loops -/

/-- Observer-based base controller `𝒦_b` (`eqn:base-ctrl`):
`x̂_{t+1} = f_o(x̂_t, ū_t, y_t)` with state-feedback law `k(x̂_t)`. -/
structure BaseController (n m p : ℕ) where
  /-- Observer state transition function `f_o : ℝ^n → ℝ^m → ℝ^p → ℝ^n`. -/
  f_o : Euc n → Euc m → Euc p → Euc n
  /-- Static state-feedback policy `k : ℝ^n → ℝ^m`. -/
  k : Euc n → Euc m

/-- The observer dynamical system `𝒪 : (ū, y) ↦ x̂` defined by `f_o` (Section III-A). -/
noncomputable def BaseController.observerSystem {n m p : ℕ} (Kb : BaseController n m p) :
    System n (m + p) n where
  f x_hat uy := Kb.f_o x_hat (vecFst uy) (vecSnd uy)
  h x_hat _ := x_hat

@[simp]
theorem BaseController.observerSystem_f {n m p : ℕ} (Kb : BaseController n m p)
    (x_hat : Euc n) (uy : Euc (m + p)) :
    Kb.observerSystem.f x_hat uy = Kb.f_o x_hat (vecFst uy) (vecSnd uy) := by rfl

@[simp]
theorem BaseController.observerSystem_h {n m p : ℕ} (Kb : BaseController n m p)
    (x_hat : Euc n) (uy : Euc (m + p)) :
    Kb.observerSystem.h x_hat uy = x_hat := by rfl

/-- Closed-loop system of plant `G` and base controller `Kb` in error coordinates
`s = (x, x̃)` with `x̃ = x - x̂`, mapping `r ↦ z = (x, k(x̂))`. -/
noncomputable def baseClosedLoopSystem {n m p : ℕ}
    (G : Plant n m p) (Kb : BaseController n m p) : System (n + n) m (n + m) where
  f s r :=
    let x := vecFst s; let x_hat := vecFst s - vecSnd s; let u_bar := Kb.k x_hat + r
    vecPair (G.f x u_bar) (G.f x u_bar - Kb.f_o x_hat u_bar (G.c x))
  h s _ := vecPair (vecFst s) (Kb.k (vecFst s - vecSnd s))

@[simp]
theorem baseClosedLoopSystem_f {n m p : ℕ}
    (G : Plant n m p) (Kb : BaseController n m p) (s : Euc (n + n)) (r : Euc m) :
    (baseClosedLoopSystem G Kb).f s r =
      vecPair (G.f (vecFst s) (Kb.k (vecFst s - vecSnd s) + r))
        (G.f (vecFst s) (Kb.k (vecFst s - vecSnd s) + r) -
          Kb.f_o (vecFst s - vecSnd s) (Kb.k (vecFst s - vecSnd s) + r)
            (G.c (vecFst s))) := by rfl

@[simp]
theorem baseClosedLoopSystem_h {n m p : ℕ}
    (G : Plant n m p) (Kb : BaseController n m p) (s : Euc (n + n)) (r : Euc m) :
    (baseClosedLoopSystem G Kb).h s r = vecPair (vecFst s) (Kb.k (vecFst s - vecSnd s)) := by rfl

/-- Closed-loop system of the disturbed plant `𝒢_d` (`eqn:plant-disturbed`) and base controller
`Kb` in `(x, x̂)` coordinates, mapping `(r, d_x, d_y) ↦ z = (x, k(x̂))`. -/
noncomputable def disturbedBaseClosedLoopSystem {n m p : ℕ}
    (G : Plant n m p) (Kb : BaseController n m p) :
    System (n + n) (m + n + p) (n + m) where
  f s r_dx_dy :=
    let x := vecFst s; let x_hat := vecSnd s
    let u_bar := Kb.k x_hat + vecFst (vecFst r_dx_dy)
    vecPair (G.f x u_bar + vecSnd (vecFst r_dx_dy))
      (Kb.f_o x_hat u_bar (G.c x + vecSnd r_dx_dy))
  h s _ := vecPair (vecFst s) (Kb.k (vecSnd s))

@[simp]
theorem disturbedBaseClosedLoopSystem_f {n m p : ℕ}
    (G : Plant n m p) (Kb : BaseController n m p)
    (s : Euc (n + n)) (r_dx_dy : Euc (m + n + p)) :
    (disturbedBaseClosedLoopSystem G Kb).f s r_dx_dy = vecPair
      (G.f (vecFst s) (Kb.k (vecSnd s) + vecFst (vecFst r_dx_dy)) + vecSnd (vecFst r_dx_dy))
      (Kb.f_o (vecSnd s) (Kb.k (vecSnd s) + vecFst (vecFst r_dx_dy))
        (G.c (vecFst s) + vecSnd r_dx_dy)) := by rfl

@[simp]
theorem disturbedBaseClosedLoopSystem_h {n m p : ℕ}
    (G : Plant n m p) (Kb : BaseController n m p)
    (s : Euc (n + n)) (r_dx_dy : Euc (m + n + p)) :
    (disturbedBaseClosedLoopSystem G Kb).h s r_dx_dy = vecPair (vecFst s) (Kb.k (vecSnd s)) := by
  rfl

/-- Dynamic Youla parameter `𝒬 : (r, ỹ) ↦ ũ` (`eqn:youla-param`) with state `q_t ∈ ℝ^q`. -/
structure YoulaParameter (m p q : ℕ) where
  /-- State transition function `f_q : ℝ^q → ℝ^m → ℝ^p → ℝ^q`. -/
  f_q : Euc q → Euc m → Euc p → Euc q
  /-- Output function `h_q : ℝ^q → ℝ^m → ℝ^p → ℝ^m`. -/
  h_q : Euc q → Euc m → Euc p → Euc m

/-- View a `YoulaParameter m p q` as a `System q (m + p) m` mapping `(r, ỹ) ↦ ũ`. -/
noncomputable def YoulaParameter.toSystem {m p q : ℕ} (Q : YoulaParameter m p q) :
    System q (m + p) m where
  f q_state ry := Q.f_q q_state (vecFst ry) (vecSnd ry)
  h q_state ry := Q.h_q q_state (vecFst ry) (vecSnd ry)

@[simp]
theorem YoulaParameter.toSystem_f {m p q : ℕ} (Q : YoulaParameter m p q)
    (q_state : Euc q) (ry : Euc (m + p)) :
    Q.toSystem.f q_state ry = Q.f_q q_state (vecFst ry) (vecSnd ry) := by rfl

@[simp]
theorem YoulaParameter.toSystem_h {m p q : ℕ} (Q : YoulaParameter m p q)
    (q_state : Euc q) (ry : Euc (m + p)) :
    Q.toSystem.h q_state ry = Q.h_q q_state (vecFst ry) (vecSnd ry) := by rfl

/-- Nominal closed-loop system `𝒢_CL` (`eqn:cl-dynamics`) of plant `G` and Youla-augmented
controller `𝒦_𝒬` in coordinates `((x, x̃), q)`, mapping `r ↦ z = (x, k(x̂) + ũ)`. -/
noncomputable def youlaClosedLoopSystem {n m p q : ℕ}
    (G : Plant n m p) (Kb : BaseController n m p) (Q : YoulaParameter m p q) :
    System (n + n + q) m (n + m) where
  f x_bar r :=
    let x := vecFst (vecFst x_bar); let x_hat := x - vecSnd (vecFst x_bar)
    let q_state := vecSnd x_bar; let y_tilde := G.c x - G.c x_hat
    let u_bar := Kb.k x_hat + Q.h_q q_state r y_tilde + r
    vecTriple (G.f x u_bar) (G.f x u_bar - Kb.f_o x_hat u_bar (G.c x)) (Q.f_q q_state r y_tilde)
  h x_bar r :=
    let x := vecFst (vecFst x_bar); let x_hat := x - vecSnd (vecFst x_bar)
    vecPair x (Kb.k x_hat + Q.h_q (vecSnd x_bar) r (G.c x - G.c x_hat))

@[simp]
theorem youlaClosedLoopSystem_f {n m p q : ℕ}
    (G : Plant n m p) (Kb : BaseController n m p) (Q : YoulaParameter m p q)
    (xb : Euc (n + n + q)) (r : Euc m) :
    (youlaClosedLoopSystem G Kb Q).f xb r = vecTriple
      (G.f (vecFst (vecFst xb)) (Kb.k (vecFst (vecFst xb) - vecSnd (vecFst xb)) + Q.h_q
        (vecSnd xb) r (G.c (vecFst (vecFst xb)) - G.c (vecFst (vecFst xb) - vecSnd (vecFst xb))) +
        r))
      (G.f (vecFst (vecFst xb)) (Kb.k (vecFst (vecFst xb) - vecSnd (vecFst xb)) + Q.h_q
        (vecSnd xb) r (G.c (vecFst (vecFst xb)) - G.c (vecFst (vecFst xb) - vecSnd (vecFst xb))) +
        r) - Kb.f_o (vecFst (vecFst xb) - vecSnd (vecFst xb)) (Kb.k (vecFst (vecFst xb) -
        vecSnd (vecFst xb)) + Q.h_q (vecSnd xb) r (G.c (vecFst (vecFst xb)) -
        G.c (vecFst (vecFst xb) - vecSnd (vecFst xb))) + r) (G.c (vecFst (vecFst xb))))
      (Q.f_q (vecSnd xb) r (G.c (vecFst (vecFst xb)) -
        G.c (vecFst (vecFst xb) - vecSnd (vecFst xb)))) := by rfl

@[simp]
theorem youlaClosedLoopSystem_h {n m p q : ℕ}
    (G : Plant n m p) (Kb : BaseController n m p) (Q : YoulaParameter m p q)
    (xb : Euc (n + n + q)) (r : Euc m) :
    (youlaClosedLoopSystem G Kb Q).h xb r = vecPair (vecFst (vecFst xb))
      (Kb.k (vecFst (vecFst xb) - vecSnd (vecFst xb)) + Q.h_q (vecSnd xb) r
        (G.c (vecFst (vecFst xb)) - G.c (vecFst (vecFst xb) - vecSnd (vecFst xb)))) := by rfl

/-- Open-loop Youla-augmented controller `𝒦_𝒬 : (r, y) ↦ u` (`eqn:youla-ctrl`) with state
`(x̂, q) ∈ ℝ^{n+q}`. -/
noncomputable def youlaControllerSystem {n m p q : ℕ}
    (G : Plant n m p) (Kb : BaseController n m p) (Q : YoulaParameter m p q) :
    System (n + q) (m + p) m where
  f xq ry :=
    let x_hat := vecFst xq; let q_state := vecSnd xq; let r := vecFst ry; let y := vecSnd ry
    let y_tilde := y - G.c x_hat; let u := Kb.k x_hat + Q.h_q q_state r y_tilde
    vecPair (Kb.f_o x_hat (u + r) y) (Q.f_q q_state r y_tilde)
  h xq ry :=
    let x_hat := vecFst xq
    Kb.k x_hat + Q.h_q (vecSnd xq) (vecFst ry) (vecSnd ry - G.c x_hat)

@[simp]
theorem youlaControllerSystem_f {n m p q : ℕ}
    (G : Plant n m p) (Kb : BaseController n m p) (Q : YoulaParameter m p q)
    (xq : Euc (n + q)) (ry : Euc (m + p)) :
    (youlaControllerSystem G Kb Q).f xq ry = vecPair
      (Kb.f_o (vecFst xq) (Kb.k (vecFst xq) +
        Q.h_q (vecSnd xq) (vecFst ry) (vecSnd ry - G.c (vecFst xq)) + vecFst ry) (vecSnd ry))
      (Q.f_q (vecSnd xq) (vecFst ry) (vecSnd ry - G.c (vecFst xq))) := by rfl

@[simp]
theorem youlaControllerSystem_h {n m p q : ℕ}
    (G : Plant n m p) (Kb : BaseController n m p) (Q : YoulaParameter m p q)
    (xq : Euc (n + q)) (ry : Euc (m + p)) :
    (youlaControllerSystem G Kb Q).h xq ry =
      Kb.k (vecFst xq) + Q.h_q (vecSnd xq) (vecFst ry) (vecSnd ry - G.c (vecFst xq)) := by rfl

/-- Closed-loop system of the disturbed plant `𝒢_d` (`eqn:plant-disturbed`) and Youla controller
`𝒦_𝒬` in `(x, x̂, q)` coordinates, mapping `(r, d_x, d_y) ↦ z = (x, u)`. -/
noncomputable def youlaDisturbedClosedLoopSystem {n m p q : ℕ}
    (G : Plant n m p) (Kb : BaseController n m p) (Q : YoulaParameter m p q) :
    System (n + n + q) (m + n + p) (n + m) where
  f state r_dx_dy :=
    let x := vecFst (vecFst state); let x_hat := vecSnd (vecFst state)
    let q_state := vecSnd state; let r := vecFst (vecFst r_dx_dy)
    let y := G.c x + vecSnd r_dx_dy; let y_tilde := y - G.c x_hat
    let u := Kb.k x_hat + Q.h_q q_state r y_tilde
    vecTriple (G.f x (u + r) + vecSnd (vecFst r_dx_dy))
      (Kb.f_o x_hat (u + r) y) (Q.f_q q_state r y_tilde)
  h state r_dx_dy :=
    let x := vecFst (vecFst state); let x_hat := vecSnd (vecFst state)
    vecPair x (Kb.k x_hat +
      Q.h_q (vecSnd state) (vecFst (vecFst r_dx_dy)) ((G.c x + vecSnd r_dx_dy) - G.c x_hat))

@[simp]
theorem youlaDisturbedClosedLoopSystem_f {n m p q : ℕ}
    (G : Plant n m p) (Kb : BaseController n m p) (Q : YoulaParameter m p q)
    (st : Euc (n + n + q)) (w : Euc (m + n + p)) :
    (youlaDisturbedClosedLoopSystem G Kb Q).f st w = vecTriple
      (G.f (vecFst (vecFst st)) (Kb.k (vecSnd (vecFst st)) + Q.h_q (vecSnd st)
        (vecFst (vecFst w)) (G.c (vecFst (vecFst st)) + vecSnd w - G.c (vecSnd (vecFst st))) +
        vecFst (vecFst w)) + vecSnd (vecFst w))
      (Kb.f_o (vecSnd (vecFst st)) (Kb.k (vecSnd (vecFst st)) + Q.h_q (vecSnd st)
        (vecFst (vecFst w)) (G.c (vecFst (vecFst st)) + vecSnd w - G.c (vecSnd (vecFst st))) +
        vecFst (vecFst w)) (G.c (vecFst (vecFst st)) + vecSnd w))
      (Q.f_q (vecSnd st) (vecFst (vecFst w))
        (G.c (vecFst (vecFst st)) + vecSnd w - G.c (vecSnd (vecFst st)))) := by rfl

@[simp]
theorem youlaDisturbedClosedLoopSystem_h {n m p q : ℕ}
    (G : Plant n m p) (Kb : BaseController n m p) (Q : YoulaParameter m p q)
    (st : Euc (n + n + q)) (w : Euc (m + n + p)) :
    (youlaDisturbedClosedLoopSystem G Kb Q).h st w = vecPair (vecFst (vecFst st))
      (Kb.k (vecSnd (vecFst st)) + Q.h_q (vecSnd st) (vecFst (vecFst w))
        (G.c (vecFst (vecFst st)) + vecSnd w - G.c (vecSnd (vecFst st)))) := by rfl

/-- General dynamic output-feedback controller `𝒦` (`eqn:K-stable`) with internal state
`ϕ_t ∈ ℝ^k`: `ϕ_{t+1} = h(ϕ_t, y_t)` and `u_t = g(ϕ_t, y_t)`. -/
structure Controller (p m k : ℕ) where
  /-- Controller state transition function `h : ℝ^k → ℝ^p → ℝ^k`. -/
  h : Euc k → Euc p → Euc k
  /-- Controller output function `g : ℝ^k → ℝ^p → ℝ^m`. -/
  g : Euc k → Euc p → Euc m

/-- View a `Controller p m k` as a `System k p m` mapping `y ↦ u`. -/
def Controller.toSystem {p m k : ℕ} (K : Controller p m k) : System k p m where
  f := K.h
  h := K.g

@[simp]
theorem Controller.toSystem_f {p m k : ℕ} (K : Controller p m k) (phi : Euc k) (y : Euc p) :
    K.toSystem.f phi y = K.h phi y := by rfl

@[simp]
theorem Controller.toSystem_h {p m k : ℕ} (K : Controller p m k) (phi : Euc k) (y : Euc p) :
    K.toSystem.h phi y = K.g phi y := by rfl

/-- Closed-loop system `𝒢̄_CL` (`eqn:cl-perturbed`) of disturbed plant `𝒢_d` and controller
`K` in `(x, ϕ)` coordinates, mapping `(r, d_x, d_y) ↦ z = (x, u)`. -/
noncomputable def controllerDisturbedClosedLoopSystem {n m p k : ℕ}
    (G : Plant n m p) (K : Controller p m k) : System (n + k) (m + n + p) (n + m) where
  f state r_dx_dy :=
    let x := vecFst state; let phi := vecSnd state; let y := G.c x + vecSnd r_dx_dy
    vecPair (G.f x (K.g phi y + vecFst (vecFst r_dx_dy)) + vecSnd (vecFst r_dx_dy)) (K.h phi y)
  h state r_dx_dy :=
    vecPair (vecFst state) (K.g (vecSnd state) (G.c (vecFst state) + vecSnd r_dx_dy))

@[simp]
theorem controllerDisturbedClosedLoopSystem_f {n m p k : ℕ}
    (G : Plant n m p) (K : Controller p m k) (st : Euc (n + k)) (w : Euc (m + n + p)) :
    (controllerDisturbedClosedLoopSystem G K).f st w = vecPair
      (G.f (vecFst st) (K.g (vecSnd st) (G.c (vecFst st) + vecSnd w) + vecFst (vecFst w)) +
        vecSnd (vecFst w))
      (K.h (vecSnd st) (G.c (vecFst st) + vecSnd w)) := by rfl

@[simp]
theorem controllerDisturbedClosedLoopSystem_h {n m p k : ℕ}
    (G : Plant n m p) (K : Controller p m k) (st : Euc (n + k)) (w : Euc (m + n + p)) :
    (controllerDisturbedClosedLoopSystem G K).h st w =
      vecPair (vecFst st) (K.g (vecSnd st) (G.c (vecFst st) + vecSnd w)) := by rfl

/-! ## Section III-B & III-C: Assumptions A1–A5, Innovation Injection, Representation -/

/-- **Assumption A1 (`ref:A1`)**: closed-loop system of `G` and `Kb` is contracting & Lipschitz. -/
def AssumptionA1 {n m p : ℕ} (G : Plant n m p) (Kb : BaseController n m p) : Prop :=
  IsContracting (baseClosedLoopSystem G Kb) ∧ IsLipschitzSystem (baseClosedLoopSystem G Kb)

theorem assumptionA1_def {n m p : ℕ} (G : Plant n m p) (Kb : BaseController n m p) :
    AssumptionA1 G Kb =
      (IsContracting (baseClosedLoopSystem G Kb) ∧
        IsLipschitzSystem (baseClosedLoopSystem G Kb)) := by rfl

/-- **Assumption A2 (`ref:A2`, Observer correctness)**: `f(x, ū) = f_o(x, ū, c(x))`. -/
def AssumptionA2 {n m p : ℕ} (G : Plant n m p) (Kb : BaseController n m p) : Prop :=
  ∀ (x : Euc n) (u_bar : Euc m), G.f x u_bar = Kb.f_o x u_bar (G.c x)

theorem assumptionA2_def {n m p : ℕ} (G : Plant n m p) (Kb : BaseController n m p) :
    AssumptionA2 G Kb =
      (∀ (x : Euc n) (u_bar : Euc m), G.f x u_bar = Kb.f_o x u_bar (G.c x)) := by rfl

/-- **Assumption A3 (`ref:A3`)**: observer `𝒪` is contracting and `(ū, y) ↦ x̂` is Lipschitz. -/
def AssumptionA3 {n m p : ℕ} (Kb : BaseController n m p) : Prop :=
  IsContracting Kb.observerSystem ∧ IsLipschitzSystem Kb.observerSystem

theorem assumptionA3_def {n m p : ℕ} (Kb : BaseController n m p) :
    AssumptionA3 Kb =
      (IsContracting Kb.observerSystem ∧ IsLipschitzSystem Kb.observerSystem) := by rfl

/-- **Assumption A4 (`ref:A4`, Smooth maps)**: `f`, `c`, `f_o`, `k` are globally Lipschitz and
`f` is `C^1` in `x` on `ℝ^n`. -/
def AssumptionA4 {n m p : ℕ} (G : Plant n m p) (Kb : BaseController n m p) : Prop :=
  IsLipschitzMap (fun xu : Euc n × Euc m => G.f xu.1 xu.2) ∧
  IsLipschitzMap G.c ∧
  IsLipschitzMap (fun xuy : Euc n × Euc m × Euc p => Kb.f_o xuy.1 xuy.2.1 xuy.2.2) ∧
  IsLipschitzMap Kb.k ∧
  (∀ u_bar : Euc m, ContDiff ℝ 1 (fun x : Euc n => G.f x u_bar))

theorem assumptionA4_def {n m p : ℕ} (G : Plant n m p) (Kb : BaseController n m p) :
    AssumptionA4 G Kb =
      (IsLipschitzMap (fun xu : Euc n × Euc m => G.f xu.1 xu.2) ∧
       IsLipschitzMap G.c ∧
       IsLipschitzMap (fun xuy : Euc n × Euc m × Euc p => Kb.f_o xuy.1 xuy.2.1 xuy.2.2) ∧
       IsLipschitzMap Kb.k ∧
       (∀ u_bar : Euc m, ContDiff ℝ 1 (fun x : Euc n => G.f x u_bar))) := by rfl

/-- Lipschitz continuity of the Youla parameter's state transition `f_q` and output `h_q`. -/
def YoulaParameter.IsLipschitzMaps {m p q : ℕ} (Q : YoulaParameter m p q) : Prop :=
  IsLipschitzMap (fun qry : Euc q × Euc m × Euc p => Q.f_q qry.1 qry.2.1 qry.2.2) ∧
  IsLipschitzMap (fun qry : Euc q × Euc m × Euc p => Q.h_q qry.1 qry.2.1 qry.2.2)

theorem YoulaParameter.isLipschitzMaps_def {m p q : ℕ} (Q : YoulaParameter m p q) :
    Q.IsLipschitzMaps =
      (IsLipschitzMap (fun qry : Euc q × Euc m × Euc p => Q.f_q qry.1 qry.2.1 qry.2.2) ∧
       IsLipschitzMap (fun qry : Euc q × Euc m × Euc p => Q.h_q qry.1 qry.2.1 qry.2.2)) := by
  rfl

/-- **Assumption A5 (`ref:A5`)**: disturbed closed-loop `(r, d_x, d_y) ↦ z` is contracting and
Lipschitz. -/
def AssumptionA5 {n m p : ℕ} (G : Plant n m p) (Kb : BaseController n m p) : Prop :=
  IsContracting (disturbedBaseClosedLoopSystem G Kb) ∧
  IsLipschitzSystem (disturbedBaseClosedLoopSystem G Kb)

theorem assumptionA5_def {n m p : ℕ} (G : Plant n m p) (Kb : BaseController n m p) :
    AssumptionA5 G Kb =
      (IsContracting (disturbedBaseClosedLoopSystem G Kb) ∧
       IsLipschitzSystem (disturbedBaseClosedLoopSystem G Kb)) := by rfl

/-- Innovation-injection observer structure: `f_o(x, u, c(x) + ỹ) - f_o(x, u, c(x))` depends only
on the innovation `ỹ`. -/
def IsInnovationInjection {n m p : ℕ} (G : Plant n m p) (Kb : BaseController n m p) : Prop :=
  ∀ (x₁ x₂ : Euc n) (u₁ u₂ : Euc m) (y_tilde : Euc p),
    Kb.f_o x₁ u₁ (G.c x₁ + y_tilde) - Kb.f_o x₁ u₁ (G.c x₁) =
      Kb.f_o x₂ u₂ (G.c x₂ + y_tilde) - Kb.f_o x₂ u₂ (G.c x₂)

theorem isInnovationInjection_def {n m p : ℕ} (G : Plant n m p) (Kb : BaseController n m p) :
    IsInnovationInjection G Kb =
      (∀ (x₁ x₂ : Euc n) (u₁ u₂ : Euc m) (y_tilde : Euc p),
        Kb.f_o x₁ u₁ (G.c x₁ + y_tilde) - Kb.f_o x₁ u₁ (G.c x₁) =
          Kb.f_o x₂ u₂ (G.c x₂ + y_tilde) - Kb.f_o x₂ u₂ (G.c x₂)) := by rfl

/-- Extracted innovation gain map `ỹ ↦ f_o(0, 0, c(0) + ỹ) - f_o(0, 0, c(0))`. -/
noncomputable def innovationGain {n m p : ℕ}
    (G : Plant n m p) (Kb : BaseController n m p) (y_tilde : Euc p) : Euc n :=
  Kb.f_o 0 0 (G.c 0 + y_tilde) - Kb.f_o 0 0 (G.c 0)

theorem innovationGain_def {n m p : ℕ}
    (G : Plant n m p) (Kb : BaseController n m p) (y_tilde : Euc p) :
    innovationGain G Kb y_tilde = Kb.f_o 0 0 (G.c 0 + y_tilde) - Kb.f_o 0 0 (G.c 0) := by rfl

@[simp]
theorem innovationGain_zero {n m p : ℕ} (G : Plant n m p) (Kb : BaseController n m p) :
    innovationGain G Kb 0 = 0 := by rw [innovationGain_def, add_zero, sub_self]

/-- Under A2 and `IsInnovationInjection`, `f_o(x, ū, c(x) + ỹ) = f(x, ū) + innovationGain`. -/
theorem Kb_f_o_eq_plant_add_innovationGain {n m p : ℕ}
    (G : Plant n m p) (Kb : BaseController n m p)
    (hA2 : AssumptionA2 G Kb) (hInj : IsInnovationInjection G Kb)
    (x : Euc n) (u_bar : Euc m) (y_tilde : Euc p) :
    Kb.f_o x u_bar (G.c x + y_tilde) = G.f x u_bar + innovationGain G Kb y_tilde := by
  rw [assumptionA2_def] at hA2; rw [isInnovationInjection_def] at hInj
  rw [innovationGain_def, ← hInj x 0 u_bar 0 y_tilde, ← hA2 x u_bar]; abel

/-- Under `Kb.f_o` Lipschitz (from A4), `innovationGain G Kb` is globally Lipschitz continuous. -/
theorem innovationGain_isLipschitz {n m p : ℕ}
    (G : Plant n m p) (Kb : BaseController n m p) (hA4 : AssumptionA4 G Kb) :
    IsLipschitzMap (innovationGain G Kb) := by
  rw [assumptionA4_def] at hA4
  obtain ⟨L_fo, hfo⟩ := (isLipschitzMap_def _).mp hA4.2.2.1
  obtain ⟨hLfo_pos, hLfo⟩ := (isLipschitzMapWith_def _ _).mp hfo
  rw [isLipschitzMap_def]; refine ⟨L_fo, ?_⟩
  rw [isLipschitzMapWith_def]; refine ⟨hLfo_pos, fun y₁ y₂ => ?_⟩
  rw [innovationGain_def, innovationGain_def]
  have hsub : (Kb.f_o 0 0 (G.c 0 + y₁) - Kb.f_o 0 0 (G.c 0)) -
      (Kb.f_o 0 0 (G.c 0 + y₂) - Kb.f_o 0 0 (G.c 0)) =
      Kb.f_o 0 0 (G.c 0 + y₁) - Kb.f_o 0 0 (G.c 0 + y₂) := by abel
  rw [hsub]
  have h1 := hLfo (0, 0, G.c 0 + y₁) (0, 0, G.c 0 + y₂)
  have hnorm : ‖((0, 0, G.c 0 + y₁) : Euc n × Euc m × Euc p) - (0, 0, G.c 0 + y₂)‖ =
      ‖y₁ - y₂‖ := by
    change max ‖(0 : Euc n) - 0‖ (max ‖(0 : Euc m) - 0‖ ‖(G.c 0 + y₁) - (G.c 0 + y₂)‖) =
      ‖y₁ - y₂‖
    simp
  rwa [hnorm] at h1

/-- Representation predicate for Theorem 2 (`thm:reverse`): `Q` represents `K` via `𝒦_𝒬`. -/
def ControllerRepresents {n m p k q : ℕ}
    (G : Plant n m p) (Kb : BaseController n m p)
    (K : Controller p m k) (Q : YoulaParameter m p q) : Prop :=
  ∀ (x_hat₀ : Euc n) (phi₀ : Euc k), ∃ q₀ : Euc q,
    (∀ (r : Signal m) (y : Signal p) (t : ℕ),
      (youlaControllerSystem G Kb Q).outputTraj (vecPair x_hat₀ q₀) (vecPairSignal r y) t =
        K.toSystem.outputTraj phi₀ y t) ∧
    (∀ (x₀ : Euc n) (r : Signal m) (d_x : Signal n) (d_y : Signal p) (t : ℕ),
      (youlaDisturbedClosedLoopSystem G Kb Q).outputTraj (vecTriple x₀ x_hat₀ q₀)
          (vecTripleSignal r d_x d_y) t =
        (controllerDisturbedClosedLoopSystem G K).outputTraj (vecPair x₀ phi₀)
          (vecTripleSignal r d_x d_y) t)

theorem controllerRepresents_def {n m p k q : ℕ}
    (G : Plant n m p) (Kb : BaseController n m p)
    (K : Controller p m k) (Q : YoulaParameter m p q) :
    ControllerRepresents G Kb K Q =
      (∀ (x_hat₀ : Euc n) (phi₀ : Euc k), ∃ q₀ : Euc q,
        (∀ (r : Signal m) (y : Signal p) (t : ℕ),
          (youlaControllerSystem G Kb Q).outputTraj (vecPair x_hat₀ q₀) (vecPairSignal r y) t =
            K.toSystem.outputTraj phi₀ y t) ∧
        (∀ (x₀ : Euc n) (r : Signal m) (d_x : Signal n) (d_y : Signal p) (t : ℕ),
          (youlaDisturbedClosedLoopSystem G Kb Q).outputTraj (vecTriple x₀ x_hat₀ q₀)
              (vecTripleSignal r d_x d_y) t =
            (controllerDisturbedClosedLoopSystem G K).outputTraj (vecPair x₀ phi₀)
              (vecTripleSignal r d_x d_y) t)) := by rfl

/-! ## Coordinate Equivalence and Consistency Lemmas (`A5 → A1`) -/

/-- When `d_x = 0` and `d_y = 0`, `youlaDisturbedClosedLoopSystem` at `(x₀, x̂₀, q₀)` yields the
same transformed state `(x_t, x_t - x̂_t, q_t)` and output `z_t` as `youlaClosedLoopSystem` at
`(x₀, x₀ - x̂₀, q₀)`. -/
theorem youlaDisturbedClosedLoop_zero_disturbance_eq {n m p q : ℕ}
    (G : Plant n m p) (Kb : BaseController n m p) (Q : YoulaParameter m p q)
    (x₀ x_hat₀ : Euc n) (q₀ : Euc q) (r : Signal m) (t : ℕ) :
    let s_dist := (youlaDisturbedClosedLoopSystem G Kb Q).stateTraj
      (vecTriple x₀ x_hat₀ q₀) (vecTripleSignal r 0 0) t
    let s_nom := (youlaClosedLoopSystem G Kb Q).stateTraj
      (vecTriple x₀ (x₀ - x_hat₀) q₀) r t
    vecTriple (vecFst (vecFst s_dist)) (vecFst (vecFst s_dist) - vecSnd (vecFst s_dist))
        (vecSnd s_dist) = s_nom ∧
      (youlaDisturbedClosedLoopSystem G Kb Q).outputTraj
          (vecTriple x₀ x_hat₀ q₀) (vecTripleSignal r 0 0) t =
        (youlaClosedLoopSystem G Kb Q).outputTraj
          (vecTriple x₀ (x₀ - x_hat₀) q₀) r t := by
  have hstate : ∀ k : ℕ,
      let s_dist := (youlaDisturbedClosedLoopSystem G Kb Q).stateTraj
        (vecTriple x₀ x_hat₀ q₀) (vecTripleSignal r 0 0) k
      vecTriple (vecFst (vecFst s_dist)) (vecFst (vecFst s_dist) - vecSnd (vecFst s_dist))
        (vecSnd s_dist) =
        (youlaClosedLoopSystem G Kb Q).stateTraj (vecTriple x₀ (x₀ - x_hat₀) q₀) r k := by
    intro k; induction k with
    | zero => simp
    | succ k ih => rw [System.stateTraj_succ, System.stateTraj_succ, ← ih]; simp [sub_sub_cancel]
  refine ⟨hstate t, ?_⟩
  rw [System.outputTraj_apply, System.outputTraj_apply, ← hstate t]; simp [sub_sub_cancel]

private theorem inner_vecPair {n m : ℕ} (a x : Euc n) (b y : Euc m) :
    @inner ℝ (Euc (n + m)) _ (vecPair a b) (vecPair x y) =
      @inner ℝ (Euc n) _ a x + @inner ℝ (Euc m) _ b y := by
  have h1 : 4 * @inner ℝ (Euc (n + m)) _ (vecPair a b) (vecPair x y) =
      ‖vecPair a b + vecPair x y‖ ^ 2 - ‖vecPair a b - vecPair x y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_sub_sq_real]; ring
  have h2 : 4 * @inner ℝ (Euc n) _ a x = ‖a + x‖ ^ 2 - ‖a - x‖ ^ 2 := by
    rw [norm_add_sq_real, norm_sub_sq_real]; ring
  have h3 : 4 * @inner ℝ (Euc m) _ b y = ‖b + y‖ ^ 2 - ‖b - y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_sub_sq_real]; ring
  rw [← vecPair_add, ← vecPair_sub, norm_vecPair_sq, norm_vecPair_sq] at h1
  linarith

private theorem vecPair_smul {n m : ℕ} (c : ℝ) (x : Euc n) (y : Euc m) :
    vecPair (c • x) (c • y) = c • vecPair x y := by
  have hsq : ‖vecPair (c • x) (c • y) - c • vecPair x y‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, real_inner_smul_right, inner_vecPair, real_inner_smul_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      norm_vecPair_sq, norm_smul, norm_smul, norm_smul, Real.norm_eq_abs,
      mul_pow, mul_pow, mul_pow, sq_abs, norm_vecPair_sq]
    ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))

private theorem vecFst_smul {n m : ℕ} (c : ℝ) (z : Euc (n + m)) :
    vecFst (c • z) = c • vecFst z := by
  have h : c • z = vecPair (c • vecFst z) (c • vecSnd z) := by
    rw [vecPair_smul, vecPair_vecFst_vecSnd]
  rw [h, vecFst_vecPair]

private theorem vecSnd_smul {n m : ℕ} (c : ℝ) (z : Euc (n + m)) :
    vecSnd (c • z) = c • vecSnd z := by
  have h : c • z = vecPair (c • vecFst z) (c • vecSnd z) := by
    rw [vecPair_smul, vecPair_vecFst_vecSnd]
  rw [h, vecSnd_vecPair]

private theorem errorCoordMap_bound (n : ℕ) (s : Euc (n + n)) :
    ‖vecPair (vecFst s) (vecFst s - vecSnd s)‖ ≤ 3 * ‖s‖ := by
  calc ‖vecPair (vecFst s) (vecFst s - vecSnd s)‖
      ≤ ‖vecFst s‖ + ‖vecFst s - vecSnd s‖ := norm_vecPair_le_add _ _
    _ ≤ ‖vecFst s‖ + (‖vecFst s‖ + ‖vecSnd s‖) := add_le_add le_rfl (norm_sub_le _ _)
    _ ≤ ‖s‖ + (‖s‖ + ‖s‖) :=
        add_le_add (norm_vecFst_le s) (add_le_add (norm_vecFst_le s) (norm_vecSnd_le s))
    _ = 3 * ‖s‖ := by ring

/-- Continuous linear involution `s ↦ (vecFst s, vecFst s - vecSnd s)` exchanging `(x, x̃)` and
`(x, x̂)`. -/
private noncomputable def errorCoordEquiv (n : ℕ) : Euc (n + n) →L[ℝ] Euc (n + n) :=
  LinearMap.mkContinuous
    { toFun := fun s => vecPair (vecFst s) (vecFst s - vecSnd s)
      map_add' := fun s₁ s₂ => by
        simp only [vecFst_add, vecSnd_add]; rw [← vecPair_add]; congr 1; abel
      map_smul' := fun c s => by
        simp only [vecFst_smul, vecSnd_smul, RingHom.id_apply]; rw [← vecPair_smul, smul_sub] }
    3 (errorCoordMap_bound n)

private theorem errorCoordEquiv_apply (n : ℕ) (s : Euc (n + n)) :
    errorCoordEquiv n s = vecPair (vecFst s) (vecFst s - vecSnd s) := rfl

private theorem errorCoordEquiv_involutive (n : ℕ) (s : Euc (n + n)) :
    errorCoordEquiv n (errorCoordEquiv n s) = s := by simp [errorCoordEquiv_apply]

private theorem norm_errorCoordEquiv_le (n : ℕ) (s : Euc (n + n)) :
    ‖errorCoordEquiv n s‖ ≤ 3 * ‖s‖ := errorCoordMap_bound n s

private theorem le_norm_errorCoordEquiv (n : ℕ) (s : Euc (n + n)) :
    ‖s‖ ≤ 3 * ‖errorCoordEquiv n s‖ := by
  have h := norm_errorCoordEquiv_le n (errorCoordEquiv n s)
  rwa [errorCoordEquiv_involutive] at h

/-- **Assumption A5 implies Assumption A1 (`Section III-C`)**:
Disturbed contraction and Lipschitz stability of `(r, d_x, d_y) ↦ z` under `𝒦_b` imply
nominal contraction and Lipschitz stability of `r ↦ z` under `𝒦_b`. -/
theorem assumptionA5_implies_assumptionA1 {n m p : ℕ}
    (G : Plant n m p) (Kb : BaseController n m p) (hA5 : AssumptionA5 G Kb) :
    AssumptionA1 G Kb := by
  rw [assumptionA5_def] at hA5; rcases hA5 with ⟨hA5_contr, hA5_lip⟩
  let Φ := errorCoordEquiv n
  have hstep_eq : ∀ (s : Euc (n + n)) (r : Euc m),
      Φ ((baseClosedLoopSystem G Kb).f s r) =
        (disturbedBaseClosedLoopSystem G Kb).f (Φ s) (vecTriple r 0 0) := fun s r => by
    simp [Φ, errorCoordEquiv_apply]
  have hcontr : IsContracting (baseClosedLoopSystem G Kb) := by
    rw [isContracting_iff_step] at hA5_contr ⊢
    rcases hA5_contr with ⟨V, c₁, c₂, α, hV, hc₁, hc₁₂, hα₀, hα₁, hbounds, hstep⟩
    have hc₂ : 0 ≤ c₂ := le_trans (le_of_lt hc₁) hc₁₂
    let V_base : Euc (n + n) × Euc (n + n) → ℝ := fun q => V (Φ q.1, Φ q.2)
    have hV_cd : ContDiff ℝ 1 V_base := ContDiff.comp hV (Φ.prodMap Φ).contDiff
    refine ⟨V_base, c₁ / 9, 9 * c₂, α, hV_cd, by positivity, by linarith, hα₀, hα₁, ?_, ?_⟩
    · intro s₁ s₂
      have hΦ_diff : Φ s₁ - Φ s₂ = Φ (s₁ - s₂) := (map_sub Φ s₁ s₂).symm
      have hlow_n : ‖s₁ - s₂‖ ^ 2 ≤ 9 * ‖Φ s₁ - Φ s₂‖ ^ 2 := by
        have h1 := le_norm_errorCoordEquiv n (s₁ - s₂); rw [← hΦ_diff] at h1
        nlinarith [norm_nonneg (s₁ - s₂), norm_nonneg (Φ s₁ - Φ s₂)]
      have hhigh_n : ‖Φ s₁ - Φ s₂‖ ^ 2 ≤ 9 * ‖s₁ - s₂‖ ^ 2 := by
        have h1 := norm_errorCoordEquiv_le n (s₁ - s₂); rw [← hΦ_diff] at h1
        nlinarith [norm_nonneg (s₁ - s₂), norm_nonneg (Φ s₁ - Φ s₂)]
      obtain ⟨hb1, hb2⟩ := hbounds (Φ s₁) (Φ s₂)
      have h1 : (c₁ / 9) * ‖s₁ - s₂‖ ^ 2 ≤ c₁ * ‖Φ s₁ - Φ s₂‖ ^ 2 := by nlinarith
      have h2 : c₂ * ‖Φ s₁ - Φ s₂‖ ^ 2 ≤ 9 * c₂ * ‖s₁ - s₂‖ ^ 2 := by nlinarith
      exact ⟨le_trans h1 hb1, le_trans hb2 h2⟩
    · intro s₁ s₂ r
      dsimp [V_base]; rw [hstep_eq s₁ r, hstep_eq s₂ r]; exact hstep (Φ s₁) (Φ s₂) (vecTriple r 0 0)
  have hlip : IsLipschitzSystem (baseClosedLoopSystem G Kb) := by
    rw [isLipschitzSystem_def] at hA5_lip ⊢
    rcases hA5_lip with ⟨γ, hγ_lip⟩
    rw [isLipschitzSystemWith_def] at hγ_lip; rcases hγ_lip with ⟨hγ, κ, hκ₀, hlip_dist⟩
    have htraj : ∀ (s₀ : Euc (n + n)) (r : Signal m) (t : ℕ),
        Φ ((baseClosedLoopSystem G Kb).stateTraj s₀ r t) =
          (disturbedBaseClosedLoopSystem G Kb).stateTraj (Φ s₀) (vecTripleSignal r 0 0) t := by
      intro s₀ r t; induction t with
      | zero => simp
      | succ t ih =>
        rw [System.stateTraj_succ, System.stateTraj_succ, ← ih, vecTripleSignal_apply, hstep_eq]
        simp only [Pi.zero_apply]
    have hout : ∀ (s₀ : Euc (n + n)) (r : Signal m),
        (baseClosedLoopSystem G Kb).outputTraj s₀ r =
          (disturbedBaseClosedLoopSystem G Kb).outputTraj (Φ s₀) (vecTripleSignal r 0 0) := by
      intro s₀ r; funext t
      rw [System.outputTraj_apply, System.outputTraj_apply, ← htraj s₀ r t]
      simp [Φ, errorCoordEquiv_apply]
    have hnorm_in : ∀ (r₁ r₂ : Signal m) (N : ℕ),
        truncNorm (vecTripleSignal r₁ (0 : Signal n) (0 : Signal p) -
          vecTripleSignal r₂ (0 : Signal n) (0 : Signal p)) N = truncNorm (r₁ - r₂) N := by
      intro r₁ r₂ N; rw [truncNorm_def, truncNorm_def]; congr 1
      refine Finset.sum_congr rfl (fun t _ => ?_)
      have hdiff : (vecTripleSignal r₁ (0 : Signal n) (0 : Signal p) -
          vecTripleSignal r₂ (0 : Signal n) (0 : Signal p)) t =
          vecPair (vecPair ((r₁ - r₂) t) (0 : Euc n)) (0 : Euc p) := by
        simp [vecTriple_def, ← vecPair_sub]
      rw [hdiff, norm_vecPair_zero_right, norm_vecPair_zero_right]
    refine ⟨γ, ?_⟩; rw [isLipschitzSystemWith_def]
    refine ⟨hγ, fun p => κ (Φ p.1, Φ p.2), fun s₁ s₂ => hκ₀ (Φ s₁) (Φ s₂), ?_⟩
    intro r₁ r₂ s₁ s₂ N; rw [hout s₁ r₁, hout s₂ r₂, ← hnorm_in r₁ r₂ N]
    exact hlip_dist (vecTripleSignal r₁ 0 0) (vecTripleSignal r₂ 0 0) (Φ s₁) (Φ s₂) N
  rw [assumptionA1_def]; exact ⟨hcontr, hlip⟩

end Papers.arxiv_2304_06193
