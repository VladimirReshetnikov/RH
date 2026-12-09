import IPRADerivations.AnalyticNumberTheory.GRH.Completion.LargeValueStep

/-!
# The value along a chain with a tame logarithmic derivative

Notation of `LargeValueStep`: a table `C` with coefficient bound `M`, its value `P(z)` and its
logarithmic derivative `logDeriv C z = P'(z)/P(z)` (the Gaussian rational `quotient`). A chain is
a program `point` with `z_k = point(k, x)`; `chainData point p a b N x` says that for every
`k < N` the points `z_k`, `z_{k+1}` lie in the contractive disk `|z| ≤ p/(p+1)` and
`|z_{k+1} - z_k| ≤ a/b`. `tameUpTo C A point K x` says `|P'(z_k)/P(z_k)| ≤ A` for every `k < K`.

* `power_ratio`, `power_pay`: for `k ≤ N` and `c ≤ c'`, `c^N c'^k ≤ c^k c'^N`, and
  `α c'^N ≤ β c^N` implies `α c'^k ≤ β c^k`.
* `floor_step`: one step of the chain at an index `k ≤ N` (from `LargeValueStep.step_lower`).
* `floor_along` (**the invariant**): if `|P(z_0)| ≥ u/v`, the chain data hold, the logarithmic
  derivative is tame (`≤ A`) at `z_0, …, z_{K-1}`, `K ≤ N`, and with `c₂ = c + 2`

      a·A·c₂ ≤ b,    a·K_M·(v c₂)·c₂^N ≤ u·b²·c^N    (`K_M = M(p+1)²·a·(p+1)`),

  then `|P(z_K)| ≥ (u c^K)/(v c₂^K)`. The proof is quantifier-free induction on `K` inside the
  calculus; the payment at the last index `N` pays every earlier step (`power_pay`).

So a tame logarithmic derivative along the chain can only lose the factor `(c/(c+2))^N` of the
value at the start. This is the finite form of `log|P(z_0)| - log|P(z_N)| ≤ ∫|P'/P|`.

Not proved here: nothing beyond the displayed hypotheses.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.LargeValueChain

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanResidualRadius (coefficientBounds)
open GaussianRationalHorner (evaluate positive_product)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalQuotientPerturbation (quotient)
open LargeValueStep (step_lower)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Definitions -/

/-- The logarithmic derivative `P'(z)/P(z)` of the table `C` at `z`. -/
def logDeriv (C z : PTm n) : PTm n :=
  quotient (GaussianRationalHornerDerivative.evaluate C z) (evaluate C z)
ipra_subst logDeriv

/-- The chain `z_k = point(k, x)`: for `k < N`, `|z_k|, |z_{k+1}| ≤ p/(p+1)` and
`|z_{k+1} - z_k| ≤ a/b`. -/
def chainData (point : PTm 2) (p a b N x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶
    bounded (inst2 point (var 0) (Syn.shift x)) (Syn.shift p) (succ (Syn.shift p)) ⋏
      (bounded (inst2 point (succ (var 0)) (Syn.shift x)) (Syn.shift p) (succ (Syn.shift p)) ⋏
        distanceBounded (inst2 point (succ (var 0)) (Syn.shift x)) (inst2 point (var 0) (Syn.shift x))
          (Syn.shift a) (Syn.shift b)))

/-- The logarithmic derivative is at most `A` at `z_0, …, z_{K-1}`. -/
def tameUpTo (C A : PTm n) (point : PTm 2) (K x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift K) ⟶
    bounded (logDeriv (Syn.shift C) (inst2 point (var 0) (Syn.shift x))) (Syn.shift A) one)

/-! ## Powers -/

/-- `c^N c'^k ≤ c^k c'^N` for `k ≤ N` and `c ≤ c'`. -/
theorem power_ratio (c c' k N : PTm n) (hcc : Γ ⊢[PRAAx] le c c') (hk : Γ ⊢[PRAAx] le k N) :
    Γ ⊢[PRAAx] le (pw c N*pw c' k) (pw c k*pw c' N) := by
  have eN : Γ ⊢[PRAAx] N ≐ k+monus N k := eq_add_of_le hk
  have left : Γ ⊢[PRAAx] pw c N*pw c' k ≐ pw c k*(pw c (monus N k)*pw c' k) :=
    (congrMul ((congrAp2 powF eN (.eqRefl c)).eqTrans (pw_add c k (monus N k))) (.eqRefl _)).eqTrans
      (mul_assoc _ _ _)
  have right : Γ ⊢[PRAAx] pw c k*pw c' N ≐ pw c k*(pw c' (monus N k)*pw c' k) :=
    congrMul (.eqRefl _) ((congrAp2 powF eN (.eqRefl c')).eqTrans
      ((pw_add c' k (monus N k)).eqTrans (mul_comm _ _)))
  exact le_congr left.eqSymm right.eqSymm
    (mul_le_mul_left (pw c k) (mul_le_mul_right (pw c' k) (pw_le_pw (monus N k) hcc)))

/-- A payment at the last index pays every earlier index: for `k ≤ N`, `c ≤ c'`, `1 ≤ c`,
`α c'^N ≤ β c^N` implies `α c'^k ≤ β c^k`. -/
theorem power_pay (α β c c' k N : PTm n) (hcc : Γ ⊢[PRAAx] le c c') (hc : Γ ⊢[PRAAx] le one c)
    (hk : Γ ⊢[PRAAx] le k N) (h : Γ ⊢[PRAAx] le (α*pw c' N) (β*pw c N)) :
    Γ ⊢[PRAAx] le (α*pw c' k) (β*pw c k) := by
  refine Common.mul_cancel_le (pw_one_le hc N) ?_
  ipra_le! with [mul_le_mul_left α (power_ratio c c' k N hcc hk), mul_le_mul_right (pw c k) h]

/-! ## One step -/

/-- **One step of the invariant** at an index `k ≤ N`. -/
theorem floor_step (C M : PTm n) (point : PTm 2) (p a b A c u v k N x : PTm n)
    (hC : Γ ⊢[PRAAx] coefficientBounds C M)
    (hu : Γ ⊢[PRAAx] le one u) (hv : Γ ⊢[PRAAx] le one v) (hc : Γ ⊢[PRAAx] le one c)
    (hb : Γ ⊢[PRAAx] le one b) (hk : Γ ⊢[PRAAx] le k N)
    (hz : Γ ⊢[PRAAx] bounded (inst2 point k x) p (succ p))
    (hw : Γ ⊢[PRAAx] bounded (inst2 point (succ k) x) p (succ p))
    (step : Γ ⊢[PRAAx] distanceBounded (inst2 point (succ k) x) (inst2 point k x) a b)
    (tame : Γ ⊢[PRAAx] bounded (logDeriv C (inst2 point k x)) A one)
    (slopePay : Γ ⊢[PRAAx] le (a*A*succ (succ c)) b)
    (remainderPay : Γ ⊢[PRAAx]
      le (a*(M*succ p*succ p*a*succ p)*(v*succ (succ c))*pw (succ (succ c)) N)
        (u*(b*b)*pw c N))
    (ih : Γ ⊢[PRAAx] lower (evaluate C (inst2 point k x)) (u*pw c k) (v*pw (succ (succ c)) k)) :
    Γ ⊢[PRAAx] lower (evaluate C (inst2 point (succ k) x)) (u*pw c (succ k))
      (v*pw (succ (succ c)) (succ k)) := by
  have payK := power_pay _ _ c (succ (succ c)) k N (by ipra_le!) hc hk remainderPay
  have next := step_lower C (inst2 point k x) (inst2 point (succ k) x) M p a b A c (u*pw c k)
    (v*pw (succ (succ c)) k) hC hz hw hb (positive_product _ _ hu (pw_one_le hc k))
    (positive_product _ _ hv (pw_one_le (Common.one_le_succ (succ c)) k)) step ih tame slopePay (by ipra_le!)
  exact lower_congr (.eqRefl _)
    ((mul_assoc u (pw c k) c).eqTrans (congrMul (.eqRefl u) (pw_succ c k).eqSymm))
    ((mul_assoc v (pw (succ (succ c)) k) _).eqTrans (congrMul (.eqRefl v) (pw_succ (succ (succ c)) k).eqSymm))
    next

/-! ## The invariant -/

/-- **The value along a tame chain.** If `|P(z_0)| ≥ u/v`, the chain data hold up to `N`, the
logarithmic derivative is at most `A` at `z_0, …, z_{K-1}` with `K ≤ N`, `a·A·(c+2) ≤ b` and
`a·K_M·(v(c+2))·(c+2)^N ≤ u·b²·c^N`, then `|P(z_K)| ≥ (u c^K)/(v (c+2)^K)`. -/
theorem floor_along (C M : PTm n) (point : PTm 2) (p a b A c u v K N x : PTm n)
    (hC : Γ ⊢[PRAAx] coefficientBounds C M)
    (hu : Γ ⊢[PRAAx] le one u) (hv : Γ ⊢[PRAAx] le one v) (hc : Γ ⊢[PRAAx] le one c)
    (hb : Γ ⊢[PRAAx] le one b) (hK : Γ ⊢[PRAAx] le K N)
    (chain : Γ ⊢[PRAAx] chainData point p a b N x)
    (tame : Γ ⊢[PRAAx] tameUpTo C A point K x)
    (start : Γ ⊢[PRAAx] lower (evaluate C (inst2 point zero x)) u v)
    (slopePay : Γ ⊢[PRAAx] le (a*A*succ (succ c)) b)
    (remainderPay : Γ ⊢[PRAAx]
      le (a*(M*succ p*succ p*a*succ p)*(v*succ (succ c))*pw (succ (succ c)) N)
        (u*(b*b)*pw c N)) :
    Γ ⊢[PRAAx] lower (evaluate C (inst2 point K x)) (u*pw c K) (v*pw (succ (succ c)) K) := by
  let Φ : Fm PTm (n+1) :=
    lower (evaluate (Syn.shift C) (inst2 point (var 0) (Syn.shift x)))
      (Syn.shift u*pw (Syn.shift c) (var 0)) (Syn.shift v*pw (succ (succ (Syn.shift c))) (var 0))
  ipra_qfind_upto K with Φ (le_QF _ _)
    [Φ, GaussianRationalLowerBounds.subst_lower, GaussianRationalHorner.subst_evaluate,
      subst_inst2, PTm.subst_mul, subst_ap2, ConciseIPRA.PTm.subst_succ, Syn.subst_var]
  · exact lower_congr (.eqRefl _)
      ((Common.mul_one_right u).eqSymm.eqTrans (congrMul (.eqRefl u) (pw_zero c).eqSymm))
      ((Common.mul_one_right v).eqSymm.eqTrans (congrMul (.eqRefl v) (pw_zero _).eqSymm)) start
  · ipra_step [ih, hlt] with [hC, hu, hv, hc, hb, hK, slopePay, remainderPay]
      using [GaussianEuclideanResidualRadius.subst_coefficientBounds]
    have hk := lt_of_lt_of_le hlt hK
    have data := (show _ ⊢[PRAAx] _ from chain.allOpen.wk2).impE hk
    exact floor_step _ _ point _ _ _ _ _ _ _ (var 0) _ _ hC hu hv hc hb (le_of_lt hk)
      data.andE₁ data.andE₂.andE₁ data.andE₂.andE₂ ((show _ ⊢[PRAAx] _ from tame.allOpen.wk2).impE hlt)
      slopePay remainderPay ih

#print axioms power_pay
#print axioms floor_along

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.LargeValueChain
