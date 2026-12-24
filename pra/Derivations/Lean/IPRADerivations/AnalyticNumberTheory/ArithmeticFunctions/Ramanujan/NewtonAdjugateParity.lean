import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonActionLinear
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonUnitReflection

/-! # Eliminating the correction in the integral adjugate identity

Compare the columns v and −v before evaluating any character. The
difference with sign (−1)^e leaves twice the coefficient of degree
e+1. The factor two stays in the identity, even at the prime two. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12500

namespace LeanProofs.IPRA.AnalyticNumberTheory.NewtonUnitMatrix

open_ipra
open LeanProofs.IPRA.Analysis.RationalIntegralAdjugate (weight)
open LeanProofs.IPRA.Combinatorics.BinomialLinear (sign subst_sign)
open LeanProofs.IPRA.Combinatorics.NewtonBernoulli (beta subst_beta)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N e s v : PTm n}

def betaBody : ZB := ZB.bundle (k := 1) (beta (var 1) (succ (var 2)) (var 0))

theorem betaBody_at (N e a : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (betaBody.val a (pairT N e)) (beta N (succ e) a) := by
  have h := ZB.bundle_at (Γ := Γ) (k := 1) (beta (var 1) (succ (var 2)) (var 0)) a ![N,e]
  rw [subst_beta] at h
  exact h

private theorem split_term (e : PTm n) (hN : Γ ⊢[PRAAx] le two N)
    (hv : Γ ⊢[PRAAx] lt v N) (uv : Γ ⊢[PRAAx] gcd v N ≐ one)
    (us : Γ ⊢[PRAAx] gcd s N ≐ one) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat one * correctedBody.val (rem (s*v) N) (pairT N e))
      (sign e * correctedBody.val (rem (s*monus N v) N) (pairT N e) +
        ZT.ofNat two * betaBody.val (rem (s*v) N) (pairT N e)) := by
  have reflected : Γ ⊢[PRAAx] ZT.eq
      (g N e (rem (s*v) N) - sign e * g N e (rem (s*monus N v) N))
      (ZT.ofNat two * beta N (succ e) (rem (s*v) N)) := by
    ipra_rw [rem_of_eq (mul_comm s v),rem_of_eq (mul_comm s (monus N v))] using
      [subst_g,subst_beta,ZT.subst_eq,ZT.subst_mul,ZT.subst_sub]
    exact reflected_difference e hN hv uv us
  ipra_zlc correctedBody_at (Γ := Γ) N e (rem (s*v) N) -
    ZT.toZ Γ (sign e) * correctedBody_at (Γ := Γ) N e (rem (s*monus N v) N) -
    2 * betaBody_at (Γ := Γ) N e (rem (s*v) N) + reflected

theorem action_split (e : PTm n) (hN : Γ ⊢[PRAAx] le two N)
    (hv : Γ ⊢[PRAAx] lt v N) (uv : Γ ⊢[PRAAx] gcd v N ≐ one) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat one * action correctedBody N e v (pairT N e))
      (sign e * action correctedBody N e (monus N v) (pairT N e) +
        ZT.ofNat two * action betaBody N e v (pairT N e)) := by
  refine action_linear _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_
  ipra_enter [_hs,us] with [hN,hv,uv] using [↓Gcd.subst_gcd,subst_sign,subst_pairT,ZT.subst_ofNat]
  exact split_term _ hN hv uv us

def parityDelta (N e v : PTm n) :=
  ZT.ofNat (eqb one v) - sign e * ZT.ofNat (eqb one (monus N v))
ipra_subst parityDelta [ZT.subst_ofNat,subst_sign,ZT.subst_sub,ZT.subst_mul]

theorem action_beta (large : Γ ⊢[PRAAx] le (num 6) N) (he : Γ ⊢[PRAAx] le one e)
    (hv : Γ ⊢[PRAAx] lt v N) (uv : Γ ⊢[PRAAx] gcd v N ≐ one) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat two * action betaBody N e v (pairT N e))
      (ZT.ofNat (weight (matrix N e) N) * parityDelta N e v) := by
  have hN : Γ ⊢[PRAAx] le two N := le_trans (by ipra_le 4) large
  have pair := UnitReflection.reflected hN hv uv
  ipra_zlc [parityDelta] action_corrected large he hv uv -
    ZT.toZ Γ (sign e) * action_corrected large he pair.andE₁ pair.andE₂ - action_split e hN hv uv

#print axioms betaBody_at
#print axioms action_split
#print axioms subst_parityDelta
#print axioms action_beta

end LeanProofs.IPRA.AnalyticNumberTheory.NewtonUnitMatrix
