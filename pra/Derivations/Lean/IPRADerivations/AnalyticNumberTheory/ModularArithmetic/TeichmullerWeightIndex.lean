import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.TeichmullerWeights
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimitiveLog
import IPRADerivations.Core.InductTactics

/-! # Reading a Teichmüller weight at every residue

The mask handles multiples of q, where the exponent index is arbitrary.
For a prime q the standard primitive seed supplies the indices at every
other residue. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.TeichmullerWeights

open_ipra
open LeanProofs.IPRA.Signum (sg sg_zero)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q k h v t : PTm n}

def mask (q t : PTm n) := sg (rem t q)
ipra_subst mask [sg,rem,subst_ap2]

theorem mask_zero (off : Γ ⊢[PRAAx] dvd q t) : Γ ⊢[PRAAx] mask q t ≐ zero :=
  (Common.congrSg off).eqTrans sg_zero

theorem mask_one (on : Γ ⊢[PRAAx] neg (dvd q t)) : Γ ⊢[PRAAx] mask q t ≐ one :=
  Common.sg_of_one_le (OrderTactics.one_le_of_ne_zero on)

theorem weight_of_index (g b t : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hk : Γ ⊢[PRAAx] le one k) (hh : Γ ⊢[PRAAx] le one h) (hv : Γ ⊢[PRAAx] le one v)
    (hit : Γ ⊢[PRAAx] neg (dvd q t) ⟶ rem (pw g b) q ≐ rem t q) :
    Γ ⊢[PRAAx] rem (mask q t * pw (root q k g h) (v*b)) (pw q k) ≐
      rem (pw t (liftExponent q k (h*v))) (pw q k) := by
  ipra_cases (eq_or_ne (rem t q) zero) as [off,on] with [hq,hk,hh,hv,hit]
  · refine (rem_of_eq (mul_eq_zero_of_left (mask_zero off))).eqTrans ?_
    exact (rem_zero _).eqTrans (lift_zero hq hk (Common.one_le_mul h v hh hv) off).eqSymm
  · refine (rem_of_eq ((congrMul (mask_one on) (.eqRefl _)).eqTrans (one_mul _))).eqTrans ?_
    exact root_power h v hq hk (hit.impE on)

theorem weight (t : PTm n) (hq : Γ ⊢[PRAAx] prime q)
    (hk : Γ ⊢[PRAAx] le one k) (hh : Γ ⊢[PRAAx] le one h) (hv : Γ ⊢[PRAAx] le one v) :
    Γ ⊢[PRAAx] rem (mask q t * pw (root q k (primitiveSeed q) h) (v * primitiveLog q t)) (pw q k) ≐
      rem (pw t (liftExponent q k (h*v))) (pw q k) :=
  weight_of_index _ _ t hq.andE₁ hk hh hv (.impI (primitive_log q t hq.wk .hyp0).andE₂)

#print axioms subst_mask
#print axioms mask_zero
#print axioms mask_one
#print axioms weight_of_index
#print axioms weight

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.TeichmullerWeights
