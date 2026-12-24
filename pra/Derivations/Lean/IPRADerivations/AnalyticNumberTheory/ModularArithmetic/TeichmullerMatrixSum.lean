import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.TeichmullerPowerSum

/-! # Evaluating the entire character sum at a lifted root -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.TeichmullerWeights

open_ipra
open Primes (prime)
open Fermat (subst_prime)
open LeanProofs.IPRA.Analysis
open RationalIntegralBlocks (integerRect subst_integerRect integer_matSum)
open RationalMatrixAlgebra (integralRect subst_integralRect)
open RationalMatrixValuation (acts subst_acts acts_matSum regular_matSum)
open RationalStarAlgebraTraceForm (isRatAlg subst_isRatAlg inRegAlg subst_inRegAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q k h v T U m r E e : PTm n}

theorem sum_integer (F : PTm 2) (N z q v : PTm n) (ht : Γ ⊢[PRAAx] integerRect T m m) :
    Γ ⊢[PRAAx] integerRect (matrixSum F N z q v T m) m m := by
  refine integer_matSum (terms F) N (params q v T m z) m ?_
  ipra_enter [_hi] with [ht] using [subst_integerRect,subst_inst2,subst_params]
  ipra_rw [terms_at] using [subst_integerRect]
  exact matrix_integer _ _ _ ht

theorem sum_regular (F : PTm 2) (N z q v : PTm n) (alg : Γ ⊢[PRAAx] isRatAlg E e m)
    (ht : Γ ⊢[PRAAx] inRegAlg E e m T) :
    Γ ⊢[PRAAx] inRegAlg E e m (matrixSum F N z q v T m) := by
  refine regular_matSum (terms F) N (params q v T m z) m ?_
  ipra_enter [_hi] with [alg,ht] using [subst_isRatAlg,subst_inRegAlg,subst_inst2,subst_params]
  ipra_rw [terms_at] using [subst_inRegAlg]
  exact matrix_regular _ _ _ alg ht

theorem sum_acts (F : PTm 2) (N z : PTm n) (hq : Γ ⊢[PRAAx] prime q)
    (hk : Γ ⊢[PRAAx] le one k) (hh : Γ ⊢[PRAAx] le one h) (hv : Γ ⊢[PRAAx] le one v)
    (ht : Γ ⊢[PRAAx] integralRect q T m m) (hu : Γ ⊢[PRAAx] integralRect q U m r)
    (hit : Γ ⊢[PRAAx] acts q k T U m r (root q k (primitiveSeed q) h)) :
    Γ ⊢[PRAAx] acts q k (matrixSum F N z q v T m) U m r
      (powerSum F N z (liftExponent q k (h*v))) := by
  refine acts_matSum (terms F) (powersOf F) N (params q v T m z)
    (pairT z (liftExponent q k (h*v))) m hq ?_
  ipra_enter [_hi] with [hq,hk,hh,hv,ht,hu,hit] using [subst_prime,subst_integralRect,subst_acts,
    subst_inst2,subst_params,subst_root,subst_primitiveSeed,subst_pairT,subst_liftExponent]
  ipra_rw [terms_at,powersOf_at] using [subst_acts]
  exact matrix_acts _ hq hk hh hv ht hu hit

#print axioms sum_integer
#print axioms sum_regular
#print axioms sum_acts

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.TeichmullerWeights
