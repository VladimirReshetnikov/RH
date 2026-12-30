import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.ValuationPowerProduct
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Mobius.Mobius
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPairSaving
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryUnitLoss

/-! # A divisor supported at the three level primes

The exceptional prime and both primes of the level pair lie beyond
the prime sum. Their exponents combine additively, without assuming
the three primes distinct. -/

set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 62500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open Mobius (val_pp)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open Primes (prime)
open ValuationMul (val_power_product)

variable {Γ : List (Fm PTm 1)} (q : Request) (r v e M : PTm 1) {p : PTm 1}

def outsideDivisor :=
  let z := principalData q q.tailOrder one
  pw z.exceptionPrime (levelCredit q r v e M) * pw (levelPair q) (pairCredit q v e)

theorem outside_size
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder) :
    let z := principalData q q.tailOrder one
    let a := cutoffCoordinate*z.base
    let T := outsideDivisor q r v e M
    Γ ⊢[PRAAx] le one T ⋏ le (pw z.exceptionPrime (levelCredit q r v e M) *
      pw z.base (num 40*num 4000000*e*v*z.placeCount*a)) T := by
  intro z a T
  have cert := ((prime_of_supply q q.tailOrder one hN).impI.ofNil.impE guard).andE₂.andE₂
  have hp : Γ ⊢[PRAAx] prime z.exceptionPrime := prime_of_test cert.andE₁
  exact .andI (Common.one_le_mul _ _ (pw_one_le (le_trans Common.one_le_two hp.andE₁) _)
    (pw_one_le (level_pair_positive q guard) _)) (mul_le_mul_left _ (pair_saving q v e guard))

theorem outside_orders
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder) (hp : Γ ⊢[PRAAx] prime p) :
    let z := principalData q q.tailOrder one
    let T := outsideDivisor q r v e M
    Γ ⊢[PRAAx] (lt p z.far ⟶ (val p T ≐ zero)) ⋏
      (le z.far p ⟶ zle (requiredOrder q r v e M p + ZT.ofNat (val p T)) (ZT.ofNat zero)) := by
  intro z T
  have cert := ((prime_of_supply q q.tailOrder one hN).impI.ofNil.impE guard).andE₂.andE₂
  have prim : Γ ⊢[PRAAx] prime z.exceptionPrime := prime_of_test cert.andE₁
  have high : Γ ⊢[PRAAx] le z.far z.exceptionPrime := cert.andE₂.andE₁
  have read : Γ ⊢[PRAAx] val p T ≐ eqb p z.exceptionPrime * levelCredit q r v e M +
      val p (levelPair q) * pairCredit q v e := by
    refine (val_power_product _ _ _ _ _ hp (le_trans Common.one_le_two prim.andE₁)
      (level_pair_positive q guard)).eqTrans ?_
    ipra_rw [val_pp hp prim]
    ipra_ring
  refine .andI (.impI ?_) (.impI ?_)
  · have early : (lt p z.far :: Γ) ⊢[PRAAx] lt p z.far := Prf.hyp0
    have ne := Common.ne_of_lt (lt_of_lt_of_le early high.wk)
    refine read.wk.eqTrans ?_
    ipra_rw [eqb_of_ne ne,level_pair_early q p guard.wk hp.wk early]
    ipra_ring
  have paid := far_order_pair_credit q r v e M p guard.wk hp.wk Prf.hyp0
  ipra_zle zsl paid with -natEq read.wk

#print axioms outside_size
#print axioms outside_orders

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
