import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealData
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryMovingReduction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexTwistPrimes

/-! # The integral order and its reductions at the three selected primes

The two principal rows and the final prime window use the same progression
modulus. Reading that modulus once supplies the three good reductions. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 34000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftLevel

open_ipra
open LeanProofs.IPRA.Analysis
open FinalLevelPlaceCount (fullCount)
open OrdinaryMovingTrace (atLevel dimension index_data reduced_at_level)
open OrdinaryTwistParameter (coefficient)
open PrimeRemainderCenterName (source)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open Primes (prime)
open PrincipalLevelModulus (progressionModulus)
open PrincipalLevelPrimeWindowScan (select_interval_spec)
open RationalIntegralRepresentation (orderData subst_orderData)
open RationalMatrixValuation (reducedAt)
open SpreadRamifiedIndex (firstLevelPrime secondLevelPrime)
open TerminalGainArchCofinal (level)
open TerminalRateSelected (certified)

variable {Γ : List (Fm PTm 1)}

theorem selected_reduction (s : Inputs) (X t w J : PTm 1)
    (orig : Γ ⊢[PRAAx] s.leftModulus ≐ num 18480)
    (res : Γ ⊢[PRAAx] rem s.twist (num 18480) ≐ num 9239)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (cert : Γ ⊢[PRAAx] certified s X t w J) :
    let T := atLevel s.twist X
    let h := two*fullCount (num 18480) X
    let p := firstLevelPrime s X t
    let q := secondLevelPrime s X t
    let N := level s X t J
    Γ ⊢[PRAAx] orderData T.E T.a h (coefficient s.twist) ⋏
      reducedAt p T.E h ⋏ reducedAt q T.E h ⋏ reducedAt N T.E h := by
  intro T h p q N
  refine .andI ?_ ?_
  · have data := index_data X srcF.andE₂.andE₁ res
    have ord : Γ ⊢[PRAAx] orderData T.E T.a T.dim (coefficient s.twist) :=
      ipra_and [data.field,data.valid.andE₂.andE₂.andE₁,data.unit,data.entries,data.valid.andE₁]
    ipra_transport ord with [dimension s.twist X] using [subst_orderData]
  let Q := progressionModulus s.leftModulus s.twist X
  have modulus : Γ ⊢[PRAAx] Q ≐ progressionModulus (num 18480) s.twist X :=
    congrAp2 powF (.eqRefl _) (congrMul orig (.eqRefl _))
  have good (r : PTm 1) (hr : Γ ⊢[PRAAx] prime r) (row : Γ ⊢[PRAAx] rem r Q ≐ one) :
      Γ ⊢[PRAAx] reducedAt r T.E h :=
    reduced_at_level X hr res ((congrAp2 remF (.eqRefl r) modulus.eqSymm).eqTrans row)
  have left := cert.andE₁.andE₂.andE₁
  have right := cert.andE₁.andE₂.andE₂.andE₁
  have last := select_interval_spec Q _ _ cert.andE₂.andE₁
  exact ipra_and [good p (prime_of_test left.andE₁) left.andE₂,
    good q (prime_of_test right.andE₁) right.andE₂,
    good N (prime_of_test last.andE₁) last.andE₂.andE₁]

#print axioms selected_reduction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftLevel
