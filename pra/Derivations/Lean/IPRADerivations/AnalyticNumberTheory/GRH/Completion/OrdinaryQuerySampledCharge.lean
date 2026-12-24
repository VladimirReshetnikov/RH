import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryProjectorCharge
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQuerySampledPrime

/-! # Local comparison with the fixed projection integer

The local test uses a denominator only through its valuation.
At each prime it therefore suffices to test one power of that prime,
with the exponent split among the three class charges and the defect. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 40000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.NormPair

open_ipra
open LeanProofs.IPRA.Analysis
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open ValuationMul (val_pw)

variable {Γ : List (Fm PTm 1)} (w : NormPair) (q : Request) {p H U a b c d D : PTm 1}

theorem localAt_of_val_le (l : PTm 1) {i : PTm 1} {T : ZT 1}
    (hd : Γ ⊢[PRAAx] le (val p d) (val p D))
    (h : Γ ⊢[PRAAx] w.localAt q d l p i T) :
    Γ ⊢[PRAAx] w.localAt q D l p i T := by
  let z := principalData q q.tailOrder one
  dsimp only [localAt] at h ⊢
  ipra_zle zsl h + 𝔞 (pw two p*z.lifts*w.dimension*(auxiliaryRank cutoffCoordinate+z.rank))*sl hd

theorem sampled_of_charge (M e l : PTm 1) (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (hp : Γ ⊢[PRAAx] prime p) (hH : Γ ⊢[PRAAx] le one H) (hU : Γ ⊢[PRAAx] le one U)
    (ha : Γ ⊢[PRAAx] dvd (pw p a) H) (hb : Γ ⊢[PRAAx] dvd (pw p b) U)
    (hc : Γ ⊢[PRAAx] dvd (pw p c) (H*levelGroup q q.tailOrder))
    (test : Γ ⊢[PRAAx] w.sampledValue q M (pw p (projectorCharge q e p a b c)) l p) :
    Γ ⊢[PRAAx] w.sampledValue q M (fixedProjector q e (H*U) (H*levelGroup q q.tailOrder)) l p := by
  have bound := projector_charge_le q e guard hp hH hU ha hb hc
  have up := le_congr (val_pw _ hp.andE₁).eqSymm (.eqRefl _) bound
  exact w.localAt_of_val_le q l up test

#print axioms localAt_of_val_le
#print axioms sampled_of_charge

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.NormPair
