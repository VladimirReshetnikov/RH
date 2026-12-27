import IPRADerivations.Analysis.Exponential.FiniteSeries.Graded.HalfThresholdCredit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQuerySampleOrders

/-! # Cancellation in the sampled orders at rank and dimension one

At a small nonsplit prime the credit for all units exactly cancels
their contribution to the gain. Retain the principal part, the loss,
the index allowance and the projector credit. -/

set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 48000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open GammaEulerMesh (factorial_positive)
open GradedExponential (repeated_half_credit)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open Products (fact)
open RationalGaussianEmbedding (scalarOne)
open RationalLogarithmRate (lowerMeshDen lowerMeshNum lowerMeshDen_positive)
open SpreadSelectionCount (stepCount)
open TerminalDeterminantProduct (principal units_at single_gain_split threshold_on withLog)
open TerminalGainPrice (at_variable)
open TerminalIndexTable (row)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalOriginalPrimeLoss (smallNonsplit)
open TerminalRateHeckeBudget (unit_at unitRow)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)

variable {Γ : List (Fm PTm 1)}

private theorem gain_decomposition (z : SourceData) (p : PTm 1) (hi : Γ ⊢[PRAAx] lt p z.far) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (z.singleGain p))
      (ZT.ofNat (inst2 (principal z) p (var 0))+ZT.ofNat z.rank*(unitRow z).val p (var 0)) := by
  have gt := single_gain_split (Γ := Γ) z p
  rw [units_at] at gt
  have unit := unit_at (Δ := Γ) z p (var 0) (by simpa only [at_variable] using hi)
  ipra_lc natEq gt - 𝔞 z.rank*ZT.toZ_eq unit

theorem sample_order_credit (q : Request) (e M p : PTm 1)
    (hk : Γ ⊢[PRAAx] le one (principalData q q.tailOrder one).rank)
    (hi : Γ ⊢[PRAAx] lt p (principalData q q.tailOrder one).far)
    (on : Γ ⊢[PRAAx] smallNonsplit (principalData q q.tailOrder one).twist p
      (principalData q q.tailOrder one).far ≐ one) :
    let z := principalData q q.tailOrder one
    let y := withLog z (lowerMeshNum z.base M) (lowerMeshDen z.base M)
    let H := y.baseLogDen*y.baseLogDen
    let F := fact z.far
    let P := (clearingPair q one one e scalarOne scalarOne).factors.power
    let i := row y P (stepCount one one y.baseLogNum y.baseLogDen*one) p (var 0)
    let a := inst2 (principal y) p (var 0)
    let b := inst2 y.signed.neg p (var 0)
    let s := ZT.ofNat (one*(auxiliaryRank cutoffCoordinate+z.rank))*
      ZT.ofNat (val p (pw p (enlargedCharge q e p)))
    let o := (sampleOrders q one one e M).subst ![p,var 0]
    Γ ⊢[PRAAx] zle (ZT.ofNat (two*H)*(ZT.ofNat P*(o-ZT.ofNat one)+ZT.ofNat (two*e*i)+s)+
      ZT.ofNat (e*z.rank*succ b)) (ZT.ofNat (two*H*e*z.rank*z.lifts*(a+two*F))) := by
  intro z y H F P i a b s o
  have hd := lowerMeshDen_positive (Γ := Γ) z.base M
  have hl : Γ ⊢[PRAAx] le one z.lifts := pw_one_le Common.one_le_two _
  have hp : Γ ⊢[PRAAx] P ≐ z.rank*F :=
    (Common.pos_of_one_le (Common.one_le_mul _ _ hk (factorial_positive z.far))).eqSymm
  dsimp only [o]
  rw [orders_at]
  exact repeated_half_credit (D := pw two p) (P := P) z.rank e i _ _ s hl
    (Common.one_le_mul _ _ hd hd) (factorial_positive z.far) (pw_one_le Common.one_le_two p)
    (Common.one_le_succ _) hp (gain_decomposition y p hi) (threshold_on y p on)

#print axioms sample_order_credit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
