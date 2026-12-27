import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQuerySampleSupport
import IPRADerivations.Foundations.SignedCeilingRow

/-! # The least product valuation at a sampled prime

All dimensions and the logarithm sample are fixed before the prime
is read. The index, class, unit and remainder allowances enter before
the single signed division. No rational factors are needed to form
the resulting row. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SignedFloor (leastRow subst_leastRow)
open FinalLevelPlaceCount (fullCount)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open PrimeRemainderAdmissibleRanks (auxiliaryRank nearRank)
open Products (fact)
open RationalGaussianEmbedding (scalarOne)
open RationalLogarithmRate (lowerMeshNum lowerMeshDen)
open SpreadSelectionCount (stepCount)
open TerminalDeterminantProduct (thresholdRow withLog)
open TerminalIndexTable (row subst_row)
open TerminalRateHeckeBudget (unitRow defectFactor groupExponent classCharge)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)

variable (q : Request) (r v e M : PTm 1)

/-- A two-variable program for the charge, with the prime in slot zero. -/
def chargeBody : PTm 2 :=
  let p : PTm 2 := var 0
  let z := principalData q q.tailOrder one
  let j := e*z.lifts*fact z.far
  let H := enlargedClassNumber q
  let G := levelGroup q q.tailOrder
  let k := auxiliaryRank cutoffCoordinate
  let f := fullCount q.movingInputs.leftModulus cutoffCoordinate
  Syn.shift (j*defectFactor z.placeCount z.lifts)*val p (Syn.shift (levelDefect q)) +
    Syn.shift (j*z.rank)*(Syn.shift (num 5*k)*(val p (Syn.shift H)+val p (Syn.shift (twistInteger q))) +
      Syn.shift (groupExponent k f)*val p (Syn.shift G)+val p (Syn.shift (H*G)))

theorem charge_at (p : PTm 1) :
    inst2 (chargeBody q e) p (var 0) = enlargedCharge q e p := by
  simp only [inst2,chargeBody,PTm.subst_add,PTm.subst_mul,↓Valuation.subst_val,subst_shift_unary,
    Syn.subst_var,Matrix.cons_val_zero,enlargedCharge,projectorCharge,classCharge]

def sampleOrders : ZT 2 :=
  let p : PTm 2 := var 0
  let x : PTm 2 := var 1
  let F := (clearingPair q r v e scalarOne scalarOne).factors
  let h := F.degree*F.power
  let z := principalData q q.tailOrder one
  let y := withLog z (lowerMeshNum z.base M) (lowerMeshDen z.base M)
  let U := stepCount v one y.baseLogNum y.baseLogDen
  let i := row y F.power (U*one) p x
  let X := ZT.ofNat two*(ZT.ofNat (Syn.shift (h*r))*(thresholdRow y).val p x) -
    ZT.ofNat two*ZT.ofNat (Syn.shift F.degree*i)
  let A := ZT.ofNat (Syn.shift (v*(auxiliaryRank cutoffCoordinate+z.rank)))*
    ZT.ofNat (val p (pw p (chargeBody q e))) +
    ZT.ofNat (Syn.shift (v*z.rank*(e*z.lifts*z.rank)))*(unitRow z).val p x
  let d := F.error q
  let E := ZT.ofNat (Syn.shift (h*d.copies*d.exponent)*val p (Syn.shift d.order))
  leastRow (pw two p) (Syn.shift (nearRank cutoffCoordinate*F.power)) X
    (ZT.ofNat (Syn.shift z.lifts)*A) E (ZT.ofNat (Syn.shift (h*d.remainder)))

theorem orders_at (p : PTm 1) :
    let F := (clearingPair q r v e scalarOne scalarOne).factors
    let h := F.degree*F.power
    let z := principalData q q.tailOrder one
    let y := withLog z (lowerMeshNum z.base M) (lowerMeshDen z.base M)
    let U := stepCount v one y.baseLogNum y.baseLogDen
    let i := row y F.power (U*one) p (var 0)
    let X := ZT.ofNat two*(ZT.ofNat (h*r)*(thresholdRow y).val p (var 0)) -
      ZT.ofNat two*ZT.ofNat (F.degree*i)
    let A := ZT.ofNat (v*(auxiliaryRank cutoffCoordinate+z.rank))*
      ZT.ofNat (val p (pw p (enlargedCharge q e p))) +
      ZT.ofNat (v*z.rank*(e*z.lifts*z.rank))*(unitRow z).val p (var 0)
    let d := F.error q
    let E := ZT.ofNat (h*d.copies*d.exponent*val p d.order)
    (sampleOrders q r v e M).subst ![p,var 0] =
      leastRow (pw two p) (nearRank cutoffCoordinate*F.power) X
        (ZT.ofNat z.lifts*A) E (ZT.ofNat (h*d.remainder)) := by
  intro F h z y U i X A d E
  have charge : Syn.subst ![p,var 0] (chargeBody q e) = enlargedCharge q e p := charge_at q e p
  simp only [sampleOrders,subst_leastRow,ZT.subst_add,ZT.subst_sub,ZT.subst_mul,ZT.subst_ofNat,
    ZB.subst_val,subst_row,↓Valuation.subst_val,PTm.subst_mul,pw,subst_ap2,subst_shift_unary,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,two,one,PTm.subst_succ,PTm.subst_zero,
    charge,F,h,z,y,U,i,X,A,d,E]

#print axioms charge_at
#print axioms orders_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
