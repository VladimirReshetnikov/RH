import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryLevelCredit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryLocalMinimum
import IPRADerivations.Foundations.SignedCeilingRank

/-! # Local saving relative to a power of the rank-one sample

The index at dimension v pays at least r copies of the unit index whenever
r ≤ v. The enlarged projector and pooled valuation error also contribute
one extra allowance per missing column. Round their sum down only once. -/

set_option autoImplicit false
set_option maxHeartbeats 5900000
set_option maxRecDepth 62500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open LeanProofs.IPRA.Foundations.SignedFloor (rankSaving repeated_rank_credit)
open GammaEulerMesh (factorial_positive)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open RationalGaussianEmbedding (scalarOne)
open RationalLogarithmRate (lowerMeshDen_positive)
open SpreadSelectionCount (stepCount le_step_count step_count_le)
open TerminalDeterminantProduct (thresholdRow)
open TerminalGainPrice (at_variable)
open TerminalIndexTable (row)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalRateHeckeBudget (pairs pooledZ pooledA pooledC)
open TerminalSourceGain (scale)
open private NormPair.unit_nonnegative from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryInactiveSample

variable {Γ : List (Fm PTm 1)}

def sampledIndex (z : SourceData) (P v p : PTm 1) :=
  row z P (stepCount v one z.baseLogNum z.baseLogDen*one) p (var 0)

theorem index_replicate (z : SourceData) (P v r p : PTm 1)
    (hd : Γ ⊢[PRAAx] le one z.baseLogDen) (rv : Γ ⊢[PRAAx] le r v) :
    Γ ⊢[PRAAx] le (r*sampledIndex z P one p) (sampledIndex z P v p) := by
  have cap := step_count_le one one z.baseLogNum z.baseLogDen (le_refl _) hd
  have grow := le_step_count v one z.baseLogNum z.baseLogDen
    (r*stepCount one one z.baseLogNum z.baseLogDen) (le_refl _) hd
    (by ipra_le 𝔞 r*sl cap + 𝔞 (num 3*z.baseLogNum)*sl rv)
  have pos : Γ ⊢[PRAAx] le one (scale z) :=
    Common.one_le_mul _ _ (Common.one_le_two_mul _ (factorial_positive z.far))
      (Common.one_le_mul _ _ hd hd)
  have floor : Γ ⊢[PRAAx] le (scale z*sampledIndex z P one p)
      (num 9*P*(stepCount one one z.baseLogNum z.baseLogDen*one)*inst2 z.signed.neg p (var 0)) := by
    simp only [sampledIndex,row,at_variable]
    exact Division.mul_quo_le (Common.pos_of_one_le pos)
  unfold sampledIndex at floor ⊢
  simp only [row,at_variable] at floor ⊢
  apply Division.le_quo_of_mul_le (Common.pos_of_one_le pos)
  ipra_le 𝔞 r*sl floor + 𝔞 (num 9*P*inst2 z.signed.neg p (var 0))*sl grow

variable (q : Request) (r v e M p : PTm 1)

def sampleSaving :=
  let z := sampleSource q M
  let P := samplePower q
  let d := (clearingPair q one one e scalarOne scalarOne).factors.error q
  rankSaving r v e P (sampledIndex z P one p) (sampledIndex z P v p)
    (auxiliaryRank cutoffCoordinate+z.rank) (val p (pw p (enlargedCharge q e p)))
    (d.copies*d.exponent*val p d.order)

theorem required_order_saving (rv : Γ ⊢[PRAAx] le r v) :
    Γ ⊢[PRAAx] zle (requiredOrder q r v e M p + ZT.ofNat (sampleSaving q r v e M p))
      (ZT.ofNat r*requiredOrder q one one e M p) := by
  let z := sampleSource q M
  let P := samplePower q
  let a := auxiliaryRank cutoffCoordinate
  let L := z.lifts
  let H := e*L*P
  let d := (clearingPair q one one e scalarOne scalarOne).factors.error q
  let f := (clearingPair q r v e scalarOne scalarOne).factors.error q
  let A := d.copies*d.exponent*val p d.order
  let E := H*d.copies*d.exponent*val p d.order
  let E' := H*f.copies*f.exponent*val p f.order
  have hE : Γ ⊢[PRAAx] le (r*E+H*monus v r*A) E' := by
    change Γ ⊢[PRAAx] le (r*(H*pooledZ L a one*d.exponent*val p d.order) +
      H*monus v r*(pooledZ L a one*d.exponent*val p d.order))
      (H*pooledZ L a v*d.exponent*val p d.order)
    unfold pooledZ
    ipra_le 0 with 𝔞 (H*num 3*pairs L a*d.exponent*val p d.order)*natEq (eq_add_of_le rv)
  have hC : Γ ⊢[PRAAx] le (r*(H*d.remainder)) (H*f.remainder) := by
    change Γ ⊢[PRAAx] le (r*(H*pooledC L a z.rank one)) (H*pooledC L a z.rank v)
    unfold pooledC pooledZ
    ipra_le 𝔞 (H*(num 3*pairs L a + L*(a+z.rank)*(one+two*(num 5*a))))*sl rv
  have hL : Γ ⊢[PRAAx] le one L := pw_one_le Common.one_le_two _
  have hi := index_replicate z P v r p (lowerMeshDen_positive _ _) rv
  unfold requiredOrder
  rw [orders_at,orders_at]
  exact repeated_rank_credit (D := pw two p) (P := P) z.rank e (a+z.rank)
    (val p (pw p (enlargedCharge q e p))) A E E' (H*d.remainder) (H*f.remainder)
    ((thresholdRow z).val p (var 0)) hL (Common.one_le_succ _) (pw_one_le Common.one_le_two p)
    (NormPair.unit_nonnegative (principalData q q.tailOrder one) p) rv hi hE hC

theorem required_order_le (rv : Γ ⊢[PRAAx] le r v) :
    Γ ⊢[PRAAx] zle (requiredOrder q r v e M p)
      (ZT.ofNat r*requiredOrder q one one e M p) := by
  ipra_zle zsl (required_order_saving q r v e M p rv) + 𝔞 (sampleSaving q r v e M p)

#print axioms index_replicate
#print axioms required_order_saving
#print axioms required_order_le

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
