import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryFramedCoordinates
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftSampleCoordinates

/-! # Signing an ordinary response column

The supply guard gives the prime certificate and the two sources.
Use its level to sign a library and the observed generator to read
the sign. The unsigned test still uses the actual observation program. -/

set_option autoImplicit false
set_option maxHeartbeats 4700000
set_option maxRecDepth 93000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Foundations.Table (cell)
open GaussianRationalMetric (distanceBounded)
open GaussianUnitProductApproximation (precision)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrimeRemainderCofinalPrincipalLevel (cutoffWithPrincipal)
open RationalMonicProductResidual (imaginaryUnit)
open TerminalGeneratorReadback (value)
open TerminalLatticeSample (limit polynomial)
open TerminalLatticeSource (observed)
open TerminalLiftBranchCost (coordinatePrecision response_positive sampled_coordinates signedLibrary
  signedMesh signReader unsignedCoordinates)
open TerminalLiftCredit (adjusted)
open TerminalLiftKernel (Program)
open TerminalLiftPayload.Family (responsePrecision)
open TerminalRateBudget (scale)
open TerminalTraceGram renaming Data → TraceData

variable {M : PRAModel} {z : M.V} (q : Request) (B K L v : PTm 1) (d : TraceData 1)

def columnPrecision :=
  let S := q.movingInputs
  let p := adjusted S cutoffCoordinate (movingOrder q.tailOrder) B (fieldDiscriminant S) K L
  coordinatePrecision d (responsePrecision d.rows (scale p.H v) (p.input v) (p.output v))

theorem signed_of_unsigned (P : Program) (A T U i j h τ a l F J R u k : PTm 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : q.supplyGuard q.tailOrder ∈ theory M z)
    (hB : le one B ∈ theory M z)
    (rank : TerminalEulerRank.test F d.degree ∈ theory M z)
    (square : imaginaryUnit F J d.degree ∈ theory M z)
    (gen : (d.generator ≐ observed F d.degree u) ∈ theory M z)
    (hi : lt i d.degree ∈ theory M z) (hl : lt l d.coordinates ∈ theory M z)
    (hk : lt k (length R) ∈ theory M z) :
    let S := q.movingInputs
    let t := movingOrder q.tailOrder
    let D := fieldDiscriminant S
    let δ := columnPrecision q B K L v d
    let C := sourceColumn S t B D K L v P d A T U i j h τ a
    let Y := signedColumn S t B D K L v (signReader J d.degree) P d A T U i j h τ a
    let V := signedLibrary S cutoffCoordinate t D F J d.degree R
    le (signedMesh S cutoffCoordinate t D F J d.degree R δ) u ∈ theory M z →
    distanceBounded (value (entry R k) d.degree (entry d.generator i))
      (cell (unsignedCoordinates S cutoffCoordinate t C d.coordinates) l zero) one
      (precision (limit F d.degree R) δ) ∈ theory M z →
    distanceBounded (value (polynomial V k) d.degree (entry d.generator i)) (cell Y l zero) one δ ∈
      theory M z := by
  intro S t D δ C Y V fine near
  have get : ∀ {φ : Fm PTm 1}, ([q.supplyGuard q.tailOrder] ⊢[PRAAx] φ) → φ ∈ theory M z :=
    fun {_} h => of_derivation (ipra_uses [guard]) h
  have supply : [q.supplyGuard q.tailOrder] ⊢[PRAAx] q.supplyGuard q.tailOrder := Prf.hyp0
  have large : [q.supplyGuard q.tailOrder] ⊢[PRAAx] le (cutoffWithPrincipal S t) cutoffCoordinate :=
    le_trans (le_add_right _ _) supply.andE₂.andE₂
  have orig : [q.supplyGuard q.tailOrder] ⊢[PRAAx] S.leftModulus ≐ num 18480 := by
    rw [show S.leftModulus = num 18480 from query_modulus q]
    exact .eqRefl _
  ipra_derive [src := get (q.supply_sources q.tailOrder),big := get large,base := get orig,
    six := get (modulus_six q),cert := get (prime_of_supply q q.tailOrder B hN),
    hB,rank,square,gen,hi,hl,hk,fine,near]
  have hp : _ ⊢[PRAAx] le one δ :=
    Common.one_le_mul _ _ (Common.one_le_succ _) (response_positive S cutoffCoordinate t B D K L v
      d.rows src.andE₁ src.andE₂ (le_trans (le_add_right _ _) big) hB)
  exact sampled_coordinates S cutoffCoordinate t D F J d.degree R d A T U i j h u δ C l k
    src.andE₁ src.andE₂ six big base cert (le_trans (Common.one_le_succ _) hi) rank square hp
    fine gen hi hl hk near

#print axioms signed_of_unsigned

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable
