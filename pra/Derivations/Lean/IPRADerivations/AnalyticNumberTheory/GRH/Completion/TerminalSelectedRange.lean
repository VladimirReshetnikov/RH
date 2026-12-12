import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalActionComparison

/-! The rank used to divide the determinant allowance is positive
under the very same action tests as the volume comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 5000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalActionComparison

open_ipra
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SpreadRamifiedOrbit (observations count)
open TerminalOrbitCeiling (selected)
open TerminalJoinNearBound (base)

variable {Γ : List (Fm PTm 1)}

theorem selected_range (S : Inputs) (t M : PTm 1) (a : Action)
    (sources : Γ ⊢[PRAAx] source S.leftModulus S.twist ⋏ source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces S t) cutoffCoordinate)
    (hm : Γ ⊢[PRAAx] le one M)
    (h : Γ ⊢[PRAAx] a.tests (base S cutoffCoordinate t)) :
    let r := selected S t M a.stack.columns
    Γ ⊢[PRAAx] le one r ⋏ le r a.dimension := by
  let s := a.stack
  let u := s.columns
  have orbit := SpreadProjectorOrbit.orbit S cutoffCoordinate t M s.coordinates s.entry
    s.reference s.perm s.inverse s.lastGroup s.dimension s.blocks s.interior s.factors s.scale
    s.parameter sources.andE₁ sources.andE₂ large (stack_checks S t M a h)
  have obs := observations S cutoffCoordinate t M u.preimage u.spanRank u.projected
    u.target u.blocks u.interior u.factors u.scale u.moment u.datum
    sources.andE₁ sources.andE₂ large orbit
  have sel := SpreadGreedyScalar.selection S cutoffCoordinate t M u.preimage u.spanRank u.projected
    u.target (count u.blocks (succ u.interior) u.factors) (count u.blocks u.interior u.factors)
    u.factors (succ u.interior) u.scale u.moment u.datum sources.andE₁ sources.andE₂ large hm obs
  ipra_rcases sel as ⟨_,hr,hv,_⟩
  exact .andI hr hv

#print axioms selected_range

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalActionComparison
