import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianAmbientMoment
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryFramedLift
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPrimeRank
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQuerySlotLifts

/-! # Width of the translated orbit

The realified coset table has two rows per group element. Both span
selection and the two-prime projection take place in this ambient space.
The bound is independent of the grid and of the number of translates. -/

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 60000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open GaussianWitness (forGrid gridSpan)
open OrdinaryInvolutionQueryRule (Request)
open PrincipalSlots (groupSize)

theorem translated_orbit_width (q : Request) (m : PTm 1) :
    [q.supplyGuard q.tailOrder] ⊢[PRAAx]
      le (translatedOrbit q m).frame.trace.columns (two * (gridSpan q).N) := by
  let a := ((forGrid m).cosetProjection q).projection
  have guard : [q.supplyGuard q.tailOrder] ⊢[PRAAx] q.supplyGuard q.tailOrder := Prf.hyp0
  have fields := query_span_fields q (gridSpan q) guard
  exact a.span.operator_rank_le a.maps.projector fields.andE₁.andE₁ fields.andE₂.andE₁

theorem rank_orbit_width (m : PTm 1) :
    [rankRequest.supplyGuard rankRequest.tailOrder] ⊢[PRAAx]
      le (translatedOrbit rankRequest m).frame.trace.columns (two * groupSize (var 0)) := by
  simp only [groupSize,inst1_var]
  exact translated_orbit_width rankRequest m

#print axioms translated_orbit_width
#print axioms rank_orbit_width

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
