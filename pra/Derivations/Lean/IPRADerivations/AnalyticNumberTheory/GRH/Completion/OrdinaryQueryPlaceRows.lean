import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQuerySinglePlace
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryRotationRows

/-! # The ordinary witness from local projectors and sampled rows

Build the pair of full seed families once. Both the sampled comparisons
and the final basis selection use the resulting coefficient functions. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 28000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.PlacePair

open_ipra
open OrdinaryInvolutionQueryRule (Request)
open SpreadRamifiedIndex (RegularWitness)

variable (v : PlacePair) (r : Request) (w : RegularWitness) (reference : Bool) (a : PTm 1)

def witness : WeightedWitness := ⟨w, v.seeds r w, reference, a⟩

theorem of_rows (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (localTests : [r.supplyGuard r.tailOrder] ⊢[PRAAx] v.tests r w)
    (rows : [r.supplyGuard r.tailOrder] ⊢[PRAAx] rotationRowTests r w (v.seeds r w) reference a)
    (rest : [r.supplyGuard r.tailOrder] ⊢[PRAAx] assemblyTests r (localWitness r w (v.seeds r w))) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] (v.witness r w reference a).tests r :=
  (v.witness r w reference a).of_rotation_rows r hN (v.ranks r w hN localTests) rows rest

#print axioms of_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.PlacePair
