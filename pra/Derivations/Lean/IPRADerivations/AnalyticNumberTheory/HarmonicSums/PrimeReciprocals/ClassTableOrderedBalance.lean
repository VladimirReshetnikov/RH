import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ClassTableBalancedImage

/-! # Balance using the same factor list as the sieve -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

variable {b : ClassTable} {M : PRAModel} {x : M.V} {B J : PTm 1} {W : PTm 2}
  {N r t z a : PTm 1} {act : PTm 3} {p : PTm 2}

theorem ordered_balance (ord : orderData b.E b.e b.d b.D ∈ theory M x)
    (a : fullIdeal b.E b.A b.d ∈ theory M x)
    (cap : le (tableFactor b.e b.d b.D) b.C ∈ theory M x) (h : b.MaximalBelow M x)
    (hv : le one b.v ∈ theory M x) (wide : le (pw (classBound b.d b.D) b.d) b.v ∈ theory M x)
    (rank : le one r ∈ theory M x) (sym : b.SymmetricLabels M x act)
    (onto : b.OntoLabels M x r act)
    (action : (b.orderedRows B).withPartners.LabelAction M x W
      (b.orderedCount B one) (b.orderedCount B two) r act) :
    ClassMask.balanced M x b.E b.e b.d b.D r act := by
  have valid := (ordered_valid ord a cap h B).prefix (ordered_length b B)
  exact action.balanced valid (ordered_predecessors ord a cap h B) sym rank hv wide onto

#print axioms ordered_balance

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable
