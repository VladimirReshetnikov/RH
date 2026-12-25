import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSampleBounds
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEntryEnvelope
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBasisMapPairing

/-! # Sample estimates on the enlarged basis

The constants for the enlarged basis depend only on the original
bounds and the order program. They are independent of the precision
and the chosen sampling rows. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1700000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalEmbeddedLength (entries)
open RationalEntryHeight (height envelope)
open RationalFunctionalPairing (SampleBounds)
open RationalMatrixAlgebra (matMul)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {R S Q A H : PTm 1}

def OrderProgram.mapBound (p : OrderProgram) := succ (height p.basisMap p.d p.d)

theorem OrderProgram.enlarged_samples (op : orderData p.E p.e p.d p.D ∈ theory M x)
    (b : SampleBounds M x p.E p.d R S Q A H) :
    SampleBounds M x p.enlarged.E p.d (matMul R p.basisMap one p.d p.d)
      (matMul S p.basisMap one p.d p.d) Q (p.d*(A*p.mapBound))
      (p.d*(p.mapBound*(p.d*(H*p.mapBound)))) := by
  have l : entries p.basisMap p.d p.d p.mapBound ∈ theory M x := by
    ipra_derive []
    exact envelope _ _ _
  exact b.pullback l (OrderProgram.basisMap_form (p := p) R op)
    (OrderProgram.basisMap_form (p := p) S op)

#print axioms OrderProgram.enlarged_samples

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
