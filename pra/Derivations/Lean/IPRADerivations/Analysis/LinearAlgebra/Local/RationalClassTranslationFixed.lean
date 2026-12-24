import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassMoveFixed
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassTagTranslation

/-! # A translation fixing the principal label fixes the whole image -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassImage

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalPermutationMatrix (fixesAll)

variable {M : PRAModel} {x : M.V} {b : ClassImage} {T S R m H I J L : PTm 1} {P Q : PTm 3}

theorem Translates.fixes (cov : b.Translates M x P Q T m)
    (ord : orderData b.E b.e b.d b.D ∈ theory M x)
    (pair : kernelPair b.E b.e b.d T S R m H I J L ∈ theory M x)
    (h : b.TagLaws M x P Q)
    (zeroTag : (b.label (b.shifted T m b.principal) ≐ zero) ∈ theory M x) :
    fixesAll (b.move T m) b.card (var 0) ∈ theory M x := by
  refine move_fixed ord ?_
  intro a ha
  have unit := principal_live ord
  have hu := shifted_live ord pair unit
  have hw := shifted_live ord pair ha
  have eq := ipra_fact [ord,zeroTag] => zeroTag.eqTrans (label_principal ord).eqSymm
  have hit := h.swap hu ha hw (cov unit ha ha (h.unit ha))
  exact (h.replace ha hu unit hw eq hit).unique ord hw ha (h.swap unit ha ha (h.unit ha))

#print axioms Translates.fixes

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassImage
