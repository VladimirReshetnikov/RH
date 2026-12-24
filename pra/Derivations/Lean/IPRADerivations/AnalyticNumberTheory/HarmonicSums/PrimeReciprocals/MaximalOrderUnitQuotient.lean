import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitQuotientRows
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.MaximalOrderCyclicIndex

/-! # Obtain the norm index bound from a finite unit quotient and separated shifts -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1750000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Algebra.FiniteAlgebra (TranslationTable)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.TranslationTable (Shifts)
open RationalMatrixAlgebra (matEq matMul)

variable {M : PRAModel} {x : M.V} {p q : OrderProgram} {S P I n B A C r : PTm 1}
variable {R : TranslationTable} {F G H J π U V : PTm 2}

theorem CyclicInclusion.index_of_unit_quotient (c : CyclicInclusion M x p q S P I n)
    (f : Separates M x p.enlarged.E (transportMatrix p p S) p.d n A C r)
    (orig : matEq (matMul S I p.d p.d q.d) I p.d q.d ∈ theory M x)
    (d : UnitQuotient M x p.enlarged (transportMatrix p p S) n R F G H π U V B)
    (s : Shifts M x R F G H J B n) :
    le n (maximalCyclicQuotient p q S P n).card ∈ theory M x :=
  c.maximal_index f (d.tags.choices c.cyclic.descent.periodic d.representatives) orig (d.ratio s)

#print axioms CyclicInclusion.index_of_unit_quotient

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
