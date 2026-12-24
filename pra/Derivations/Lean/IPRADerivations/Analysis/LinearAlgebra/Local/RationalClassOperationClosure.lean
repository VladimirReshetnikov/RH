import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassOperationUnit
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassTagTranslation

/-! # Closure of the tag image under the proposed operation

A match is available at the principal class. At a kernel step the
previous decoded result moves to a new witness, which can again
be replaced by the decoded result of the lookup. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassImage

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

variable {M : PRAModel} {x : M.V} {b : ClassImage} {a j T S R m H I J L : PTm 1}
  {P Q : PTm 3} {u w : PTm 1}

abbrev Realized (b : ClassImage) (M : PRAModel) (x : M.V) (P Q : PTm 3) (a j : PTm 1) :=
  b.Produces M x P Q a (b.decode j) (b.result P Q a j)

def Closed (b : ClassImage) (M : PRAModel) (x : M.V) (P Q : PTm 3) : Prop :=
  ∀ {a j}, b.Live M x a → lt j b.card ∈ theory M x → b.Realized M x P Q a j

theorem TagLaws.start (h : b.TagLaws M x P Q) (ord : orderData b.E b.e b.d b.D ∈ theory M x)
    (hj : lt j b.card ∈ theory M x) : b.Realized M x P Q b.principal j := by
  have hu := (read_label ord hj).1
  exact (h.unit hu).result ord hu

theorem Translates.witness (cov : b.Translates M x P Q T m)
    (ord : orderData b.E b.e b.d b.D ∈ theory M x) (ha : b.Live M x a)
    (hj : lt j b.card ∈ theory M x) (ok : b.Realized M x P Q a j) :
    b.Produces M x P Q (b.shifted T m a) (b.decode j) (b.shifted T m (b.result P Q a j)) :=
  cov ha (read_label ord hj).1 (result_spec ord P Q a j).1 ok

theorem Translates.advance (cov : b.Translates M x P Q T m)
    (ord : orderData b.E b.e b.d b.D ∈ theory M x) (pair : kernelPair b.E b.e b.d T S R m H I J L ∈ theory M x)
    (ha : b.Live M x a) (hj : lt j b.card ∈ theory M x) (ok : b.Realized M x P Q a j) :
    b.Realized M x P Q (b.shifted T m a) j :=
  (cov.witness ord ha hj ok).result ord (shifted_live ord pair (result_spec ord P Q a j).1)

#print axioms TagLaws.start
#print axioms Translates.witness
#print axioms Translates.advance

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassImage
