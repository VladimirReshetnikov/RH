import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclicHomothety
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRecoverKernelAddress
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrincipalHomothety

/-! # Recover a source address from a reference and the contracted class -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1900000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalCyclicProduct
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra
open RationalOrthogonalBasis (vecZero)

variable {M : PRAModel} {x : M.V} {p q : OrderProgram}
variable {S P I n A B m k i i' j j' γ γ' : PTm 1}

def twistedKernel (p : OrderProgram) (k i j γ : PTm 1) :=
  multiplied p.E (referenceKernel p k i j) p.d γ

def contractedAddress (p q : OrderProgram) (I L : PTm 1) :=
  classIndex q.enlarged.E q.enlarged.e q.d q.enlarged.D (contractedIdeal p q I L)

theorem CyclicInclusion.contract_active (c : CyclicInclusion M x p q S P I n)
    {L : PTm 1} (l : fullIdeal p.enlarged.E L p.d ∈ theory M x) :
    q.enlarged.Active M x (contractedAddress p q I L) :=
  ipra_fact [ord := c.cyclic.relativeNorm.target,h := c.contracted l] => (class_list ord h).andE₂.andE₁

theorem CyclicInclusion.recover_address (c : CyclicInclusion M x p q S P I n)
    (f : Separates M x p.enlarged.E (transportMatrix p p S) p.d n A B m)
    (pres : ClassPresentations M x p.enlarged.E p.enlarged.e p.d p.enlarged.D k)
    (hi : p.enlarged.Active M x i) (hi' : p.enlarged.Active M x i')
    (hj : p.enlarged.Active M x j) (hj' : p.enlarged.Active M x j')
    (same : (j ≐ j') ∈ theory M x)
    (ig : integerRect γ p.d one ∈ theory M x) (lg : neg (vecZero γ p.d) ∈ theory M x)
    (ig' : integerRect γ' p.d one ∈ theory M x) (lg' : neg (vecZero γ' p.d) ∈ theory M x)
    (stable : let L := twistedKernel p.enlarged k i j γ
      MapsIdeal M x L L p.d (transportMatrix p p S))
    (stable' : let R := twistedKernel p.enlarged k i' j' γ'
      MapsIdeal M x R R p.d (transportMatrix p p S))
    (eq : (contractedAddress p q I (twistedKernel p.enlarged k i j γ) ≐
      contractedAddress p q I (twistedKernel p.enlarged k i' j' γ')) ∈ theory M x) :
    (i ≐ i') ∈ theory M x := by
  have ord := c.cyclic.descent.source
  have l := pres.reference_full (p := p.enlarged) ord hi hj
  have r := pres.reference_full (p := p.enlarged) ord hi' hj'
  have a := ipra_fact [ord,l,ig,lg] => multiplied_full ord l ig lg
  have b := ipra_fact [ord,r,ig',lg'] => multiplied_full ord r ig' lg'
  have h := c.reflect_class f a b stable stable' eq
  refine pres.reference_recover (p := p.enlarged) ord hi hi' hj same ?_
  ipra_derive [ord,l,r,ig,lg,ig',lg',h]
  exact (multiplied_class ord l ig lg).eqSymm.eqTrans
    (h.eqTrans (multiplied_class ord r ig' lg'))

#print axioms CyclicInclusion.contract_active
#print axioms CyclicInclusion.recover_address

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
