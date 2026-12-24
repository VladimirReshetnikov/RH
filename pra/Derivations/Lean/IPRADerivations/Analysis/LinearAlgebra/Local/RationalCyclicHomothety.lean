import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclicInclusionLink
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFixedHomothety
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFixedContraction

/-! # Recovering a homothety of stable ideals from their contractions -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1850000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalCyclicProduct
open RationalIntegralBlocks (integer_mul)
open RationalMatrixAlgebra

variable {M : PRAModel} {x : M.V} {p q : OrderProgram}
variable {S P I n A B m L R W u r : PTm 1}
open RationalDivision (rationalEq_refl)
open RationalMatrixScaling (scaleMat_congr_matEq)
open RationalStarAlgebraTraceForm (regRep)

theorem CyclicInclusion.lift_homothety (c : CyclicInclusion M x p q S P I n)
    (f : Separates M x p.enlarged.E (transportMatrix p p S) p.d n A B m)
    (a : fullIdeal p.enlarged.E L p.d ∈ theory M x)
    (b : fullIdeal p.enlarged.E R p.d ∈ theory M x)
    (sl : MapsIdeal M x L L p.d (transportMatrix p p S))
    (sr : MapsIdeal M x R R p.d (transportMatrix p p S))
    (h : MemberHomothety M x q.enlarged.E q.d (contractedIdeal p q I L)
      (contractedIdeal p q I R) u r) :
    MemberHomothety M x p.enlarged.E p.d L R
      (matMul (transportMatrix q p I) u p.d q.d one) r := by
  let V := transportMatrix q p I
  have iu := ipra_fact [iv := (c.inclusion.matrix c.law).1,iu := h.integral] => integer_mul iv iu
  refine c.cyclic.descent.homothety_of_fixed f a b sl sr iu
    (c.include_live h.integral h.live) h.positive ?_ ?_
  · intro X z fix
    obtain ⟨Y,y,eq⟩ := h.forward (c.contract_fixed b z fix)
    refine ⟨_,c.include_contracted a y,?_⟩
    ipra_derive [back := c.fixed_image z.integral fix,link := c.include_link u _ Y r eq]
    exact matEq_trans (matMul_congr_right (regRep p.enlarged.E p.d (matMul V u p.d q.d one))
      p.d p.d one (matEq_symm back)) link
  · intro Y y fix
    obtain ⟨X,z,eq⟩ := h.back (c.contract_fixed a y fix)
    refine ⟨_,c.include_contracted b z,?_⟩
    ipra_derive [back := c.fixed_image y.integral fix,link := c.include_link u X _ r eq]
    exact matEq_trans link (scaleMat_congr_matEq (rationalEq_refl _) back)

theorem CyclicInclusion.reflect_class (c : CyclicInclusion M x p q S P I n)
    (f : Separates M x p.enlarged.E (transportMatrix p p S) p.d n A B m)
    (a : fullIdeal p.enlarged.E L p.d ∈ theory M x)
    (b : fullIdeal p.enlarged.E R p.d ∈ theory M x)
    (sl : MapsIdeal M x L L p.d (transportMatrix p p S))
    (sr : MapsIdeal M x R R p.d (transportMatrix p p S))
    (eq : (classIndex q.enlarged.E q.enlarged.e q.d q.enlarged.D (contractedIdeal p q I L) ≐
      classIndex q.enlarged.E q.enlarged.e q.d q.enlarged.D (contractedIdeal p q I R)) ∈ theory M x) :
    (classIndex p.enlarged.E p.enlarged.e p.d p.enlarged.D L ≐
      classIndex p.enlarged.E p.enlarged.e p.d p.enlarged.D R) ∈ theory M x := by
  have h := member_homothety c.cyclic.relativeNorm.target (c.contracted a) (c.contracted b) eq
  exact (c.lift_homothety f a b sl sr h).class_eq c.cyclic.descent.source a b

#print axioms CyclicInclusion.lift_homothety
#print axioms CyclicInclusion.reflect_class

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
