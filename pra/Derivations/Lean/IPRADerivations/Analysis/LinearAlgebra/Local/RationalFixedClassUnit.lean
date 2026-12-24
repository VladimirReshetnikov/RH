import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFixedMultiplier
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitQuotientUnit

/-! # The fixed unit of an invariant ideal class in a maximal order -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1850000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalCyclicProduct
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {S n L U b W : PTm 1}
open RationalIntegralAdjugate (weight)

def fixedClassUnit (p : OrderProgram) (S n L : PTm 1) :=
  orbitQuotientValue p S n (fixedMultiplier p S n L) (weight (actionIdeal p S n L) p.d)

structure FixedUnit (M : PRAModel) (x : M.V) (p : OrderProgram) (S η : PTm 1) : Prop where
  integral : integerRect η p.d one ∈ theory M x
  unit : (norm p.E p.d η ≐ one) ∈ theory M x
  fixed : matEq (matMul S η p.d p.d one) η p.d one ∈ theory M x

theorem PeriodicAction.fixed_unit (t : PeriodicAction M x p S n)
    (a : fullIdeal p.E L p.d ∈ theory M x)
    (fixed : (classIndex p.E p.e p.d p.D L ≐
      classIndex p.E p.e p.d p.D (actionIdeal p S n L)) ∈ theory M x)
    (maximal : p.Maximal M x) :
    let η := fixedClassUnit p S n L
    let U := fixedMultiplier p S n L
    let b := weight (actionIdeal p S n L) p.d
    FixedUnit M x p S η ∧
      matEq (orbitProduct p.E p.e S p.d U n) (scaleMat (natCode (pw b n)) η p.d one)
        p.d one ∈ theory M x := by
  have h := member_homothety t.source a (t.ideal a) fixed
  obtain ⟨iη,eq⟩ := t.integral_quotient maximal a h.integral h.positive (t.multiplier_maps a h)
  refine ⟨⟨iη,?_,?_⟩,eq⟩
  · ipra_derive [ord := t.source,is' := t.integral,act := t.action,hn := t.positive,per := t.period,
      iu := h.integral,nu := t.fixed_multiplier_norm a fixed,iη,hb := h.positive,eq]
    exact orbit_quotient_unit ord is' act hn per iu nu iη hb eq
  · ipra_derive [ord := t.source,act := t.action,u := t.unit,per := t.period,hb := h.positive,eq]
    exact orbit_quotient_fixed ord.andE₁.andE₁ act u per hb eq

#print axioms PeriodicAction.fixed_unit

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
