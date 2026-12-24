import IPRADerivations.Analysis.LinearAlgebra.Local.RationalActionWeight
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalActionMembers
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassHomothety
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalScaledImage
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFixedClassQuotient

/-! # The computed scalar relating an ideal to its cyclic image -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalCyclicProduct
open RationalIntegralBlocks (integer_mul)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (regRep)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {S n L U b W : PTm 1}
open RationalIntegralAdjugate (weight)
open RationalCosetCode (width_size)

def fixedMultiplier (p : OrderProgram) (S n L : PTm 1) :=
  multiplier p.E p.e p.d p.D L (actionIdeal p S n L)

theorem PeriodicAction.fixed_multiplier_norm (t : PeriodicAction M x p S n)
    (a : fullIdeal p.E L p.d ∈ theory M x)
    (fixed : (classIndex p.E p.e p.d p.D L ≐
      classIndex p.E p.e p.d p.D (actionIdeal p S n L)) ∈ theory M x) :
    (norm p.E p.d (fixedMultiplier p S n L) ≐
      pw (weight (actionIdeal p S n L) p.d) p.d) ∈ theory M x := by
  ipra_derive [ord := t.source,a,z := t.ideal a,fixed,w := t.action_weight a]
  have hd := ord.andE₂.andE₂.andE₂.andE₂
  have h := homothetyBit_spec ord.andE₂.andE₁ hd a.andE₁ a.andE₂.andE₁ z.andE₁ z.andE₂.andE₁
    (equivalent_of_classIndex ord a z fixed)
  exact ipra_chain [h.andE₂.andE₂.andE₁,mul_comm _ _,congrMul w.eqSymm (.eqRefl _),
    width_size (actionIdeal p S n L) hd]

theorem PeriodicAction.multiplier_maps (t : PeriodicAction M x p S n)
    (a : fullIdeal p.E L p.d ∈ theory M x)
    (h : MemberHomothety M x p.E p.d L (actionIdeal p S n L) U b) :
    MapsIdeal M x L (scaleMat (natCode b) L p.d p.d) p.d (twistedMatrix p.E S p.d U) := by
  intro X z
  obtain ⟨Y,y,eq⟩ := h.forward (t.push a z)
  have ip := ipra_fact [ord := t.source,is' := t.integral,iu := h.integral] =>
    twisted_integer ord.andE₂.andE₁ is' iu
  refine (scaled_image_iff t.source a h.positive).mpr
    ⟨ipra_fact [ip,ix := z.integral] => integer_mul ip ix,Y,y,?_⟩
  ipra_derive [eq]
  exact matEq_trans (matMul_assoc (regRep p.E p.d U) S X p.d p.d p.d one) eq

#print axioms PeriodicAction.fixed_multiplier_norm
#print axioms PeriodicAction.multiplier_maps

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
