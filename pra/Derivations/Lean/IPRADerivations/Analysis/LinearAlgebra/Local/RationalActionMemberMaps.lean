import IPRADerivations.Analysis.LinearAlgebra.Local.RationalActionMembers
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassHomothety

/-! # Transporting members of a fixed ideal class

A homothety from the image ideal to L gives the same equation
U · S Z = b Z' starting from either member of L. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalMatrixAlgebra (matEq matMul matMul_congr_right matEq_trans)
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (algMul regRep)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {L S n U b Z Z' : PTm 1}

theorem MemberHomothety.action_forward
    (h : MemberHomothety M x p.E p.d L (actionIdeal p S n L) U b)
    (t : PeriodicAction M x p S n) (l : fullIdeal p.E L p.d ∈ theory M x)
    (z : InIdeal M x L p.d Z) :
    ∃ Z', InIdeal M x L p.d Z' ∧
      matEq (algMul p.E p.d U (matMul S Z p.d p.d one))
        (scaleMat (natCode b) Z' p.d one) p.d one ∈ theory M x :=
  h.forward (t.push l z)

theorem MemberHomothety.action_back
    (h : MemberHomothety M x p.E p.d L (actionIdeal p S n L) U b)
    (t : PeriodicAction M x p S n) (l : fullIdeal p.E L p.d ∈ theory M x)
    (z' : InIdeal M x L p.d Z') :
    ∃ Z, InIdeal M x L p.d Z ∧
      matEq (algMul p.E p.d U (matMul S Z p.d p.d one))
        (scaleMat (natCode b) Z' p.d one) p.d one ∈ theory M x := by
  obtain ⟨_,y,eq⟩ := h.back z'
  obtain ⟨Z,z,sy⟩ := t.onto l y
  refine ⟨Z,z,?_⟩
  ipra_derive [sy,eq]
  exact matEq_trans (matMul_congr_right (regRep p.E p.d U) p.d p.d one sy) eq

#print axioms MemberHomothety.action_forward
#print axioms MemberHomothety.action_back

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
