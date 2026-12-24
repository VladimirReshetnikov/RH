import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMaximalOrder
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralDivision

/-! # Integral quotient of a multiplier stabilizing a full ideal

An integral factor through the dilated basis gives all the column
tests for maximality. The quotient is read in the scalar lattice. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_and_iff)
open RationalCosetCode (columns_of_factor)
open RationalIntegralBlocks (integerRect integer_regular integer_mul)
open RationalMatrixAlgebra (matEq matEq_symm matMul)
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {L U b W : PTm 1}

theorem OrderProgram.Maximal.stabilizer_quotient (h : p.Maximal M x)
    (a : fullIdeal p.E L p.d ∈ theory M x)
    (iu : integerRect U p.d one ∈ theory M x) (hb : le one b ∈ theory M x)
    (iw : integerRect W p.d p.d ∈ theory M x)
    (eq : matEq (multiplied p.E L p.d U)
      (matMul (scaleMat (natCode b) L p.d p.d) W p.d p.d p.d) p.d p.d ∈ theory M x) :
    integerRect (divideVector U p.d b) p.d one ∈ theory M x ∧
      matEq U (scaleMat (natCode b) (divideVector U p.d b) p.d one) p.d one ∈ theory M x := by
  have cols : stabilizes p.E L p.d U b ∈ theory M x := by
    ipra_derive [ord := h.data,a,iu,hb,iw,eq]
    have g := dilation_full ord a hb
    exact columns_of_factor g.andE₁ g.andE₂.andE₁ ord.andE₂.andE₂.andE₂.andE₂
      (integer_mul (integer_regular ord.andE₂.andE₁ iu) a.andE₁) iw (matEq_symm eq)
  have hit := h.test b hb a iu cols
  exact mem_and_iff.mp (ipra_fact [hb,iu,hit] => divideVector_spec hb iu hit)

#print axioms OrderProgram.Maximal.stabilizer_quotient

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
