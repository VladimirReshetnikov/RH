import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalStarAlgebraTraceForm

/-! # The trace adjoint of multiplication by a basis element -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianRationalRowIndependence (transpose)
open RationalLocalOptimalCarry (transpose_congr_matEq)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (isStarAlg basisTraceGram basisTraceGram_adjoint_regRep
  algStar algStar_invol regRep_congr_matEq regRep_algStar regRep_stdCol stdCol)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a C h i : PTm n}

theorem trace_action (star : Γ ⊢[PRAAx] isStarAlg E a C h) (hi : Γ ⊢[PRAAx] lt i h) :
    let T := basisTraceGram E C h
    let X := entry E i
    let Z := matMul C (matMul X C h h h) h h h
    Γ ⊢[PRAAx] matEq (matMul T X h h h) (matMul (transpose Z h h) T h h h) h h := by
  intro T X Z
  let e := stdCol h i
  have basis := regRep_stdCol E h i hi
  have back := matEq_trans (regRep_congr_matEq (algStar_invol E a C h e star)) basis
  have conj := matEq_trans (regRep_algStar E a C h e star)
    (matMul_congr_right C h h h (matMul_congr_left C h h h basis))
  exact matEq_trans (matMul_congr_right T h h h (matEq_symm back))
    (matEq_trans (matEq_symm (basisTraceGram_adjoint_regRep E a C h (algStar C h e) star))
      (matMul_congr_left T h h h (transpose_congr_matEq conj)))

#print axioms trace_action

end LeanProofs.IPRA.Analysis.RationalMetricGraph
