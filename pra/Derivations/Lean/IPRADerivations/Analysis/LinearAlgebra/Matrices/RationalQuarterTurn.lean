import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalQuadraticTables
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTwoByTwoGram
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockAlgebraLiftExchange
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMetricTraceInequalities

/-! # Multiplication by the imaginary unit in real coordinates

The quarter turn J has zero trace, adjoint −J and J* J = I.
These identities control the mixed terms in a realified matrix product. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalRealification

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalGaussianEmbedding (scalarZero scalarOne subst_scalarZero subst_scalarOne)
open RationalArithmetic (negative subst_negative)
open RationalAlgebra (negative_congr add_congr)
open RationalBlockTriangular (matNeg matNeg_at)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace diagSumBody inst2_diagSumBody)
open RationalMetricTraceInequalities (rectMetricAdjoint)
open RationalBlockAlgebraLiftExchange (ratInv_identityMat)
open RationalTwoByTwo

variable {n : ℕ} {Γ : List (Fm PTm n)}

def J : PTm n := square scalarZero (negative scalarOne) scalarOne scalarZero

ipra_subst J [subst_square,subst_scalarZero,subst_scalarOne,subst_negative]

theorem trace_J : Γ ⊢[PRAAx] matTrace (J : PTm n) two ≐ scalarZero := by
  refine (sum_two diagSumBody J).eqTrans ?_
  rw [RationalFiniteSum.term,inst2_diagSumBody,RationalFiniteSum.term,inst2_diagSumBody]
  unfold J
  refine (add_congr (at00 _ _ _ _) (at11 _ _ _ _)).eqTrans ?_
  ipra_natcode

theorem transpose_J : Γ ⊢[PRAAx] matEq (transpose (J : PTm n) two two) (matNeg J two two) two two := by
  unfold J
  refine matEq_trans (transpose_square _ _ _ _) (of_entries ?_ ?_ ?_ ?_)
  · refine (at00 _ _ _ _).eqTrans (Prf.eqTrans ?_ ((matNeg_at _ _ _ _ _ low low).eqTrans
      (negative_congr (at00 _ _ _ _))).eqSymm)
    ipra_natcode
  · refine (at01 _ _ _ _).eqTrans (Prf.eqTrans ?_ ((matNeg_at _ _ _ _ _ low high).eqTrans
      (negative_congr (at01 _ _ _ _))).eqSymm)
    ipra_natcode
  · exact (at10 _ _ _ _).eqTrans ((matNeg_at _ _ _ _ _ high low).eqTrans
      (negative_congr (at10 _ _ _ _))).eqSymm
  · refine (at11 _ _ _ _).eqTrans (Prf.eqTrans ?_ ((matNeg_at _ _ _ _ _ high high).eqTrans
      (negative_congr (at11 _ _ _ _))).eqSymm)
    ipra_natcode

theorem gram_J :
    Γ ⊢[PRAAx] matEq (matMul (transpose (J : PTm n) two two) J two two two)
      (identityMat two) two two := by
  refine matEq_trans ?_ RationalQuadratic.unit_matrix
  unfold J RationalQuadratic.unitMatrix
  apply gram_square <;> unfold dot <;> ipra_natcode

theorem adjoint_id_metric (A m s : PTm n) :
    Γ ⊢[PRAAx] matEq (rectMetricAdjoint (identityMat m) (identityMat s) A m s)
      (transpose A m s) s m :=
  matEq_trans (matMul_id_right _ s m) (matEq_trans
    (matMul_congr_left _ s s m (ratInv_identityMat s)) (matMul_id_left _ s m))

theorem adjoint_J :
    Γ ⊢[PRAAx] matEq (rectMetricAdjoint (identityMat two) (identityMat two) (J : PTm n) two two)
      (matNeg J two two) two two :=
  matEq_trans (adjoint_id_metric J two two) transpose_J

theorem adjoint_mul_J :
    let I := identityMat (two : PTm n)
    Γ ⊢[PRAAx] matEq (matMul (rectMetricAdjoint I I J two two) J two two two) I two two :=
  matEq_trans (matMul_congr_left J two two two (adjoint_id_metric J two two)) gram_J

#print axioms trace_J
#print axioms adjoint_J
#print axioms adjoint_mul_J

end LeanProofs.IPRA.Analysis.RationalRealification
