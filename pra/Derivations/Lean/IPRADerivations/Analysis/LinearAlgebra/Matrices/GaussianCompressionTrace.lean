import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMatrixTrace
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianOrbitCompression

/-! # Tracing a Gaussian compression on its ambient space

For rectangular Gaussian factors A and B and a real action U,
cyclicity takes Re tr(A U B) to tr(U Re(B A)). In particular the
trace of W* U W depends only on the real part of W W*. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.GaussianMatrixEnergy

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadOrthogonalProjector (adjoint subst_adjoint)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open RationalArgmin (subst_rationalEq)
open RationalDivision (rationalEq_of_eq rationalEq_symm rationalEq_trans subtract_congr)
open RationalGaussianProduct (project project_at subst_project)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace matTrace_congr_matEq matTrace_mul_cyclic
  matTrace_sub matMul_sub_right)
open RationalRealification (productReal)
open RationalRowSpanGaussianEmbedding (matrix)

variable {n : ℕ} {Γ : List (Fm PTm n)} {T X Y m s : PTm n}

theorem project_of_parts (h : Γ ⊢[PRAAx] parts T X Y m s) :
    Γ ⊢[PRAAx] matEq (project T m s) X m s := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [h] using [subst_rationalEq,subst_cell,subst_project,subst_parts]
  exact rationalEq_trans (rationalEq_of_eq (project_at _ hi hj))
    (rationalEq_symm (parts_at h hi hj).andE₁)

private theorem cycle (A U B m s : PTm n) :
    Γ ⊢[PRAAx] matTrace (matMul A (matMul U B m m s) s m s) s ≐
      matTrace (matMul U (matMul B A m s m) m m m) m :=
  (matTrace_mul_cyclic A (matMul U B m m s) s m).eqTrans
    (matTrace_congr_matEq (matMul_assoc U B A m m s m))

theorem realTrace_cycle (A U B m s : PTm n)
    (h : Γ ⊢[PRAAx] parts T (matMul U (project B m s) m m s)
      (matMul U (imaginary B m s) m m s) m s) :
    Γ ⊢[PRAAx] realTrace (rightMap A T s m s) s ≐
      matTrace (matMul U (project (rightMap B A m s m) m m) m m m) m := by
  have left := project_of_parts (parts_product (coordinates A s m) h)
  have right := project_of_parts (parts_product (coordinates (Γ := Γ) B m s) (coordinates A s m))
  refine (matTrace_congr_matEq left).eqTrans (Prf.eqTrans ?_
    (matTrace_congr_matEq (matMul_congr_right U m m m right)).eqSymm)
  unfold productReal
  refine (matTrace_sub _ _ _).eqTrans (Prf.eqTrans ?_
    (matTrace_congr_matEq (matMul_sub_right _ _ _ _ _ _)).eqSymm)
  exact (subtract_congr (cycle _ _ _ _ _) (cycle _ _ _ _ _)).eqTrans (matTrace_sub _ _ _).eqSymm

def ambientKernel (W m s : PTm n) := project (rightMap W (adjoint W m s) m s m) m m

ipra_subst ambientKernel [subst_project,subst_rightMap,subst_adjoint]

theorem compression_trace (W U m s : PTm n) :
    Γ ⊢[PRAAx] realTrace (compressed (identityMat m) W U m s) s ≐
      matTrace (matMul U (ambientKernel W m s) m m m) m := by
  have action := parts_real_action U m (coordinates (Γ := Γ) W m s)
  have frame := parts_real_action (identityMat m) m action
  exact realTrace_cycle (adjoint W m s) U W m s
    (parts_congr frame (matMul_id_left _ _ _) (matMul_id_left _ _ _))

#print axioms realTrace_cycle
#print axioms compression_trace

end LeanProofs.IPRA.Analysis.GaussianMatrixEnergy
