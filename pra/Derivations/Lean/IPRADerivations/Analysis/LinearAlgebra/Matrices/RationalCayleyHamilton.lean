import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCharacteristicIdentity

/-! # Cayley–Hamilton for rational matrices of variable size in iPRA

The leading coefficient is one. The remaining m coefficients are
read from the same characteristic determinant, taking the real part
of its Gaussian coefficients. Every trace test of the evaluated
polynomial vanishes, hence so does the matrix. Both the matrix code
and its dimension are quantified inside the closed sentence. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 29000

namespace LeanProofs.IPRA.Analysis.RationalCharacteristicVariation

open_ipra

open RationalArgmin (subst_rationalEq)
open RationalBlockTriangular (zeroMat subst_zeroMat)
open RationalDivision (rationalEq_of_eq)
open RationalGaussianEmbedding (scalarOne subst_scalarOne)
open RationalMatrixAlgebra (matEq subst_matEq subst_matMul)
open RationalMatrixHorner (scalarHorner subst_scalarHorner trace_zero)
open RationalMatrixTraceAndProjectors (matEq_of_trace_tests traceTests subst_matTrace)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def monicAnnihilator (F : PTm 2) (A m d y : PTm n) :=
  inst2 F zero y ≐ scalarOne ⋏ matEq (scalarHorner F A m d y (succ d)) (zeroMat m m) m m

ipra_subst monicAnnihilator [subst_inst2,subst_scalarOne,subst_matEq,subst_scalarHorner,subst_zeroMat]

theorem cayley_hamilton (A m : PTm n) :
    Γ ⊢[PRAAx] matEq (partialValue A m (succ m)) (zeroMat m m) m m := by
  apply matEq_of_trace_tests
  unfold traceTests
  ipra_enter [] using [subst_rationalEq,subst_matTrace,subst_matMul,subst_partialValue,subst_zeroMat]
  exact rationalEq_of_eq ((trace_characteristic _ _ _).eqTrans (trace_zero _ _).eqSymm)

theorem characteristic_monic_annihilator (A m : PTm n) :
    Γ ⊢[PRAAx] monicAnnihilator coefficients A m m (pairT A m) :=
  .andI (coefficients_monic A m) (cayley_hamilton A m)

theorem cayley_hamilton_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 2
    (monicAnnihilator coefficients (var 0) (var 1) (var 1) (pairT (var 0) (var 1))) :=
  closeUniv 2 (characteristic_monic_annihilator _ _)

#print axioms cayley_hamilton
#print axioms characteristic_monic_annihilator
#print axioms cayley_hamilton_closed

end LeanProofs.IPRA.Analysis.RationalCharacteristicVariation
