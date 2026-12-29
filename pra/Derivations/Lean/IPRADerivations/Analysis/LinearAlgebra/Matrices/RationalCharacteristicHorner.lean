import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCharacteristicVariation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalHornerTrace

/-! # Horner evaluation of the characteristic coefficients

The leading-first coefficient program uses the matrix size as its
degree. Its trace against B advances by sending B to AB and adding
the next coefficient times the trace of B. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 17500

namespace LeanProofs.IPRA.Analysis.RationalCharacteristicVariation

open_ipra

open RationalArithmetic (add multiply)
open RationalBlockTriangular (zeroMat)
open RationalGaussianEmbedding (scalarOne scalarZero)
open RationalMatrixAlgebra
open RationalMatrixHorner (scalarHorner subst_scalarHorner scalarHorner_zero
  trace_scalarHorner_succ trace_zero)
open RationalMatrixTraceAndProjectors (matTrace matTrace_congr_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {m i : PTm n}

def coefficients : PTm 2 := coeff (fstT (var 1)) (sndT (var 1)) (var 0)

def partialValue (A m i : PTm n) := scalarHorner coefficients A m m (pairT A m) i

ipra_subst partialValue [subst_scalarHorner]

theorem coefficients_at (A m i : PTm n) :
    Γ ⊢[PRAAx] inst2 coefficients i (pairT A m) ≐ coeff A m i := by
  ipra_eval! [coefficients,subst_coeff]

theorem coefficients_monic (A m : PTm n) :
    Γ ⊢[PRAAx] inst2 coefficients zero (pairT A m) ≐ scalarOne :=
  (coefficients_at A m zero).eqTrans (coeff_zero A m)

theorem partial_zero (A B m : PTm n) :
    Γ ⊢[PRAAx] matTrace (matMul (partialValue A m zero) B m m m) m ≐ scalarZero :=
  (matTrace_congr_matEq (matMul_congr_left B m m m
    (scalarHorner_zero coefficients A m m (pairT A m)))).eqTrans (trace_zero B m)

theorem partial_succ (A B : PTm n) (hi : Γ ⊢[PRAAx] le i m) :
    Γ ⊢[PRAAx] matTrace (matMul (partialValue A m (succ i)) B m m m) m ≐
      add (matTrace (matMul (partialValue A m i) (matMul A B m m m) m m m) m)
        (multiply (matTrace B m) (coeff A m i)) :=
  (trace_scalarHorner_succ coefficients A B m (pairT A m) hi).eqTrans
    (RationalAlgebra.add_congr (.eqRefl _) (RationalAlgebra.multiply_congr (.eqRefl _) (coefficients_at _ _ _)))

#print axioms coefficients_at
#print axioms coefficients_monic
#print axioms partial_zero
#print axioms partial_succ

end LeanProofs.IPRA.Analysis.RationalCharacteristicVariation
