import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalStarAlgebraTraceForm

/-! # Separation of rectangular matrices by the trace pairing

Cyclicity reduces the product with a matrix unit to a one by one
matrix. The test works for arbitrary rational codes and empty shapes. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.Analysis.RationalMatrixTraceAndProjectors

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRowIndependence (transpose transpose_lookup)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalDivision (rationalEq_trans rationalEq_symm rationalEq_of_eq)
open RationalLocalOptimalCarry (transpose_matMul transpose_transpose)
open RationalMatrixAlgebra
open RationalOrthogonalBasis (matTrace_one)
open RationalStarAlgebraTraceForm (stdCol matMul_stdCol colOfMat_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B d m i j : PTm n}

def traceTests (A B d m : PTm n) :=
  Fm.all (let a := Syn.shift d
          let b := Syn.shift m
          rationalEq (matTrace (matMul (Syn.shift A) (var 0) a b a) a)
            (matTrace (matMul (Syn.shift B) (var 0) a b a) a))

ipra_subst traceTests [Syn.shift_subst,Syn.subst_shift,subst_matMul,subst_matTrace,subst_rationalEq]

theorem trace_test_at (tests : Γ ⊢[PRAAx] traceTests A B d m) (W : PTm n) :
    Γ ⊢[PRAAx] rationalEq (matTrace (matMul A W d m d) d) (matTrace (matMul B W d m d) d) := by
  ipra_elim tests at W using [traceTests,subst_matMul,subst_matTrace,subst_rationalEq]

theorem trace_unit_entry (A : PTm n) (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j m) :
    let W := matMul (stdCol m j) (transpose (stdCol d i) d one) m one d
    Γ ⊢[PRAAx] rationalEq (matTrace (matMul A W d m d) d) (cell A i j) := by
  intro W
  let U := matMul A (stdCol m j) d m one
  let R := transpose (stdCol d i) d one
  have flip := matEq_trans (transpose_matMul (Γ := Γ) R U one d one)
    (matEq_trans (matMul_congr_right _ one d one (transpose_transpose (stdCol d i) d one))
      (matMul_stdCol (transpose U d one) one d i hi))
  have eq := (matTrace_congr_matEq (matMul_assoc (Γ := Γ) A (stdCol m j) R d m one d)).eqSymm
  have rot := (matTrace_mul_cyclic (Γ := Γ) U R d one).eqTrans
    ((matTrace_transpose (matMul R U one d one) one).eqSymm.eqTrans (matTrace_congr_matEq flip))
  have z : Γ ⊢[PRAAx] lt zero one := le_refl one
  have pick := (colOfMat_at (Γ := Γ) (transpose U d one) i one zero z).eqTrans
    (transpose_lookup U d one zero i z hi)
  have col := matEq_at (matMul_stdCol A d m j hj) hi z
  exact rationalEq_trans (rationalEq_of_eq (eq.eqTrans rot))
    (rationalEq_trans (matTrace_one _) (rationalEq_trans (rationalEq_of_eq pick)
      (rationalEq_trans col (rationalEq_of_eq (colOfMat_at A j d i hi)))))

theorem matEq_of_trace_tests (tests : Γ ⊢[PRAAx] traceTests A B d m) :
    Γ ⊢[PRAAx] matEq A B d m := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [tests] using [subst_traceTests,subst_cell,subst_rationalEq]
  exact rationalEq_trans (rationalEq_symm (trace_unit_entry _ hi hj))
    (rationalEq_trans (trace_test_at tests _) (trace_unit_entry _ hi hj))

#print axioms trace_unit_entry
#print axioms matEq_of_trace_tests

end LeanProofs.IPRA.Analysis.RationalMatrixTraceAndProjectors
