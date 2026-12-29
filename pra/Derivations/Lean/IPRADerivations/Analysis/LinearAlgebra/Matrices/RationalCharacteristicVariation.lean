import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianCharacteristicBoundary
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalTraceDeterminant

/-! # Characteristic coefficient recurrence over the rationals

Project the coefficient identity onto the real axis. Only the trace
multiplier must be real, so the argument needs no assertion about the
imaginary coordinates of the determinant coefficients. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.Analysis.RationalCharacteristicVariation

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianCharacteristicVariation (buffer subst_buffer coefficient_zero coefficient_step coefficient_end)
open GaussianRationalCharacteristicPolynomial (polynomial subst_polynomial polynomial_monic)
open GaussianRationalHorner (qadd qmul)
open GaussianRationalMatrixFiniteSums (matrixProduct)
open GaussianRationalMatrixTrace (trace)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRightMapCode (right_map_square)
open RationalAlgebra (add_congr multiply_commutative)
open RationalArithmetic (add multiply)
open RationalGaussianEmbedding (scalarZero scalarOne embed_one)
open RationalGaussianProduct (standard trace_embedding)
open RationalGaussianRealPart (real_zero real_add real_product)
open RationalMatrixAlgebra (matMul matrix_matMul)
open RationalMatrixTraceAndProjectors (matTrace)
open RationalNormalForm (normalize_fixed_point normalize_well_formed)
open RationalRowSpanGaussianEmbedding (matrix subst_matrix)

variable {n : ℕ} {Γ : List (Fm PTm n)} {i m : PTm n}

def coeff (A m i : PTm n) :=
  fstT (entry (polynomial (matrix A m m) m) i)

def value (A B m i : PTm n) :=
  fstT (entry (buffer (matrix A m m) (matrix B m m) m) i)

ipra_subst coeff [subst_entry,subst_polynomial,subst_matrix]
ipra_subst value [subst_entry,subst_buffer,subst_matrix]

theorem coeff_zero (A m : PTm n) :
    Γ ⊢[PRAAx] coeff A m zero ≐ scalarOne :=
  (congrFst (polynomial_monic (matrix A m m) m)).eqTrans
    (((congrFst embed_one).eqSymm.eqTrans (fst_pair _ _)).eqTrans
      (normalize_fixed_point _ (normalize_well_formed _ _ (le_refl one))))

theorem value_zero (A B m : PTm n) :
    Γ ⊢[PRAAx] value A B m zero ≐ scalarZero :=
  (congrFst (coefficient_zero (matrix A m m) (matrix B m m) m)).eqTrans real_zero

private theorem project_step (A B m i : PTm n) :
    Γ ⊢[PRAAx] fstT (qadd
      (entry (buffer (matrix A m m) (matrixProduct (matrix A m m) (matrix B m m) m) m) i)
      (qmul (trace (matrix B m m) m) (entry (polynomial (matrix A m m) m) i))) ≐
      add (value A (matMul A B m m m) m i) (multiply (matTrace B m) (coeff A m i)) := by
  refine (real_add _ _).eqTrans (add_congr ?_ ?_)
  · have e := (matrix_matMul (Γ := Γ) A B m m m).eqTrans (right_map_square _ _ _)
    unfold value
    ipra_rw [e] using [subst_fstT,subst_entry,subst_buffer]
  · have t := trace_embedding (standard (Γ := Γ) B m m)
    refine (congrFst ((qmul_congr t.eqSymm (.eqRefl _)).eqTrans (qmul_commutative _ _))).eqTrans ?_
    exact (real_product _ _).eqTrans (multiply_commutative _ _)

theorem value_succ (A B : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] value A B m (succ i) ≐
      add (value A (matMul A B m m m) m i) (multiply (matTrace B m) (coeff A m i)) :=
  (congrFst (coefficient_step (matrix A m m) (matrix B m m) hi)).eqTrans (project_step A B m i)

theorem value_end (A B m : PTm n) :
    Γ ⊢[PRAAx] scalarZero ≐
      add (value A (matMul A B m m m) m m) (multiply (matTrace B m) (coeff A m m)) :=
  real_zero.eqSymm.eqTrans
    ((congrFst (coefficient_end (matrix A m m) (matrix B m m) m)).eqTrans (project_step A B m m))

#print axioms coeff_zero
#print axioms value_zero
#print axioms value_succ
#print axioms value_end

end LeanProofs.IPRA.Analysis.RationalCharacteristicVariation
