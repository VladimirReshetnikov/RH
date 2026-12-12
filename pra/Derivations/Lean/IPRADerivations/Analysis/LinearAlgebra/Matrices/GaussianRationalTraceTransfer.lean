import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalMatrixTrace
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalSquareProduct
import IPRADerivations.Analysis.Polynomials.RootFinding.Characteristic.GaussianCharacteristicFactorBounds
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalRoundedPower

/-! A uniform finite matrix residual controls the trace error after
multiplication by a bounded exact inverse. -/

set_option autoImplicit false
set_option maxHeartbeats 190000

namespace LeanProofs.IPRA.Analysis.GaussianRationalTraceTransfer

open_ipra
open GaussianCharacteristicFactorBounds (entryBounds entryDistances subst_entryBounds subst_entryDistances
  entry_bound_at entry_distance_at)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalMatrixFiniteSums (matrixProduct subst_matrixProduct product_lookup scalarDot scalar_body_at subst_scalarData)
open GaussianRationalMatrixTrace (trace trace_cyclic)
open GaussianRationalFiniteSum (sum)
open GaussianScalarTriangularDeterminant (diagonalBody diagonal_body_at)
open GaussianRationalPermutationSum (recodeBody sum_recode)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSquareProduct (associative_at identity_left_at identity_right_at)
open GaussianScalarIdentityDeterminant (identityEntries subst_identityEntries)
open GaussianTranslatedNonconstant (recode_congr recode_eq)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem product_distance_at (X A C m B R U i j : PTm n)
    (hU : Γ ⊢[PRAAx] le one U) (norms : Γ ⊢[PRAAx] entryBounds X m B)
    (errors : Γ ⊢[PRAAx] entryDistances A C m R U)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] distanceBounded (cell (matrixProduct X A m) i j)
      (cell (matrixProduct X C m) i j) (m*(B*R)) U := by
  refine distance_congr (product_lookup X A m i j hi hj).eqSymm
    (product_lookup X C m i j hi hj).eqSymm (.eqRefl _) (.eqRefl _) ?_
  ipra_qsum_dist (B*R) U [hk] with [hU,norms,errors,hi,hj] using
    [scalarDot,subst_scalarData,subst_entryBounds,subst_entryDistances,one]
  ipra_scope k sh Δ
  have x := entry_bound_at (sh X) (sh m) (sh B) (sh i) k norms hi hk
  have err := entry_distance_at (sh A) (sh C) (sh m) (sh R) (sh U) k (sh j) errors hk hj
  exact distance_congr (scalar_body_at (sh X) (sh A) (sh i) (sh j) k).eqSymm
    (scalar_body_at (sh X) (sh C) (sh i) (sh j) k).eqSymm (.eqRefl _) (.eqRefl _)
    (distance_mul_left_one hU x err)

theorem product_trace_distance (X A C m B R U : PTm n)
    (hU : Γ ⊢[PRAAx] le one U) (norms : Γ ⊢[PRAAx] entryBounds X m B)
    (errors : Γ ⊢[PRAAx] entryDistances A C m R U) :
    Γ ⊢[PRAAx] distanceBounded (trace (matrixProduct X A m) m)
      (trace (matrixProduct X C m) m) (m*(m*(B*R))) U := by
  ipra_qsum_dist (m*(B*R)) U [hi] with [hU,norms,errors] using
    [trace,subst_matrixProduct,subst_entryBounds,subst_entryDistances,one]
  ipra_scope i sh Δ
  exact product_distance_at (sh X) (sh A) (sh C) (sh m) (sh B) (sh R) (sh U) i i hU norms errors hi hi

private theorem trace_left (X W A m : PTm n)
    (left : Γ ⊢[PRAAx] identityEntries (matrixProduct X W m) m) :
    Γ ⊢[PRAAx] trace (matrixProduct X (matrixProduct W A m) m) m ≐ trace A m := by
  refine Prf.eqTrans ?_ (sum_recode diagonalBody m A)
  show Γ ⊢[PRAAx] trace (matrixProduct X (matrixProduct W A m) m) m ≐ sum (recodeBody diagonalBody) m A
  ipra_qsum_congr [hi] with [left] using [trace,subst_matrixProduct,subst_identityEntries,subst_cell]
  ipra_scope i sh Δ
  exact (associative_at (sh X) (sh W) (sh A) (sh m) i i hi hi).eqSymm.eqTrans
    (identity_left_at (matrixProduct (sh X) (sh W) (sh m)) (sh A) (sh m) i i left hi hi)

private theorem trace_right (D X W m : PTm n)
    (right : Γ ⊢[PRAAx] identityEntries (matrixProduct W X m) m) :
    Γ ⊢[PRAAx] trace (matrixProduct X (matrixProduct D W m) m) m ≐ trace D m := by
  refine (trace_cyclic X (matrixProduct D W m) m).eqTrans (Prf.eqTrans ?_ (sum_recode diagonalBody m D))
  show Γ ⊢[PRAAx] trace (matrixProduct (matrixProduct D W m) X m) m ≐ sum (recodeBody diagonalBody) m D
  ipra_qsum_congr [hi] with [right] using [trace,subst_matrixProduct,subst_identityEntries,subst_cell]
  ipra_scope i sh Δ
  exact (associative_at (sh D) (sh W) (sh X) (sh m) i i hi hi).eqTrans
    (identity_right_at (sh D) (matrixProduct (sh W) (sh X) (sh m)) (sh m) i i right hi hi)

/-- The actual multiplication trace differs from the intended trace by
at most the summed, inverse-weighted entrywise conjugation residual. -/
theorem transfer (D W M X m B R U : PTm n) (hU : Γ ⊢[PRAAx] le one U)
    (left : Γ ⊢[PRAAx] identityEntries (matrixProduct X W m) m)
    (right : Γ ⊢[PRAAx] identityEntries (matrixProduct W X m) m)
    (norms : Γ ⊢[PRAAx] entryBounds X m B)
    (errors : Γ ⊢[PRAAx] entryDistances (matrixProduct D W m) (matrixProduct W M m) m R U) :
    Γ ⊢[PRAAx] distanceBounded (trace D m) (trace M m) (m*(m*(B*R))) U :=
  distance_congr (trace_right D X W m right) (trace_left X W M m left) (.eqRefl _) (.eqRefl _)
    (product_trace_distance X (matrixProduct D W m) (matrixProduct W M m) m B R U hU norms errors)

#print axioms transfer

end LeanProofs.IPRA.Analysis.GaussianRationalTraceTransfer
