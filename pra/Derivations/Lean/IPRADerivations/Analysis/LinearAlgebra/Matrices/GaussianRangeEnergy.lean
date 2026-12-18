import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRangeKernel
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalEnergyOverlap

/-! # The energy of a compressed real operator

When the realified range projector is K ⊗ I₂, the Gaussian
squared norm of W* U W equals the trace pairing of K with U K Uᵀ.
This equality only needs the projector formula. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.GaussianMatrixEnergy

open_ipra
open GaussianRationalRowIndependence (transpose)
open GaussianRationalSyntheticBounds (natCode)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalBlockAlgebraLiftExchange (ratEq_cancel_left selfAdjoint_mul_adjoint_right)
open RationalDivision (rationalEq_of_eq)
open RationalIdentityMetric (sym pivots)
open RationalKroneckerProduct (matKron matKron_id transpose_matKron matKron_congr_matEq
  symmetric_matKron product_id_right)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace matTrace_congr_matEq)
open RationalMetricTraceInequalities (rectMetricAdjoint rectMetricAdjoint_mul selfAdjoint_congr_matEq)
open RationalNaturalScaling (nat_nonzero)
open RationalPositiveDefiniteEquivalence (positivePivots_matKron)
open RationalPositiveDefiniteInverse (symmetric_to_matEq_transpose)
open RationalProjectedEnergy (energy overlap_eq)
open RationalSymmetricFactorization (symmetric positivePivots symmetric_positive_nonzero)
open private trace_double from IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRangeKernel

variable {n : ℕ} {Γ : List (Fm PTm n)} {W K m s : PTm n}

private theorem metric_sym (m : PTm n) : Γ ⊢[PRAAx] symmetric (sourceMetric m) (m*two) :=
  symmetric_matKron _ _ _ _ (sym m) (sym two)

private theorem metric_pos (m : PTm n) : Γ ⊢[PRAAx] positivePivots (sourceMetric m) (m*two) :=
  positivePivots_matKron _ _ _ _ (sym m) (pivots m) (sym two) (pivots two)

private theorem transpose_double (U m : PTm n) :
    let k := m*two
    Γ ⊢[PRAAx] matEq (transpose (matKron U (identityMat two) m m two two) k k)
      (matKron (transpose U m m) (identityMat two) m m two two) k k :=
  matEq_trans (transpose_matKron _ _ _ _ _ _)
    (matKron_congr_matEq (matEq_refl _ _ _) (symmetric_to_matEq_transpose (sym two)))

theorem range_transpose (h : Γ ⊢[PRAAx] rangeKernel W K m s) :
    Γ ⊢[PRAAx] rangeKernel W (transpose K m m) m s := by
  have hs := selfAdjoint_mul_adjoint_right (Γ := Γ) _ _ (realified W m s) _ _
    (metric_sym m) (metric_sym s) (symmetric_positive_nonzero _ _ (metric_sym s) (metric_pos s))
  have e := selfAdjoint_congr_matEq h hs
  have id := matKron_id (Γ := Γ) m two
  refine matEq_trans h (matEq_trans ?_ (transpose_double _ _))
  refine matEq_trans (matEq_symm (matMul_id_left _ _ _)) ?_
  exact matEq_trans (matMul_congr_left _ _ _ _ (matEq_symm id))
    (matEq_trans e (matEq_trans (matMul_congr_right _ _ _ _ id) (matMul_id_right _ _ _)))

def pushed (U K m : PTm n) := matMul (matMul U K m m m) (transpose U m m) m m m

theorem pushed_energy (U : PTm n) (h : Γ ⊢[PRAAx] rangeKernel W K m s) :
    let V := matKron U (identityMat two) m m two two
    let Y := matMul V (realified W m s) (m*two) (m*two) (s*two)
    Γ ⊢[PRAAx] matEq (energy (sourceMetric m) (sourceMetric s) Y (m*two) (s*two))
      (matKron (pushed U K m) (identityMat two) m m two two) (m*two) (m*two) := by
  intro V Y
  let A := realified W m s
  let B := sourceAdjoint (identityMat m) W m s
  let d := m*two
  let t := s*two
  have adj := rectMetricAdjoint_mul (Γ := Γ) (sourceMetric m) (sourceMetric m) (sourceMetric s) V A d d t
    (symmetric_positive_nonzero _ _ (metric_sym m) (metric_pos m))
  have tr := matEq_trans (adjoint_of_identity V (matKron_id m two)) (transpose_double U m) (Γ := Γ)
  refine matEq_trans (matMul_congr_right Y _ _ _ adj) ?_
  refine matEq_trans (matEq_symm (matMul_assoc Y B _ d t d d)) ?_
  have left := matEq_trans (matMul_assoc V A B d d t d)
    (matEq_trans (matMul_congr_right V _ _ _ h) (product_id_right _ _ _ _ _ _))
  exact matEq_trans (matMul_congr_left _ _ _ _ left)
    (matEq_trans (matMul_congr_right _ _ _ _ tr) (product_id_right _ _ _ _ _ _))

theorem compression_energy (U : PTm n) (h : Γ ⊢[PRAAx] rangeKernel W K m s) :
    Γ ⊢[PRAAx] rationalEq (total (compressed (identityMat m) W U m s) s s)
      (matTrace (matMul (transpose K m m) (pushed U K m) m m m) m) := by
  let A := realified W m s
  let V := matKron U (identityMat two) m m two two
  let Y := matMul V A (m*two) (m*two) (s*two)
  have e := matEq_trans (matEq_symm (matMul_assoc (sourceAdjoint (identityMat m) W m s) V A _ _ _ _))
    (compressed_realified _ _ _ _ _) (Γ := Γ)
  have z := norm_eq_total (matKron_id s two) e (coordinates _ _ _)
  apply ratEq_cancel_left _ _ _ (nat_nonzero two Common.one_le_two)
  apply rationalEq_of_eq
  refine z.eqSymm.eqTrans ((overlap_eq A Y (metric_sym m) (metric_pos m) (metric_sym s) (metric_pos s)).eqSymm.eqTrans ?_)
  refine (matTrace_congr_matEq (matMul_congr_left _ _ _ _ (range_transpose h))).eqTrans ?_
  refine (matTrace_congr_matEq (matMul_congr_right _ _ _ _ (pushed_energy U h))).eqTrans ?_
  exact (matTrace_congr_matEq (product_id_right _ _ _ _ _ _)).eqTrans (trace_double _ _)

#print axioms range_transpose
#print axioms pushed_energy
#print axioms compression_energy

end LeanProofs.IPRA.Analysis.GaussianMatrixEnergy
