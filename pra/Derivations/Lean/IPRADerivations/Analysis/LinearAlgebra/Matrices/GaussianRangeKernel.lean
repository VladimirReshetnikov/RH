import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianCompressionTrace
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianStableColumns
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockAlgebraLiftExchange

/-! # Stability and traces from a real range projector

If the realified range projector is K ⊗ I₂, then only K matters
for stability and traces against real operators. A column isometry
then determines the trace of K without a separate rank calculation. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.GaussianMatrixEnergy

open_ipra
open GaussianRationalSyntheticBounds (natCode natCode_multiply)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalAlgebra (multiply_congr multiply_commutative)
open RationalBlockAlgebraLiftExchange (ratEq_cancel_left)
open RationalCyclicAction (commutes)
open RationalDivision (rationalEq_of_eq)
open RationalKroneckerProduct (matKron subst_matKron matKron_congr_matEq matTrace_matKron product_id_right)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace matTrace_id matTrace_mul_cyclic matTrace_congr_matEq)
open RationalNaturalScaling (nat_nonzero)
open RationalRealification (trace_realify)

variable {n : ℕ} {Γ : List (Fm PTm n)} {W K m s U : PTm n}

def rangeKernel (W K m s : PTm n) :=
  matEq (rangeProjector W m s) (matKron K (identityMat two) m m two two) (m*two) (m*two)

ipra_subst rangeKernel [subst_matEq,subst_rangeProjector,subst_matKron,subst_identityMat]

theorem stable_of_range (h : Γ ⊢[PRAAx] rangeKernel W K m s)
    (e : Γ ⊢[PRAAx] commutes K U m) :
    Γ ⊢[PRAAx] stableColumns W m s U := by
  refine matEq_trans (matMul_congr_left _ _ _ _ h)
    (matEq_trans ?_ (matEq_symm (matMul_congr_right _ _ _ _ h)))
  exact matEq_trans (product_id_right _ _ _ _ _ _)
    (matEq_trans (matKron_congr_matEq e (matEq_refl _ _ _)) (matEq_symm (product_id_right _ _ _ _ _ _)))

private theorem trace_double (K m : PTm n) :
    Γ ⊢[PRAAx] matTrace (matKron K (identityMat two) m m two two) (m*two) ≐
      multiply (natCode two) (matTrace K m) :=
  (matTrace_matKron _ _ _ _).eqTrans
    ((multiply_congr (.eqRefl _) (matTrace_id two)).eqTrans (multiply_commutative _ _))

theorem trace_of_range (h : Γ ⊢[PRAAx] rangeKernel W K m s)
    (gram : Γ ⊢[PRAAx] columnGram W m s) :
    Γ ⊢[PRAAx] rationalEq (matTrace K m) (natCode s) := by
  apply ratEq_cancel_left _ _ _ (nat_nonzero two Common.one_le_two)
  apply rationalEq_of_eq
  refine (trace_double _ _).eqSymm.eqTrans ((matTrace_congr_matEq h).eqSymm.eqTrans ?_)
  refine (matTrace_mul_cyclic _ _ _ _).eqTrans ((matTrace_congr_matEq (orthonormal_of_gram gram)).eqTrans ?_)
  exact (matTrace_id _).eqTrans ((natCode_multiply _ _).eqSymm.eqTrans (multiply_commutative _ _))

theorem compression_of_range (U : PTm n) (h : Γ ⊢[PRAAx] rangeKernel W K m s) :
    Γ ⊢[PRAAx] rationalEq (realTrace (compressed (identityMat m) W U m s) s)
      (matTrace (matMul U K m m m) m) := by
  let A := realified W m s
  let L := sourceAdjoint (identityMat m) W m s
  let V := matKron U (identityMat two) m m two two
  apply ratEq_cancel_left _ _ _ (nat_nonzero two Common.one_le_two)
  apply rationalEq_of_eq
  refine (trace_realify _ _ _).eqSymm.eqTrans
    ((matTrace_congr_matEq (compressed_realified _ _ _ _ _)).eqSymm.eqTrans ?_)
  refine (matTrace_congr_matEq (matMul_assoc L V A _ _ _ _)).eqTrans
    ((matTrace_mul_cyclic _ _ _ _).eqTrans ?_)
  refine (matTrace_congr_matEq (matMul_assoc V A L _ _ _ _)).eqTrans ?_
  exact (matTrace_congr_matEq (matMul_congr_right V _ _ _ h)).eqTrans
    ((matTrace_congr_matEq (product_id_right _ _ _ _ _ _)).eqTrans (trace_double _ _))

#print axioms stable_of_range
#print axioms trace_of_range
#print axioms compression_of_range

end LeanProofs.IPRA.Analysis.GaussianMatrixEnergy
