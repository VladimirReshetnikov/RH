import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSourceColumns
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSharedListRows
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderComplement

/-! # Change the width of the full and final source columns

Only the two source lists and the last pair of columns depend on the
presentation of the width. Keep the test columns fixed. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Analysis.RationalIntegralPlane

open_ipra
open RationalBlockMatrices (subst_hcatMat subst_subMat subst_vcatMat)
open RationalBlockPartitions (subst_upper subst_lower)
open RationalBlockTriangular (zeroMat subst_zeroMat subst_matNeg subst_matAdd)
open RationalBorderMetric (cross subst_cross reduced)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (subst_metricGram)
open RationalMetricGraph (subst_inclusion)
open RationalMetricGraph.Coordinates (lastPair)
open RationalPositiveDefiniteInverse (subst_ratInv)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G K X p h r d V m w A : PTm n}

def sourceLast (X p h r d : PTm n) :=
  lastPair (inclusions p h r) (sourceColumns X p h r d) d r h

ipra_subst sourceColumns [subst_matMul,subst_ratInv,inclusions,subst_vcatMat,
  subst_zeroMat,subst_lower,subst_upper]
ipra_subst sourcePair [subst_sourceColumns,subst_matNeg,subst_subMat,subst_hcatMat,
  inclusions,subst_vcatMat,subst_zeroMat,subst_lower,subst_upper]
ipra_subst sourceLast [lastPair,subst_sourceColumns,subst_inclusion,subst_hcatMat,subst_matMul,
  inclusions,subst_vcatMat,subst_zeroMat,subst_lower,subst_upper]

theorem source_perp_width (width : Γ ⊢[PRAAx] r ≐ w)
    (perp : Γ ⊢[PRAAx] matEq (cross G (sourcePair X p h r d) V d (r+r) m)
      (zeroMat (r+r) m) (r+r) m) :
    Γ ⊢[PRAAx] matEq (cross G (sourcePair X p h w d) V d (w+w) m)
      (zeroMat (w+w) m) (w+w) m := by
  ipra_rw [← width] using [subst_matEq,subst_cross,subst_sourcePair,subst_zeroMat]
  exact perp

theorem source_reduced_width (width : Γ ⊢[PRAAx] r ≐ w)
    (eq : Γ ⊢[PRAAx] matEq (reduced G K (sourceLast X p h w d) V d (h+h) m) A m m) :
    Γ ⊢[PRAAx] matEq (reduced G K (sourceLast X p h r d) V d (h+h) m) A m m := by
  ipra_rw [width] using [subst_matEq,reduced,subst_matAdd,subst_metricGram,subst_cross,subst_sourceLast]
  exact eq

#print axioms source_perp_width
#print axioms source_reduced_width

end LeanProofs.IPRA.Analysis.RationalIntegralPlane
