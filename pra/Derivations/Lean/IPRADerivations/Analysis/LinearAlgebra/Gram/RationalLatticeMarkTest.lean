import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeMarkCodes

/-! # Bounded test for the two source keys and the position of a lift -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.Analysis.RationalLatticeBox

open_ipra
open RationalMatrixAlgebra
open RationalIntegralBlocks (integerRect integer_mul integer_identity)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalMatrixTraceAndProjectors (metricGram)

variable {n : ℕ} {Γ : List (Fm PTm n)} {M q t k i j X : PTm n}

variable {Y Z a b c d G H U V J T h : PTm n}

open RationalMatrixTraceAndProjectors (subst_metricGram)
open RationalIntegralBlocks (subst_integerRect)
open RationalDeterminantPrimeIntegral (subst_integerMatrix)
variable {A B : PTm n}

open RationalSplitColumn (extend extend_integer extend_compose extend_product subst_extend
  respects respects_identity)

open RationalSplitColumn (CosetTable)
variable {K L : PTm n}

open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm bit formula bit_subst bit_nonzero_iff)

open RationalSplitColumn.OrbitMap (integerB)

def hasMarkB (g j G J X Z M q t h m : PTm n) : BFm n :=
  .and (integerB G q) (.and (integerRectB J q (q*h))
    (.and (.eq (rectKey G q q M) g) (.and (.eq (rectKey J q (q*h) M) j)
      (.eq (labelAt g j Z X M q t h) m))))

theorem formula_hasMarkB (g j G J X Z M q t h m : PTm n) :
    formula (hasMarkB g j G J X Z M q t h m) = hasMark g j G J X Z M q t h m := rfl

#print axioms formula_hasMarkB

end LeanProofs.IPRA.Analysis.RationalLatticeBox
