import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeRectRight

/-! # Fixing a rectangular system of columns modulo a level -/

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

def fixesColumns (Z X M q t : PTm n) :=
  rectKey (matMul X Z q q t) q t M ≐ rectKey Z q t M

ipra_subst fixesColumns [subst_rectKey,subst_matMul]

theorem fixesColumns_id (hm : Γ ⊢[PRAAx] le one M) (z : Γ ⊢[PRAAx] integerRect Z q t) :
    Γ ⊢[PRAAx] fixesColumns Z (identityMat q) M q t :=
  rectKey_congr hm (integer_mul (integer_identity q) z) z (matMul_id_left Z q t)

theorem fixesColumns_mul (hm : Γ ⊢[PRAAx] le one M) (z : Γ ⊢[PRAAx] integerRect Z q t)
    (x : Γ ⊢[PRAAx] integerMatrix X q) (y : Γ ⊢[PRAAx] integerMatrix Y q)
    (p : Γ ⊢[PRAAx] fixesColumns Z X M q t) (r : Γ ⊢[PRAAx] fixesColumns Z Y M q t) :
    Γ ⊢[PRAAx] fixesColumns Z (matMul X Y q q q) M q t := by
  have e := rectKey_congr hm (integer_mul (integer_mul x y) z) (integer_mul x (integer_mul y z))
    (matMul_assoc X Y Z q q q t)
  exact e.eqTrans ((rectKey_mul_left hm x (integer_mul y z) z r).eqTrans p)

#print axioms fixesColumns_mul

end LeanProofs.IPRA.Analysis.RationalLatticeBox
