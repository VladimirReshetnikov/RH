import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeRectTensor
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalScalarRightCancel

/-! # Scalar extensions on residues of rectangular matrices -/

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

open RationalIntegralBlocks (integer_kron)
open RationalSplitColumn (extend)

theorem rectKey_extend (hm : Γ ⊢[PRAAx] le one M)
    (j : Γ ⊢[PRAAx] integerRect J a (q*h)) (u : Γ ⊢[PRAAx] integerRect T a (q*h))
    (x : Γ ⊢[PRAAx] integerRect X q t) (y : Γ ⊢[PRAAx] integerRect Y q t)
    (e : Γ ⊢[PRAAx] rectKey J a (q*h) M ≐ rectKey T a (q*h) M)
    (f : Γ ⊢[PRAAx] rectKey X q t M ≐ rectKey Y q t M) :
    Γ ⊢[PRAAx] rectKey (extend J X a q t h) a (t*h) M ≐ rectKey (extend T Y a q t h) a (t*h) M :=
  rectKey_product hm j u (integer_kron x (integer_identity h)) (integer_kron y (integer_identity h))
    e (rectKey_kron hm x y (integer_identity h) f)

#print axioms rectKey_extend

end LeanProofs.IPRA.Analysis.RationalLatticeBox
