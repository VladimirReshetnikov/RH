import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeRectTranspose
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftChainExchange

/-! # The packed Gram matrix depends only on the two input residues -/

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

open RationalDualRetraction (integer_transpose)

theorem gram_integral (g : Γ ⊢[PRAAx] integerMatrix G q) (x : Γ ⊢[PRAAx] integerRect X q t) :
    Γ ⊢[PRAAx] integerMatrix (metricGram G X q t) t :=
  integer_mul (integer_mul (integer_transpose x) g) x

theorem rectKey_gram (hm : Γ ⊢[PRAAx] le one M)
    (g : Γ ⊢[PRAAx] integerMatrix G q) (h : Γ ⊢[PRAAx] integerMatrix H q)
    (x : Γ ⊢[PRAAx] integerRect X q t) (y : Γ ⊢[PRAAx] integerRect Y q t)
    (e : Γ ⊢[PRAAx] rectKey G q q M ≐ rectKey H q q M)
    (f : Γ ⊢[PRAAx] rectKey X q t M ≐ rectKey Y q t M) :
    Γ ⊢[PRAAx] rectKey (metricGram G X q t) t t M ≐ rectKey (metricGram H Y q t) t t M :=
  rectKey_product hm (integer_mul (integer_transpose x) g) (integer_mul (integer_transpose y) h)
    x y (rectKey_product hm (integer_transpose x) (integer_transpose y) g h
      (rectKey_transpose hm x y f) e) f

#print axioms rectKey_gram

end LeanProofs.IPRA.Analysis.RationalLatticeBox
