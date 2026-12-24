import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCosetMembership
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDigitOffset

/-! # The block of a grid offset is the coset of the translated point

Take the refinement factor to be the absolute determinant. The block
number depends only on the offset, independently of the coarse word
and of the integral center before dilation. -/

set_option autoImplicit false
set_option maxRecDepth 9600

namespace LeanProofs.IPRA.Analysis.RationalCosetCode

open_ipra
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalIntegralAdjugate (weight)
open RationalIntegralBlocks (integerRect)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

open RationalDigitColumns (refined offset integer_refined)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A d C L r : PTm n}

theorem quotient_of_refined (w : PTm n) (ia : Γ ⊢[PRAAx] integerMatrix A d)
    (nz : Γ ⊢[PRAAx] nonzero (determinant A d)) (hd : Γ ⊢[PRAAx] le one d)
    (hC : Γ ⊢[PRAAx] integerRect C d one) (hL : Γ ⊢[PRAAx] le one L)
    (hr : Γ ⊢[PRAAx] lt r (pw (weight A d) d)) :
    Γ ⊢[PRAAx] quo (inst2 key r (pairT A d)) (width A d) ≐
      code A d (refined C d L (weight A d) w r) := by
  have same := offset w hC hL nz hr
  exact (congrAp2 quoF (congrInst2 key same.eqSymm (.eqRefl _)) (.eqRefl _)).eqTrans
    (quotient_of_residue ia nz hd (integer_refined _ _ _ _ hC))

#print axioms quotient_of_refined

end LeanProofs.IPRA.Analysis.RationalCosetCode
