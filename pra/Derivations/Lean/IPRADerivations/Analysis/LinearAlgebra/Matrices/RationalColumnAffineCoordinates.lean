import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRegularAffineLine
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnComparison
import IPRADerivations.Core.SignedLinearCombination

/-! # Signed coordinates along an integral affine line

A column that represents the same vector as P + iQ has signed
coordinates given by the same affine functions of i. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalColumnComparison

open_ipra
open RationalAffineDeterminant (column integer_column)
open RationalBlockTriangular (matAdd matAdd_at)
open RationalImageTransport (integer_scale)
open RationalIntegralBlocks (integerRect integer_add integer_at)
open RationalMatrixAlgebra (matEq)
open RationalRepresentationOrder (represents_numerator_of_denominator_one)
open RationalRepresentations (scalar_add_same)
open private read_value from IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnHeightTriangle

variable {n : ℕ} {Γ : List (Fm PTm n)} {P Q X d i j : PTm n}

theorem coord_add (hp : Γ ⊢[PRAAx] integerRect P d one)
    (hq : Γ ⊢[PRAAx] integerRect Q d one) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] ZT.eq (coord (matAdd P Q d one) j) (coord P j + coord Q j) := by
  have a := represents_numerator_of_denominator_one (integer_at hp hj (le_refl one))
  have b := represents_numerator_of_denominator_one (integer_at hq hj (le_refl one))
  exact ZT.derive (read_value (integer_at (integer_add hp hq) hj (le_refl one))
    (scalar_add_same _ _ _ _ one (le_refl one) a b) (matAdd_at _ _ _ _ _ _ hj (le_refl one)))

theorem coord_affine (i : PTm n) (hp : Γ ⊢[PRAAx] integerRect P d one)
    (hq : Γ ⊢[PRAAx] integerRect Q d one) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] ZT.eq (coord (column P Q d i) j) (coord P j + ZT.ofNat i * coord Q j) := by
  unfold column
  ipra_zlc coord_add hp (integer_scale i hq) hj + coord_scale i hq hj

theorem coord_affine_of_matEq (ix : Γ ⊢[PRAAx] integerRect X d one)
    (hp : Γ ⊢[PRAAx] integerRect P d one) (hq : Γ ⊢[PRAAx] integerRect Q d one)
    (eq : Γ ⊢[PRAAx] matEq X (column P Q d i) d one) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] ZT.eq (coord X j) (coord P j + ZT.ofNat i * coord Q j) :=
  ZT.eq_trans (coord_eq ix (integer_column i hp hq) eq hj) (coord_affine i hp hq hj)

#print axioms coord_add
#print axioms coord_affine
#print axioms coord_affine_of_matEq

end LeanProofs.IPRA.Analysis.RationalColumnComparison
