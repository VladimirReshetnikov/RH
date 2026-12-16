import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalOnesSquare
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalInverseDiagonal
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTensorDiagonal

/-! # Gram matrix after appending one constant row

Appending a row of ones to the identity adds the all-ones matrix
to its Gram matrix. Each column therefore has squared norm two. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalDeterminantOrder

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalSyntheticBounds (natCode natCode_congr natCode_order natCode_add)
open RationalAlgebra (add_congr)
open RationalArgmin (rationalEq subst_rationalLE)
open RationalBlockMatrices (vcatMat subst_vcatMat)
open RationalBlockTriangular (matAdd matAdd_at)
open RationalBorderScale (border subst_border)
open RationalDivision (rationalEq_of_eq rationalEq_symm rationalEq_trans)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)
open RationalPositiveDefiniteInverse (rationalLE_of_rationalEq)
open RationalRowSampling (ones subst_ones)
open private graph_pairing from IPRADerivations.Analysis.LinearAlgebra.Gram.RationalInverseDiagonal

variable {n : ℕ} {Γ : List (Fm PTm n)} {m i p : PTm n}

def augmented (m : PTm n) := vcatMat (identityMat m) (ones m) m one m

ipra_subst augmented [subst_vcatMat,subst_identityMat,subst_ones]

theorem augmented_gram (m : PTm n) :
    Γ ⊢[PRAAx] matEq (metricGram (identityMat (m+one)) (augmented m) (m+one) m)
      (matAdd (identityMat m) (allOnes m) m m) m m :=
  graph_pairing (ones m) (ones m) one m

theorem augmented_diag (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] rationalEq (cell (metricGram (identityMat (m+one)) (augmented m) (m+one) m) i i)
      (natCode two) := by
  refine rationalEq_trans (matEq_at (augmented_gram m) hi hi) (rationalEq_of_eq ?_)
  have unit := identityMat_diag m i i hi hi (.eqRefl _)
  exact (matAdd_at _ _ m m i i hi hi).eqTrans ((add_congr unit (allOnes_at hi hi)).eqTrans
    ((natCode_add one one).eqTrans (natCode_congr (by ipra_ring))))

theorem augmented_cap (hp : Γ ⊢[PRAAx] le two p) (m : PTm n) :
    Γ ⊢[PRAAx] diagLe (metricGram (identityMat (m+one)) (augmented m) (m+one) m) (border p m) m := by
  unfold diagLe
  ipra_enter [hi] with [hp] using [subst_rationalLE,subst_cell,subst_metricGram,
    subst_identityMat,subst_augmented,subst_border]
  exact rationalLE_of_rationalEq (rationalEq_symm (augmented_diag hi))
    (rationalEq_of_eq (border_diag_at _ hi).eqSymm) (natCode_order _ _ hp)

#print axioms augmented_gram
#print axioms augmented_diag
#print axioms augmented_cap

end LeanProofs.IPRA.Analysis.RationalDeterminantOrder
