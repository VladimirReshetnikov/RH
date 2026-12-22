import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalSignedInteger
import IPRADerivations.Analysis.LinearAlgebra.DifferenceTensor.SpreadRamifiedEnergy
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIndependentColumns

/-! # Euclidean squared length of a signed integer column

A column encoded by normalized signed integers has rational quadratic
form equal to the natural sum of the squares of their absolute values. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSignedEnergy

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRowIndependence (transpose transpose_lookup subst_transpose)
open GaussianRationalRowSpan (columnData subst_columnData)
open RationalIntegerNormalization (normalize subst_normalize)
open RationalSignedInteger (natCode subst_natCode)
open RationalRowSpanGaussianEmbedding (columnBody column_body_at combinationAt)
open RationalMatrixAlgebra
open RationalFiniteSum (subst_term)
open RationalAlgebra (multiply_congr)
open SpreadRamifiedDifference (square square_at energy)
open RationalPositiveDefiniteInverse (quadForm bilinearForm)
open RationalArgmin (rationalEq)
open RationalDivision (rationalEq_trans rationalEq_of_eq)

variable {n : ℕ} {Γ : List (Fm PTm n)}

export RationalSignedInteger (signed_square natural_sum)

def signedColumn (a : ZB) (V m x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    cell (Syn.shift V) (var 0) zero ≐ normalize (a.val (var 0) (Syn.shift x)) one)

theorem signed_norm (a : ZB) (V m x : PTm n) (h : Γ ⊢[PRAAx] signedColumn a V m x) :
    Γ ⊢[PRAAx] rationalEq (quadForm (identityMat m) V m) (natCode (energy a m x)) := by
  let U := transpose V m one
  have pos : Γ ⊢[PRAAx] lt zero one := le_refl one
  refine rationalEq_trans (matEq_at (matMul_congr_left V one m one (matMul_id_right U one m))
    pos pos) (rationalEq_of_eq ?_)
  refine (matMul_cell U V one m one zero zero pos pos).eqTrans ?_
  refine natural_sum columnBody (square a) m (columnData V (entry U zero) zero) x ?_
  unfold U
  ipra_enter [hi] using [subst_term,subst_columnData,subst_transpose,subst_entry,subst_natCode]
  ipra_scope i sh Δ shifting [V,m,x]
  have signed := h.allOpen.wk.impE hi
  have tr := transpose_lookup V' m' one zero i (le_refl one) hi
  refine (column_body_at _ _ _ _).eqTrans ((multiply_congr (tr.eqTrans signed) signed).eqTrans ?_)
  rw [square_at]
  exact signed_square _

#print axioms signed_norm

end LeanProofs.IPRA.Analysis.RationalSignedEnergy
