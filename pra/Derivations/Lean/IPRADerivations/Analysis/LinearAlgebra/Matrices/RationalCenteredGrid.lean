import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalOnesSquare
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockIdentity

/-! # A pair of centered coordinates with uniform repetitions

Rows are ordered by the repetition, then by the two coordinates,
with the second coordinate varying fastest. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalCenteredFrame

open_ipra
open GaussianRationalRowIndependence (transpose subst_transpose transpose_lookup)
open GaussianRationalRowSpan (subst_columnData)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open private zero_index from IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockIdentity
open RationalArgmin (subst_rationalEq)
open RationalDeterminantOrder (allOnes subst_allOnes)
open private ones_at unit_product from IPRADerivations.Analysis.LinearAlgebra.Gram.RationalOnesSquare
open RationalDivision (reciprocal subst_reciprocal rationalEq_of_eq rationalEq_trans rationalEq_symm
  rationalEq_recode multiply_one_right)
open RationalFiniteSum (termwiseEq subst_term sum_ext)
open RationalKroneckerProduct (matKron subst_matKron)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_at)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub diagSumBody matTrace_id)
open RationalRowSampling (ones subst_ones)
open RationalRowSpanGaussianEmbedding (columnBody)
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open GaussianPolynomialDeterminantTerms (subst_cell)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def average (N : PTm n) := scaleMat (reciprocal (natCode N)) (allOnes N) N N

def center (q : PTm n) := matSub (identityMat q) (average q) q q

def grid (q p R : PTm n) :=
  matKron (average R) (matKron (center q) (center p) q q p p) R R (q*p) (q*p)

def repeatedGrid (q p R M : PTm n) :=
  matKron (identityMat M) (grid q p R) M M (R*(q*p)) (R*(q*p))

def gridWidth (q p : PTm n) := pred p * (pred q * num 4)

def gridDenominator (q p R : PTm n) := (q * pred q) * (p * pred p) * R

ipra_subst average [subst_scaleMat,subst_reciprocal,subst_natCode,subst_allOnes]
ipra_subst center [subst_matSub,subst_identityMat,subst_average]
ipra_subst grid [subst_matKron,subst_average,subst_center]
ipra_subst repeatedGrid [subst_matKron,subst_identityMat,subst_grid]
ipra_subst gridWidth
ipra_subst gridDenominator

theorem ones_gram (m : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (ones m) (transpose (ones m) one m) one m one)
      (scaleMat (natCode m) (identityMat one) one one) one one := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] using [subst_cell,subst_rationalEq,subst_matMul,subst_ones,subst_transpose,
    subst_scaleMat,subst_natCode,subst_identityMat]
  ipra_scope [i,j] sh Δ shifting [m]
  refine rationalEq_trans (rationalEq_of_eq ((matMul_cell _ _ _ _ _ _ _ hi hj).eqTrans
    (Prf.eqTrans ?_ (matTrace_id m')))) ?_
  · refine sum_ext columnBody diagSumBody _ _ _ ?_
    unfold termwiseEq
    ipra_enter [hk] with [hi,hj] using [subst_rationalEq,subst_term,subst_columnData,subst_entry,
      subst_ones,subst_transpose,subst_identityMat]
    exact unit_product hk (ones_at hi hk) ((transpose_lookup _ _ _ _ _ hk hj).eqTrans (ones_at hj hk))
  · have eq : Δ ⊢[PRAAx] i ≐ j := (zero_index hi).eqTrans (zero_index hj).eqSymm
    exact rationalEq_symm (rationalEq_trans (rationalEq_of_eq
      ((scaleMat_at _ _ _ _ _ _ hi hj).eqTrans
        ((RationalAlgebra.multiply_congr (.eqRefl _) (identityMat_diag _ _ _ hi hj eq)).eqTrans
          (multiply_one_right _)))) (rationalEq_recode _))

#print axioms ones_gram

end LeanProofs.IPRA.Analysis.RationalCenteredFrame
