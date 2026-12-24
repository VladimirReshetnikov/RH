import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalResidualPairing
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBlockTriangular
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixScaling
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalSignedInteger
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalRepresentationOrder
import IPRADerivations.Core.IntegerEquality

/-! # Signed entries along an affine line of integral matrices -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalAffineDeterminant

open_ipra
open GaussianPolynomialDeterminantTerms (cell)
open RationalArithmetic (represents)
open RationalBlockTriangular (matAdd matAdd_at subst_matAdd)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalMatrixScaling (scaleMat scaleMat_at subst_scaleMat)
open RationalRepresentationOrder (represents_numerator_of_denominator_one)
open RationalRepresentations (represents_multiply scalar_add_same scalar_congr)
open RationalResidualBlock (integer_at)
open RationalSignedInteger (natCode natCode_represents subst_natCode)
open RationalSupMetric (numeratorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def line (P Q d i : PTm n) := matAdd P (scaleMat (natCode i) Q d d) d d

ipra_subst line [subst_matAdd, subst_scaleMat, subst_natCode]

theorem cell_line {P Q d a b : PTm n} (i : PTm n)
    (hp : Γ ⊢[PRAAx] integerMatrix P d) (hq : Γ ⊢[PRAAx] integerMatrix Q d)
    (ha : Γ ⊢[PRAAx] lt a d) (hb : Γ ⊢[PRAAx] lt b d) :
    Γ ⊢[PRAAx] represents (cell (line P Q d i) a b)
      (numeratorOf (cell P a b) + ZT.ofNat i * numeratorOf (cell Q a b)) one := by
  have p := represents_numerator_of_denominator_one (integer_at hp ha hb)
  have q := represents_numerator_of_denominator_one (integer_at hq ha hb)
  have scaled := scalar_congr (scaleMat_at (natCode i) Q d d a b ha hb).eqSymm
    (ZT.eq_refl _) (one_mul one) (represents_multiply _ _ _ _ _ _ (natCode_represents i) q)
  exact scalar_congr (matAdd_at P _ d d a b ha hb).eqSymm (ZT.eq_refl _) (.eqRefl one)
    (scalar_add_same _ _ _ _ _ (le_refl one) p scaled)

#print axioms subst_line
#print axioms cell_line

end LeanProofs.IPRA.Analysis.RationalAffineDeterminant
