import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCoupledIntegral

/-! # Integral representatives for a coupled determinant

Changing the diagonal blocks preserves the determinant as a rational
value. The denominator calculation applies to the integral representative. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalCoupled

open_ipra
open RationalArgmin (rationalEq)
open RationalBlockTriangular (matNeg matEq_hcatMat matEq_vcatMat)
open RationalBorderScale (border)
open RationalDeterminantPrimeIntegral (integerMatrix determinant_denominator_one)
open RationalIntegralBlocks (integer_neg integer_border)
open RationalMatrixAlgebra
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSupMetric (denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {M M' P P' b p h : PTm n}

theorem coupled_congr (X Y : PTm n)
    (em : Γ ⊢[PRAAx] matEq M M' b b) (ep : Γ ⊢[PRAAx] matEq P P' b b) :
    Γ ⊢[PRAAx] matEq (coupled M X Y P b) (coupled M' X Y P' b) (b+b) (b+b) :=
  matEq_vcatMat (matEq_hcatMat em (matEq_refl X b b)) (matEq_hcatMat (matEq_refl Y b b) ep)

theorem coupled_denominator (N : PTm n) (dim : Γ ⊢[PRAAx] b ≐ p+h)
    (im : Γ ⊢[PRAAx] integerMatrix M' b) (ip : Γ ⊢[PRAAx] integerMatrix P' b) :
    let X := corner (matNeg (border N h) h h) p h
    Γ ⊢[PRAAx] denominatorOf (determinant (coupled M' X X P' b) (b+b)) ≐ one := by
  have ix := integer_corner dim (integer_neg (integer_border N h))
  exact determinant_denominator_one _ _ (integer_coupled im ix ix ip)

theorem coupled_representative (N : PTm n) (dim : Γ ⊢[PRAAx] b ≐ p+h)
    (em : Γ ⊢[PRAAx] matEq M M' b b) (ep : Γ ⊢[PRAAx] matEq P P' b b)
    (im : Γ ⊢[PRAAx] integerMatrix M' b) (ip : Γ ⊢[PRAAx] integerMatrix P' b) :
    let X := corner (matNeg (border N h) h h) p h
    let d := determinant (coupled M' X X P' b) (b+b)
    Γ ⊢[PRAAx] rationalEq (determinant (coupled M X X P b) (b+b)) d ⋏ denominatorOf d ≐ one := by
  intro X d
  exact .andI (determinant_congr_matEq _ _ _ (coupled_congr X X em ep)) (coupled_denominator N dim im ip)

#print axioms coupled_congr
#print axioms coupled_denominator
#print axioms coupled_representative

end LeanProofs.IPRA.Analysis.RationalCoupled
