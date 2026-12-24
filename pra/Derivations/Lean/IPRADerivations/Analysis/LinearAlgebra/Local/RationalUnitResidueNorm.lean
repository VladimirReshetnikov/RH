import IPRADerivations.Analysis.LinearAlgebra.Local.RationalColumnAdjustment
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCoprimeResidue

/-! # The norm of a unit residue is coprime to every power of the modulus

An integral shift of the unit by a multiple of m translates the regular
matrix by a multiple of m. Apply the determinant congruence criterion
before raising m to a power. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (coprime_one coprime_pow_left)
open RationalBlockTriangular (matAdd)
open RationalIntegralBlocks (integerBasis integerRect integer_regular)
open RationalMatrixAlgebra (matEq)
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (isRatAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d X G m : PTm n}

theorem norm_coprime_power (k : PTm n) (alg : Γ ⊢[PRAAx] isRatAlg E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d) (ie : Γ ⊢[PRAAx] integerRect e d one)
    (hm : Γ ⊢[PRAAx] le one m) (ig : Γ ⊢[PRAAx] integerRect G d one)
    (ix : Γ ⊢[PRAAx] integerRect X d one)
    (eq : Γ ⊢[PRAAx] matEq G (matAdd e (scaleMat (natCode m) X d one) d one) d one) :
    Γ ⊢[PRAAx] gcd (pw m k) (norm E d G) ≐ one := by
  have unit : Γ ⊢[PRAAx] gcd m (norm E d e) ≐ one :=
    (Gcd.congrGcd (.eqRefl m) (norm_unit alg base ie)).eqTrans (coprime_one m)
  exact coprime_pow_left (RationalCoprimeResidue.coprime_add hm (integer_regular base ig)
    (integer_regular base ie) (integer_regular base ix) unit
    (RationalRegularInterpolation.reg_shift E eq)) k

#print axioms norm_coprime_power

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
