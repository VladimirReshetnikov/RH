import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdempotentExponent
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalGeometricComplement
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPowerResidue

/-! # Splitting the identity by an idempotent modulo M

Given U, compute Z in the ideal of U and e − Z in the ideal of e − U.
The two summands have product divisible by M. All three quotients
are explicit integral columns, even for composite moduli. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalIntegralBlocks (integerBasis integerRect integer_regular integer_add integer_neg)
open RationalLatticeBox (rectQuotient)
open RationalMatrixAlgebra (matEq)
open RationalMatrixScaling (scaleMat)
open RationalMatrixTraceAndProjectors (matSub)
open RationalPowerOrbit (exponent subst_exponent double_residue)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (algMul isRatAlg regRep subst_regRep)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d U M : PTm n}

def splitExponent (E e d U M : PTm n) := exponent (regRep E d U) d e M

ipra_subst splitExponent [subst_exponent,subst_regRep]

theorem idempotent_split (alg : Γ ⊢[PRAAx] isRatAlg E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d) (ie : Γ ⊢[PRAAx] integerRect e d one)
    (iu : Γ ⊢[PRAAx] integerRect U d one) (hm : Γ ⊢[PRAAx] le one M) :
    let k := splitExponent E e d U M
    let Z := powerValue E e d U k
    let W := matSub e Z d one
    let P := powerFactor E e d U k
    let Q := geometricFactor E e d U k
    let R := rectQuotient M Z (algMul E d Z Z) d one
    Γ ⊢[PRAAx] le one k ⋏ le k (pw M d * pw M d) ⋏
      integerRect Z d one ⋏ integerRect W d one ⋏ integerRect P d one ⋏
      integerRect Q d one ⋏ integerRect R d one ⋏
      matEq (algMul E d U P) Z d one ⋏
      matEq (algMul E d (matSub e U d one) Q) W d one ⋏
      matEq (algMul E d Z W) (scaleMat (natCode M) R d one) d one := by
  intro k Z W P Q R
  ipra_rcases double_residue (integer_regular base iu) ie hm as ⟨hk,bound,hit⟩
  have iz := integer_powerValue k base ie iu
  have r := power_residue k alg base ie iu hm hit
  exact ipra_and [hk,bound,iz,integer_add ie (integer_neg iz),integer_powerFactor k base ie iu,
    integer_geometricFactor k base ie iu,r.andE₁,power_factor E e d U hk,
    geometric_complement U k alg,r.andE₂]

#print axioms subst_splitExponent
#print axioms idempotent_split

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
