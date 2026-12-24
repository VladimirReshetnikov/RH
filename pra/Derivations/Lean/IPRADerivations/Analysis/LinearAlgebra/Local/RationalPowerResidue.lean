import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeRectQuotient
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRegularIntegral
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegerOrbit
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRadicalStep
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicPowers
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixProductCode

/-! # An idempotent residue of a power in a rational algebra

If the powers at k and 2k have the same residue key, the power Z
at k satisfies Z(e − Z) = MR with an explicit integral column R.
The argument applies to arbitrary positive moduli. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCyclicAction (power power_add)
open RationalIntegralBlocks (integerBasis integerRect integer_regular integer_power integer_mul)
open RationalLatticeBox (rectKey subst_rectKey rectQuotient rectKey_quotient)
open RationalMatrixAlgebra (matEq matEq_trans matEq_symm matEq_refl matMul_congr_left
  matMul_replace_left product_code)
open RationalMatrixScaling (scaleMat)
open RationalMatrixTraceAndProjectors (matSub matSub_congr_matEq matMul_sub_right)
open RationalMatrixValuation (regular_power)
open GaussianRationalSyntheticBounds (natCode)
open RationalStarAlgebraTraceForm (isRatAlg regRep inRegAlg_regRep algCoords algMul algCoords_regRep)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d U M : PTm n}

theorem power_code_mul (U i j : PTm n) (alg : Γ ⊢[PRAAx] isRatAlg E e d) :
    let L := regRep E d U
    let v := fun k => algCoords (power L d k) e d
    Γ ⊢[PRAAx] algMul E d (v i) (v j) ≐ v (i+j) := by
  intro L v
  have h := regular_power i alg (inRegAlg_regRep E e d U alg)
  exact product_code (matEq_trans (matMul_congr_left (v j) d d one (matEq_symm h))
    (matMul_replace_left e one (matEq_symm (power_add L d i j))))

theorem power_residue (k : PTm n) (alg : Γ ⊢[PRAAx] isRatAlg E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d) (ie : Γ ⊢[PRAAx] integerRect e d one)
    (iu : Γ ⊢[PRAAx] integerRect U d one) (hm : Γ ⊢[PRAAx] le one M)
    (hit : Γ ⊢[PRAAx] rectKey (algCoords (power (regRep E d U) d k) e d) d one M ≐
      rectKey (algCoords (power (regRep E d U) d (k+k)) e d) d one M) :
    let Z := algCoords (power (regRep E d U) d k) e d
    let R := rectQuotient M Z (algMul E d Z Z) d one
    Γ ⊢[PRAAx] integerRect R d one ⋏
      matEq (algMul E d Z (matSub e Z d one)) (scaleMat (natCode M) R d one) d one := by
  intro Z R
  have iz : Γ ⊢[PRAAx] integerRect Z d one := integer_mul (integer_power k (integer_regular base iu)) ie
  have izz : Γ ⊢[PRAAx] integerRect (algMul E d Z Z) d one := integer_mul (integer_regular base iz) iz
  have keys : Γ ⊢[PRAAx] rectKey Z d one M ≐ rectKey (algMul E d Z Z) d one M := by
    have sq : Γ ⊢[PRAAx] algMul E d Z Z ≐ algCoords (power (regRep E d U) d (k+k)) e d :=
      power_code_mul U k k alg
    ipra_rw [sq] using [subst_rectKey]
    exact hit
  have q := rectKey_quotient hm iz izz keys
  refine .andI q.andE₁ ?_
  exact ipra_chain matEq_trans [matMul_sub_right (regRep E d Z) e Z d d one,
    matSub_congr_matEq (algCoords_regRep E e d Z alg) (matEq_refl _ _ _), q.andE₂]

#print axioms power_code_mul
#print axioms power_residue

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
