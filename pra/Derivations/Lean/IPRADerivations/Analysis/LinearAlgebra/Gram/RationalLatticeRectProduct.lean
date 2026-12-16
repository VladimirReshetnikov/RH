import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralProduct
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeRectQuotient

/-! # Matrix equality and left multiplication on packed residue keys -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalLatticeBox

open_ipra
open RationalMatrixAlgebra
open RationalIntegralBlocks (integerRect integer_mul)
open RationalMatrixTraceAndProjectors (matSub_congr_matEq matMul_sub_right)
open RationalLocalInversion (scaleMat_mul_left)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {X Y Z M q t a : PTm n}

theorem rectKey_congr (hm : Γ ⊢[PRAAx] le one M)
    (ix : Γ ⊢[PRAAx] integerRect X q t) (iy : Γ ⊢[PRAAx] integerRect Y q t)
    (e : Γ ⊢[PRAAx] matEq X Y q t) :
    Γ ⊢[PRAAx] rectKey X q t M ≐ rectKey Y q t M := by
  have zero := rectKey_quotient hm iy iy (.eqRefl _)
  exact rectKey_same hm ix iy zero.andE₁
    (matEq_trans (matSub_congr_matEq e (matEq_refl Y q t)) zero.andE₂)

theorem rectKey_mul_left (hm : Γ ⊢[PRAAx] le one M)
    (iz : Γ ⊢[PRAAx] integerRect Z a q)
    (ix : Γ ⊢[PRAAx] integerRect X q t) (iy : Γ ⊢[PRAAx] integerRect Y q t)
    (e : Γ ⊢[PRAAx] rectKey X q t M ≐ rectKey Y q t M) :
    Γ ⊢[PRAAx] rectKey (matMul Z X a q t) a t M ≐ rectKey (matMul Z Y a q t) a t M := by
  have d := rectKey_quotient hm ix iy e
  exact rectKey_same hm (integer_mul iz ix) (integer_mul iz iy) (integer_mul iz d.andE₁)
    (matEq_trans (matEq_symm (matMul_sub_right Z X Y a q t))
      (matEq_trans (matMul_congr_right Z a q t d.andE₂) (scaleMat_mul_left _ Z _ a q t)))

#print axioms rectKey_congr
#print axioms rectKey_mul_left

end LeanProofs.IPRA.Analysis.RationalLatticeBox
