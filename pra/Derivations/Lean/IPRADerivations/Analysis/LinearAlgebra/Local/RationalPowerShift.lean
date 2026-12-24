import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPowerCollision
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegerOrbit
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeRectProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicPowers
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixProductCode

/-! # A repeated column residue persists after any common shift -/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.Analysis.RationalPowerOrbit

open_ipra
open RationalLatticeBox (subst_rectKey)
open RationalCyclicAction (power subst_power)
open RationalStarAlgebraTraceForm (algCoords subst_algCoords)
open RationalIntegralBlocks (integerRect integer_mul integer_power)
open RationalMatrixAlgebra (matMul matMul_replace_left product_code matEq_symm)

variable {n : ℕ} {Γ : List (Fm PTm n)} {L d x M i j : PTm n}

theorem advance (L d x s i : PTm n) :
    Γ ⊢[PRAAx] matMul (power L d s) (algCoords (power L d i) x d) d d one ≐
      algCoords (power L d (s+i)) x d :=
  product_code (matMul_replace_left x one (matEq_symm (RationalCyclicAction.power_add L d s i)))

theorem shift_residue (s : PTm n) (il : Γ ⊢[PRAAx] integerRect L d d)
    (ix : Γ ⊢[PRAAx] integerRect x d one) (hm : Γ ⊢[PRAAx] le one M)
    (eq : Γ ⊢[PRAAx] residue L d x M i ≐ residue L d x M j) :
    Γ ⊢[PRAAx] residue L d x M (s+i) ≐ residue L d x M (s+j) := by
  have h := RationalLatticeBox.rectKey_mul_left hm (integer_power s il)
    (integer_mul (integer_power i il) ix) (integer_mul (integer_power j il) ix) eq
  unfold residue
  ipra_rw [← advance L d x s i, ← advance L d x s j] using [subst_rectKey]
  exact h

#print axioms advance
#print axioms shift_residue

end LeanProofs.IPRA.Analysis.RationalPowerOrbit
