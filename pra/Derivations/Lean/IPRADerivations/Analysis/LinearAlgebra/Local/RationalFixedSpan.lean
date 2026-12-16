import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSaturation

/-! # Extending equality to a saturated basis

The inverse coordinate matrix recovers the primitive basis from
the original columns, so agreement on those columns suffices. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSaturation

open_ipra
open RationalMatrixAlgebra
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {F G L X a b p : PTm n}

theorem same_span (left : Γ ⊢[PRAAx] matEq (matMul L X p a p) (identityMat p) p p) :
    let K := basis X a p
    let D := reader X a p
    Γ ⊢[PRAAx] matEq (matMul X (ratInv (matMul D X p a p) p) a p p) K a p := by
  intro K D
  let T := matMul D X p a p
  have h := (saturated left).andE₂.andE₂.andE₂
  refine matEq_trans (matMul_congr_left (ratInv T p) a p p (matEq_symm h.andE₁)) ?_
  exact matEq_trans (matMul_assoc K T (ratInv T p) a p p p)
    (matEq_trans (matMul_congr_right K a p p (ratInv_mul_right T p h.andE₂)) (matMul_id_right K a p))

theorem extend (left : Γ ⊢[PRAAx] matEq (matMul L X p a p) (identityMat p) p p)
    (eq : Γ ⊢[PRAAx] matEq (matMul F X b a p) (matMul G X b a p) b p) :
    Γ ⊢[PRAAx] matEq (matMul F (basis X a p) b a p) (matMul G (basis X a p) b a p) b p := by
  let U := ratInv (matMul (reader X a p) X p a p) p
  have span := same_span left
  refine matEq_trans (matMul_congr_right F b a p (matEq_symm span)) ?_
  refine matEq_trans (matEq_symm (matMul_assoc F X U b a p p)) ?_
  exact matEq_trans (matMul_congr_left U b p p eq)
    (matEq_trans (matMul_assoc G X U b a p p) (matMul_congr_right G b a p span))

#print axioms same_span
#print axioms extend

end LeanProofs.IPRA.Analysis.RationalSaturation
