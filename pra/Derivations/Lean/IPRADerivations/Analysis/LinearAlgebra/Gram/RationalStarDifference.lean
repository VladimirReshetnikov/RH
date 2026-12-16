import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalStarAlgebraTraceForm

/-! # Subtracting products with their conjugates in a rational star algebra

Distributing the difference first allows the two products to be
regrouped without dividing by either element. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSelectedTests

open_ipra
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matMul_sub_left matSub_congr_matEq)
open RationalStarAlgebraTraceForm (isStarAlg isRatAlg isCommRatAlg algMul algStar algStar_invol
  regRep regRep_sub regRep_algMul regRep_comm regRep_algStar isRatAlg_leftUnit)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {E a C h : PTm n}

theorem algMul_assoc (alg : Γ ⊢[PRAAx] isRatAlg E a h) (x y z : PTm n) :
    Γ ⊢[PRAAx] matEq (algMul E h (algMul E h x y) z) (algMul E h x (algMul E h y z)) h one :=
  matEq_trans (matMul_congr_left z h h one (regRep_algMul E a h x y alg))
    (matMul_assoc _ _ z h h h one)

theorem algMul_left_comm (comm : Γ ⊢[PRAAx] isCommRatAlg E a h) (x y z : PTm n) :
    Γ ⊢[PRAAx] matEq (algMul E h x (algMul E h y z)) (algMul E h y (algMul E h x z)) h one :=
  matEq_trans (matEq_symm (matMul_assoc _ _ z h h h one))
    (matEq_trans (matMul_congr_left z h h one (regRep_comm E a h x y comm))
      (matMul_assoc _ _ z h h h one))

theorem algStar_mul (star : Γ ⊢[PRAAx] isStarAlg E a C h) (x y : PTm n) :
    Γ ⊢[PRAAx] matEq (algStar C h (algMul E h x y))
      (algMul E h (algStar C h x) (algStar C h y)) h one := by
  let L := regRep E h x
  have cancel := matEq_trans (matMul_assoc L C (algStar C h y) h h h one)
    (matMul_congr_right L h h one (algStar_invol E a C h y star))
  exact matEq_symm (matEq_trans (matMul_congr_left _ h h one (regRep_algStar E a C h x star))
    (matEq_trans (matMul_assoc C _ _ h h h one) (matMul_congr_right C h h one cancel)))

theorem star_difference (star : Γ ⊢[PRAAx] isStarAlg E a C h) (u δ : PTm n) :
    Γ ⊢[PRAAx] matEq (algMul E h (matSub a (algMul E h (algStar C h u) u) h one)
      (algMul E h δ (algStar C h δ)))
      (matSub (algMul E h δ (algStar C h δ))
        (algMul E h (algMul E h u δ) (algStar C h (algMul E h u δ))) h one) h one := by
  let b := algStar C h u
  let d := algStar C h δ
  let w := algMul E h δ d
  have comm := star.andE₁
  have alg := comm.andE₁
  have unit := matEq_trans (matMul_congr_left w h h one (isRatAlg_leftUnit alg)) (matMul_id_left w h one)
  have dist := matEq_trans (matMul_congr_left w h h one (regRep_sub (Γ := Γ) E h a (algMul E h b u)))
    (matMul_sub_left _ _ w h h one)
  refine matEq_trans dist (matSub_congr_matEq unit ?_)
  refine matEq_trans (algMul_assoc alg b u w) (matEq_trans (algMul_left_comm comm b u w) ?_)
  refine matEq_trans (matMul_congr_right (regRep E h u) h h one (algMul_left_comm comm b δ d)) ?_
  exact matEq_trans (matEq_symm (algMul_assoc alg u δ (algMul E h b d)))
    (matMul_congr_right _ h h one (matEq_symm (algStar_mul star u δ)))

#print axioms algStar_mul
#print axioms star_difference

end LeanProofs.IPRA.Analysis.RationalSelectedTests
