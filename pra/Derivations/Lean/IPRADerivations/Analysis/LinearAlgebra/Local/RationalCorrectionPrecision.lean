import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntertwiningCorrection

/-! # Precision of a correction by two opposite maps

The two changes are the intertwining errors multiplied on the right
by the complementary factors. Integrality of these two factors alone
suffices to preserve every digit. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalSlicedFrame

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockTriangular (matAdd matAdd_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixDistributivity (matMul_add_right)
open RationalMatrixValuation (modAt eqAt symmAt transAt addAt rightAt)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k P R F G X Y m : PTm n}

private theorem right_parts (Z : PTm n) {A B C D : PTm n}
    (e : Γ ⊢[PRAAx] matEq (matAdd (matMul A B m m m) (matMul C D m m m) m m)
      (identityMat m) m m) :
    Γ ⊢[PRAAx] matEq (matAdd (matMul (matMul Z A m m m) B m m m)
      (matMul (matMul Z C m m m) D m m m) m m) Z m m :=
  ipra_chain matEq_trans [matAdd_congr_matEq (matMul_assoc Z A B m m m m)
    (matMul_assoc Z C D m m m m), matEq_symm (matMul_add_right Z _ _ m m m),
    matMul_congr_right Z m m m e, matMul_id_right Z m m]

theorem corrected_precision (hp : Γ ⊢[PRAAx] prime p)
    (iF : Γ ⊢[PRAAx] integralRect p F m m) (iG : Γ ⊢[PRAAx] integralRect p G m m)
    (left : Γ ⊢[PRAAx] matEq (matAdd (matMul F P m m m) (matMul R G m m m) m m)
      (identityMat m) m m)
    (right : Γ ⊢[PRAAx] matEq (matAdd (matMul P F m m m) (matMul G R m m m) m m)
      (identityMat m) m m)
    (go : Γ ⊢[PRAAx] modAt p k (matMul P X m m m) (matMul Y P m m m) m m)
    (back : Γ ⊢[PRAAx] modAt p k (matMul X R m m m) (matMul R Y m m m) m m) :
    Γ ⊢[PRAAx] modAt p k (correctSource P R F G X Y m) X m m ⋏
      modAt p k (correctTarget P R F G X Y m) Y m m := by
  unfold correctSource correctTarget
  refine .andI (transAt hp ?_ (eqAt hp (right_parts X left)))
    (transAt hp ?_ (eqAt hp (right_parts Y right)))
  · exact addAt hp (eqAt hp (matEq_refl _ m m)) (rightAt hp (symmAt hp back) iG)
  · exact addAt hp (rightAt hp go iF) (eqAt hp (matEq_refl _ m m))

#print axioms corrected_precision

end LeanProofs.IPRA.Analysis.RationalSlicedFrame
