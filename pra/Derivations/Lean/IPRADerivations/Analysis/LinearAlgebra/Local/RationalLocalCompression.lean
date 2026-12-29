import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPlanePairing
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSylvesterCompression

/-! # Compressing a local radical equation

For complementary frames, UZ and ZB control the error when inserting
the projections BC and DU. The rectangular equation needs only these
two bounds, even when the ambient action has a nonzero upper block. -/

set_option autoImplicit false
set_option maxHeartbeats 956000
set_option maxRecDepth 16400

namespace LeanProofs.IPRA.Analysis.RationalSlicedFrame

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockTriangular (matAdd)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub_eq_of_add)
open RationalMatrixValuation
open RationalRadicalConjugacy (embed compress)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k m b r B C D U K X Y Z : PTm n}

theorem compress_integral (hp : Γ ⊢[PRAAx] prime p)
    (ic : Γ ⊢[PRAAx] integralRect p C b m) (id : Γ ⊢[PRAAx] integralRect p D m r)
    (iz : Γ ⊢[PRAAx] integralRect p Z m m) :
    Γ ⊢[PRAAx] integralRect p (compress C D Z m b r) b r :=
  integralRect_matMul _ _ _ _ _ _ hp (integralRect_matMul _ _ _ _ _ _ hp ic iz) id

theorem compress_at (hp : Γ ⊢[PRAAx] prime p)
    (ic : Γ ⊢[PRAAx] integralRect p C b m) (id : Γ ⊢[PRAAx] integralRect p D m r)
    (h : Γ ⊢[PRAAx] modAt p k X Y m m) :
    Γ ⊢[PRAAx] modAt p k (compress C D X m b r) (compress C D Y m b r) b r :=
  rightAt hp (leftAt hp ic h) id

theorem project_left (hp : Γ ⊢[PRAAx] prime p)
    (id : Γ ⊢[PRAAx] integralRect p D m r)
    (part : Γ ⊢[PRAAx] matEq (matAdd (matMul B C m b m) (matMul D U m r m) m m) (identityMat m) m m)
    (uz : Γ ⊢[PRAAx] bound p (matMul U Z r m m) r m (ZT.ofNat k)) :
    Γ ⊢[PRAAx] modAt p k Z (matMul (matMul B C m b m) Z m m m) m m := by
  refine of_equal hp (matSub_eq_of_add ?_ (matEq_refl _ _ _)) (integral_left hp id uz)
  refine matEq_trans (matEq_symm (matEq_trans (matMul_congr_left Z m m m part)
    (matMul_id_left _ _ _))) ?_
  ipra_mat_expr

theorem project_right (hp : Γ ⊢[PRAAx] prime p)
    (ic : Γ ⊢[PRAAx] integralRect p C b m)
    (part : Γ ⊢[PRAAx] matEq (matAdd (matMul B C m b m) (matMul D U m r m) m m) (identityMat m) m m)
    (zb : Γ ⊢[PRAAx] bound p (matMul Z B m m b) m b (ZT.ofNat k)) :
    Γ ⊢[PRAAx] modAt p k Z (matMul Z (matMul D U m r m) m m m) m m := by
  refine of_equal hp (matSub_eq_of_add ?_ (matEq_refl _ _ _)) (integral_right hp zb ic)
  refine matEq_trans (matEq_symm (matEq_trans (matMul_congr_right Z m m m part)
    (matMul_id_right _ _ _))) ?_
  ipra_mat_expr

theorem compress_equation (hp : Γ ⊢[PRAAx] prime p)
    (ik : Γ ⊢[PRAAx] integralRect p K m m)
    (ic : Γ ⊢[PRAAx] integralRect p C b m) (id : Γ ⊢[PRAAx] integralRect p D m r)
    (part : Γ ⊢[PRAAx] matEq (matAdd (matMul B C m b m) (matMul D U m r m) m m) (identityMat m) m m)
    (uz : Γ ⊢[PRAAx] bound p (matMul U Z r m m) r m (ZT.ofNat k))
    (zb : Γ ⊢[PRAAx] bound p (matMul Z B m m b) m b (ZT.ofNat k))
    (eq : Γ ⊢[PRAAx] modAt p k (matAdd (matMul K Z m m m) Y m m) (matMul Z K m m m) m m) :
    let W := compress C B K m b b
    let T := compress U D K m r r
    let z := compress C D Z m b r
    Γ ⊢[PRAAx] modAt p k (matAdd (matMul W z b b r) (compress C D Y m b r) b r)
      (matMul z T b r r) b r := by
  have l := addAt hp (leftAt hp ik (project_left hp id part uz)) (eqAt hp (matEq_refl Y m m))
  have h := transAt hp (symmAt hp l) (transAt hp eq (rightAt hp (project_right hp ic part zb) ik))
  refine congrAt hp (compress_at hp ic id h) ?_ ?_ <;> unfold compress <;> ipra_mat_expr

#print axioms compress_integral
#print axioms compress_at
#print axioms project_left
#print axioms project_right
#print axioms compress_equation

end LeanProofs.IPRA.Analysis.RationalSlicedFrame
