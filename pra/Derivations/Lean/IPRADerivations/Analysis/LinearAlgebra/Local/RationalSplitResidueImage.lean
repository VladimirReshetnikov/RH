import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalCompression
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrecisionCongruence

/-! # Restricting a commuting operator to a split image modulo p

Suppose S ≡ SJP and DSJ = I. Write C = SJ and W = PZJ. If Z
commutes with S, then ZC ≡ CW. Thus SZ² ≡ 0 implies W² ≡ 0,
and W ≡ 0 implies SZ ≡ 0. All congruences are modulo p. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 33000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalCyclicAction (commutes)
open RationalMatrixAlgebra
open RationalRadicalConjugacy (compress)
open RationalSlicedFrame (compress_integral)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p S P J D h k Z W : PTm n}

def splitImage (p S P J D h k : PTm n) :=
  let C := matMul S J h h k
  integralRect p S h h ⋏ integralRect p P k h ⋏ integralRect p J h k ⋏ integralRect p D k h ⋏
    matEq (matMul D C k h k) (identityMat k) k k ⋏ modAt p one S (matMul C P h k h) h h

ipra_subst splitImage [subst_integralRect,subst_matEq,subst_matMul,subst_identityMat,subst_modAt]

theorem split_action (hp : Γ ⊢[PRAAx] prime p)
    (split : Γ ⊢[PRAAx] splitImage p S P J D h k)
    (iz : Γ ⊢[PRAAx] integralRect p Z h h) (c : Γ ⊢[PRAAx] commutes Z S h) :
    let C := matMul S J h h k
    Γ ⊢[PRAAx] modAt p one (matMul Z C h h k)
      (matMul C (compress P J Z h k k) h k k) h k := by
  intro C
  unfold splitImage at split
  ipra_rcases split as ⟨_,_,ij,_,_,low⟩
  refine transAt hp (eqAt hp ?_) (transAt hp (rightAt hp (rightAt hp low iz) ij) (eqAt hp ?_))
  · unfold C
    ipra_mat_mul [c]
  · unfold C compress
    ipra_mat_mul

theorem square_intertwines (C : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (iz : Γ ⊢[PRAAx] integralRect p Z h h) (iw : Γ ⊢[PRAAx] integralRect p W k k)
    (act : Γ ⊢[PRAAx] modAt p one (matMul Z C h h k) (matMul C W h k k) h k) :
    Γ ⊢[PRAAx] modAt p one (matMul Z (matMul Z C h h k) h h k)
      (matMul C (matMul W W k k k) h k k) h k :=
  transAt hp (leftAt hp iz act) (transAt hp (eqAt hp (matEq_symm (matMul_assoc _ _ _ _ _ _ _)))
    (transAt hp (rightAt hp act iw) (eqAt hp (matMul_assoc _ _ _ _ _ _ _))))

theorem split_square (hp : Γ ⊢[PRAAx] prime p)
    (split : Γ ⊢[PRAAx] splitImage p S P J D h k)
    (iz : Γ ⊢[PRAAx] integralRect p Z h h) (c : Γ ⊢[PRAAx] commutes Z S h)
    (z2 : Γ ⊢[PRAAx] bound p (matMul S (matMul Z Z h h h) h h h) h h (ZT.ofNat one)) :
    let W := compress P J Z h k k
    Γ ⊢[PRAAx] bound p (matMul W W k k k) k k (ZT.ofNat one) := by
  intro W
  have act := split_action hp split iz c
  unfold splitImage at split
  ipra_rcases split as ⟨_,ip,ij,id,inv,_⟩
  have e := square_intertwines _ hp iz (compress_integral hp ip ij iz) act
  refine of_equal hp ?_ (integral_left hp id (transfer hp ?_ e))
  · ipra_mat_mul [inv]
  · refine of_equal hp ?_ (integral_right hp z2 ij)
    ipra_mat_mul [c]

theorem split_zero (hp : Γ ⊢[PRAAx] prime p)
    (split : Γ ⊢[PRAAx] splitImage p S P J D h k)
    (iz : Γ ⊢[PRAAx] integralRect p Z h h) (c : Γ ⊢[PRAAx] commutes Z S h)
    (w : Γ ⊢[PRAAx] bound p (compress P J Z h k k) k k (ZT.ofNat one)) :
    Γ ⊢[PRAAx] bound p (matMul S Z h h h) h h (ZT.ofNat one) := by
  have act := split_action hp split iz c
  unfold splitImage at split
  ipra_rcases split as ⟨is,ip,ij,_,_,low⟩
  have ic := integralRect_matMul _ _ _ _ _ _ hp is ij
  have zc := from_difference hp act (integral_left hp ic w)
  exact of_equal hp (matEq_symm c) (from_difference hp (leftAt hp iz low)
    (of_equal hp (matEq_symm (matMul_assoc _ _ _ _ _ _ _)) (integral_right hp zc ip)))

#print axioms subst_splitImage
#print axioms split_action
#print axioms square_intertwines
#print axioms split_square
#print axioms split_zero

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
