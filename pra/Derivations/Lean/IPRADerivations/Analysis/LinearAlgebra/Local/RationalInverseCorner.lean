import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPlaneActions
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalApproximateInverse
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrecisionLoss
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixProducts

/-! # A stable summand stays stable under an approximate inverse

On the summand the forward map W has a left inverse modulo p.
Correcting this left inverse makes W cancellable in valuation
bounds without changing the depth. Only one inverse congruence
on the ambient space is required. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalSlicedFrame

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockTriangular (matAdd zeroMat)
open RationalIndependentColumns (right_of_equal_width)
open RationalMatrixAlgebra
open RationalMatrixValuation
open RationalRadicalConjugacy (compress)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {p m b r k W P X B C D U K L : PTm n} {s : ZT n}

theorem cancel_right_near (hp : Γ ⊢[PRAAx] prime p)
    (ip : Γ ⊢[PRAAx] integralRect p P b b)
    (pw : Γ ⊢[PRAAx] modAt p one (matMul P W b b b) (identityMat b) b b)
    (h : Γ ⊢[PRAAx] bound p (matMul X W m b b) m b s) :
    Γ ⊢[PRAAx] bound p X m b s := by
  ipra_obtain ⟨iz,_,zi⟩ := near_inverse hp pw
  have i := integralRect_matMul _ _ _ _ _ _ hp iz ip
  have l := matEq_trans (matMul_assoc _ _ _ _ _ _ _) zi
  have inv := right_of_equal_width (.eqRefl b) l
  exact of_equal hp (matEq_symm (matMul_inverse_pair_right X m inv)) (integral_right hp h i)

theorem inverse_summand (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (ip : Γ ⊢[PRAAx] integralRect p P m b) (ic : Γ ⊢[PRAAx] integralRect p C b m)
    (iu : Γ ⊢[PRAAx] integralRect p U r m)
    (cb : Γ ⊢[PRAAx] matEq (matMul C B b m b) (identityMat b) b b)
    (ub : Γ ⊢[PRAAx] matEq (matMul U B r m b) (zeroMat r b) r b)
    (h : Γ ⊢[PRAAx] modAt p k (matMul P W m b b) B m b) :
    Γ ⊢[PRAAx] bound p (matMul U P r m b) r b (ZT.ofNat k) := by
  have t := congrAt hp (leftAt hp ic h) (matMul_assoc _ _ _ _ _ _ _) cb
  refine cancel_right_near hp (integralRect_matMul _ _ _ _ _ _ hp ic ip) (lowerAt hk t) ?_
  refine of_equal hp ?_ (leftAt hp iu h)
  ipra_mat_expr [ub]

theorem inverse_corner (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (ib : Γ ⊢[PRAAx] integralRect p B m b) (ic : Γ ⊢[PRAAx] integralRect p C b m)
    (id : Γ ⊢[PRAAx] integralRect p D m r) (iu : Γ ⊢[PRAAx] integralRect p U r m)
    (il : Γ ⊢[PRAAx] integralRect p L m m)
    (part : Γ ⊢[PRAAx] matEq (matAdd (matMul B C m b m) (matMul D U m r m) m m) (identityMat m) m m)
    (cb : Γ ⊢[PRAAx] matEq (matMul C B b m b) (identityMat b) b b)
    (ub : Γ ⊢[PRAAx] matEq (matMul U B r m b) (zeroMat r b) r b)
    (lk : Γ ⊢[PRAAx] modAt p k (matMul L K m m m) (identityMat m) m m)
    (corner : Γ ⊢[PRAAx] bound p (compress U B K m r b) r b (ZT.ofNat k)) :
    Γ ⊢[PRAAx] bound p (compress U B L m r b) r b (ZT.ofNat k) := by
  have eq := transAt hp (leftAt hp il (symmAt hp (stable_columns hp id part corner)))
    (congrAt hp (rightAt hp lk ib) (matEq_symm (matMul_assoc _ _ _ _ _ _ _)) (matMul_id_left _ _ _))
  have h := congrAt hp eq (matMul_assoc _ _ _ _ _ _ _) (matEq_refl _ _ _)
  exact of_equal hp (matMul_assoc _ _ _ _ _ _ _) (inverse_summand hp hk
    (integralRect_matMul _ _ _ _ _ _ hp il ib) ic iu cb ub h)

#print axioms cancel_right_near
#print axioms inverse_summand
#print axioms inverse_corner

end LeanProofs.IPRA.Analysis.RationalSlicedFrame
