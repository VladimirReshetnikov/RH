import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalCompression

/-! # Transporting columns and rows from a small lower-left block

The incoming columns X and outgoing rows Y may have arbitrary
widths. With X = B and Y = U these recover the two diagonal
actions of K in a single complementary frame. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 17500

namespace LeanProofs.IPRA.Analysis.RationalSlicedFrame

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockTriangular (matAdd)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub_eq_of_add)
open RationalMatrixValuation
open RationalRadicalConjugacy (compress)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k m b r B C D U K X Y s : PTm n}

theorem stable_columns (hp : Γ ⊢[PRAAx] prime p) (id : Γ ⊢[PRAAx] integralRect p D m r)
    (part : Γ ⊢[PRAAx] matEq (matAdd (matMul B C m b m) (matMul D U m r m) m m) (identityMat m) m m)
    (corner : Γ ⊢[PRAAx] bound p (compress U X K m r s) r s (ZT.ofNat k)) :
    Γ ⊢[PRAAx] modAt p k (matMul K X m m s) (matMul B (compress C X K m b s) m b s) m s := by
  refine of_equal hp (matSub_eq_of_add ?_ (matEq_refl _ _ _)) (integral_left hp id corner)
  refine matEq_trans (matEq_symm (matEq_trans (matMul_congr_left (matMul K X m m s) m m s part)
    (matMul_id_left _ _ _))) ?_
  unfold compress
  ipra_mat_expr

theorem stable_rows (hp : Γ ⊢[PRAAx] prime p) (ic : Γ ⊢[PRAAx] integralRect p C b m)
    (part : Γ ⊢[PRAAx] matEq (matAdd (matMul B C m b m) (matMul D U m r m) m m) (identityMat m) m m)
    (corner : Γ ⊢[PRAAx] bound p (compress Y B K m s b) s b (ZT.ofNat k)) :
    Γ ⊢[PRAAx] modAt p k (matMul Y K s m m) (matMul (compress Y D K m s r) U s r m) s m := by
  refine of_equal hp (matSub_eq_of_add ?_ (matEq_refl _ _ _)) (integral_right hp corner ic)
  refine matEq_trans (matEq_symm (matEq_trans (matMul_congr_right (matMul Y K s m m) s m m part)
    (matMul_id_right _ _ _))) ?_
  unfold compress
  ipra_mat_expr

#print axioms stable_columns
#print axioms stable_rows

end LeanProofs.IPRA.Analysis.RationalSlicedFrame
