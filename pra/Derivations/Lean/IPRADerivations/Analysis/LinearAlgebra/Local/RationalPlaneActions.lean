import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalCompression

/-! # Reading the two diagonal actions from a small lower-left block

With BC + DU equal to the identity, a bound on UKB also bounds
the defects of KB = BW and UK = TU at the same precision. -/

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

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k m b r B C D U K : PTm n}

theorem stable_columns (hp : Γ ⊢[PRAAx] prime p) (id : Γ ⊢[PRAAx] integralRect p D m r)
    (part : Γ ⊢[PRAAx] matEq (matAdd (matMul B C m b m) (matMul D U m r m) m m) (identityMat m) m m)
    (corner : Γ ⊢[PRAAx] bound p (compress U B K m r b) r b (ZT.ofNat k)) :
    Γ ⊢[PRAAx] modAt p k (matMul K B m m b) (matMul B (compress C B K m b b) m b b) m b := by
  refine of_equal hp (matSub_eq_of_add ?_ (matEq_refl _ _ _)) (integral_left hp id corner)
  refine matEq_trans (matEq_symm (matEq_trans (matMul_congr_left (matMul K B m m b) m m b part)
    (matMul_id_left _ _ _))) ?_
  unfold compress
  ipra_mat_expr

theorem stable_rows (hp : Γ ⊢[PRAAx] prime p) (ic : Γ ⊢[PRAAx] integralRect p C b m)
    (part : Γ ⊢[PRAAx] matEq (matAdd (matMul B C m b m) (matMul D U m r m) m m) (identityMat m) m m)
    (corner : Γ ⊢[PRAAx] bound p (compress U B K m r b) r b (ZT.ofNat k)) :
    Γ ⊢[PRAAx] modAt p k (matMul U K r m m) (matMul (compress U D K m r r) U r r m) r m := by
  refine of_equal hp (matSub_eq_of_add ?_ (matEq_refl _ _ _)) (integral_right hp corner ic)
  refine matEq_trans (matEq_symm (matEq_trans (matMul_congr_right (matMul U K r m m) r m m part)
    (matMul_id_right _ _ _))) ?_
  unfold compress
  ipra_mat_expr

#print axioms stable_columns
#print axioms stable_rows

end LeanProofs.IPRA.Analysis.RationalSlicedFrame
