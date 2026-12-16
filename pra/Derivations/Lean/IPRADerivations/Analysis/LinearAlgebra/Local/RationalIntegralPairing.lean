import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMetricPairing

/-! # Local integrality and divisibility of differences of matrix pairings -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricPairing

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianRationalRowIndependence (transpose)
open GaussianRationalSyntheticBounds (natCode)
open RationalLocalInversion (scaleMat scaleMat_mul_left scaleMat_mul_right)
open RationalLocalOptimalCarry (integralRect_transpose)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matMul_sub_left matMul_sub_right matSub_congr_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem integral_lift (p J N S N' a m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hJ : Γ ⊢[PRAAx] integralRect p J a a)
    (hN : Γ ⊢[PRAAx] integralRect p N a m)
    (hs : Γ ⊢[PRAAx] integralRect p S a a)
    (hn : Γ ⊢[PRAAx] integralRect p N' a m) :
    Γ ⊢[PRAAx] integralRect p (pairing J N (matMul S N' a a m) a m) m m :=
  integralRect_matMul p _ _ m a m hp
    (integralRect_matMul p _ J m a a hp (integralRect_transpose p N a m hN) hJ)
    (integralRect_matMul p S N' a a m hp hs hn)

/-- The relation I − K = M S supplies a quotient for the difference of the pairings. -/
theorem lift_multiple (J N K S N' a m M : PTm n)
    (cong : Γ ⊢[PRAAx] matEq (scaleMat (natCode M) S a a) (matSub (identityMat a) K a a) a a) :
    Γ ⊢[PRAAx] matEq (scaleMat (natCode M) (pairing J N (matMul S N' a a m) a m) m m)
      (matSub (pairing J N N' a m) (pairing J N (matMul K N' a a m) a m) m m) m m := by
  let L := matMul (transpose N a m) J m a a
  have diff := matEq_trans (matMul_congr_left N' a a m cong)
    (matEq_trans (matMul_sub_left (identityMat a) K N' a a m)
      (matSub_congr_matEq (matMul_id_left N' a m) (matEq_refl (matMul K N' a a m) a m)))
  have scaled := matEq_trans (matEq_symm (scaleMat_mul_right (natCode M) S N' a a m)) diff
  exact matEq_trans (matEq_symm (scaleMat_mul_left (natCode M) L (matMul S N' a a m) m a m))
    (matEq_trans (matMul_congr_right L m a m scaled) (matMul_sub_right L N' _ m a m))

#print axioms integral_lift
#print axioms lift_multiple

end LeanProofs.IPRA.Analysis.RationalMetricPairing
