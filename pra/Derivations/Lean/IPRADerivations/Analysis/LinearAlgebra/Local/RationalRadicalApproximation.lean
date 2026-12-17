import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeMultiple
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRadicalTransfer

/-! # The radical test from an approximation after multiplication -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalCyclicAction (commutes)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matMul_sub_right)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p S T Y B m : PTm n}

/-- Suppose ST = pI and F = TY. If F² is a multiple of T in the order,
it suffices to test S B² for a commuting approximation B with S(F−B) ≡ 0. -/
theorem radical_approximation (hp : Γ ⊢[PRAAx] prime p)
    (st : Γ ⊢[PRAAx] primeMultiple p S T m)
    (i : Γ ⊢[PRAAx] integralRect p (matMul T Y m m m) m m)
    (ii : Γ ⊢[PRAAx] integralRect p (matMul (matMul T Y m m m) Y m m m) m m)
    (ty : Γ ⊢[PRAAx] commutes T Y m)
    (b : Γ ⊢[PRAAx] integralRect p B m m)
    (fb : Γ ⊢[PRAAx] commutes (matMul T Y m m m) B m)
    (diff : Γ ⊢[PRAAx] bound p (matMul S (matSub (matMul T Y m m m) B m m) m m m)
      m m (ZT.ofNat one))
    (test : (Γ ⊢[PRAAx] bound p (matMul S (matMul B B m m m) m m m) m m (ZT.ofNat one)) →
      (Γ ⊢[PRAAx] bound p (matMul S B m m m) m m (ZT.ofNat one))) :
    Γ ⊢[PRAAx] bound p Y m m (ZT.ofNat zero) := by
  let F := matMul T Y m m m
  have eq : Γ ⊢[PRAAx] matEq (matMul F F m m m) (matMul T (matMul F Y m m m) m m m) m m := by
    have c := RationalCyclicAction.commute_mul
      (show Γ ⊢[PRAAx] commutes T T m from matEq_refl _ _ _) ty
    exact matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _))
      (matEq_trans (matMul_congr_left _ _ _ _ (matEq_symm c)) (matMul_assoc _ _ _ _ _ _ _))
  have sq := of_equal hp (matMul_congr_right S m m m eq) (prime_bound hp st ii)
  exact prime_cancel hp st (from_difference hp
    (of_equal hp (matEq_symm (matMul_sub_right _ _ _ _ _ _)) diff)
    (test (transfer_square hp i b fb diff sq)))

#print axioms radical_approximation

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
