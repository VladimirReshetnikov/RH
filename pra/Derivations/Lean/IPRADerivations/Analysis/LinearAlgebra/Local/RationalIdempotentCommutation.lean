import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdempotentContraction
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPowerContraction

/-! # Commutation with an idempotent from one congruence modulo p -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra

open RationalBlockTriangular (zeroMat)
open RationalCyclicAction (commutes flip)
open RationalIndependentColumns (idempotent complement complement_idempotent commute_complement)
open RationalLocalTiltingDescent (matSub_sub_cancel)
open RationalMatrixTraceAndProjectors (matSub matSub_congr_matEq matMul_sub_left matMul_sub_right)
open private matEq_of_matSub_zero from IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalDivision (rationalEq_of_eq)
open RationalMatrixAlgebra
open RationalPrimeSumFloor (atLeast subst_atLeast floor_of_equal)
open RationalPrimeValuationOrder

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B m k r i j p : PTm n} {s t : ZT n}

variable {P M : PTm n}

theorem commute_of_blocks
    (upper : Γ ⊢[PRAAx] matEq (matMul (matMul P M m m m) (complement P m) m m m)
      (zeroMat m m) m m)
    (lower : Γ ⊢[PRAAx] matEq (matMul (matMul (complement P m) M m m m) P m m m)
      (zeroMat m m) m m) :
    Γ ⊢[PRAAx] commutes P M m := by
  have l := matEq_of_matSub_zero (matEq_trans (matEq_symm (matMul_sub_right _ _ _ _ _ _)) upper)
  have r := matEq_of_matSub_zero (matEq_trans (matEq_symm (matMul_sub_left _ _ _ _ _ _))
    (matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _)) lower))
  refine matEq_trans (matEq_symm (matMul_id_right _ _ _)) (matEq_trans l ?_)
  exact matEq_trans (matMul_assoc _ _ _ _ _ _ _) (matEq_trans (matEq_symm r) (matMul_id_left _ _ _))

/-- For commuting A and P with P idempotent and P ≡ A modulo p,
every matrix commuting with A also commutes with P. -/
theorem commute_of_congruence (hp : Γ ⊢[PRAAx] prime p)
    (near : Γ ⊢[PRAAx] bound p (matSub P A m m) m m (ZT.ofNat one))
    (e : Γ ⊢[PRAAx] idempotent P m) (ap : Γ ⊢[PRAAx] commutes A P m)
    (am : Γ ⊢[PRAAx] commutes A M m) : Γ ⊢[PRAAx] commutes P M m := by
  have adj := flip (commute_complement (flip (commute_complement ap)))
  have closed := off_diagonal hp (congruent_complement hp near) (complement_idempotent e)
    adj (flip (commute_complement (flip am)))
  apply commute_of_blocks (off_diagonal hp near e ap am)
  exact matEq_trans (matMul_congr_right _ _ _ _ (matEq_symm (matSub_sub_cancel _ _ _ _))) closed

/-- A nilpotent error modulo p already forces exact commutation over the rationals. -/
theorem commute_of_nilpotent {d : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (near : Γ ⊢[PRAAx] nilpotentAt p (matSub P A m m) m d)
    (e : Γ ⊢[PRAAx] idempotent P m) (ap : Γ ⊢[PRAAx] commutes A P m)
    (am : Γ ⊢[PRAAx] commutes A M m) : Γ ⊢[PRAAx] commutes P M m :=
  commute_of_blocks (power_contraction hp near near (.orI₁ (upper_eq e ap am)))
    (power_contraction hp near near (.orI₂ (lower_eq e ap am)))

#print axioms commute_of_nilpotent
#print axioms commute_of_congruence

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
