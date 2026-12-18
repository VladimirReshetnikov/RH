import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeTransfer
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitFactor

/-!
# Taking powers cannot decrease the valuation of A−I

The orbit sum is an integral left factor in Aᵏ−I. This gives
monotonicity for the gauge of any valid lattice, even if A
does not commute with the lattice generator.
-/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalLatticeDivisibility

open_ipra
open Polynomials.Valuations
open RationalBlockTriangular (matMul_zero_right matNeg_congr_matEq)
open RationalCyclicAction (power orbitSum commutes orbit_integral commute_difference
  commute_sum flip)
open RationalLocalExceptional (matMul_neg_right)
open RationalLocalTiltingDescent (integralRect_matSub)
open private matSub_anti from IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalTiltingDescent
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matSub_congr_matEq)
open RationalMatrixValuation (geometric_difference)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p W m d A X Y Z k : PTm n}

theorem gauge_le_of_left_factor (a : Γ ⊢[PRAAx] valid p W m d)
    (x : Γ ⊢[PRAAx] integralRect p X m m) (y : Γ ⊢[PRAAx] integralRect p Y m m)
    (z : Γ ⊢[PRAAx] integralRect p Z m m) (e : Γ ⊢[PRAAx] matEq Z (matMul X Y m m m) m m) :
    Γ ⊢[PRAAx] valLE (gauge p W m d Y) (gauge p W m d Z) := by
  have b := gauge_measured a z
  ipra_cases gauge_measured a y as [inf,fin] with [a,x,b,e]
  · exact valLE_inf_right _ (zero_inf a b (matEq_trans e (matEq_trans
      (matMul_congr_right _ _ _ _ inf.andE₂) (matMul_zero_right _ _ _ _))))
  · exact valLE_trans fin.andE₁.andE₁ (le_of_depth a b
      (transfer a.andE₁ e (left_mul a.andE₁ x fin.andE₂.andE₁)))

theorem power_sub_identity (A m k : PTm n) :
    Γ ⊢[PRAAx] matEq (matSub (power A m k) (identityMat m) m m)
      (matMul (orbitSum A m k) (matSub A (identityMat m) m m) m m m) m m := by
  have b : Γ ⊢[PRAAx] commutes A A m := matEq_refl _ _ _
  have c := commute_difference (flip (commute_sum k b))
  have e := matEq_trans c (geometric_difference A m k)
  have f := matSub_anti (Γ := Γ) (identityMat m) (power A m k) m m
  have g := matSub_anti (Γ := Γ) (identityMat m) A m m
  have q := matMul_congr_right (orbitSum A m k) m m m g
  exact matEq_trans f (matEq_trans (matNeg_congr_matEq (matEq_symm e))
    (matEq_symm (matEq_trans q (matMul_neg_right _ _ _ _ _))))

theorem power_distance (a : Γ ⊢[PRAAx] valid p W m d)
    (x : Γ ⊢[PRAAx] integralRect p A m m) (z : Γ ⊢[PRAAx] integralRect p Z m m)
    (e : Γ ⊢[PRAAx] matEq Z (power A m k) m m) :
    Γ ⊢[PRAAx] valLE (gauge p W m d (matSub A (identityMat m) m m))
      (gauge p W m d (matSub Z (identityMat m) m m)) := by
  have b := integralRect_identityMat p m a.andE₁
  exact gauge_le_of_left_factor a (orbit_integral _ _ _ k a.andE₁ x)
    (integralRect_matSub a.andE₁ x b) (integralRect_matSub a.andE₁ z b)
    (matEq_trans (matSub_congr_matEq e (matEq_refl _ _ _)) (power_sub_identity _ _ _))

#print axioms gauge_le_of_left_factor
#print axioms power_sub_identity
#print axioms power_distance

end LeanProofs.IPRA.Analysis.RationalLatticeDivisibility
