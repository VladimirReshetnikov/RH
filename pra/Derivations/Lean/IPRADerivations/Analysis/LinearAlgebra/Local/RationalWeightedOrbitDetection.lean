import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrecisionCongruence
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeDivisibility
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalWeightedOrbit
import IPRADerivations.Core.OrderTactics

/-! # Detecting a weighted orbit with a left eigenvector

If LT ≡ WL modulo a prime power, applying L to the i-term orbit
gives i W^i LX at the same precision. In particular, the orbit is
nonzero modulo p when LX is nonzero and i W^i is a unit. -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalCyclicAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalBlockTriangular (matAdd_congr_matEq matMul_zero_right integralRect_zeroMat
  integralRect_matAdd)
open RationalDivision (rationalEq_of_eq)
open RationalLocalInversion (scaleMat subst_scaleMat integralRect_scaleMat scaleMat_mul_left
  scaleMat_mul_right scaleMat_congr_matEq)
open RationalLocalModuleLength (peDivRect)
open RationalMatrixAlgebra
open RationalMatrixDistributivity (matMul_add_right)
open RationalMatrixTraceAndProjectors (matSub_sub_cancel)
open RationalMatrixValuation
open RationalNaturalScaling (scale_zero)
open RationalPrimeDivisibility (nat_integral)
open RationalSignedInteger (natCode subst_natCode natCode_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p e T X m r L s W i : PTm n}

theorem weighted_orbit_integral (W i : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ht : Γ ⊢[PRAAx] integralRect p T m m) (hx : Γ ⊢[PRAAx] integralRect p X m r) :
    Γ ⊢[PRAAx] integralRect p (weightedOrbit T X m r W i) m r := by
  ipra_binduct i using [subst_integralRect,subst_weightedOrbit]
  · ipra_rw [weighted_orbit_zero] using [subst_integralRect]
    exact integralRect_zeroMat _ _ _ hp
  · ipra_step [ih] with [hp,ht,hx] using [subst_prime,subst_integralRect,subst_weightedOrbit]
    ipra_rw [weighted_orbit_succ] using [subst_integralRect]
    exact integralRect_matAdd _ _ _ _ _ hp (integralRect_matMul _ _ _ _ _ _ hp ht ih)
      (integralRect_scaleMat _ _ _ _ _ hp (nat_integral _ _ hp) hx)

private theorem read_step (i : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ht : Γ ⊢[PRAAx] integralRect p T m m) (hx : Γ ⊢[PRAAx] integralRect p X m r)
    (eigen : Γ ⊢[PRAAx] modAt p e (matMul L T s m m) (scaleMat (natCode W) L s m) s m)
    (ih : Γ ⊢[PRAAx] modAt p e (matMul L (weightedOrbit T X m r W i) s m r)
      (scaleMat (natCode (i * pw W i)) (matMul L X s m r) s r) s r) :
    Γ ⊢[PRAAx] modAt p e (matMul L (weightedOrbit T X m r W (succ i)) s m r)
      (scaleMat (natCode (succ i * pw W (succ i))) (matMul L X s m r) s r) s r := by
  let U := weightedOrbit T X m r W i
  have shift : Γ ⊢[PRAAx] modAt p e (matMul L (matMul T U m m r) s m r)
      (scaleMat (natCode W) (matMul L U s m r) s r) s r := by
    refine transAt hp (eqAt hp (matEq_symm (matMul_assoc _ _ _ _ _ _ _))) ?_
    exact transAt hp (rightAt hp eigen (weighted_orbit_integral W i hp ht hx))
      (eqAt hp (scaleMat_mul_right _ _ _ _ _ _))
  ipra_rw [weighted_orbit_succ] using [subst_modAt,subst_matMul]
  refine transAt hp (eqAt hp (matMul_add_right _ _ _ _ _ _)) ?_
  refine transAt hp (addAt hp (transAt hp shift (scaleAt W hp ih))
    (eqAt hp (scaleMat_mul_left _ _ _ _ _ _))) (eqAt hp ?_)
  refine matEq_trans (matAdd_congr_matEq (nat_scale_mul _ _ _ _ _) (matEq_refl _ _ _)) ?_
  refine matEq_trans (nat_scale_add _ _ _ _ _) ?_
  refine scaleMat_congr_matEq (rationalEq_of_eq (natCode_congr ?_)) (matEq_refl _ _ _)
  ipra_rw* [pw_succ] using [pw,subst_ap2]
  ipra_ring

theorem weighted_read (i : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ht : Γ ⊢[PRAAx] integralRect p T m m) (hx : Γ ⊢[PRAAx] integralRect p X m r)
    (eigen : Γ ⊢[PRAAx] modAt p e (matMul L T s m m) (scaleMat (natCode W) L s m) s m) :
    Γ ⊢[PRAAx] modAt p e (matMul L (weightedOrbit T X m r W i) s m r)
      (scaleMat (natCode (i * pw W i)) (matMul L X s m r) s r) s r := by
  ipra_binduct i using [subst_modAt,subst_matMul,subst_weightedOrbit,subst_scaleMat,subst_natCode,pw]
  · ipra_rw [weighted_orbit_zero,zero_mul] using [subst_modAt,subst_matMul,subst_scaleMat,subst_natCode]
    exact eqAt hp (matEq_trans (matMul_zero_right _ _ _ _) (matEq_symm (scale_zero _ _ _)))
  · ipra_step [ih] with [hp,ht,hx,eigen] using [subst_prime,subst_integralRect,subst_modAt,
      subst_matMul,subst_weightedOrbit,subst_scaleMat,subst_natCode,pw]
    exact read_step _ hp ht hx eigen ih

theorem weighted_live (hp : Γ ⊢[PRAAx] prime p)
    (ht : Γ ⊢[PRAAx] integralRect p T m m) (hx : Γ ⊢[PRAAx] integralRect p X m r)
    (hl : Γ ⊢[PRAAx] integralRect p L s m)
    (eigen : Γ ⊢[PRAAx] modAt p one (matMul L T s m m) (scaleMat (natCode W) L s m) s m)
    (live : Γ ⊢[PRAAx] neg (peDivRect p one (matMul L X s m r) s r))
    (unit : Γ ⊢[PRAAx] neg (dvd p (i * pw W i))) :
    Γ ⊢[PRAAx] neg (peDivRect p one (weightedOrbit T X m r W i) m r) := by
  have nz : Γ ⊢[PRAAx] neg (i * pw W i ≐ zero) :=
    .impI (unit.wk.impE ((rem_of_eq .hyp0).eqTrans (rem_zero p)))
  have u := natural_unit hp (OrderTactics.one_le_of_ne_zero nz) unit
  have read := weighted_read i hp ht hx eigen
  refine .impI (live.wk.impE (divide_integral hp.wk (unscale hp.wk u.wk ?_)))
  refine of_equal hp.wk (matEq_symm (matSub_sub_cancel (matMul L (weightedOrbit T X m r W i) s m r) _ _ _)) ?_
  exact RationalMatrixValuation.difference hp.wk
    (integral_left hp.wk hl.wk (bound_of_divisible hp.wk .hyp0)) read.wk

#print axioms weighted_orbit_integral
#print axioms weighted_read
#print axioms weighted_live

end LeanProofs.IPRA.Analysis.RationalCyclicAction
