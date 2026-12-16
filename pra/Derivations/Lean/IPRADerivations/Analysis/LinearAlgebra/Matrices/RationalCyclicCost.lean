import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicDenominator
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalScalarClearing
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.RationalScaleValuation

/-! # Local cost of testing simultaneous cyclic kernels

The difference product itself is integral. Testing on its columns
bounds the cost for any k integral inputs in the joint kernel up to
k f v_p(i). Thus away from divisors of the common period the test
on these columns already attains the maximum. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

namespace LeanProofs.IPRA.Analysis.RationalCyclicAction

open_ipra
open RationalMatrixAlgebra
open RationalBlockTriangular
open RationalMatrixTraceAndProjectors (matSub subst_matSub matSub_congr_matEq matSub_self
  matAdd_sub_cancel matMul_sub_left matMul_sub_right)
open RationalLocalExceptional (matMul_add_left matMul_add_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationMul (val_zero_of_not_dvd)
open RationalLocalClearing (clearCost cost_of_scaled cost_product)
open RationalLocalOptimalCarry (clearCost_congr_matEq)
open RationalScaleValuation (val_power)

theorem preimage_cost (p T m i f Y k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hi : Γ ⊢[PRAAx] le one i)
    (h : Γ ⊢[PRAAx] integralFamily p T m f) (int : Γ ⊢[PRAAx] integralRect p Y m k) :
    Γ ⊢[PRAAx] le (clearCost p (matMul (sections T m i f) Y m m k) m k) (k * (f * val p i)) := by
  ipra_rw [← val_power p i f hp hi]
  exact cost_of_scaled _ _ _ _ _ hp (pw_one_le hi f) (preimage_integral p T m i f Y k hp hi h int)

theorem test_cost (p T m i f F N Y k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hi : Γ ⊢[PRAAx] le one i)
    (h : Γ ⊢[PRAAx] integralFamily p T m f) (e : Γ ⊢[PRAAx] commuting T m f)
    (ker : Γ ⊢[PRAAx] joint T m i f Y k) (int : Γ ⊢[PRAAx] integralRect p Y m k) :
    Γ ⊢[PRAAx] le (clearCost p (matMul F Y N m k) N k)
      (clearCost p (matMul F (product T m f) N m m) N m + k * (f * val p i)) := by
  let P := product T m f
  let X := matMul (sections T m i f) Y m m k
  have eq := matEq_trans (matMul_assoc F P X N m m k)
    (matMul_congr_right F N m k (joint_section T m i f Y k hi e ker))
  refine le_congr (clearCost_congr_matEq p _ _ N k hp eq) (.eqRefl _) ?_
  exact le_trans (cost_product p _ X N m k hp)
    (add_le_add_left _ (preimage_cost p T m i f Y k hp hi h int))

theorem test_maximum (p T m i f F N Y k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hi : Γ ⊢[PRAAx] le one i)
    (unit : Γ ⊢[PRAAx] neg (dvd p i))
    (h : Γ ⊢[PRAAx] integralFamily p T m f) (e : Γ ⊢[PRAAx] commuting T m f)
    (per : Γ ⊢[PRAAx] periodic T m i f)
    (ker : Γ ⊢[PRAAx] joint T m i f Y k) (int : Γ ⊢[PRAAx] integralRect p Y m k) :
    let P := product T m f
    Γ ⊢[PRAAx] joint T m i f P m ⋏ integralRect p P m m ⋏
      le (clearCost p (matMul F Y N m k) N k) (clearCost p (matMul F P N m m) N m) := by
  intro P
  refine .andI (product_joint T m i f e per) (.andI (product_integral p T m f hp h) ?_)
  have b := test_cost p T m i f F N Y k hp hi h e ker int
  have v := val_zero_of_not_dvd hp.andE₁ (Common.pos_of_one_le hi) unit
  ipra_rw [v,mul_zero,mul_zero,add_zero] at b
  exact b

#print axioms test_cost
#print axioms test_maximum

end LeanProofs.IPRA.Analysis.RationalCyclicAction
