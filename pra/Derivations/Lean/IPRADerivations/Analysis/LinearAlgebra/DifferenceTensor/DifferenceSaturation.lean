import IPRADerivations.Analysis.LinearAlgebra.DifferenceTensor.RationalDifferenceRecovery
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalColumnScale
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSaturatedColumns

/-! # The difference basis preserves local clearing costs

The default solver preserves integrality at every prime of the
input. Uniqueness then gives saturation of the image, so passing
to the recovered coefficients has exactly zero extra local cost. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6700

namespace LeanProofs.IPRA.Analysis.SpreadRamifiedTrace

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalMatrixAlgebra
open RationalColumnDenominator (scale_unit cleared)
open RationalLocalClearing (clearCost saturated saturated_cost cancel_full)
open RationalLocalOptimalCarry (clearCost_congr_matEq)
open SpreadTensorMatrix (rational subst_rational rational_integral rational_rank)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem solve_integral (p c z f Y k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (int : Γ ⊢[PRAAx] integralRect p Y (c*pw (succ z) f) k) :
    Γ ⊢[PRAAx] integralRect p (solve c z f Y k) (c*pw z f) k :=
  solveAt_integral p c z f k _ _ hp (cleared Y _ k).andE₁ (scale_unit p Y _ k hp int)

theorem solve_unique (c z f Y k B : PTm n)
    (hc : Γ ⊢[PRAAx] le one c) (hz : Γ ⊢[PRAAx] le one z)
    (eq : Γ ⊢[PRAAx] matEq (matMul (rational c z f) B (c*pw (succ z) f) (c*pw z f) k)
      Y (c*pw (succ z) f) k) :
    Γ ⊢[PRAAx] matEq B (solve c z f Y k) (c*pw z f) k := by
  have h := image_in_kernel c z f Y k B hc hz eq
  have inverse := (kernel_iff_solved c z f Y k hc hz).andE₁.impE h
  exact cancel_full _ B _ _ _ k (rational_rank c z f hc hz) (matEq_trans eq (matEq_symm inverse))

theorem grid_saturated (p c z f k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hc : Γ ⊢[PRAAx] le one c) (hz : Γ ⊢[PRAAx] le one z) :
    Γ ⊢[PRAAx] saturated p (rational c z f) (c*pw (succ z) f) (c*pw z f) k := by
  unfold saturated
  ipra_enter [wf,int] with [hp,hc,hz] using
    [subst_prime,subst_wellFormedRect,subst_integralRect,subst_matMul,subst_rational]
  ipra_scope B sh Δ shifting [p,c,z,f,k]
  let m := c'*pw (succ z') f'
  let s := c'*pw z' f'
  let Y := matMul (rational c' z' f') B m s k'
  exact integralRect_congr_matEq p' B _ s k' hp wf
    (solve_unique c' z' f' Y k' B hc hz (matEq_refl _ _ _))
    (solve_integral p' c' z' f' Y k' hp int)

theorem grid_cost (p c z f B k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hc : Γ ⊢[PRAAx] le one c) (hz : Γ ⊢[PRAAx] le one z) :
    let m := c*pw (succ z) f
    let s := c*pw z f
    Γ ⊢[PRAAx] clearCost p (matMul (rational c z f) B m s k) m k ≐ clearCost p B s k :=
  saturated_cost p _ B _ _ k hp (rational_integral p c z f hp) (grid_saturated p c z f k hp hc hz)

theorem solve_cost (p c z f Y k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hc : Γ ⊢[PRAAx] le one c) (hz : Γ ⊢[PRAAx] le one z)
    (h : Γ ⊢[PRAAx] kernel c z f Y k) :
    Γ ⊢[PRAAx] clearCost p (solve c z f Y k) (c*pw z f) k ≐ clearCost p Y (c*pw (succ z) f) k :=
  (grid_cost p c z f _ k hp hc hz).eqSymm.eqTrans
    (clearCost_congr_matEq p _ Y _ k hp ((kernel_iff_solved c z f Y k hc hz).andE₁.impE h))

#print axioms solve_unique
#print axioms solve_integral
#print axioms grid_saturated
#print axioms solve_cost

end LeanProofs.IPRA.Analysis.SpreadRamifiedTrace
