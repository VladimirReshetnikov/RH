import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKernelFactor

/-! # The constant Gram factor one -/

set_option autoImplicit false
set_option maxHeartbeats 410000

namespace LeanProofs.IPRA.Analysis.RationalNaturalKernel

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPositiveGram (dot dot_succ)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.FiniteGramEnergy (entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def unitColumn : ZB3 := ⟨one,zero⟩

theorem unit_dot (i j : PTm n) :
    ZT.toZ Γ (dot unitColumn unitColumn one i j zero zero) = 1 := by
  change ZT.toZ Γ (dot unitColumn unitColumn (succ zero) i j zero zero) = 1
  rw [dot_succ,show ZT.toZ Γ (dot unitColumn unitColumn zero i j zero zero) = 0 from ZB.toZ_sum_zero _ _]
  simp [entry,unitColumn,inst3,ZT.toZ,Q.mk_zero]

theorem unit_factor (W : PTm 3) (N z : PTm n) :
    Γ ⊢[PRAAx] factor W W unitColumn N one z z zero := by
  unfold factor factorRow
  ipra_enter [_hi,_hj] using [subst_factorAt]
  apply ZT.derive
  rw [ZT.toZ_mul,unit_dot,_root_.mul_one]

#print axioms unit_factor

end LeanProofs.IPRA.Analysis.RationalNaturalKernel
