import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedResidualPowers
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedResidualWord
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedReducedLineWord

/-! # Scalar shifts of a translated residual word

The translating matrix B is invertible and preserves V. A nonzero
row killing V detects every power of the unshifted product. For a
nonzero shift the column V itself detects every power. -/

set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.DivisionBounds (rem_lt)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m t V F L B R D a x k : PTm n} {U : PTm 2}

theorem residual_shift_power_ne_zero (j : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hv : Γ ⊢[PRAAx] lt V (size p m one)) (lv : Γ ⊢[PRAAx] mul p one m one L V ≐ unit p one)
    (hf : Γ ⊢[PRAAx] lt F (size p t m)) (f : Γ ⊢[PRAAx] neg (F ≐ zero))
    (fv : Γ ⊢[PRAAx] mul p t m one F V ≐ zero)
    (bv : Γ ⊢[PRAAx] mul p m m one B V ≐ mul p m one one V D)
    (inv : Γ ⊢[PRAAx] mul p m m m B R ≐ unit p m) (ha : Γ ⊢[PRAAx] lt a p) :
    let C := mul p m m m (residual p m one V L) B
    Γ ⊢[PRAAx] neg (matrixPower p m (add p m m C (scalarMatrix p m a)) j ≐ zero) := by
  have h := le_trans Common.one_le_two hp.andE₁
  have kill := mul_kills_of_intertwine h (residual_kills hp.andE₁ hv lv) bv
  have v := (split_maps_ne_zero hp.andE₁ (le_refl one) lv).andE₂
  have nz := residual_power_ne_zero L j hp.andE₁ hv hf f fv bv inv
  ipra_cases (eq_or_ne a zero) as [z,ne] with [hp,h,hv,v,ha,kill,nz]
  · ipra_rw [z,scalar_shift_zero hp.andE₁ (mul_lt _ _ _ _ _ h)]
      using [subst_matrixPower,subst_add,subst_scalarMatrix]
    exact nz
  · exact matrixPower_ne_zero_of_subspace j hp.andE₁ hv v (scalar_line_action hp.andE₁ kill)
      (scalar_line_unit hp ha (OrderTactics.one_le_of_ne_zero ne))

theorem residual_word_shift_ne_zero (j a : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hv : Γ ⊢[PRAAx] lt V (size p m one))
    (steps : Γ ⊢[PRAAx] residualSteps U p m one V x k)
    (hf : Γ ⊢[PRAAx] lt F (size p t m)) (f : Γ ⊢[PRAAx] neg (F ≐ zero))
    (fv : Γ ⊢[PRAAx] mul p t m one F V ≐ zero)
    (bv : Γ ⊢[PRAAx] mul p m m one B V ≐ mul p m one one V D)
    (inv : Γ ⊢[PRAAx] mul p m m m B R ≐ unit p m) :
    let C := mul p m m m (matrixWord (residualAt U) p m (residualData p m one V x) k) B
    Γ ⊢[PRAAx] neg (matrixPower p m (add p m m C (scalarMatrix p m a)) j ≐ zero) := by
  ipra_rw [residual_word hp.andE₁ hv steps,scalarMatrix_rem m a hp.andE₁]
    using [subst_matrixPower,subst_add,subst_mul]
  exact residual_shift_power_ne_zero j hp hv (residualSteps_at steps (le_refl k)) hf f fv bv inv
    (rem_lt _ p (le_trans Common.one_le_two hp.andE₁))

#print axioms residual_shift_power_ne_zero
#print axioms residual_word_shift_ne_zero

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
