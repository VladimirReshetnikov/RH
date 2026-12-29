import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedLineFlag
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedPowerObstruction
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedScalarLine
import IPRADerivations.Core.OrderTactics

/-! # Scalar shifts of positive powers of a line operator

Suppose A kills a nonzero line and induces an invertible operator on
a nonzero quotient. The same holds after taking any positive power
and composing with a flag stabilizer. Over a prime field no scalar
shift of such a product is nilpotent. -/

set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m t V F A U B W D a : PTm n}

theorem lineFlag_power (k : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hv : Γ ⊢[PRAAx] lt V (size p m one)) (hf : Γ ⊢[PRAAx] lt F (size p t m))
    (h : Γ ⊢[PRAAx] lineFlag p m t V F A D U) :
    Γ ⊢[PRAAx] lineFlag p m t V F (matrixPower p m A k) (matrixPower p one D k)
      (matrixPower p t U k) := by
  ipra_obtain ⟨av,fa,_,fr⟩ := h
  have u := le_trans Common.one_le_two hp
  exact ipra_and [matrixPower_intertwine k hp hv av, (matrixPower_intertwine k hp hf fa.eqSymm).eqSymm,
    matrixPower_lt _ _ _ u, frameTest_of (matrixPower_lt _ _ _ u)
      (matrixPower_cancel k hp (frameInverse_spec fr).andE₂)]

theorem lineFlag_power_translate (k : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hv : Γ ⊢[PRAAx] lt V (size p m one)) (hf : Γ ⊢[PRAAx] lt F (size p t m))
    (h : Γ ⊢[PRAAx] lineFlag p m t V F A zero U)
    (b : Γ ⊢[PRAAx] lineFlag p m t V F B D W) :
    Γ ⊢[PRAAx] lineFlag p m t V F (mul p m m m (matrixPower p m A (succ k)) B) zero
      (mul p t t t (matrixPower p t U (succ k)) W) := by
  have x := lineFlag_power (succ k) hp hv hf h
  have z := (matrixPower_succ p one zero k).eqTrans
    (zero_mul_matrix _ _ _ _ (le_trans Common.one_le_two hp))
  ipra_rw [z] at x using [subst_lineFlag]
  exact lineFlag_zero_left hp x b

theorem lineFlag_shift_power_ne_zero (k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hv : Γ ⊢[PRAAx] lt V (size p m one)) (v : Γ ⊢[PRAAx] neg (V ≐ zero))
    (hf : Γ ⊢[PRAAx] lt F (size p t m)) (f : Γ ⊢[PRAAx] neg (F ≐ zero))
    (h : Γ ⊢[PRAAx] lineFlag p m t V F A zero U)
    (bound : Γ ⊢[PRAAx] lt A (size p m m)) (ha : Γ ⊢[PRAAx] lt a p) :
    Γ ⊢[PRAAx] neg (matrixPower p m (add p m m A (scalarMatrix p m a)) k ≐ zero) := by
  ipra_obtain ⟨av,fa,_,fr⟩ := h
  have kill := av.eqTrans (mul_zero _ _ _ _ (le_trans Common.one_le_two hp.andE₁))
  ipra_cases (eq_or_ne a zero) as [z,nz] with [hp,hv,v,hf,f,bound,ha,kill,fa,fr]
  · ipra_rw [z,scalar_shift_zero hp.andE₁ bound] using [subst_matrixPower,subst_add,subst_scalarMatrix]
    exact matrixPower_ne_zero_of_quotient k hp.andE₁ hf f fa (frameInverse_spec fr).andE₂
  · exact matrixPower_ne_zero_of_subspace k hp.andE₁ hv v (scalar_line_action hp.andE₁ kill)
      (scalar_line_unit hp ha (OrderTactics.one_le_of_ne_zero nz))

#print axioms lineFlag_power
#print axioms lineFlag_power_translate
#print axioms lineFlag_shift_power_ne_zero

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
