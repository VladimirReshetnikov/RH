import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelCoordinateDegree
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.ValuationMul

/-! # Kernel degree at a prime modulus

The degree divides the d-th power of the modulus. At a prime
modulus its valuation gives the exact exponent. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationMul (divisor_of_power)
open RationalIntegralBlocks (integerRect)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A T p : PTm n}

theorem kernel_degree_power (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (hp : Γ ⊢[PRAAx] prime p)
    (it : Γ ⊢[PRAAx] integerRect T d one) :
    Γ ⊢[PRAAx] kernelDegree E A d T p ≐ pw p (val p (kernelDegree E A d T p)) :=
  (divisor_of_power hp (kernel_divides_power ord a it (le_trans Common.one_le_two hp.andE₁))).andE₁

theorem kernel_degree_val_le (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (hp : Γ ⊢[PRAAx] prime p)
    (it : Γ ⊢[PRAAx] integerRect T d one) :
    Γ ⊢[PRAAx] le (val p (kernelDegree E A d T p)) d :=
  (divisor_of_power hp (kernel_divides_power ord a it (le_trans Common.one_le_two hp.andE₁))).andE₂

theorem kernel_degree_val_pos (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (hp : Γ ⊢[PRAAx] prime p)
    (it : Γ ⊢[PRAAx] integerRect T d one)
    (large : Γ ⊢[PRAAx] le two (kernelDegree E A d T p)) :
    Γ ⊢[PRAAx] le one (val p (kernelDegree E A d T p)) := by
  have ne := Order.ne_symm (Common.ne_of_lt (a := one) large)
  refine OrderTactics.one_le_of_ne_zero (.impI (ne.wk.impE ?_))
  exact ipra_chain [(kernel_degree_power ord a hp it).wk,
    congrAp2 powF Prf.hyp0 (.eqRefl p), pw_zero p]

#print axioms kernel_degree_power
#print axioms kernel_degree_val_le
#print axioms kernel_degree_val_pos

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
