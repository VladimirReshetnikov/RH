import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlendMomentValuation

/-! A valuation bound on the unscaled coefficient suffices, including the zero coefficient. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend

open_ipra
open LeanProofs.IPRA.Analysis
open RationalPrimeValuation (nonzero subst_nonzero value_multiply val_prime_power subst_value)
open RationalDeterminantPrimeIntegral (integral subst_integral integral_multiply)
open RationalArithmetic (multiply multiply_guard subst_multiply)
open RationalAlgebra (multiply_congr multiply_associative multiply_commutative)
open GaussianRationalSyntheticBounds (natCode)
open PolynomialBisection (zle_add zle_congr zle_refl)
open Primes (prime)
open MinorLift (adjust adjust_mul)
local notation "ν" => RationalPrimeValuation.value

variable {n : ℕ} {Γ : List (Fm PTm n)}

def covers (p u x r : PTm n) :=
  nonzero x ⟶ zle (ν p r) (ZT.ofNat u + ν p x)
ipra_subst covers [subst_nonzero,subst_value]

theorem adjusted_integral (p u x r : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hr : Γ ⊢[PRAAx] nonzero r) (h : Γ ⊢[PRAAx] covers p u x r) :
    Γ ⊢[PRAAx] integral p (multiply x (adjust (pw p u) r)) := by
  refine TerminalIndexedValuation.integral_of_nonnegative _ _ hp (multiply_guard _ _) ?_
  ipra_enter [hy] with [hp,hr,h]
  have v := adjusted_valuation _ _ _ _ hp hr hy
  have price := h.impE (TerminalIndexedFactors.factors _ _ hy).andE₁
  refine zle_congr ?_ ?_ (zle_add price (zle_refl (-(ν p r))))
  · simp [ZT.toZ_add,ZT.toZ_neg,ZT.toZ_ofNat,Q.mk_zero]
  · rw [ZT.toZ_add,ZT.toZ_neg,← ZT.toZ_eq v,ZT.toZ_add]
    ring

#print axioms adjusted_integral

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend
