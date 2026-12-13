import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorLiftNormalize
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesMixedNatural
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexedValuation

/-! Read the exact valuation after correcting a coefficient by the real source factor. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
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

theorem adjusted_product (p u x r : PTm n) (hr : Γ ⊢[PRAAx] nonzero r) :
    Γ ⊢[PRAAx] multiply (multiply x (adjust (pw p u) r)) r ≐
      multiply (natCode (pw p u)) x :=
  (multiply_associative _ _ _).eqTrans ((multiply_congr (.eqRefl _) (adjust_mul _ _ hr)).eqTrans
    (multiply_commutative _ _))

theorem adjusted_valuation (p u x r : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hr : Γ ⊢[PRAAx] nonzero r)
    (hy : Γ ⊢[PRAAx] nonzero (multiply x (adjust (pw p u) r))) :
    let y := multiply x (adjust (pw p u) r)
    Γ ⊢[PRAAx] ZT.eq (ν p y + ν p r) (ZT.ofNat u + ν p x) := by
  intro y
  have a := (value_multiply p y r hp hy hr).andE₂
  have hx := (TerminalIndexedFactors.factors _ _ hy).andE₁
  have b := (natural_multiple_value p (pw p u) x hp
    (pw_one_le (le_trans (le_succ_self one) hp.andE₁) u) hx).andE₂
  have e := adjusted_product p u x r hr
  have c : Γ ⊢[PRAAx] ZT.eq (ν p (multiply y r)) (ZT.ofNat u + ν p x) := by
    unfold y
    ipra_rw [e] using [subst_value]
    have v : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (Valuation.val p (pw p u))) (ZT.ofNat u) :=
      congrAdd (val_prime_power p u hp) (.eqRefl _)
    apply ZT.derive
    rw [ZT.toZ_eq b,ZT.toZ_add,ZT.toZ_add,ZT.toZ_eq v]
  apply ZT.derive
  rw [← ZT.toZ_eq a,ZT.toZ_eq c]

#print axioms adjusted_product
#print axioms adjusted_valuation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend
