import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.ExponentialScales
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalPrimeValuation
import IPRADerivations.Core.CertificateTactics
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.LinearCombination

/-! Use the cleared frame prices without rounding each price separately. A single quotient accounts for the root component and the entire network. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.Analysis.GradedExponential

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)
open Valuation (val)
open ExponentialScales (scales)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalPrimeValuation (value nonzero)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def shiftPrice (p J D I d w t : PTm n) :=
  quo (pw p J*d+I*t) (pw p J*D) + w
ipra_subst shiftPrice

def clearedEstimate (p J D I C d cost w fees x : PTm n) :=
  zle (ZT.ofNat (pw p J*monus C one*d))
    (ZT.ofNat (pw p J*D)*(value p x+ZT.ofNat (w+cost))+ZT.ofNat (I*fees))
ipra_subst clearedEstimate [RationalPrimeValuation.subst_value]

theorem recover_price (p J D I C d cost w t fees x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hs : Γ ⊢[PRAAx] scales p D I C)
    (ht : Γ ⊢[PRAAx] le t fees)
    (h : Γ ⊢[PRAAx] le (d+monus p one*val p (denominatorOf x))
      (monus p one*(shiftPrice p J D I d w t+val p (zabs (numeratorOf x))+cost))) :
    Γ ⊢[PRAAx] clearedEstimate p J D I C d cost w fees x := by
  have hC : Γ ⊢[PRAAx] le one C := by
    ipra_cases (zero_or_succ C) as [bad,good] with [hs]
    · have eq := hs.andE₂.andE₁.eqTrans ((congrMul (.eqRefl _) bad).eqTrans (mul_zero _))
      exact lt_zero_absurd _ (le_congr (.eqRefl _) eq hs.andE₁)
    exact Common.one_le_of_pos good
  have hz := pw_one_le (le_trans Common.one_le_two hp.andE₁) J
  have pos := Common.one_le_mul _ _ hz hs.andE₁
  have q := Division.mul_quo_le (x := pw p J*d+I*t) (Common.pos_of_one_le pos)
  have v := mul_le_mul_left C h
  have a : Γ ⊢[PRAAx] le (C*d+D*val p (denominatorOf x))
      (D*(shiftPrice p J D I d w t+val p (zabs (numeratorOf x))+cost)) := by
    refine le_congr ?_ ?_ v
    · ipra_lc -𝔞 (val p (denominatorOf x))*natEq hs.andE₂.andE₁
    · ipra_lc -𝔞 (shiftPrice p J D I d w t+val p (zabs (numeratorOf x))+cost)*natEq hs.andE₂.andE₁
  unfold shiftPrice at a
  have split : Γ ⊢[PRAAx] zle (ZT.ofNat (val p (zabs (numeratorOf x))))
      (value p x+ZT.ofNat (val p (denominatorOf x))) := by
    unfold zle value
    apply le_congr _ _ (le_refl (val p (zabs (numeratorOf x))+val p (denominatorOf x)))
    · exact congrAdd (.eqRefl _) (add_zero _).eqSymm
    · exact (add_zero _).eqSymm
  unfold clearedEstimate
  ipra_zle 𝔞 (pw p J)*sl a + sl q + 𝔞 I*sl ht + 𝔞 (pw p J*D)*zsl split with
    𝔞 (pw p J*d)*natEq (eq_add_of_le hC)

#print axioms recover_price

end LeanProofs.IPRA.Analysis.GradedExponential
