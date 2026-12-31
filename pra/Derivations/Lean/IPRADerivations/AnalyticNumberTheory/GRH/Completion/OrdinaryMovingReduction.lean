import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceOrderReduction
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.PrincipalLevelModulus
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryMovingTrace
import IPRADerivations.Foundations.NumeralDivisors

/-! # Reducedness of the moving order away from 18480 times the twist

All powers in the two variable cyclotomic factors have prime
divisors in the fixed conductor. Only the quadratic discriminant
can add a prime. The selected level primes are a special case. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 34000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryMovingTrace

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_dvd)
open FinalLevelPlaceCount (fullCount)
open OrdinaryTraceOrder (binaryIndex ternaryIndex)
open OrdinaryTwistParameter (coefficient coefficient_spec)
open PrimeDivisorSupport (supportedBy avoid of_dvd support_one support_mul support_pow away_of_rem_one)
open Primes (prime)
open PrincipalLevelModulus (progressionModulus)
open RationalIntegralRepresentation (orderData)
open RationalMatrixValuation (reducedAt reducedOutside reducedOutside_at)
open RationalMetricGraph.TraceOrder
open RationalQuadratic (certificate_valid)

variable {n : ℕ} {Γ : List (Fm PTm n)} {d p : PTm n}

theorem moving_data (X : PTm n) (hd : Γ ⊢[PRAAx] prime d)
    (res : Γ ⊢[PRAAx] rem d (num 18480) ≐ num 9239) :
    Γ ⊢[PRAAx] orderData (atLevel d X).E (atLevel d X).a (two*fullCount (num 18480) X)
      (coefficient d) :=
  (index_data X hd res).order_at (dimension d X)

theorem moving_frame (d X : PTm n) : Γ ⊢[PRAAx] (atLevel d X).integralFrame := by
  refine tensor_frame (binary_frame _) ?_
  refine tensor_frame (cyclotomic_frame _ _ _) ?_
  refine tensor_frame (cyclotomic_frame _ _ _) ?_
  refine tensor_frame (cyclotomic_frame _ _ _) ?_
  exact tensor_frame (cyclotomic_frame _ _ _) (quadratic_frame _ _ _ _ _ _)

theorem moving_scale (d X : PTm n) :
    Γ ⊢[PRAAx] supportedBy (atLevel d X).scale (num 18480*d) := by
  have small (q : ℕ) (pos : 1 ≤ q) (div : q ∣ 18480) :
      Γ ⊢[PRAAx] supportedBy (num q) (num 18480*d) :=
    of_dvd (dvd_mul_all d (num_dvd pos div))
  have odd := small 3 (by decide) (by decide)
  have unit := support_one (Γ := Γ) (num 18480*d)
  refine support_mul (support_pow (succ (binaryIndex X)) (small 2 (by decide) (by decide))) ?_
  refine support_mul (support_mul odd (support_pow (ternaryIndex X) odd)) ?_
  refine support_mul (support_mul (small 5 (by decide) (by decide)) unit) ?_
  refine support_mul (support_mul (small 7 (by decide) (by decide)) unit) ?_
  refine support_mul (support_mul (small 11 (by decide) (by decide)) unit) ?_
  exact of_dvd (dvd_of_multiple (mul_comm _ d))

theorem moving_reduced_outside (X : PTm n)
    (res : Γ ⊢[PRAAx] rem d (num 18480) ≐ num 9239) :
    Γ ⊢[PRAAx] reducedOutside (num 18480*d) (atLevel d X).E (two*fullCount (num 18480) X) := by
  have valid : Γ ⊢[PRAAx] (atLevel d X).valid :=
    OrdinaryTraceExtension.tables_valid (binaryIndex X) (ternaryIndex X)
      (certificate_valid (coefficient_spec res).andE₁)
  exact reduced_outside valid (moving_frame d X) (moving_scale d X) (dimension d X)

theorem reduced_away (X : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (res : Γ ⊢[PRAAx] rem d (num 18480) ≐ num 9239)
    (away : Γ ⊢[PRAAx] neg (dvd p (num 18480*d))) :
    Γ ⊢[PRAAx] reducedAt p (atLevel d X).E (two*fullCount (num 18480) X) :=
  reducedOutside_at (moving_reduced_outside X res) hp away

theorem away_of_level {q X : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (prog : Γ ⊢[PRAAx] rem p (progressionModulus q d X) ≐ one) :
    Γ ⊢[PRAAx] neg (dvd p (q*d)) :=
  away_of_rem_one hp.andE₁ (Common.dvd_pw _ (Common.one_le_mul _ _ Common.one_le_two
    (le_trans (Common.one_le_succ (num 5)) (le_add_left _ _)))) prog

theorem good_at_level (X : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (prog : Γ ⊢[PRAAx] rem p (progressionModulus (num 18480) d X) ≐ one) :
    Γ ⊢[PRAAx] (atLevel d X).goodAt p :=
  .andI (moving_frame d X) (avoid (moving_scale d X) hp (away_of_level hp prog))

theorem reduced_at_level (X : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (res : Γ ⊢[PRAAx] rem d (num 18480) ≐ num 9239)
    (prog : Γ ⊢[PRAAx] rem p (progressionModulus (num 18480) d X) ≐ one) :
    Γ ⊢[PRAAx] reducedAt p (atLevel d X).E (two*fullCount (num 18480) X) :=
  reduced_away X hp res (away_of_level hp prog)

#print axioms moving_data
#print axioms moving_frame
#print axioms moving_scale
#print axioms moving_reduced_outside
#print axioms reduced_away
#print axioms away_of_level
#print axioms good_at_level
#print axioms reduced_at_level

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryMovingTrace
