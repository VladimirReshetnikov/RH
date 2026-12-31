import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceGoodPrime
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.PrincipalLevelModulus
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryMovingTrace
import IPRADerivations.Foundations.NumeralDivisors

/-! # Reducedness of the moving trace order at level primes

The progression modulus contains every prime used by the cyclotomic
factors and the quadratic discriminant. Thus each factor's dual frame
remains integral with invertible scale at a selected prime. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryMovingTrace

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_dvd)
open FactorVector (prime_dvd_pw)
open FinalLevelPlaceCount (fullCount)
open OrdinaryTraceOrder (binaryIndex ternaryIndex)
open OrdinaryTwistParameter (coefficient coefficient_spec)
open Primes (prime)
open PrincipalLevelModulus (progressionModulus)
open RationalMatrixValuation (reducedAt subst_reducedAt)
open RationalMetricGraph.TraceOrder
open RationalQuadratic (certificate certificate_valid)

variable {n : ℕ} {Γ : List (Fm PTm n)} {d p : PTm n}

theorem good_at_level (X : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (prog : Γ ⊢[PRAAx] rem p (progressionModulus (num 18480) d X) ≐ one) :
    Γ ⊢[PRAAx] (atLevel d X).goodAt p := by
  have base : Γ ⊢[PRAAx] dvd (num 18480*d) (progressionModulus (num 18480) d X) :=
    Common.dvd_pw _ (Common.one_le_mul _ _ Common.one_le_two
      (le_trans (Common.one_le_succ (num 5)) (le_add_left _ _)))
  have away {q : PTm n} (h : Γ ⊢[PRAAx] dvd q (num 18480*d)) :
      Γ ⊢[PRAAx] neg (dvd p q) := by
    refine .impI ((Common.not_dvd_one hp.andE₁).wk.impE ?_)
    have div := dvd_trans_all (Prf.hyp0 (φ := dvd p q)) (dvd_trans_all h base).wk
    exact dvd_congr prog.wk ((rem_rem_of_dvd div).eqTrans (dvd_refl p))
  have small (q : ℕ) (pos : 1 ≤ q) (div : q ∣ 18480) : Γ ⊢[PRAAx] neg (dvd p (num q)) :=
    away (dvd_mul_all d (num_dvd pos div))
  have bin : Γ ⊢[PRAAx] (binary (binaryIndex X)).goodAt p :=
    .andI (binary_frame _) (.impI ((small 2 (by decide) (by decide)).wk.impE
      (prime_dvd_pw hp.wk .hyp0)))
  refine tensor_good hp bin ?_
  refine tensor_good hp (cyclotomic_power_good two (ternaryIndex X) hp (small 3 (by decide) (by decide))) ?_
  refine tensor_good hp (cyclotomic_good (num 4) hp (small 5 (by decide) (by decide))) ?_
  refine tensor_good hp (cyclotomic_good (num 6) hp (small 7 (by decide) (by decide))) ?_
  refine tensor_good hp (cyclotomic_good (num 10) hp (small 11 (by decide) (by decide))) ?_
  exact quadratic_good _ _ _ _ _ (away (dvd_of_multiple (mul_comm _ d)))

theorem reduced_at_level (X : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (res : Γ ⊢[PRAAx] rem d (num 18480) ≐ num 9239)
    (prog : Γ ⊢[PRAAx] rem p (progressionModulus (num 18480) d X) ≐ one) :
    Γ ⊢[PRAAx] reducedAt p (atLevel d X).E (two*fullCount (num 18480) X) := by
  have valid : Γ ⊢[PRAAx] (atLevel d X).valid :=
    OrdinaryTraceExtension.tables_valid (binaryIndex X) (ternaryIndex X)
      (certificate_valid (coefficient_spec res).andE₁)
  have red := reduced hp valid (good_at_level X hp prog)
  ipra_transport red with [dimension d X] using [subst_reducedAt]

#print axioms good_at_level
#print axioms reduced_at_level

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryMovingTrace
