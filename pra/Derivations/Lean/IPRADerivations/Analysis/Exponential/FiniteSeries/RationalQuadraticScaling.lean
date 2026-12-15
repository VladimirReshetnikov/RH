import IPRADerivations.Analysis.Exponential.FiniteSeries.RationalQuadraticExponential

/-! # Splitting the common prime-power scaling of a quadratic Taylor term

Use exact rational identities before reducing the two scaled terms. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.Analysis.RationalQuadraticExponential

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime fact_pos)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LogarithmExponentialCoefficients (value)
open FiniteExponential (power)
open Products (fact)
open RationalIntegerNormalization (normalize)
open RationalArithmetic (multiply)
open RationalAlgebra (multiply_congr multiply_associative)
open RationalQuadraticFactorial (cancel_denominator)
open GaussianRationalSyntheticBounds (natCode natCode_congr)

open private regroup from
  IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalQuadraticFactorialProduct

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem apply_weight (D W c : PTm n) (a : ZT n) (hd : Γ ⊢[PRAAx] le one D)
    (e : Γ ⊢[PRAAx] multiply W (natCode D) ≐ natCode c) :
    Γ ⊢[PRAAx] multiply (natCode c) (normalize a D) ≐ multiply W (normalize a one) :=
  (multiply_congr e.eqSymm (.eqRefl _)).eqTrans ((multiply_associative _ _ _).eqTrans
    (multiply_congr (.eqRefl _) (cancel_denominator D a hd)))

theorem scale_summand (p d A h j W V : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hj : Γ ⊢[PRAAx] le j (quo d two)) :
    let i := monus d (j+j)
    (Γ ⊢[PRAAx] multiply W (natCode (fact i)) ≐ natCode (pw p i)) →
    (Γ ⊢[PRAAx] multiply V (natCode (pw p j * fact j)) ≐ natCode (pw p (j+j))) →
    (Γ ⊢[PRAAx] multiply (natCode (pw p d)) (summand p d A h j) ≐
      multiply (multiply W (normalize (value (entry A i)) one))
        (multiply V (normalize (power h j) one))) := by
  intro i w v
  have low : Γ ⊢[PRAAx] le (j+j) d :=
    le_congr (by ipra_ring) (.eqRefl _) (Division.mul_le_of_le_quo (.eqRefl two) hj)
  have split := (eq_add_of_le low).eqTrans (add_comm _ _)
  have e := (congrAp2 powF split (.eqRefl p)).eqTrans (pw_add p i (j+j))
  have pos := Common.one_le_mul _ _ (pw_one_le (le_trans Common.one_le_two hp.andE₁) j)
    (Common.one_le_of_pos (fact_pos j))
  refine (multiply_congr (natCode_congr e) (.eqRefl _)).eqTrans ?_
  refine (regroup _ _ _ _).eqSymm.eqTrans ?_
  exact multiply_congr (apply_weight _ _ _ _ (Common.one_le_of_pos (fact_pos i)) w)
    (apply_weight _ _ _ _ pos v)

#print axioms apply_weight
#print axioms scale_summand

end LeanProofs.IPRA.Analysis.RationalQuadraticExponential
