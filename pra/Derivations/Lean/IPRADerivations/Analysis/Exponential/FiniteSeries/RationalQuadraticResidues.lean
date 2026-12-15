import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ExponentialWeightFactorial
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ScaledNaturalSums
import IPRADerivations.Analysis.Exponential.FiniteSeries.RationalQuadraticScaling
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ScalarCriterion

/-! # Reduce one signed Taylor term times a quadratic exponential term

The weights on the two signed numerators are p^i/i! and p^j/j!.
The second term had degree 2j and denominator p^j j! before
the substitution Z ↦ p Z. Both weights already occur in the
cleared curve calculation. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Analysis.RationalQuadraticExponential

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open RationalPrimeDivisibility
open ExponentialScalar
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open Primes (prime)
open Fermat (subst_prime)
open GaussianRationalSyntheticBounds (natCode natCode_congr subst_natCode)
open RationalArithmetic (multiply subst_multiply)
open RationalIntegerNormalization (normalize subst_normalize)
open RationalDeterminantPrimeIntegral (integral integral_normalize integral_multiply)
open LogarithmExponentialCoefficients (value subst_value)
open FiniteExponential (power subst_power)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def signedWeight (p k i z : PTm n) :=
  weight p k (i+i) i * scalarResidue p k (normalize (LogarithmExponentialCoefficients.value z) one)
ipra_subst signedWeight [subst_weight,subst_scalarResidue,subst_normalize,LogarithmExponentialCoefficients.subst_value]

def taylorWeight (p k d A h j : PTm n) :=
  let i := monus d (j+j)
  signedWeight p k i (entry A i) * signedWeight p k j (FiniteExponential.powerCode h j)
ipra_subst taylorWeight [subst_signedWeight,subst_entry,FiniteExponential.subst_powerCode]

private theorem signed_weight (p k i z : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    let y := multiply (expRatio p (i+i) i) (normalize (LogarithmExponentialCoefficients.value z) one)
    Γ ⊢[PRAAx] integral p y ⋏ agreesAt p k y (natCode (signedWeight p k i z)) := by
  have a := exp_ratio_integral p (i+i) i hp (le_refl _)
  have b := integral_normalize p one (LogarithmExponentialCoefficients.value z) hp (le_refl one) (ValuationMul.not_dvd_one hp.andE₁)
  exact .andI (integral_multiply _ _ _ hp a b)
    (product_agreement hp a (scalar_residue p k _ hp a) (scalar_residue p k _ hp b))

theorem taylor_weight (p k d A h j : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hj : Γ ⊢[PRAAx] le j (quo d two)) :
    Γ ⊢[PRAAx] agreesAt p k (multiply (natCode (pw p d)) (summand p d A h j))
      (natCode (taylorWeight p k d A h j)) := by
  let i := monus d (j+j)
  have e := scale_summand p d A h j _ _ hp hj (exp_ratio_factorial p i hp) (clear_ratio p (j+j) j hp)
  have a := signed_weight p k i (entry A i) hp
  have b := signed_weight p k j (FiniteExponential.powerCode h j) hp
  exact agree_congr e.eqSymm (.eqRefl _) (product_agreement hp a.andE₁ a.andE₂ b.andE₂)

#print axioms taylor_weight

def taylorBody : PTm 2 :=
  let v := sndT (var 1)
  let t := fstT v
  let z := sndT v
  taylorWeight (fstT t) (fstT (var 1)) (sndT t) (fstT z) (sndT z) (var 0)

def taylorSum (p k d A h : PTm n) :=
  ap2 (sumF taylorBody) (succ (quo d two)) (pairT k (pairT (pairT p d) (pairT A h)))
ipra_subst taylorSum [quo]

theorem taylor_body (p k d A h j : PTm n) :
    Γ ⊢[PRAAx] inst2 taylorBody j (pairT k (pairT (pairT p d) (pairT A h))) ≐
      taylorWeight p k d A h j := by
  ipra_eval [taylorBody,subst_taylorWeight]

theorem taylor_sum (p k d A h : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] agreesAt p k (multiply (natCode (pw p d)) (coefficient p d A h))
      (natCode (taylorSum p k d A h)) := by
  refine scaled_natural_sum _ _ _ _ _ _ _ _ hp ?_
  ipra_enter [hj] with [hp] using [subst_prime,pw,quo]
  ipra_rw [body_at,taylor_body] using [subst_agreesAt,subst_multiply,subst_natCode]
  exact taylor_weight _ _ _ _ _ _ hp (Order.le_of_lt_succ hj)

theorem taylor_agreement (p k d A h y : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (e : Γ ⊢[PRAAx] y ≐ RationalQuadraticExponential.coefficient p d A h) :
    let v := multiply (natCode (pw p d)) y
    Γ ⊢[PRAAx] integral p v ⋏ agreesAt p k v (natCode (taylorSum p k d A h)) := by
  have u := agree_congr (RationalAlgebra.multiply_congr (.eqRefl _) e.eqSymm) (.eqRefl _)
    (taylor_sum p k d A h hp)
  exact .andI (integral_of_product_agreement hp u) u

#print axioms taylor_agreement
#print axioms taylor_body
#print axioms taylor_sum

end LeanProofs.IPRA.Analysis.RationalQuadraticExponential
