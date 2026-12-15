import IPRADerivations.Analysis.Exponential.FiniteSeries.Graded.OrderBudget
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ExponentialScalar
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.RationalAdjustment
import IPRADerivations.Analysis.Polynomials.RootFinding.RealRoots.PolynomialBisection

/-! Include the original exponential denominator and undo the integral part of the source scaling. The remaining price is the raw coefficient valuation. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.Analysis.GradedExponential.RawOrder

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open ExponentialScales (scales rootExponent factorialCost)
open Primes (prime)
open ExponentialScalar (divisor divisor_value divisor_positive)
open RationalIntegerNormalization (normalize normalize_preserves_value subst_normalize)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_ofNat)
open RationalPrimeValuation (nonzero value_of_representation val_prime_power value_multiply)
open Valuation (val)
open ValuationMul (val_mul val_congr)
open RationalArithmetic (multiply)
open PolynomialBisection (zle_congr)
local notation "ν" => RationalPrimeValuation.value

variable {n : ℕ} {Γ : List (Fm PTm n)}

def multiplier (p m s q : PTm n) :=
  normalize (ZT.ofNat (pw p q)) (pw p s * divisor p m)
ipra_subst multiplier [subst_normalize,ZT.subst_ofNat,ExponentialScalar.subst_divisor,pw,subst_ap2]

theorem multiplier_value (p m s q : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] nonzero (multiplier p m s q) ⋏
      ZT.eq (ν p (multiplier p m s q)) ⟨q,s+factorialCost p m⟩ := by
  have pos := le_trans Common.one_le_two hp.andE₁
  have den := Common.one_le_mul _ _ (pw_one_le pos s) (divisor_positive p m hp)
  have num := le_congr (.eqRefl _) (zabs_ofNat _).eqSymm (pw_one_le pos q)
  have value := value_of_representation p _ _ _ hp num den (normalize_preserves_value _ _ den)
  have a := (val_congr p (zabs_ofNat _)).eqTrans (val_prime_power p q hp)
  have b := (val_mul hp (Common.pos_of_one_le (pw_one_le pos s))
    (Common.pos_of_one_le (divisor_positive p m hp))).eqTrans
      (congrAdd (val_prime_power _ _ hp) (divisor_value _ _ hp))
  refine .andI value.andE₁ (ZT.derive ?_)
  unfold multiplier
  rw [ZT.toZ_eq value.andE₂]
  simp only [ZT.toZ,natEq a,natEq b]

theorem covered (p u m s q a y R X : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (mass : Γ ⊢[PRAAx] zle (ν p R) (ZT.ofNat a))
    (cost : Γ ⊢[PRAAx] le (s+factorialCost p m+a) (u+q+y))
    (price : Γ ⊢[PRAAx] nonzero X ⟶ zle (ZT.ofNat y) (ν p X)) :
    Γ ⊢[PRAAx] RationalPrimeDivisibility.covers p u (multiply (multiplier p m s q) X) R := by
  unfold RationalPrimeDivisibility.covers
  refine .impI ?_
  have factors := RationalPrimeFactors.factors _ _ (Prf.hyp0 (Γ := Γ)
    (φ := nonzero (multiply (multiplier p m s q) X)))
  have prod := (value_multiply _ _ _ hp.wk factors.andE₁ factors.andE₂).andE₂
  have coeff := price.wk.impE factors.andE₂
  have val := (multiplier_value p m s q hp).andE₂
  refine zle_congr rfl ?_ (show nonzero (multiply (multiplier p m s q) X) :: Γ ⊢[PRAAx] zle (ν p R)
    (ZT.ofNat u + ((⟨q,s+factorialCost p m⟩ : ZT n) + ν p X)) from ?_)
  · simp only [ZT.toZ_add,ZT.toZ_eq prod,ZT.toZ_eq val.wk]
  · refine PolynomialBisection.zle_trans mass.wk (PolynomialBisection.zle_trans ?_
      (PolynomialBisection.zle_add (PolynomialBisection.zle_refl _)
        (PolynomialBisection.zle_add (PolynomialBisection.zle_refl _) coeff)))
    change _ ⊢[PRAAx] le (a + (zero + (s + factorialCost p m + zero))) (u + (q + y) + zero)
    exact le_congr (by ipra_ring) (by ipra_ring) cost.wk

#print axioms multiplier_value
#print axioms covered

end LeanProofs.IPRA.Analysis.GradedExponential.RawOrder
