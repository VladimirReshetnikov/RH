import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaNativeCharacterProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaNativeCharacterNorm
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.CoprimeModulus

/-! Multiplicativity of the original sampled twist, including nonunit factors. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaNativeCharacterMultiplication

open_ipra
open LeanProofs.IPRA.Analysis
open CoprimeModulus (cop_of_mul)
open LeanProofs.IPRA.DiophantineNumberTheory.QuarticStep (congrGcd)
open CharacterCyclicRootMultiplication (cyclicProductBudget)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (qmul qzero positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left)
open GeneratedExponentTables (count)
open TwistThetaNativeCharacterNorm (native_nonunit)
open TwistThetaNativeCharacterProduct (native_twist_product)
open TwistThetaResidueClasses (nativeTwist)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The native twist multiplies up to its original phase error for all
indices. When the first factor is a nonunit both sides vanish exactly. -/
theorem native_character_multiplication (q o d c a b r : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hd : Γ ⊢[PRAAx] Primes.prime d) (hodd : Γ ⊢[PRAAx] par d ≐ one)
    (late : Γ ⊢[PRAAx] le (phasePrecisionFloor r) c) :
    Γ ⊢[PRAAx] distanceBounded (qmul (nativeTwist q o d c a) (nativeTwist q o d c b))
      (nativeTwist q o d c (a*b)) cyclicProductBudget (unit r) := by
  let P := q*d
  have hdp := Common.pos_of_two_le hd.andE₁
  have hP := Common.pos_of_one_le (positive_product q d (Common.one_le_of_pos hq) (Common.one_le_of_pos hdp))
  ipra_cases (eq_or_ne (gcd a P) one) as [ha, hna] with [hq, ho, hd, hodd, late, hdp, hP]
  · exact native_twist_product q o d c a b r hq ho hd hodd ha late
  · have prodNonunit : neg (gcd a P ≐ one) :: Γ ⊢[PRAAx] neg (gcd (a*b) P ≐ one) := by
      ipra_enter [hab] with [hna, hP]
      have commuted := (congrGcd (mul_comm b a) (.eqRefl P)).eqTrans hab
      exact hna.impE (cop_of_mul hP commuted)
    let v := nativeTwist q o d c b
    have left := (qmul_congr (native_nonunit q o d c a hq hdp ho hna) (.eqRefl v)).eqTrans (qmul_zero_left v)
    have right := native_nonunit q o d c (a*b) hq hdp ho prodNonunit
    exact distance_congr left.eqSymm right.eqSymm (.eqRefl _) (.eqRefl _)
      (MetricTactics.distance_refl (z := qzero) (unit_positive r))

#print axioms native_character_multiplication

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaNativeCharacterMultiplication
