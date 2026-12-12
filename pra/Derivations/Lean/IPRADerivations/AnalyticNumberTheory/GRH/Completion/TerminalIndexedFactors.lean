import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalWeightedClearing

/-! Nonvanishing of the selected norm implies nonvanishing of both
factors in a cleared presentation. This allows different powers to
test their local index losses. No inverse is required. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexedFactors

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr)
open Primes (prime)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply multiply_value product_denominator_positive)
open RationalNormalForm (absolute_scale_right)
open RationalPrimeValuation (value nonzero congr_value value_multiply)
open RationalSupMetric (numeratorOf denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem positive_left (a b : PTm n) (h : Γ ⊢[PRAAx] le one (a*b)) :
    Γ ⊢[PRAAx] le one a := by
  ipra_cases (zero_or_succ a) as [hz,hs] with [h]
  · exact lt_zero_absurd _ (le_congr (.eqRefl _) (mul_eq_zero_of_left hz) h)
  · exact Order.zero_lt_of_eq_succ hs

theorem factors (x y : PTm n) (h : Γ ⊢[PRAAx] nonzero (multiply x y)) :
    Γ ⊢[PRAAx] nonzero x ⋏ nonzero y := by
  let a := numeratorOf x
  let b := numeratorOf y
  let t := multiply x y
  have cross : Γ ⊢[PRAAx] zabs (a*b)*denominatorOf t ≐
      zabs (numeratorOf t)*RationalArithmetic.productDenominator x y :=
    (absolute_scale_right _ _).eqSymm.eqTrans
      ((zabs_congr (ZT.toZ_eq (multiply_value x y))).eqTrans (absolute_scale_right _ _))
  have pos := le_congr (.eqRefl _) cross.eqSymm
    (RationalAlgebra.positive_product h (product_denominator_positive _ _))
  have both := le_congr (.eqRefl _) (Foundations.GapDecision.zabs_mul a b) (positive_left _ _ pos)
  exact .andI (positive_left _ _ both) (positive_left _ _ (le_congr (.eqRefl _) (mul_comm _ _) both))

theorem values (p X Y U : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hn : Γ ⊢[PRAAx] nonzero X)
    (e : Γ ⊢[PRAAx] rationalEq X (multiply Y U)) :
    Γ ⊢[PRAAx] nonzero Y ⋏ nonzero U ⋏ ZT.eq (value p X) (value p Y + value p U) := by
  have prod := congr_value p (multiply Y U) X hp hn e.eqSymm
  have nz := factors _ _ prod.andE₁
  have val := value_multiply p Y U hp nz.andE₁ nz.andE₂
  exact .andI nz.andE₁ (.andI nz.andE₂ (ZT.derive
    ((ZT.toZ_eq prod.andE₂).symm.trans (ZT.toZ_eq val.andE₂))))

#print axioms values

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexedFactors
