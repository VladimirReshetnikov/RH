import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumCyclotomicNativeResidual

/-! At primitive phases of the current divisor, the quotient of the
ambient binomial by the earlier divisor-stage product is cofinally
small. This uses exact division by that earlier product and the
already-checked exact divisions at smaller conductors. -/

set_option autoImplicit false
set_option maxHeartbeats 240000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumCyclotomicCompositeCofactor

open_ipra
open LeanProofs.IPRA.Analysis
open CyclotomicBinomialValue (binomial_value)
open CyclotomicCompositeDivides (dividesBinomial)
open CyclotomicCompositeStage (stage subst_stage)
open CyclotomicCompositeValues (degreeOf monicOf subst_degreeOf subst_monicOf)
open CyclotomicExactDivides (cyclotomicExact)
open CyclotomicRowsConstantBridge (monic_list_length monic_list_lead)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianPowerFactorMonicQuotient (cofactor cofactor_length power_product_evaluation subst_cofactor)
open GaussianRationalHorner (evaluate qmul horner_canonical)
open GaussianRationalLowerBounds (cancel_bounded_product)
open GaussianRationalMetric (bounded qsub)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (qone power bound_congr)
open TerminalVacuumCyclotomicDivisorReadback (value)
open TerminalVacuumCyclotomicPowers (generator period_multiple)
open TerminalVacuumCyclotomicResidualClock (factor_denominator_positive productDenominator)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def quotient (k D : PTm n) := cofactor (monicOf (stage k D)) (degreeOf (stage k D)) k

def clock (k D t : PTm n) := TerminalVacuumCyclotomicResidualClock.clock D t+
  TerminalVacuumCyclotomicPowers.clock (succ k) t

ipra_subst quotient [subst_cofactor,subst_monicOf,subst_stage,subst_degreeOf]

theorem quotient_length (k D : PTm n) :
    Γ ⊢[PRAAx] Foundations.SequenceComposition.length (quotient k D) ≐ succ (succ (succ k)) :=
  cofactor_length _ _ _

/-- Exact division by the stored prefix gives the product identity
with the original powered phase. -/
theorem quotient_value (k D z : PTm n) (h : Γ ⊢[PRAAx] dividesBinomial (stage k D) k) :
    Γ ⊢[PRAAx] qmul (evaluate (quotient k D) z) (value k D z) ≐ qsub (power z (succ k)) qone := by
  let S := stage k D
  let F := monicOf S
  let m := degreeOf S
  let Q := quotient k D
  have hf : Γ ⊢[PRAAx] Foundations.SequenceComposition.length F ≐ succ m := monic_list_length _ _
  have same := power_product_evaluation F m k z h.andE₁ hf (monic_list_lead _ _) h.andE₂
  have product := GaussianRationalPolynomialProduct.product_evaluation (Γ := Γ) F Q m (succ (succ k)) z hf
    (quotient_length k D)
  exact (qmul_commutative _ _).eqTrans (product.eqSymm.eqTrans (same.eqTrans (binomial_value (succ k) z)))

/-- The original cofactor has the displayed bound at every sufficiently
late primitive phase for the admitted divisor. -/
theorem quotient_bound (k D p a t : PTm n) (hD : Γ ⊢[PRAAx] le one D) (endAt : Γ ⊢[PRAAx] le D (succ k))
    (unitAct : Γ ⊢[PRAAx] gcd D a ≐ one) (divides : Γ ⊢[PRAAx] dvd D (succ k))
    (hp : Γ ⊢[PRAAx] le (clock k D t) p) (hexact : Γ ⊢[PRAAx] cyclotomicExact k)
    (h : Γ ⊢[PRAAx] dividesBinomial (stage k D) k) :
    Γ ⊢[PRAAx] bounded (evaluate (quotient k D) (generator p D a)) (productDenominator D) (unit t) := by
  let z := generator p D a
  let Q := evaluate (quotient k D) z
  let S := value k D z
  let B := productDenominator D
  have away := (TerminalVacuumCyclotomicNativeResidual.prefix_floor k D p a t hD endAt unitAct
    (le_trans (le_add_right _ _) hp) hexact).andE₂
  have near := period_multiple p D a (succ k) (succ k) t hD (le_refl _) divides
    (le_trans (le_add_left _ _) hp)
  have small : Γ ⊢[PRAAx] bounded (qmul Q S) one (unit t) :=
    bound_congr (quotient_value k D z h).eqSymm (.eqRefl _) (.eqRefl _) near
  exact bound_congr (.eqRefl _) (one_mul B) (.eqRefl _)
    (cancel_bounded_product Q S one (unit t) B (horner_canonical _ _ _) (unit_positive t)
      (pw_one_le (factor_denominator_positive D hD) D) away small)

#print axioms quotient_value
#print axioms quotient_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumCyclotomicCompositeCofactor
