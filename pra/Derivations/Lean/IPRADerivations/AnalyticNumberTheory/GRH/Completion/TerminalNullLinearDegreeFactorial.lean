import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearDegreeExponential

/-! The product of the individual exponential denominators is exactly
the reciprocal of the slot multi-index factorial. -/

set_option autoImplicit false
set_option maxHeartbeats 1030000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalFiniteProduct (qprod subst_qprod product_zero product_succ)
open GaussianRationalPolynomialExponential (inverseFactorial subst_inverseFactorial inverse_factorial_zero)
open TerminalJetDivisibility (multiFact subst_multiFact)
open Products (fact)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def digitFactor : PTm 2 := inverseFactorial (entry (var 1) (var 0))

theorem digit_factor_at (A i : PTm n) :
    inst2 digitFactor i A = inverseFactorial (entry A i) := by
  simp only [digitFactor,inst2,subst_inverseFactorial,subst_entry,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]

theorem factorial_product (A N : PTm n) :
    Γ ⊢[PRAAx] qprod digitFactor N A ≐ reciprocalWeight (multiFact A N) := by
  ipra_induct_upto N using [subst_qprod,subst_reciprocalWeight,subst_multiFact]
  · have z : Γ ⊢[PRAAx] multiFact A zero ≐ fact zero :=
      (prod_zero _ _).eqTrans (fact_zero zero).eqSymm
    ipra_rw [z] using [subst_reciprocalWeight]
    exact (GaussianRationalFiniteProduct.product_zero _ _).eqTrans
      (inverse_factorial_zero.eqSymm.eqTrans (reciprocal_factorial _).eqSymm)
  · ipra_step [ih,_hi] using [subst_qprod,subst_reciprocalWeight,subst_multiFact]
    refine (GaussianRationalFiniteProduct.product_succ _ _ _).eqTrans ?_
    rw [digit_factor_at]
    exact (qmul_congr ih (reciprocal_factorial _).eqSymm).eqTrans (reciprocal_step _ _).eqSymm

#print axioms digit_factor_at
#print axioms factorial_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
