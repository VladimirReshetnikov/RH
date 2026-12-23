import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.QuadraticProductValue
import IPRADerivations.Algebra.FiniteSeries.MonicQuadraticProduct

/-! # Multiplication under evaluation in a quadratic cyclotomic order

Represent an element by the two integer rows of its coefficients in the
basis 1, B. If B² is the negative of δ and W evaluates the reduced powers,
the row product evaluates to the product of the two values. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 8500

namespace LeanProofs.IPRA.Analysis.RationalMonicAction

open_ipra
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis)
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.FiniteSeries.Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open CyclotomicRowsIntegerCompanion (integerRows)
open TerminalVacuumQuadraticProductRows (constantRows basisRows)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}
  {q F R S D δ W B G H K L : PTm n}

def quadraticValue (q F R S W B m G H : PTm n) :=
  coeffAdd q F (rowValue q F R S W m G) (coeffMul q F R S B (rowValue q F R S W m H))

omit [Coefficients] in
ipra_subst quadraticValue [subst_coeffAdd,subst_coeffMul,subst_rowValue]

variable [ModularCoefficients] [CoordinateCoefficients] [MonicCoefficients]

theorem quadratic_value_mul (hq : Γ ⊢[PRAAx] le two q)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hD : Γ ⊢[PRAAx] le one D) (bound : Γ ⊢[PRAAx] le (phi D + phi D) D)
    (powers : Γ ⊢[PRAAx] readsPowers q F R S W D)
    (sq : Γ ⊢[PRAAx] coeffMul q F R S B B ≐ coeffNeg q F (coeffScale q F δ (basis q F zero)))
    (g : Γ ⊢[PRAAx] integerRows G (phi D) zero) (h : Γ ⊢[PRAAx] integerRows H (phi D) zero)
    (k : Γ ⊢[PRAAx] integerRows K (phi D) zero) (l : Γ ⊢[PRAAx] integerRows L (phi D) zero) :
    let E := quadraticValue q F R S W B (phi D)
    Γ ⊢[PRAAx] E (constantRows D δ G H K L) (basisRows D G H K L) ≐
      coeffMul q F R S (E G H) (E K L) := by
  intro E
  have v := quadratic_product_values δ hq hF hR hD bound powers g h k l
  exact (sum_congr q F v.andE₁ (mul_pair_congr q F R S (.eqRefl B) v.andE₂)).eqTrans
    (MonicCoefficients.monic_quadratic_product q F R S δ B _ _ _ _ hq hF hR sq).eqSymm

#print axioms quadratic_value_mul

end LeanProofs.IPRA.Analysis.RationalMonicAction
