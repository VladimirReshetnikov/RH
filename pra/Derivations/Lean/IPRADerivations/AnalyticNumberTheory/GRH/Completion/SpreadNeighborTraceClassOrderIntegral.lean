import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassOrderDefect
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassOrderRows
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.QuadraticProductRows

/-! # Integrality of the constant and linear rows for the quadratic order -/

set_option autoImplicit false
set_option maxHeartbeats 165000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborOrderEvaluation

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open CyclotomicRowsIntegerScalars (integer_one)
open CyclotomicRowsIntegerCompanion (integerRows)
open RationalGaussianEmbedding (scalarOne)
open TerminalVacuumQuadraticCyclotomicProduct (integer_remainder)
open TerminalVacuumQuadraticProductRows (integer_product_rows)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q : PTm n}

theorem integral_product (G H K L : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (g : Γ ⊢[PRAAx] integerRows G (phi q) zero) (h : Γ ⊢[PRAAx] integerRows H (phi q) zero)
    (k : Γ ⊢[PRAAx] integerRows K (phi q) zero) (l : Γ ⊢[PRAAx] integerRows L (phi q) zero) :
    Γ ⊢[PRAAx] integerRows (constant q G H K L) (phi q) zero ⋏
      integerRows (linear q G H K L) (phi q) zero := by
  have pair := integer_product_rows q (num 2310) G H K L hq g h k l
  have e := CyclotomicExactDegree.cyclotomic_degree_phi q hq
  exact .andI pair.andE₁ (change_count e (integral_affine _ _ scalarOne _
    (change_count e.eqSymm pair.andE₂) (integer_remainder H L hq h l) integer_one))

#print axioms integral_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborOrderEvaluation
