import IPRADerivations.Analysis.Polynomials.Products.RationalPolynomialMatrix

/-! # Crossed Gram matrices of two polynomial tables -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCrossGram

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell)
open RationalPolynomialDot (dot)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def gram (P Q d h k : PTm n) :=
  RationalPolynomialMatrix.cross P Q d h k k

ipra_subst gram [RationalPolynomialMatrix.subst_cross]

theorem lookup (P Q d h k i j : PTm n) (hi : Γ ⊢[PRAAx] lt i k) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (gram P Q d h k) i j ≐ dot P Q d i j h :=
  RationalPolynomialMatrix.cross_lookup _ _ _ _ _ _ _ _ hi hj

#print axioms lookup

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCrossGram

namespace LeanProofs.IPRA.Analysis.RationalPolynomialGram

export LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCrossGram
  (gram subst_gram lookup)

end LeanProofs.IPRA.Analysis.RationalPolynomialGram
