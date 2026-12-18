import IPRADerivations.Analysis.Polynomials.Evaluation.GaussianPolynomialTableBounds
import IPRADerivations.Analysis.Polynomials.Products.RationalPolynomialDot

/-! # A uniform bound on a rational polynomial rectangle -/

set_option autoImplicit false
set_option maxHeartbeats 440000

namespace LeanProofs.IPRA.Analysis.RationalPolynomialTableRadius

open_ipra
open GaussianPolynomialDeterminantTerms (cell)
open GaussianPolynomialTableBounds (cost subst_cost at_cell)
open GaussianRationalMetric (bounded)
open GaussianRationalMonicReduction (evaluate_congr)
open GaussianRationalReciprocal (bound_congr)
open GaussianScalarDeterminant (evaluated_lookup)
open RationalPolynomialDeterminantTermsGaussianEmbedding (embeddedTable subst_embeddedTable table_cell)
open RationalPolynomialDot (value)

variable {n : ℕ} {Γ : List (Fm PTm n)} {h k i j z R : PTm n}

def radius (P d h k R : PTm n) := cost (embeddedTable P (h+k) d) (h+k) R

ipra_subst radius

theorem cell_bound (P d : PTm n) (hz : Γ ⊢[PRAAx] bounded z R one)
    (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] bounded (value (cell P i j) d z) (radius P d h k R) one := by
  have u := lt_of_lt_of_le hi (le_add_right h k)
  have v := lt_of_lt_of_le hj (le_add_left k h)
  have e := (evaluated_lookup (embeddedTable P (h+k) d) (h+k) z i j u v).eqTrans
    (evaluate_congr (table_cell _ _ _ _ _ u v) (.eqRefl _))
  exact bound_congr e (.eqRefl _) (.eqRefl _) (at_cell _ _ _ _ _ _ hz u v)

#print axioms cell_bound

end LeanProofs.IPRA.Analysis.RationalPolynomialTableRadius
