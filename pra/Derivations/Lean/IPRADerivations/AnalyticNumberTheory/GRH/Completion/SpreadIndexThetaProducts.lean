import IPRADerivations.Analysis.Polynomials.Products.RationalPolynomialDotRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexThetaShared

/-! # Two row products for a shared theta packet

Evaluate each translated response against the support matrix.
A second row product applies the common projection to the resulting
group coordinates. Both formulas hold on just the selected prefix. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalThetaPolynomial

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianScalarColumnSelection (cell_congr)
open RationalPolynomialDot (dotRow same_dot_of_entries same_dot_of_reversed subst_sameDot matchedColumns)
open TerminalThetaProjection (at_class classTable subst_classTable)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P t r N k G u i : PTm n}

theorem response_product (d X i : PTm n)
    (src : Γ ⊢[PRAAx] shared P t r) (hu : Γ ⊢[PRAAx] lt u G) :
    Γ ⊢[PRAAx] dotRow (responses P t d G X r i) (response (cell P t zero) u)
      (supports P t X r) d X r u i := by
  unfold dotRow
  ipra_enter [hj] with [src,hu] using [subst_shared,subst_sameDot,subst_cell,
    subst_responses,subst_response,subst_supports]
  refine same_dot_of_entries (responses_at _ _ _ _ _ hu hj) ?_
  unfold matchedColumns
  ipra_enter [hx] with [src,hj] using [subst_cell,subst_response,subst_shared,subst_support,subst_supports]
  exact .andI (cell_congr (common_response _ src hj) (.eqRefl _) (.eqRefl _))
    (supports_at _ _ hx hj).eqSymm

theorem class_product (d G X : PTm n) (src : Γ ⊢[PRAAx] shared P t r)
    (hr : Γ ⊢[PRAAx] le r k) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] dotRow (classTable P d N k G X t) (group (cell P t zero))
      (responses P t d G X r i) (d+d) G r i zero := by
  unfold dotRow
  ipra_enter [hj] with [src,hr,hi] using [subst_shared,subst_sameDot,subst_cell,subst_classTable,
    subst_responses,subst_group]
  refine same_dot_of_reversed (at_class _ _ _ _ _ _ _ _ _ hi (lt_of_lt_of_le hj hr)) ?_
  unfold matchedColumns
  ipra_enter [hu] with [src,hj,hi] using [subst_cell,subst_chains,subst_responses,subst_shared,subst_group]
  exact .andI ((at_chain _ _ _ _ _ _ _ hu hi).eqTrans (responses_at _ _ _ _ _ hu hj).eqSymm)
    (cell_congr (shared_at src hj).andE₂ (.eqRefl _) (.eqRefl _))

#print axioms response_product
#print axioms class_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalThetaPolynomial
