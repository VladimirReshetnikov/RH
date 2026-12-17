import IPRADerivations.Analysis.Polynomials.Products.RationalChangedDot
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexThetaProducts

/-! # Move the selected basis through both theta sums

A common action and group projection make the two sums linear in
the support vectors. Only these vectors need to be bounded after
the selected change. There is no integrality assumption on the
change itself. -/

set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalThetaPolynomial

open_ipra
open LeanProofs.IPRA.Analysis
open Fermat (subst_prime)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open Primes (prime)
open RationalArithmetic (multiply subst_multiply)
open RationalGraphColumns (changeTable subst_changeTable)
open RationalIntegralColumns (weightedTail weightedRow subst_weightedTail)
open RationalPolynomialDot (weighted_changed_dot)
open RationalWeightedDot (column subst_column tail_column)
open RationalWeightedLocal (subst_coefficients)
open TerminalThetaProjection (classTable subst_classTable)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p a b g P t d G X N r k B i j l : PTm n}

theorem changed_responses (hp : Γ ⊢[PRAAx] prime p)
    (src : Γ ⊢[PRAAx] shared P t r) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j l)
    (act : Γ ⊢[PRAAx] actionBounds p a g (cell P t zero) d N G X)
    (sup : Γ ⊢[PRAAx] column p b (changeTable (supports P t X r) B X r l d) X d j) :
    Γ ⊢[PRAAx] column p (multiply a b)
      (changeTable (responses P t d G X r i) B G r l (d+d)) G (d+d) j := by
  unfold column
  ipra_enter [hu] with [hp,src,hi,hj,sup,act] using [subst_actionBounds,subst_prime,subst_shared,subst_column,subst_multiply,
    subst_changeTable,subst_cell,subst_responses,subst_supports,subst_coefficients]
  have h := act.andE₂
  ipra_specialize h at (var 0) as hresp with [hu] using [subst_weightedTail,subst_response]
  exact weighted_changed_dot hp hu hj (response_product _ _ _ src hu)
    (tail_column hresp hi (zero_le _)) sup

theorem changed_projection (hp : Γ ⊢[PRAAx] prime p)
    (src : Γ ⊢[PRAAx] shared P t r) (hr : Γ ⊢[PRAAx] le r k)
    (act : Γ ⊢[PRAAx] actionBounds p a g (cell P t zero) d N G X)
    (sup : Γ ⊢[PRAAx] weightedTail p b (changeTable (supports P t X r) B X r l d) X zero l d) :
    Γ ⊢[PRAAx] weightedTail p (multiply g (multiply a b))
      (changeTable (classTable P d N k G X t) B N r l (degree d)) N zero l (degree d) := by
  unfold weightedTail weightedRow
  ipra_enter [hi,hj,low] with [hp,src,hr,act,sup] using [subst_prime,subst_shared,subst_actionBounds,
    subst_weightedTail,subst_multiply,subst_changeTable,subst_cell,subst_classTable,subst_supports,
    subst_degree,subst_coefficients]
  exact weighted_changed_dot hp hi hj (class_product _ _ _ src hr hi) act.andE₁
    (changed_responses hp src hi hj act (tail_column sup hj low))

#print axioms changed_responses
#print axioms changed_projection

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalThetaPolynomial
