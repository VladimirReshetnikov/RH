import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisShortCap

/-! The absolute value of a polynomial coefficient is bounded by
the product of the permutation counts of the actual column heights.
The horizon controls the computation but does not enter this bound. -/

set_option autoImplicit false
set_option maxHeartbeats 235000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis.Short

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (count subst_count)
open GaussianRationalLowCoefficientConvolution (exponentCoefficient exponent_inside exponent_outside)
open GaussianRationalMetric (bounded)
open GaussianRationalMonicReduction (singleton_lookup)
open GaussianRationalReciprocal (bound_congr qone_bounded)
open GaussianPolynomialDeterminantTerms (cell)
open TerminalFillingPolynomialProduct (fillingPolynomial fillingHorizon empty_filling_horizon)
open TerminalFillingPolynomialRows (coefficientTable coefficient_table_at)
open SourceCoefficientReductionPivotConvolution (filling_coefficient_convolution)
open private fold_zero from
  IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingPolynomialProduct

variable {n : ℕ} {Γ : List (Fm PTm n)}

def factor : PTm 2 := count (sndT (entry (var 1) (var 0)))
def budget (F d : PTm n) := ap2 (prodF factor) d F

ipra_subst budget

theorem factor_at (F d : PTm n) :
    Γ ⊢[PRAAx] inst2 factor d F ≐ count (sndT (entry F d)) := by
  ipra_eval [factor,subst_count]

theorem budget_step (F d : PTm n) :
    Γ ⊢[PRAAx] budget F (succ d) ≐ count (sndT (entry F d))*budget F d :=
  (prod_succ factor d F).eqTrans
    ((congrMul (.eqRefl _) (factor_at F d)).eqTrans (by unfold budget; ipra_ring))

theorem next_bound (F b d e : PTm n)
    (h : Γ ⊢[PRAAx] cap (fillingPolynomial F b d) (fillingHorizon F b d) (budget F d)) :
    Γ ⊢[PRAAx] bounded (exponentCoefficient (fillingPolynomial F b (succ d))
      (fillingHorizon F b (succ d)) e) (budget F (succ d)) one := by
  let E := fstT (entry F d)
  let m := sndT (entry F d)
  let P := fillingPolynomial F b d
  let N := fillingHorizon F b d
  exact bound_congr ((filling_coefficient_convolution F b d e).eqTrans (expand P N E b m e)).eqSymm
    (budget_step F d).eqSymm (.eqRefl _) (all_words P N E b m e _ h)

theorem prefix_bound (F b d : PTm n) :
    Γ ⊢[PRAAx] cap (fillingPolynomial F b d) (fillingHorizon F b d) (budget F d) := by
  ipra_binduct d
  · ipra_enter [he]
    refine bound_congr (Prf.eqSymm ?_) (prod_zero factor _).eqSymm (.eqRefl _) qone_bounded
    exact (exponent_inside _ _ _ (Order.le_of_lt_succ he)).eqTrans
      ((entry_congr (fold_zero _ _)
        ((congrMonus (empty_filling_horizon _ _) (.eqRefl _)).eqTrans (zero_monus _))).eqTrans
        (singleton_lookup _))
  · ipra_step [ih]
    ipra_enter [_he] with [ih]
    exact next_bound _ _ _ (var 0) ih

theorem coefficient_bound (F b d e : PTm n) :
    Γ ⊢[PRAAx] bounded (exponentCoefficient (fillingPolynomial F b d) (fillingHorizon F b d) e)
      (budget F d) one :=
  .orE (lt_or_le (fillingHorizon F b d) e)
    (bound_congr (exponent_outside _ _ _ Prf.hyp0).eqSymm (.eqRefl _) (.eqRefl _) (zero_bound _))
    (at_degree _ _ _ e (prefix_bound F b d) (Order.lt_succ_of_le Prf.hyp0))

theorem table_bound (F b d k H i j : PTm n) (hi : Γ ⊢[PRAAx] lt i k) (hj : Γ ⊢[PRAAx] le j H) :
    Γ ⊢[PRAAx] bounded (cell (coefficientTable F b d k H) i j) (budget (entry F i) d) one :=
  bound_congr (coefficient_table_at F b d k H i j hi hj).eqSymm (.eqRefl _) (.eqRefl _)
    (coefficient_bound (entry F i) b d j)

#print axioms factor_at
#print axioms budget_step
#print axioms next_bound
#print axioms prefix_bound
#print axioms coefficient_bound
#print axioms table_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis.Short
