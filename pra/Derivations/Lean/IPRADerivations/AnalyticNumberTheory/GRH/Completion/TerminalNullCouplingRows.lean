import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingCatalogueSum

/-! Group a flat rational sum into rows of equal width. The entry at column
w of row t comes from the original index t*F+w. The width may be zero. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open RationalFiniteSum (subst_sum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rationalRowBody (f : PTm 2) : PTm 2 :=
  let F := fstT (var 1)
  RationalFiniteSum.sum (offB f) F (pairT (var 0 * F) (sndT (var 1)))

theorem rational_row_at (f : PTm 2) (t F x : PTm n) :
    Γ ⊢[PRAAx] inst2 (rationalRowBody f) t (pairT F x) ≐
      RationalFiniteSum.sum (offB f) F (pairT (t*F) x) := by
  ipra_eval [rationalRowBody,subst_sum]

theorem rational_sum_rows (f : PTm 2) (N F x : PTm n) :
    Γ ⊢[PRAAx] RationalFiniteSum.sum f (N*F) x ≐
      RationalFiniteSum.sum (rationalRowBody f) N (pairT F x) := by
  ipra_induct N using [subst_sum,subst_pairT]
  · exact (RationalSumSegments.sum_congr _ (zero_mul _) (.eqRefl _)).eqTrans
      ((RationalFiniteSum.sum_zero _ _).eqTrans (RationalFiniteSum.sum_zero _ _).eqSymm)
  · ipra_step [ih] using [subst_sum,subst_pairT]
    refine (RationalSumSegments.sum_congr _ (succ_mul _ _) (.eqRefl _)).eqTrans
      ((RationalSumSegments.split _ _ _ _).eqTrans
        (Prf.eqTrans ?_ (RationalFiniteSum.sum_succ _ _ _).eqSymm))
    exact RationalAlgebra.add_congr ih (rational_row_at _ _ _ _).eqSymm

#print axioms rational_row_at
#print axioms rational_sum_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
