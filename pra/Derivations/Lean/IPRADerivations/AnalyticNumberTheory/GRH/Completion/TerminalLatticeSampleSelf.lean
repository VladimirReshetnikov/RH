import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleRefinement

/-! Use the right table itself as a reference frame. Only the
discrepancy of the conjugated left table has to be bounded. -/

set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalDistanceOrder (distance_radius_mono_den distance_radius_mono_same)
open GaussianRationalPowerDifference (distance_refl_zero)
open TerminalCrossStack (subst_adjust)
open TerminalTraceGram (Data)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem fit_self (T b k J R : PTm n) (hr : Γ ⊢[PRAAx] le one R) :
    Γ ⊢[PRAAx] fits false T T b k J R := by
  unfold fits fitRow
  ipra_enter [hi,hj] with [hr] using [subst_adjust,subst_cell]
  exact distance_radius_mono_same hr (zero_le _) (distance_refl_zero _ _ hr)

theorem fit_weaken (left : Bool) {T Y b k J R S : PTm n}
    (hr : Γ ⊢[PRAAx] le one R) (h : Γ ⊢[PRAAx] le R S)
    (f : Γ ⊢[PRAAx] fits left T Y b k J S) :
    Γ ⊢[PRAAx] fits left T Y b k J R := by
  unfold fits fitRow
  ipra_enter [hi,hj] with [hr,h,f] using [subst_adjust,subst_cell,subst_fits]
  exact distance_radius_mono_den hr h (fit_at left f hi hj)

variable (a : Data n) (r i J : PTm n)

def rightAt := tableAt a r a.original i

def discrepancy (R : PTm n) :=
  fits true (tableAt a r a.conjugate i) (rightAt a r i) (a.rows*a.classes) a.columns J R

theorem paired_fit {R S : PTm n} (hr : Γ ⊢[PRAAx] le one R) (h : Γ ⊢[PRAAx] le R S)
    (p : Γ ⊢[PRAAx] discrepancy a r i J S) :
    Γ ⊢[PRAAx] pairFits a r i (rightAt a r i) J R :=
  .andI (fit_weaken true hr h p) (fit_self _ _ _ _ _ hr)

#print axioms fit_self
#print axioms fit_weaken
#print axioms paired_fit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
