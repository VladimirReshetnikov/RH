import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullGradeBudgetNetwork

/-! Compute the exact price of every supported exponent pattern.
It is the same for all live coefficients. A larger allowance for
heights or charges gives the corresponding weak inequality. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.GradeBudget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open MinorBudget (rows detBody chargeBody counts subst_counts)
open MinorSource (records degree)
open MinorAxis (setup)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (a : FamilyNetwork n)

theorem live_exact (E V G C m b W D I e : PTm n)
    (hb : Γ ⊢[PRAAx] le b a.N)
    (shape : Γ ⊢[PRAAx] setup (records a.records E V G C m a.Q b) a.records a.Q)
    (support : Γ ⊢[PRAAx] live (records a.records E V G C m a.Q b) a.records a.Q b e) :
    let T := records a.records E V G C m a.Q b
    Γ ⊢[PRAAx] amount a b W D I (degree T a.records a.Q) e ≐
      I * observed a V + (pw a.p a.J * D) * filling a W V := by
  intro T
  have eq := record_charge (rows a) W I (pw a.p a.J * D) a.records E V G C m a.Q b a.N e hb shape support
  exact eq.eqTrans (congrAdd (congrMul (.eqRefl _)
    (regroup_cost (sums (rows a) a.Q a.N) a.records E V G C m a.Q b a.N hb shape)) (.eqRefl _))

theorem live_cost (E V G C m b W D I e : PTm n)
    (hb : Γ ⊢[PRAAx] le b a.N)
    (shape : Γ ⊢[PRAAx] setup (records a.records E V G C m a.Q b) a.records a.Q)
    (support : Γ ⊢[PRAAx] live (records a.records E V G C m a.Q b) a.records a.Q b e)
    (num : Γ ⊢[PRAAx] a.counts ≐ histogram a V) :
    let T := records a.records E V G C m a.Q b
    Γ ⊢[PRAAx] amount a b W D I (degree T a.records a.Q) e ≐
      I * a.cost + (pw a.p a.J * D) * filling a W V :=
  (live_exact a E V G C m b W D I e hb shape support).eqTrans
    (congrAdd (congrMul (.eqRefl _) (observed_eq a V num)) (.eqRefl _))

theorem live_bound (E V G C m b W D I e : PTm n)
    (hb : Γ ⊢[PRAAx] le b a.N)
    (shape : Γ ⊢[PRAAx] setup (records a.records E V G C m a.Q b) a.records a.Q)
    (support : Γ ⊢[PRAAx] live (records a.records E V G C m a.Q b) a.records a.Q b e)
    (num : Γ ⊢[PRAAx] enough (histogram a V) a.counts a.Q a.N)
    (w : PTm n) (hw : Γ ⊢[PRAAx] le (filling a W V) w) :
    let T := records a.records E V G C m a.Q b
    Γ ⊢[PRAAx] le (amount a b W D I (degree T a.records a.Q) e)
      (I * a.cost + (pw a.p a.J * D) * w) :=
  le_congr (live_exact a E V G C m b W D I e hb shape support).eqSymm (.eqRefl _)
    (Common.add_le_add (mul_le_mul_left I (observed_le a V num)) (mul_le_mul_left _ hw))

#print axioms live_exact
#print axioms live_cost
#print axioms live_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.GradeBudget
