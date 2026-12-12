import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticePivotStep

/-! After j moves only the first N-j power readings are required. -/

set_option autoImplicit false
set_option maxHeartbeats 325000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeDescent

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs subst_zabs)
open LeanProofs.IPRA.Signum (sg)
open Primes (prime)
open RationalArithmetic (select select_one select_zero subst_select)
open RationalPrimeValuation (nonzero value subst_nonzero subst_value)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalMatrixProductDeterminant (product subst_product)
open RationalSupMetric (numeratorOf subst_numeratorOf)
open TerminalLocalReplacement (replace subst_replace)
open TerminalNewtonPrefix (subst_zle)
open TerminalIndexedCompanion (unit subst_unit)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open TerminalIndexedColumn (equal subst_equal)
open TerminalIndexedLattice (walk subst_walk at_cell)
open RationalDeterminantPrimeIntegral (integral integralMatrix integralRow subst_integralMatrix)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def horizon (p G X m N j : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift (succ N)) ⟶ le (var 0 + Syn.shift j) (Syn.shift N) ⟶
    guard (Syn.shift p) (Syn.shift G) (Syn.shift X) (Syn.shift m) (run (Syn.shift p) (Syn.shift X) (Syn.shift m) (Syn.shift j)) (var 0))

ipra_subst horizon [Syn.subst_shift,Syn.shift_subst,subst_guard,subst_run]

theorem guarded (p G X m N j l : PTm n)
    (h : Γ ⊢[PRAAx] horizon p G X m N j)
    (fit : Γ ⊢[PRAAx] le (l+j) N) :
    Γ ⊢[PRAAx] guard p G X m (run p X m j) l := by
  have hl : Γ ⊢[PRAAx] lt l (succ N) := by ipra_le sl fit + sl (zero_le j)
  ipra_specialize h at l as g with [hl,fit] using [horizon,subst_guard,subst_run]
  exact g

private theorem next_horizon (p G X m N j : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (ih : Γ ⊢[PRAAx] horizon p G X m N j) :
    Γ ⊢[PRAAx] horizon p G X m N (succ j) := by
  unfold horizon
  ipra_enter [_hl,fit] with [hm,ih] using [subst_run,subst_guard,subst_horizon]
  ipra_scope l sh Δ shifting [p,G,X,m,N,j]
  ipra_rw [advance] using [subst_guard]
  refine guard_pivot _ _ _ _ _ _ hm (guarded _ _ _ _ _ _ _ ih ?_) (guarded _ _ _ _ _ _ _ ih ?_)
  · ipra_le sl fit + sl (zero_le one)
  · ipra_le sl fit

theorem window (p G X m N j : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (h : Γ ⊢[PRAAx] horizon p G X m N zero) :
    Γ ⊢[PRAAx] horizon p G X m N j := by
  ipra_binduct_upto j using [subst_horizon]
  · exact h
  · ipra_step [ih,_hi] with [hm] using [subst_horizon]
    exact next_horizon _ _ _ _ _ _ hm ih

#print axioms guarded
#print axioms window

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeDescent
