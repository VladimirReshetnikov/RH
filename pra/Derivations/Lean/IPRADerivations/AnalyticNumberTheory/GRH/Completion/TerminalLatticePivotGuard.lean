import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticePivotColumn

/-! If all columns at times l and l+1 give integral readings,
they still do at time l after any one basis exchange. -/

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

def guard (p G X m B l : PTm n) := integralMatrix p (product G (walk X B m l) m) m
ipra_subst guard [subst_integralMatrix,subst_walk]

theorem copied (p G X m B D l i j k : PTm n)
    (h : Γ ⊢[PRAAx] guard p G X m D l)
    (col : Γ ⊢[PRAAx] equal B D m j k)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] integral p (cell (product G (walk X B m l) m) i j) :=
  TerminalLocalCoefficient.transfer p
    (left_at G _ _ _ _ _ _ (follow X _ _ _ _ _ _ col hj hk) hi hj hk)
    (at_cell _ _ _ _ _ h hi hk)

theorem exchanged (p G X m B l a b : PTm n)
    (hb : Γ ⊢[PRAAx] lt b m)
    (h : Γ ⊢[PRAAx] guard p G X m B l)
    (t : Γ ⊢[PRAAx] guard p G X m B (succ l)) :
    Γ ⊢[PRAAx] guard p G X m (replace B (product X B m) m a b) l := by
  unfold guard at t
  ipra_rw [← peel] at t using [subst_integralMatrix,subst_walk]
  unfold guard integralMatrix integralRow
  ipra_enter [hi,hj] with [h,t,hb] using [subst_guard,subst_walk,subst_integralMatrix]
  ipra_scope [i,j] sh Δ shifting [p,G,X,m,B,l,a,b]
  ipra_cases (eq_or_ne j a') as [yes,no] with [hi,hj,h,t,hb]
  · refine copied p' G' X' m' _ (product X' B' m') l' i j b' t ?_ hi hj hb
    unfold equal
    ipra_enter [hk] with [yes,hj] using [subst_replace]
    exact (TerminalLocalReplacement.lookup _ _ _ _ _ _ _ hk hj).eqTrans (select_one _ _ _ (eqb_of_eq yes))
  · refine copied p' G' X' m' _ B' l' i j j h ?_ hi hj hj
    unfold equal
    ipra_enter [hk] with [no,hj] using [subst_replace]
    exact (TerminalLocalReplacement.lookup _ _ _ _ _ _ _ hk hj).eqTrans (select_zero _ _ _ (eqb_of_ne no))

#print axioms copied
#print axioms exchanged

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeDescent
