import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartDefect
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticePivotMoments

/-! Apply the stopping criterion to a rectangular lattice chart.
The chart and its error map do not enter the pivot program. -/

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
open TerminalIndexSplit (moments)
open TerminalLatticeChart (rows intertwines recovers withError subst_rows subst_intertwines
  subst_recovers absorb plus_integral compose)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem observed (p G L C X Z r m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hg : Γ ⊢[PRAAx] nonzero (determinant G m))
    (hc : Γ ⊢[PRAAx] rows p C r m) (hz : Γ ⊢[PRAAx] integralMatrix p Z r)
    (hl : Γ ⊢[PRAAx] rows p L m r)
    (h : Γ ⊢[PRAAx] intertwines C X Z r m) (g : Γ ⊢[PRAAx] recovers G L C r m) :
    Γ ⊢[PRAAx] moments p G X m := by
  refine .andI hg ?_
  unfold horizon
  ipra_enter [_hl,_fit] with [hp,hc,hz,hl,h,g] using [subst_run,subst_guard,subst_limit,
    Fermat.subst_prime,subst_rows,subst_integralMatrix,subst_intertwines,subst_recovers]
  ipra_rw [start] using [subst_guard]
  exact TerminalLatticeChart.bound _ _ _ _ _ _ _ _ _ hp hc hz hl h g

theorem corrected (p G L C X Z E r m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hg : Γ ⊢[PRAAx] nonzero (determinant G m))
    (hc : Γ ⊢[PRAAx] rows p C r m) (hz : Γ ⊢[PRAAx] integralMatrix p Z r)
    (hl : Γ ⊢[PRAAx] rows p L m r) (he : Γ ⊢[PRAAx] rows p E r m)
    (h : Γ ⊢[PRAAx] withError C X Z E G r m) (g : Γ ⊢[PRAAx] recovers G L C r m) :
    Γ ⊢[PRAAx] moments p G X m :=
  observed _ _ _ _ _ _ _ _ hp hg hc (plus_integral hp hz (compose p E L r m r hp he hl))
    hl (absorb _ _ _ _ _ _ _ _ h g) g

#print axioms observed
#print axioms corrected

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeDescent
