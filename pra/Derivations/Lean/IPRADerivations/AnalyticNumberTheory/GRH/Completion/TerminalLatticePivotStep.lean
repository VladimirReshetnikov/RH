import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticePivotStable
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticePivotGuard

/-! Keep a power bound through one step of the determinant descent. -/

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

private theorem safe_guard (p G X m B l u : PTm n)
    (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] guard p G X m B l)
    (t : Γ ⊢[PRAAx] guard p G X m B (succ l)) :
    Γ ⊢[PRAAx] guard p G X m (safe B (product X B m) m u) l := by
  have hb : Γ ⊢[PRAAx] lt (rem u m) m := (div_mod_at (Common.pos_of_one_le hm)).andE₂
  ipra_cases (alternatives B (product X B m) m u) as [old,new] with [h,t,hb]
  · ipra_rw [old] using [subst_guard]
    exact h
  · ipra_rw [new.andE₁] using [subst_guard]
    exact exchanged _ _ _ _ _ _ (quo u m) _ hb h t

theorem guard_pivot (p G X m B l : PTm n)
    (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] guard p G X m B l)
    (t : Γ ⊢[PRAAx] guard p G X m B (succ l)) :
    Γ ⊢[PRAAx] guard p G X m (pivot p X B m) l := by
  ipra_cases (change p X B m) as [old,new] with [hm,h,t]
  · ipra_rw [stops p X B m old] using [subst_guard]
    exact h
  · ipra_rw [new.andE₁] using [subst_guard]
    exact safe_guard _ _ _ _ _ _ (choice p B (product X B m) m) hm h t

#print axioms guard_pivot

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeDescent
