import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartMixedTrace
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartSpacing
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnBudget

/-! The unit column determines the required precision. The height
controls evaluation on the sample grid. The reduced denominator of
each exact Hankel moment divides the same column spacing. -/

set_option autoImplicit false
set_option maxHeartbeats 270000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeMixed

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_le')
open GaussianRationalReciprocal (bound_congr)
open RationalIntegerNormalization (positive_form)
open RationalMatrixProductDeterminant (product_cell)
open RationalSupMetric (denominatorOf)
open TerminalGeneratorCoefficients (small)
open TerminalInverseColumn (read)
open TerminalTraceRecovery (hankel)

export LeanProofs.IPRA.Analysis.RationalColumnBudget
  (scalar coefficient weight height spacing subst_scalar subst_height subst_spacing bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def demand (Z m : PTm n) := succ ((m*height Z m + one)*(spacing Z m*spacing Z m))
ipra_subst demand

theorem height_bound (Z m : PTm n) :
    Γ ⊢[PRAAx] small (read Z m) m (height Z m) := by
  unfold small
  ipra_enter [hj]
  ipra_scope j sh Δ shifting [Z,m]
  exact bound_congr (column_at Z' m' j hj).eqSymm (.eqRefl _) (.eqRefl _)
    (RationalColumnBudget.height_at Z' m' j hj)

theorem spacing_dvd (T Z m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] dvd (denominatorOf (exactMoment T Z m i)) (spacing Z m) := by
  refine RationalColumnBudget.dot_dvd coefficient m Z
    (product_cell (hankel T m) Z m i zero hi (le_trans (Common.one_le_succ _) hi)) ?_
  ipra_enter [hj] with [hi]
  ipra_scope j sh Δ shifting [T,Z,m,i]
  exact .andI (congrSucc ((congrSnd (IntegerHankel.at_hankel T' m' i' j hi hj)).eqTrans (snd_pair _ _)))
    (RationalColumnBudget.coefficient_at Z' j).eqSymm

theorem spacing_bound (T Z m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] le (denominatorOf (exactMoment T Z m i)) (spacing Z m) :=
  dvd_le' (positive_form (RationalArgmin.denominator_positive _)) (spacing_dvd T Z m i hi)
    (positive_form (RationalFiniteSum.denominator_positive coefficient m Z))

#print axioms height_bound
#print axioms spacing_dvd
#print axioms spacing_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeMixed
