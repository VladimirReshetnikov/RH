import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartExact
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnBudget

/-! The product of the denominators of the recovered coefficients
clears every discrepancy, independently of the shift and any extension
of the original integer trace table. -/

set_option autoImplicit false
set_option maxHeartbeats 270000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeChart

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_le')
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianPolynomialMultiplicationMatrix (slot)
open RationalArithmetic (select)
open RationalGaussianEmbedding (scalarOne)
open RationalIntegerNormalization (positive_form)
open RationalSupMetric (denominatorOf)
open TerminalTraceRecovery (modulus)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def scalarBody : PTm 2 :=
  select (eqb (var 0) (sndT (var 1)))
    (entry (fstT (var 1)) (slot (sndT (var 1)) (var 0))) scalarOne

def spacing (P m : PTm n) := RationalFiniteSum.denominator scalarBody (succ m) (pairT P m)

ipra_subst spacing

private theorem scalar_at (T m j : PTm n) :
    Γ ⊢[PRAAx] inst2 scalarBody j (pairT (modulus T m) m) ≐ relation T m j := by
  unfold relation
  ipra_eval [scalarBody]

theorem discrepancy_dvd (T m t i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] dvd (denominatorOf (discrepancy T m t i)) (spacing (modulus T m) m) := by
  refine RationalColumnBudget.dot_dvd scalarBody (succ m) (pairT (modulus T m) m)
    (lookup (window T m t) (monicColumn T m) m (succ m) one i zero hi (le_refl one)) ?_
  ipra_enter [hj] with [hi]
  ipra_scope j sh Δ shifting [T,m,t,i]
  have h := window_at T' m' t' i' j hi (Order.le_of_lt_succ hj)
  exact .andI (congrSucc ((congrSnd h).eqTrans (snd_pair _ _)))
    ((coefficient_cell T' m' j hj).eqTrans ((relation_at T' m' j).eqTrans (scalar_at T' m' j).eqSymm))

theorem discrepancy_denominator (T m t i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] le (denominatorOf (discrepancy T m t i)) (spacing (modulus T m) m) :=
  dvd_le' (positive_form (RationalArgmin.denominator_positive _)) (discrepancy_dvd T m t i hi)
    (positive_form (RationalFiniteSum.denominator_positive scalarBody (succ m) _))

#print axioms discrepancy_dvd
#print axioms discrepancy_denominator

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeChart
