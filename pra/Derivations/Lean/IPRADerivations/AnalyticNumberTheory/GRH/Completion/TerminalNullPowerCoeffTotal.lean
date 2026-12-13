import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPowerProductTotals
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayGradeSum
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayGradeTransfer
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMultinomialScalar

/-! Collect the complete powered pairing in one coordinate and transfer the block grades to it. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open TerminalFillingKronecker (totalDegree)
open HeckeColengthPrimePrecision (rem_of_multiple_precision)
open ReplayLinear (sum_grade_prf transfer_grade gradedSummands)
open Primes (prime)
open Fermat (subst_prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def pairedCoefficient (p F S H M d N b m s t r k j l : PTm n) :=
  rem (productTotal p F S H M d N b m s t r k j l) (pw p (succ H))
ipra_subst pairedCoefficient [subst_productTotal]

theorem grade_unreduced (p H V D I G y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hI : Γ ⊢[PRAAx] le I D)
    (h : Γ ⊢[PRAAx] gradedEquations p V D I G (rem y (pw p (succ H)))) :
    Γ ⊢[PRAAx] gradedEquations p V D I G y := by
  have h1 := le_trans Common.one_le_two hp.andE₁
  refine transfer_grade _ _ _ _ _ _ _ _ one hp hI (le_refl _) ?_ h
  ipra_rw [one_mul]
  exact (rem_of_multiple_precision _ _ _ _ (pw_one_le h1 _) h1
    ((pw_succ p H).eqTrans (mul_comm _ _))).eqSymm

theorem paired_grade (p F S H M d N b m s t r k j l V D I G : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hI : Γ ⊢[PRAAx] le I D)
    (h : Γ ⊢[PRAAx] gradedSummands columnTotalBody p V D I G N
      (pairT m (productData p F S H M d N b m s t r k j l))) :
    Γ ⊢[PRAAx] gradedEquations p V D I G (pairedCoefficient p F S H M d N b m s t r k j l) := by
  have h1 := le_trans Common.one_le_two hp.andE₁
  refine sum_grade_prf _ _ _ _ _ _ _ _ _ hp hI ?_ h
  unfold pairedCoefficient
  refine (rem_of_multiple_precision _ _ _ _ (pw_one_le h1 _) h1
    ((pw_succ p H).eqTrans (mul_comm _ _))).eqTrans ?_
  exact congrAp2 remF (column_total_eq_product _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).eqSymm (.eqRefl _)

#print axioms grade_unreduced
#print axioms paired_grade

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
