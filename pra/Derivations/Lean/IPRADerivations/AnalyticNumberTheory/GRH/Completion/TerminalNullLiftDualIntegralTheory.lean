import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftDualIntegralColumn

/-! Apply the column criterion to the coordinate tests in a generated model. -/

set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence)
open Primes (prime)
open ReplayLinear (dualColumn commonOrder)
open RationalDeterminantPrimeIntegral (integral subst_integral)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalModelInstances (all_iff)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)

variable {M : PRAModel} {x : M.V}

theorem dual_column_zero (g : Generated M x) (p F d U i J : PTm 1) (G : PTm 2) (B : PTm 3)
    (hp : prime p ∈ theory M x)
    (h : ∀ l : PTm 1, lt l F ∈ theory M x →
      integral p (pairing d U i G B J (var 0) l) ∈ theory M x) :
    let T := jetFunctional d U G
    (dualColumn p (commonOrder p d J T) F d U i J T B ≐ sequence zero F zero) ∈ theory M x := by
  have terms : allIntegral p F d U i J G B (var 0) ∈ theory M x := by
    unfold allIntegral
    rw [all_iff g]
    simp only [Fm.subst_imp,subst_lt,subst_integral,subst_pairing,subst_inst1,Syn.subst_inst_shift,
      Syn.subst_var,Syn.inst_zero,slot_inst]
    exact h
  have ctx := prepend hp (prepend terms (by simp [Uses] : Uses (theory M x) []))
  exact close (maximal M x) ctx (dual_column_zero_prf p F d U i J G B (item ctx 0) (item ctx 1))

#print axioms dual_column_zero

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual
