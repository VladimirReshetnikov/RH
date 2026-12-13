import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftDualPaidColumn

/-! In a generated model test the scaled rational pairing separately
at each coordinate and assemble the zero column. -/

set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence)
open HeckeColengthResidueSums (scalarVector)
open Primes (prime)
open ReplayLinear (dualColumn commonOrder)
open RationalArithmetic (multiply subst_multiply)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalDeterminantPrimeIntegral (integral subst_integral)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalModelInstances (all_iff)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)

variable {M : PRAModel} {x : M.V}

theorem paid_column_zero (g : Generated M x) (p F d U i J c : PTm 1) (G : PTm 2) (B : PTm 3)
    (hp : prime p ∈ theory M x)
    (h : ∀ l : PTm 1, lt l F ∈ theory M x →
      integral p (multiply (natCode c) (pairing d U i G B J (var 0) l)) ∈ theory M x) :
    let T := jetFunctional d U G
    let K := commonOrder p d J T
    (scalarVector (pw p K) F c (dualColumn p K F d U i J T B) ≐ sequence zero F zero) ∈ theory M x := by
  have terms : allPaid p F d U i J c G B (var 0) ∈ theory M x := by
    unfold allPaid
    rw [all_iff g]
    simp only [Fm.subst_imp,subst_lt,subst_integral,subst_multiply,subst_natCode,subst_pairing,
      subst_inst1,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero,slot_inst]
    exact h
  have ctx := prepend hp (prepend terms (by simp [Uses] : Uses (theory M x) []))
  exact close (maximal M x) ctx (paid_column_zero_prf p F d U i J c G B (item ctx 0) (item ctx 1))

#print axioms paid_column_zero

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual
