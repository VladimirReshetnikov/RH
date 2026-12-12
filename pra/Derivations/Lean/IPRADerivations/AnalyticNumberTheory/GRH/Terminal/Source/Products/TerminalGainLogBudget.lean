import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalGainSupport
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.DecayScheduleHarmonic

/-! The actual finite harmonic logarithms give the charge bound for
the nonsplit-prime prefix and one exceptional level prime. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainLogBudget

open_ipra
open LeanProofs.IPRA.Analysis
open DecayScheduleHarmonic (log_num_le_cutoff)
open PrimeRemainderHarmonicBound (logNum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A bound for a masked harmonic-logarithm numerator on the source
support. The available charge numerator at denominator `F` is at
least (X^2 F+operatorname{logNum}(M,F,P)). -/
theorem log_budget (w : PTm 2) (X P x M F B : PTm n)
    (hXP : Γ ⊢[PRAAx] le X P)
    (head : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift X) ⟶
      le (inst2 w (var 0) (Syn.shift x)) (logNum (Syn.shift M) (Syn.shift F) (var 0))))
    (gap : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift (monus P X)) ⟶
      (inst2 w (Syn.shift X+var 0) (Syn.shift x) ≐ zero)))
    (level : Γ ⊢[PRAAx] le (inst2 w P x) (logNum M F P))
    (paid : Γ ⊢[PRAAx] le (X*(X*F)+logNum M F P) B) :
    Γ ⊢[PRAAx] le (ap2 (sumF w) (succ P) x) B := by
  refine TerminalGainSupport.budget w X P x (X*F) B hXP ?_ gap
    (le_trans (add_le_add_left _ level) paid)
  ipra_enter [small]
  exact le_trans (head.allOpen.wk.impE small)
    (log_num_le_cutoff (Syn.shift M) (Syn.shift F) (var 0) (Syn.shift X)
      (le_trans (le_of_lt small)
        (le_trans (le_succ_self _) (RationalClosure.succ_le_two_pow _))))

#print axioms log_budget

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainLogBudget
