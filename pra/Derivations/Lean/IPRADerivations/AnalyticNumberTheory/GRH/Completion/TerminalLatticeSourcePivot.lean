import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeCyclicProgram
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSourceObserved
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSourceAgreement

/-! The basis program reads the Hankel table only through the
pivot clock. Its output on the labelled root list is exactly that
of the integral companion, for every local index. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

open_ipra
open LeanProofs.IPRA.Analysis
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalCorrectedGram (Data)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalLatticeSource (integers observed_agreement observed_limit)
open TerminalTraceRecovery (hankel subst_hankel)
open TerminalLatticeDescent (limit subst_limit subst_run)
open TerminalLatticeJoint (rectangle localTrace subst_localTrace)
open TerminalStandardBasis (at_prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable (s : SourceData) (P τ h r : PTm 1) (a : Data 1) (g w : PTm 2) (u : PTm 1)

def observedTable (a : Data 1) (u : PTm 1) := TerminalTraceGenerator.powers (observedList a u) a.degree

theorem observedTable_at (x : PTm n) :
    scalarAt (observedTable a u) x =
      TerminalTraceGenerator.powers
        (TerminalLatticeSource.observed (scalarAt a.modulus x) (scalarAt a.degree x) (scalarAt u x))
        (scalarAt a.degree x) := by
  rw [observedTable, show scalarAt (TerminalTraceGenerator.powers (observedList a u) a.degree) x =
      TerminalTraceGenerator.powers (scalarAt (observedList a u) x) (scalarAt a.degree x) from
      TerminalTraceGenerator.subst_powers (fun _ => x) _ _, observed_at]

theorem observed_clock (p x : PTm n)
    (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (int : Γ ⊢[PRAAx] integers (scalarAt a.modulus x) (scalarAt a.degree x))
    (rank : Γ ⊢[PRAAx] TerminalEulerRank.test (scalarAt a.modulus x) (scalarAt a.degree x)) :
    Γ ⊢[PRAAx] inst2 (clock a (observationProgram a (observedTable a u))) p x ≐
      inst2 (clock a (observationProgram a (arithmeticTable a))) p x := by
  rw [clock_at,clock_at,observation_at,observation_at,observedTable_at,arithmetic_at]
  exact observed_limit _ _ _ _ hm int rank

theorem observed_choice (p x : PTm n)
    (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (int : Γ ⊢[PRAAx] integers (scalarAt a.modulus x) (scalarAt a.degree x))
    (rank : Γ ⊢[PRAAx] TerminalEulerRank.test (scalarAt a.modulus x) (scalarAt a.degree x)) :
    Γ ⊢[PRAAx] inst2 (pivotChoice s P τ h r a g w (clock a (observationProgram a (observedTable a u)))) p x ≐
      inst2 (pivotChoice s P τ h r a g w (clock a (observationProgram a (arithmeticTable a)))) p x := by
  unfold pivotChoice
  rw [TerminalStandardBasis.at_prime,TerminalStandardBasis.at_prime,pivotProgram_at,pivotProgram_at]
  ipra_rw [observed_clock a u p x hm int rank] using [subst_run,RationalArithmetic.subst_select]

#print axioms observed_clock
#print axioms observed_choice

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
