import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPoolChart
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePairedInverse
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleRank
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalTraceOneLive

/-! # A single Gram test for the fixed polynomial tables

Over a quotient domain the two unit corrections are already live.
It suffices to detect the Gram factor at one embedding, for example
by a bounded approximate inverse of the paired matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 47000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable.PoolPlan

open_ipra
open LeanProofs.IPRA.Analysis
open OrdinaryInvolutionQueryRule (Request)
open RationalMonicFiniteHeight (nonzero_of_rank)
open RationalMonicKernel (zeroAt)
open TerminalLatticeSample (full_of_live_factors pairedMatrix inverseMesh rightInverseTest paired_nonzero)
open TerminalLatticeSource (integers)
open TerminalTraceOne (unit_live)

variable {Γ : List (Fm PTm 1)} (a : PoolPlan) (q : Request) (b : PTm 1)

theorem live_of_gram
    (int : Γ ⊢[PRAAx] integers a.polynomial (succ a.degreeIndex))
    (valid : Γ ⊢[PRAAx] TerminalEulerRank.test a.polynomial (succ a.degreeIndex)) :
    let f := (a.input q b).field
    (Γ ⊢[PRAAx] f.fieldTest) → (Γ ⊢[PRAAx] neg (zeroAt f.D f.degree)) →
      (Γ ⊢[PRAAx] a.live q b) := by
  intro f dom gram
  have hm : Γ ⊢[PRAAx] le one f.degree := Common.one_le_succ a.degreeIndex
  have unit := unit_live a.polynomial f.degree hm int valid
  exact nonzero_of_rank f.F (f.H (a.rank q b)) f.degree
    (full_of_live_factors f (a.rank q b) hm dom gram unit unit)

theorem live_of_inverse (X H i : PTm 1)
    (int : Γ ⊢[PRAAx] integers a.polynomial (succ a.degreeIndex))
    (valid : Γ ⊢[PRAAx] TerminalEulerRank.test a.polynomial (succ a.degreeIndex)) :
    let f := (a.input q b).field
    (Γ ⊢[PRAAx] f.fieldTest) → (Γ ⊢[PRAAx] lt i f.degree) →
    (Γ ⊢[PRAAx] rightInverseTest (pairedMatrix f (inverseMesh f H) i) X f.columnCount H) →
      (Γ ⊢[PRAAx] a.live q b) := by
  intro f dom hi inv
  exact a.live_of_gram q b int valid dom
    (paired_nonzero f X H i (Common.one_le_succ a.degreeIndex) hi inv)

#print axioms live_of_gram
#print axioms live_of_inverse

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable.PoolPlan
