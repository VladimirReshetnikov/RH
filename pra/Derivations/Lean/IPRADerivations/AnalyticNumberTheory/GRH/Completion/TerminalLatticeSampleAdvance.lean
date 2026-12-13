import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleSelf

/-! Choose the mesh before reading any of the reference tables.
The input V is a bound on the computed inverse height. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalTraceGram (Data)
open TerminalGeneratorGram (diagonalCost)
open TerminalGeneratorSchedule (resolution)
open TerminalGeneratorGap (divisor)
open TerminalLatticeSource (gap radius)

variable {Γ : List (Fm PTm 1)}

variable (a : Data 1) (L r K J V : PTm 1)

def targetFor := inverseDemand a.columns V
  (diagonalCost (a.rows*a.classes) (errorAt a L K J) (capAt a L K J))

def precisionFor := resolution (divisor (gap a.generator a.degree)) (targetFor a L K J V)

def advanceGrid :=
  let H := radius a.generator a.degree
  let Q := divisor (gap a.generator a.degree)
  mesh a.generator a.degree L (succ (TerminalGeneratorSchedule.charge a.degree H Q (targetFor a L K J V)))

theorem advance (Y : PTm 1) (h : Γ ⊢[PRAAx] le (heightAt a L r Y) V) :
    Γ ⊢[PRAAx] le (frameGrid a L r Y K J) (advanceGrid a L K J V) ⋏
      le (resolutionAt a L r Y K J) (precisionFor a L K J V) := by
  have t : Γ ⊢[PRAAx] le (targetAt a L r Y K J) (targetFor a L K J V) :=
    inverseDemand_mono _ _ h
  exact .andI (mesh_mono _ _ _ (Common.succ_le_succ (charge_mono _ _ _ t)))
    (add_le_add₂ (le_refl _) t)

#print axioms advance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
