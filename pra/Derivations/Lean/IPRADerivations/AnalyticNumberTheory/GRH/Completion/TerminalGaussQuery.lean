import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGaussMultiple

/-! Certify the computed prime recurrence by a single congruence on any monic multiple. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGauss

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalIndexSplit (directPos directNeg chargedAction)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalCorrectedGram (Data)
open TerminalPrimeRecurrence (check check_iff polynomial)
open TerminalLatticeSlope (criterion)
open Primes (prime)

variable {Γ : List (Fm PTm 1)}

variable (s : SourceData) (τ h r : PTm 1) (a : Data 1) (p : PTm 1)

def probe (D d : PTm 1) :=
  multiple p (directPos s τ h r p (var 0)) (directNeg s r p (var 0))
    (polynomial r a) D a.degree d

theorem of_probe (D d : PTm 1) (hp : Γ ⊢[PRAAx] prime p)
    (paid : Γ ⊢[PRAAx] probe s τ h r a p D d) :
    Γ ⊢[PRAAx] check s τ h r a p := by
  have prices := ((both _ _ _ _ _ _ _ hp).iffMp paid).andE₁
  exact (check_iff s τ h r a p hp).iffMpr ((criterion _ _ _ _ _).iffMp prices)

theorem on_square (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] Fm.iff (probe s τ h r a p (polynomial r a) a.degree) (check s τ h r a p) := by
  refine .andI (.impI (of_probe _ _ _ _ _ _ _ _ hp.wk .hyp0)) ?_
  ipra_enter [ok] with [hp]
  have u := (check_iff s τ h r a p hp).iffMp ok
  exact (square _ _ _ _ _ hp).iffMpr ((criterion _ _ _ _ _).iffMpr u)

#print axioms of_probe
#print axioms on_square

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGauss
