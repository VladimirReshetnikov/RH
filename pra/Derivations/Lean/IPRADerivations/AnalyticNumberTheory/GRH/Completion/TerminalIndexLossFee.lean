import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexLossTail
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexLossScale

/-! Pay the fee of the chart's actual signed index rows from
prime-by-prime bounds against the unrounded source loss. T counts
the translates times the ramified dimension. -/

set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 6600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexLossFee

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Analysis.GammaEulerMesh (factorial_positive)
open TerminalEmbeddingSource (fees)
open TerminalGainFold (weighted)
open TerminalGainPrice (at_variable)
open TerminalGainWeight (column column_reads)
open TerminalIndexLossScan (localCaps scan)
open TerminalLocalHeight (Chart)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalRateExactFees (fee)
open TerminalRateSchedule (loss)
open TerminalSourceGain (scale)

variable {Γ : List (Fm PTm 1)}

def caps (z : Chart) (s : SourceData) (T : PTm 1) :=
  localCaps (fees z.index one z.degree) s.signed.neg (scale s) (num 9*z.clearing*T)
    (z.extent s) (var 0)

theorem index (z : Chart) (s : SourceData) (D M L T ℓ : PTm 1)
    (hd : Γ ⊢[PRAAx] le one z.clearing)
    (hp : Γ ⊢[PRAAx] le s.far s.exceptionPrime)
    (hf : Γ ⊢[PRAAx] le one s.baseLogDen)
    (h : Γ ⊢[PRAAx] caps z s T)
    (budget : Γ ⊢[PRAAx] loss s M L)
    (unit : Γ ⊢[PRAAx] D*s.placeCount*(s.near*s.base)*(s.baseLogNum*s.baseLogNum*s.baseLogNum)
      ≐ ℓ*(s.baseLogDen*s.baseLogDen*s.baseLogDen)) :
    Γ ⊢[PRAAx] zle (fee z s D M L z.index) (ZT.ofNat (T*ℓ)) := by
  let w := column M L
  let e := fees z.index one z.degree
  let A := (weighted e w).sum (z.extent s) (var 0)
  let V := ap2 (sumF (s.signed.neg*w)) (z.extent s) (var 0)
  have read := column_reads (Γ := Γ) M L (z.extent s) (var 0)
  rw [at_variable M,at_variable L] at read
  have sum := scan e s.signed.neg w _ _ _ _ _ _ read h
  have tail := TerminalIndexLossTail.estimate s M L (z.extent s) hp (le_add_right _ _) budget
  exact TerminalIndexLossScale.settle D (fact L) T z.clearing (fact s.far) s.placeCount
    (s.near*s.base) s.baseLogNum s.baseLogDen ℓ V A (Common.one_le_mul _ _ hd (factorial_positive L))
    (factorial_positive s.far) hf sum tail unit

#print axioms index

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexLossFee
