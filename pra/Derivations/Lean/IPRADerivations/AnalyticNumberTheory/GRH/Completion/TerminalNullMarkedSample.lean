import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMarkedVectors
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPivotTarget

/-! The coordinate detected by the raw marking survives for the sum
of the original filling polynomials, with the given signed row weights. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis.RationalPrimeValuation (nonzero)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open TerminalFillingDiagramRows (diagramPolynomials)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace Family

variable (a : Family n)

def fillingSum (q F W A : PTm n) :=
  weightedFillings q F W A (diagramPolynomials a.diagram a.marking a.count a.size) a.radix a.count a.size

theorem evaluate_rows (p F S H J A : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (fit : Γ ⊢[PRAAx] le (a.fieldDegree p J) F) :
    Γ ⊢[PRAAx] evaluateRows p F S H J a.radix a.extent A a.coefficients a.size a.extent ≐
      a.fillingSum (pw p (succ H)) F (pw p J) A :=
  evaluate_marked_rows p F S H J a.extent a.diagram a.marking a.count a.size A hp a.extent_bound fit

theorem sample_filling_sum (p F S J u R i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (fit : Γ ⊢[PRAAx] le (a.fieldDegree p J) F) :
    let H := rowOrder p u R i
    Γ ⊢[PRAAx] a.rowSample p F S J u R i ≐
      a.fillingSum (pw p (succ H)) F (pw p J) (rowWeights p H u R a.size) :=
  a.evaluate_rows p F S _ J _ hp fit

theorem filling_sum_live (p F J u R i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] a.valid)
    (fit : Γ ⊢[PRAAx] le (a.fieldDegree p J) F)
    (hi : Γ ⊢[PRAAx] lt i a.size) (hq : Γ ⊢[PRAAx] nonzero (entry R i)) :
    let j := a.detection p J u R i
    let H := rowOrder p u R i
    let q := pw p (succ H)
    let Y := a.fillingSum q F (pw p J) (rowWeights p H u R a.size)
    Γ ⊢[PRAAx] lt j F ⋏ neg (rem (entry Y j) q ≐ zero) := by
  have live := a.target_detected p F zero J u R i hp h fit hi hq
  ipra_rw [a.sample_filling_sum p F zero J u R i hp fit] at live using [subst_entry]
  exact live

end Family

#print axioms Family.evaluate_rows
#print axioms Family.sample_filling_sum
#print axioms Family.filling_sum_live

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
