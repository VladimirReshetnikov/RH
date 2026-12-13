import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMarkedRow

/-! Each marked row is exactly the vector of the original filling
polynomial at its own horizon. The common table covers every such
horizon by construction, independently of the marking conditions. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open TerminalDiagramRadix (diagramRadix)
open TerminalFillingDiagramGrid (increasingPolynomials)
open TerminalFillingDiagramRows (diagramPolynomials)
open TerminalFillingProductAction (retainedFillingCount)
open TerminalFillingPolynomialRows (degree_le_common_right)
open TerminalFillingPolynomialProduct (fillingPolynomial fillingHorizon)
open SourceCoefficientReductionInverseCap (markedTable markedHorizon)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem marked_horizon_covers (D P d N i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] le (fillingHorizon (entry (diagramPolynomials D P d N) i) (diagramRadix D d) d)
      (markedHorizon D P d N) :=
  degree_le_common_right (increasingPolynomials D d) (diagramPolynomials D P d N) (diagramRadix D d)
    d (retainedFillingCount D d) N i hi

theorem evaluate_marked_row (p F S H J v D P d N i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hl : Γ ⊢[PRAAx] le (succ (markedHorizon D P d N)) (pw (diagramRadix D d) v))
    (fit : Γ ⊢[PRAAx] le (pw p J * succ (markedHorizon D P d N)) F)
    (hi : Γ ⊢[PRAAx] lt i N) :
    let R := entry (diagramPolynomials D P d N) i
    let b := diagramRadix D d
    Γ ⊢[PRAAx] evaluateRow p F S H J b v (markedTable D P d N) N (succ (markedHorizon D P d N)) i ≐
      polynomialVector (pw p (succ H)) F (pw p J) (fillingPolynomial R b d) (fillingHorizon R b d) :=
  evaluate_table_row p F S H J (diagramRadix D d) v (diagramPolynomials D P d N) d N _ i
    hp (Common.one_le_succ _) hl fit hi (marked_horizon_covers D P d N i hi)

namespace Family

variable (a : Family n)

def filling (i : PTm n) := entry (diagramPolynomials a.diagram a.marking a.count a.size) i

theorem evaluate_row (p F S H J i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (fit : Γ ⊢[PRAAx] le (a.fieldDegree p J) F)
    (hi : Γ ⊢[PRAAx] lt i a.size) :
    Γ ⊢[PRAAx] evaluateRow p F S H J a.radix a.extent a.coefficients a.size a.extent i ≐
      polynomialVector (pw p (succ H)) F (pw p J) (fillingPolynomial (a.filling i) a.radix a.count)
        (fillingHorizon (a.filling i) a.radix a.count) :=
  evaluate_marked_row p F S H J a.extent a.diagram a.marking a.count a.size i hp a.extent_bound fit hi

end Family

#print axioms marked_horizon_covers
#print axioms evaluate_marked_row
#print axioms Family.evaluate_row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
