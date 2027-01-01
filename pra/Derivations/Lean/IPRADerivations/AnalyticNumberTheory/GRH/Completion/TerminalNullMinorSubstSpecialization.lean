import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingPowerSpecialization
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSubstEvaluation

/-! Identify the shared assignment semantics with the original
filling polynomial at a vector of Kronecker powers. The slot layout
supplies the required label bounds for the direction filling. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalFillingPolynomialProduct (fillingPolynomial)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem slot_power_specialization (Q N S V r b z : PTm n)
    (layout : Γ ⊢[PRAAx] slotLayout Q N S V r) :
    Γ ⊢[PRAAx] fillingValue (powerVector b z (slotCount Q N)) (slotFilling N S V r) r ≐
      GaussianRationalHorner.evaluate (fillingPolynomial (slotFilling N S V r) b r) z :=
  power_specialization _ _ _ _ _ (slot_labels Q N S V r layout)

#print axioms slot_power_specialization

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
