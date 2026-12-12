import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftResponses

/-! Recover the actual translated chain energy at the signed ceiling
already allocated by the mass calculation. The tuple count, jet
residuals and branching costs are inside the response allowance.
Only the support mass is applied outside that allowance. -/

set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 6800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftKernel.Program

open_ipra
open LeanProofs.IPRA.Analysis
open RationalArgmin (rationalLE)
open TerminalRestrictedMass (size)
open TerminalRestrictedMassPrice (mass priced remainder)
open TerminalRestrictedMetric (energy)
open TerminalRestrictedPayment (limit)
open TerminalRestrictedResponse (tests)
open TerminalRateBudget (scale raw scale_positive)
open TerminalRateCeiling (top bottom)

variable {Γ : List (Fm PTm 1)} (s : Program)

def allowance (D u Y : PTm 1) (C : ZT 1) :=
  remainder (raw u C-ZT.ofNat one) (ZT.ofNat (scale D u*Y))

def scheduled (F U m i b N G X I H z k B P Q c d D u Y : PTm 1) (C : ZT 1) :=
  s.rows F U m i b N G X I H z k B P Q c d
    (top (scale D u) (allowance D u Y C)) (bottom (scale D u) (allowance D u Y C))

theorem at_mass (F U m i b N G X I H z k B P Q c d D u Y : PTm 1) (C : ZT 1)
    (hd : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] s.scheduled F U m i b N G X I H z k B P Q c d D u Y C) :
    Γ ⊢[PRAAx] tests F U m i b N G X (TerminalRestrictedMassPrice.response D u Y C) :=
  s.tests_of_rows F U m i b N G X I H z k B P Q c d
    (top (scale D u) (allowance D u Y C)) (bottom (scale D u) (allowance D u Y C))
    (TerminalRateCeiling.paid _ _ (scale_positive D u hd)).andE₁.andE₂ h

theorem chain (F U m i b N G X I H z k B P Q c d D u Y : PTm 1) (C : ZT 1)
    (hd : Γ ⊢[PRAAx] le one D)
    (hw : Γ ⊢[PRAAx] rationalLE (size U m i X) (mass D u Y))
    (h : Γ ⊢[PRAAx] s.scheduled F U m i b N G X I H z k B P Q c d D u Y C) :
    Γ ⊢[PRAAx] energy F U m i b N G X (limit D u C) :=
  TerminalRestrictedMass.chain F U m i b N G X (mass D u Y)
    (TerminalRestrictedMassPrice.response D u Y C) (limit D u C) (priced D u Y C hd) hw
    (s.at_mass F U m i b N G X I H z k B P Q c d D u Y C hd h)

#print axioms at_mass
#print axioms chain

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftKernel.Program
