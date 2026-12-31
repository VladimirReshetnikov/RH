import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalTraceOneLift

/-! # Norms of the observed Gram determinant and the two unit multipliers

Set the covolume allowance from the selected column rate and the
projection factor. One paid pair of observations then gives all
three norm bounds and full rank of the generator Hankel matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalTraceOne

open_ipra
open TerminalLiftSamples (Programs mass_tests)
open TerminalLiftSettled (Price)
open TerminalLocalHeight (Budget)
open TerminalRateBudget (rates)
open TerminalRateObservations (Heights prior precision)
open TerminalRestrictedRate (rate)
open TerminalTraceGenerator (regular)
open TerminalTraceGram (Data)

variable {Γ : List (Fm PTm 1)}

def selectedBudget (p : Price) (r : PTm 1) (b : Budget) :=
  {b with covolume := rate r p.H (pw p.x (num 99)) p.rate}

theorem observed_norms (s : Programs) (p : Price) (a : Data 1) (r : PTm 1)
    (h : Heights) (b : Budget) (extra : PTm 1)
    (hp : Γ ⊢[PRAAx] le one p.H)
    (paid : Γ ⊢[PRAAx] p.paid (monus a.columns r))
    (pos : Γ ⊢[PRAAx] allowances h b)
    (src : Γ ⊢[PRAAx] observations s p a r h (selectedBudget p r b) extra) :
    let z := rates (selectedBudget p r b) p.H (monus a.columns r)
    Γ ⊢[PRAAx] regular a.generator a.degree ⋏ ((units a).field r).norms r z := by
  let v := units a
  let w := selectedBudget p r b
  let u := monus a.columns r
  let X := pw p.x (num 99)
  have checks := lift s p a r h w extra hp pos src
  have mass := mass_tests s p v r h w extra paid checks
  have raw := TerminalRestrictedMassReadings.observations v r h w p.H extra X p.Y p.rate hp mass
  have cols := TerminalRestrictedReadings.observations v r h w p.H extra X p.rate rfl hp raw
  have samples := TerminalRateObservations.observations v r h w p.H extra hp cols
  exact .andI (rank s p v r h w extra checks)
    (v.norms_of_traces r (rates w p.H u) (prior h w p.H u) (precision v r h w p.H extra) samples)

#print axioms observed_norms

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalTraceOne
