import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalPrincipalPlaces
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalGainCofinalSource
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalAmountReserve

/-! The actual cofinal conductor has exactly c raw class-one residues.
The source counts c times the totient of the original modulus, so the
same estimate holds with the place count used by the loss. -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open SignedGammaWindowSelection.Grid (scalarAt)
open Products (fact)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalGainPrice (at_variable)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderCofinalPlaces (totalPlaceCount cutoffWithPlaces)
open TerminalGainCofinalSource (data)
open TerminalGainCofinalPlaces (fibre_read)
open CenteredGeometricPrimeModelGuard (totient_positive)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)

variable {Γ : List (Fm PTm 1)}

theorem slots_le_places (s : Inputs) (x t B P : PTm 1) (hq : Γ ⊢[PRAAx] le one s.leftModulus) :
    Γ ⊢[PRAAx] le (totalPlaceCount x) (data s x t B P).placeCount :=
  le_congr (Common.mul_one_right _) (.eqRefl _)
    (mul_le_mul_left _ (totient_positive _ hq))

theorem cofinal_principal_slots (s : Inputs) (x t B P p : PTm 1)
    (hp : Γ ⊢[PRAAx] le two p) (hq : Γ ⊢[PRAAx] le two s.leftModulus) :
    let z := data s x t B P
    Γ ⊢[PRAAx] le (p*inst2 (principal z) p (var 0))
      (num 4*fact z.far*totalPlaceCount x*(z.near*z.base)) :=
  principal_cap (data s x t B P) p (totalPlaceCount x) hp hq (fibre_read _ _)

theorem cofinal_principal (s : Inputs) (x t B P p : PTm 1)
    (hp : Γ ⊢[PRAAx] le two p) (hq : Γ ⊢[PRAAx] le two s.leftModulus) :
    let z := data s x t B P
    Γ ⊢[PRAAx] le (p*inst2 (principal z) p (var 0))
      (num 4*fact z.far*z.placeCount*(z.near*z.base)) :=
  le_trans (cofinal_principal_slots s x t B P p hp hq) (mul_le_mul_right _
    (mul_le_mul_left _ (slots_le_places s x t B P (le_trans Common.one_le_two hq))))

#print axioms slots_le_places
#print axioms cofinal_principal_slots
#print axioms cofinal_principal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
