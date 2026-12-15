import IPRADerivations.Algebra.DividedPowers.HorizontalFactorial
import IPRADerivations.Algebra.FiniteSeries.FactorialResidueSign
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaRamifiedDifferential
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaParameterCancellation

/-! # The first signed row of the ramified differential

Cancel the common power p^I. Wilson's theorem absorbs the sign
of the horizontal row, leaving the derivative at order p−1. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.DividedPowers.Cleared (projected_x_factorial)
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.DividedPowers
open LeanProofs.IPRA.Analysis.Products (fact)
open Primes (prime)
open Coefficients
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem ramified_chi_history (p k D I R S U V d a E : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw p k) p D I R S U V)
    (period : Γ ⊢[PRAAx] I ≐ pred p) (hk : Γ ⊢[PRAAx] lt I k)
    (live : Γ ⊢[PRAAx] lt I (succ d))
    (he : Γ ⊢[PRAAx] jetVanish (pw p k) D (succ d) E two)
    (change : let q := pw p k
      Γ ⊢[PRAAx] curveParameter p k D I R S d a ≐
        evalJet q D R S d (succ d) (translatedCoordinate p k D R S d a) (coordinateGenerator q D R S d E)) :
    let q := pw p k
    let H := curveHistory q D R S a (coeffZero q D) d
    Γ ⊢[PRAAx] scalarVector p I one (entry (projectedChi q p D I R S d a E) I) ≐
      scalarVector p I one (inst2 readX I H) := by
  have pack := packet
  unfold parameterPacket at pack
  ipra_rcases pack as ⟨_,hq,_,hI,hID,hD2,hR,_,_,_⟩
  have hd := le_trans hI (Common.le_of_lt_succ live)
  have raw := projected_x_factorial p k D I R S d a E hp hq
    (le_trans Common.one_le_two hD2) hR hI live he change
  exact (project_ramified_chi_leading _ _ _ _ _ _ _ _ _ _ _ packet hd he period live).eqTrans
    (factorial_residue_sign p k D I I _ _ hp hk hID period raw)

#print axioms ramified_chi_history

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
