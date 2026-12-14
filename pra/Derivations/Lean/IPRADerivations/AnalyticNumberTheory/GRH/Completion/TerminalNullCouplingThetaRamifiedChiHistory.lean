import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaHorizontalFactorial
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaRamifiedDifferential
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaParameterCancellation
import IPRADerivations.DiophantineNumberTheory.WilsonConverse

/-! # The first signed row of the ramified differential

Cancel the common power p^I. Wilson's theorem absorbs the sign
of the horizontal row, leaving the derivative at order p−1. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.DividedPowers
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.DiophantineNumberTheory.WilsonConverse (wilson_prime)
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
  let q := pw p k
  let X := entry (projectedX q D R S d a E) I
  have pack := packet
  unfold parameterPacket at pack
  ipra_rcases pack as ⟨h₂,hq,hdiv,hI,hID,hD2,hR,_,_,_⟩
  have pos := le_trans Common.one_le_two h₂
  have big := le_trans Common.one_le_two hq
  have hd := le_trans hI (Common.le_of_lt_succ live)
  have raw := projected_x_factorial p k D I R S d a E hp hq
    (le_trans Common.one_le_two hD2) hR hI live he change
  have cancel := packet_scalar_cancel p k D I (pw p I) _ _ hp (pw_one_le pos I)
    (WeightedMangoldt.pw_lt_exp h₂ hk) hID raw
  have wilson : Γ ⊢[PRAAx] rem (fact I) p ≐ rem (pred p) p := by
    have posp := Common.pos_of_two_le h₂
    refine (congrAp2 remF (congrAp2 factF period (.eqRefl _)) (.eqRefl _)).eqTrans ?_
    exact (wilson_prime hp).eqTrans (Division.div_mod_of_lt posp (Common.pred_lt posp)).andE₂.eqSymm
  refine (project_ramified_chi_leading _ _ _ _ _ _ _ _ _ _ _ packet hd he period live).eqTrans ?_
  refine Prf.eqTrans ?_ cancel
  refine Prf.eqTrans ?_ (project_scale p q D I (fact I) X pos big hdiv hID).eqSymm
  refine Prf.eqTrans ?_ (scale_mul _ _ _ _ _ pos).eqSymm
  ipra_rw [Common.mul_one_right] using [subst_scalarVector]
  exact coeff_scale_residue _ _ _ _ _ pos wilson.eqSymm

#print axioms ramified_chi_history

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
