import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTaylorCurve
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaUnitAction
import IPRADerivations.Algebra.DividedPowers.CurveSecondOrder
import IPRADerivations.Algebra.DividedPowers.SignedTaylorReduction

/-! # A scalar differential test for a theta coefficient

The test uses the signed correction r, with a² = −7r, throughout.
The horizontal coordinate and its velocity need no choice of a. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open Fermat (subst_prime)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Algebra.DividedPowers
open TableRing

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem second_order_taylor (p F R S d a A h x u v : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p (d+d)))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p (d+d)) F)) :
    let k := d+d
    let q := pw p k
    let c : TableContext Γ := ⟨q,F,R,S,d,hq,hF,hR⟩
    let X := MonicBasis.basis q F one
    let r := signedResidue p k h
    let V := actionScalar q F R S r
    let t := signedTable p k F R S d A
    (constantTable c a ^ 2 = -(7 * tableScalar c r)) →
    SecondOrderTheta c (-(7 * tableScalar c r)) 0 x u v t →
    (Γ ⊢[PRAAx] entry (curveSeries p k F R S X d a V) d ≐ taylorVector p F d R S A h) := by
  intro k q c X r V t sq system
  refine curve_taylor_vector _ _ _ _ _ _ _ _ hp hq hF hR ?_
  refine Cleared.raw_taylor_of_reduction _ _ _ _ _ _ _ _ hq hF hR ?_
  refine curve_theta_of_second_order c a (coeffZero q F) (x := x) (u := u) (v := v) ?_
  rw [sq,constant_table_zero]
  exact system

#print axioms second_order_taylor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
