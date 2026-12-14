import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTranslatedThetaAddition
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaDerivativeProduct
import IPRADerivations.Algebra.DividedPowers.CurveThetaJet

/-! # A polynomial theta quotient on the cleared curve

Keep the missing quadratic term explicit as the image of a
Gaussian derivative table. The calculation uses the same
weights for every factor, including that correction. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open Fermat (subst_prime)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Algebra.DividedPowers
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)
open DividedPowers.TableRing DividedPowers.OrdinaryRing

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem translated_theta_quotient (p k F R S d a b z j m P e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hP : Γ ⊢[PRAAx] entry P zero ≐ coeffUnit (pw p k) F R S)
    (test :
      let q := pw p k
      let c : TableContext Γ := ⟨q, F, R, S, d, hq, hF, hR⟩
      curveThetaTest c a b z j m P (ofTable c (jetConst q F d e))) :
    let q := pw p k
    let c : TableContext Γ := ⟨q, F, R, S, succ d, hq, hF, hR⟩
    let H := clearedCurve p k F R S a b d
    let X := sequence readX (succ d) H
    let T := sequence readT (succ d) H
    let G := derivativeMap p k F (succ d) (gaussian q F R S (succ d) e)
    let J := ofJet c
    J (jetRescale q F R S (succ d) z T) = J (jetPower q F R S (succ d) T j) * J G *
      J (evalJet q F R S (succ (succ m)) (succ d) X P) := by
  intro q c H X T G J
  let raw := curveHistory q F R S a b d
  exact curve_theta_jet ⟨q, F, R, S, d, hq, hF, hR⟩ derivativeFactor (pairT p k)
    a b z j m P e X T (derivative_factor_initial p k hp hq)
    (derivative_product p k F R S (succ d) hp hF)
    (derivative_map_X p k F d raw) (derivative_map_T p k F d raw) hP test

#print axioms translated_theta_quotient

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
