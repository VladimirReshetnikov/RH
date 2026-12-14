import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaClearedTangent
import IPRADerivations.Algebra.FiniteSeries.CongruencePart

/-! # The formal parameter from the cleared curve

Retain the translated Y coefficients of degrees congruent to one
modulo I. This is the parameter at pz, before shifting by X. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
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

variable {n : ℕ} {Γ : List (Fm PTm n)}

def curveParameter (p k D I R S d a : PTm n) :=
  let q := pw p k
  let C := clearedCurve p k D R S a (coeffZero q D) d
  congruencePart q D (succ d) I one (sequence readY (succ d) C)
ipra_subst curveParameter [pw,subst_clearedCurve,subst_coeffZero,subst_congruencePart,subst_sequence]

theorem curve_parameter_initial (p k D I R S d a : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D)) (hd : Γ ⊢[PRAAx] le one d) :
    let q := pw p k
    let T := curveParameter p k D I R S d a
    Γ ⊢[PRAAx] jetVanish q D (succ d) T one ⋏ entry T one ≐ coeffScale q D p (coeffUnit q D R S) := by
  intro q T
  let C := clearedCurve p k D R S a (coeffZero q D) d
  have init := cleared_curve_initial p k D R S a (coeffZero q D) d hp hq hD hR
  have first := cleared_y_tangent p k D R S a (coeffZero q D) d hp hq hD hR (scalar_zero_vec _ _ _) hd
  have hi := Common.succ_le_succ hd
  refine .andI (congruence_part_vanish _ _ _ _ _ _ _ (jet_vanish_of_constant _ _ _ _ ?_)) ?_
  · exact (sequence_decode readY (Common.lt_succ_of_le (zero_le d))).eqTrans (readY_row init)
  · exact (congruence_part_tangent q D (succ d) I (sequence readY (succ d) C) hi).eqTrans
      ((sequence_decode readY hi).eqTrans first)

#print axioms curve_parameter_initial

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
