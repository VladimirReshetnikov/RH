import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCurveParameter
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaWeightFactor
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaScalar
import IPRADerivations.Algebra.FiniteSeries.CongruenceDivisibility

/-! # Divisibility of the computed parameter

At a positive index the clearing weight contributes a factor p.
The translated curve supplies the zero constant term. Selecting
the required degrees preserves divisibility. -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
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

theorem cleared_y_divisible (p k D R S a b d j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hj : Γ ⊢[PRAAx] le one j) (hd : Γ ⊢[PRAAx] le j d) :
    Γ ⊢[PRAAx] coeffDivisible (pw p k) D p (inst2 readY j (clearedCurve p k D R S a b d)) := by
  let q := pw p k
  let H := curveHistory q D R S a b d
  have pos := pw_one_le (le_trans Common.one_le_two hp.andE₁) k
  have row := readY_row (derivative_row_at p k D d H j hd)
  refine coeff_divisible_of_scale _ _ _ _ (coeffScale q D (weightQuotient p k j) (inst2 readY j H))
    (row.eqTrans ?_)
  exact (scalar_residue_congr _ _ _ _ _ pos (weight_factor p k j hp hj)).eqTrans (scale_mul _ _ _ _ _ pos).eqSymm

theorem curve_parameter_divisible (p k D I R S d a : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D)) :
    Γ ⊢[PRAAx] jetDivisible (pw p k) D p (succ d) (curveParameter p k D I R S d a) := by
  have init := cleared_curve_initial p k D R S a (coeffZero (pw p k) D) d hp hq hD hR
  refine congruence_part_divisible _ _ _ _ _ _ _ (jet_divisible_of_positive _ _ _ _ _ ?_ ?_)
  · refine jet_vanish_of_constant _ _ _ _ ?_
    exact (sequence_decode readY (Common.lt_succ_of_le (zero_le d))).eqTrans (readY_row init)
  · ipra_enter [hi,pos] with [hp] using
      [subst_prime,subst_sequence,subst_clearedCurve,subst_coeffZero,subst_coeffDivisible,pw]
    ipra_rw [sequence_decode readY hi] using [subst_coeffDivisible]
    exact cleared_y_divisible _ _ _ _ _ _ _ _ _ hp pos (Common.le_of_lt_succ hi)

#print axioms cleared_y_divisible
#print axioms curve_parameter_divisible

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
