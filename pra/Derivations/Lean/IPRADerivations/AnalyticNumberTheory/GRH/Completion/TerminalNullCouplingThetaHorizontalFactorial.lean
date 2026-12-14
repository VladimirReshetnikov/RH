import IPRADerivations.Algebra.FiniteSeries.CongruenceZeroTangent
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaProjectedCoordinate
import IPRADerivations.Algebra.FiniteSeries.EvaluationFixed

/-! # Recover the first horizontal row before clearing

The class-zero substitution gives p^I times the horizontal row.
Multiplying by I! identifies it with p^I times the derivative row.
Both computations are at the original modulus. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.DividedPowers
open LeanProofs.IPRA.Analysis.Products (fact)
open Primes (prime)
open Coefficients
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence_decode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem projected_x_factorial (p k D I R S d a E : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
    (hI : Γ ⊢[PRAAx] le one I) (live : Γ ⊢[PRAAx] lt I (succ d))
    (he : Γ ⊢[PRAAx] jetVanish (pw p k) D (succ d) E two)
    (change : let q := pw p k
      Γ ⊢[PRAAx] curveParameter p k D I R S d a ≐
        evalJet q D R S d (succ d) (translatedCoordinate p k D R S d a) (coordinateGenerator q D R S d E)) :
    let q := pw p k
    let X := projectedX q D R S d a E
    let H := curveHistory q D R S a (coeffZero q D) d
    Γ ⊢[PRAAx] scalarVector q D (pw p I) (scalarVector q D (fact I) (entry X I)) ≐
      scalarVector q D (pw p I) (inst2 readX I H) := by
  let q := pw p k
  let X := projectedX q D R S d a E
  have pos := le_trans Common.one_le_two hq
  have hd := le_trans hI (Common.le_of_lt_succ live)
  have init := curve_parameter_initial p k D I R S d a hp hq hD hR hd
  have proj := projected_x_part p k D I R S d a E zero hp hq hD hR hd hI he change
  have first := congruence_zero_tangent q D R S d I p _ _ X hq hD hR hI live
    init.andE₁ init.andE₂ (eval_jet_fixed _ _ _ _ _ _ _ _ hq hD hR) proj
  have raw := (sequence_decode readX (x := clearedCurve p k D R S a (coeffZero q D) d) live).eqTrans
    (readX_row (derivative_row_at _ _ _ _ _ _ (Common.le_of_lt_succ live)))
  refine (scale_mul _ _ _ _ _ pos).eqTrans ?_
  ipra_rw [mul_comm (pw p I) (fact I)] using [subst_scalarVector]
  refine (scale_mul _ _ _ _ _ pos).eqSymm.eqTrans ?_
  refine (scalar_right_congr _ _ _ (first.eqSymm.eqTrans raw)).eqTrans ?_
  refine (scale_mul _ _ _ _ _ pos).eqTrans ?_
  exact scalar_residue_congr _ _ _ _ _ pos
    ((congrAp2 remF (mul_comm _ _) (.eqRefl _)).eqTrans (weight_factorial _ _ _ hp))

#print axioms projected_x_factorial

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
