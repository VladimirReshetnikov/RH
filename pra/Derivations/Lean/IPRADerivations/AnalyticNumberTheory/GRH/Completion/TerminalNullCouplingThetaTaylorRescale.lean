import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTaylorSeries
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaEvaluateQuadratic

/-! # Corrected rational coefficients after a common change of variable

At each index multiply the raw derivative by z^i before applying its
factorial weight. Only one additional equality is needed for the
quadratic numerator, at exponent two. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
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
open LeanProofs.IPRA.Analysis.RationalQuadraticExponential (series)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem curve_rational_rescale (p k F R S X d a V z A h : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (rows : let q := pw p k
      let T := sequence readT (succ d) (clearedCurve p k F R S a (coeffZero q F) d)
      Γ ⊢[PRAAx] weightedRows p k F R S (jetRescale q F R S (succ d) z T) A d)
    (weight : let q := pw p k
      Γ ⊢[PRAAx] coeffMul q F R S (coeffPower q F R S z two) V ≐
        actionScalar q F R S (signedResidue p k h)) :
    let q := pw p k
    Γ ⊢[PRAAx] jetRescale q F R S (succ d) z (curveSeries p k F R S X d a V) ≐
      scaledRationalSeries p k F R S X d (series p d A h) := by
  let q := pw p k
  let T := sequence readT (succ d) (clearedCurve p k F R S a (coeffZero q F) d)
  refine (jet_rescale_comm q F R S (succ d) z X _ hq hF hR).eqTrans ?_
  refine .eqTrans ?_ (weighted_rational_series _ _ _ _ _ _ _ _ _ _ hp hq hF hR rows)
  refine jet_rescale_congr _ _ _ _ _ (.eqRefl _) ?_
  refine (jet_rescale_mul q F R S (succ d) z T _ hq hF hR).eqTrans ?_
  refine jet_mul_congr _ _ _ _ _ (.eqRefl _) ?_
  refine (quadratic_rescale p k F R S d z V hq hF hR).eqTrans ?_
  ipra_rw [weight] using [subst_quadraticSeries]

#print axioms curve_rational_rescale

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
