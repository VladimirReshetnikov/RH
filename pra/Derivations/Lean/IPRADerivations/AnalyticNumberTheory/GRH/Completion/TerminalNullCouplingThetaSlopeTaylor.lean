import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCurveSlope
import IPRADerivations.Algebra.FiniteSeries.TaylorLinearQuadratic
import IPRADerivations.Algebra.FiniteSeries.FrobeniusGram

/-! # One coefficient list for every slope evaluation

For V the velocity history, the coefficient of degree j in the slope
is −p times V at j−1, with the constant set to zero and a separate
2ph contribution in degree two. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open Fermat (subst_prime)
open Coefficients
open LeanProofs.IPRA.Analysis.RationalArithmetic (select)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Algebra.DividedPowers

variable {n : ℕ} {Γ : List (Fm PTm n)}

def slopeData (p k F R S d a h : PTm n) :=
  let q := pw p k
  linearQuadraticData q F (clearedCurve p k F R S a (coeffZero q F) d)
    (p * pred q) (coeffScale q F (p * two) h)
ipra_subst slopeData [pw,subst_linearQuadraticData,subst_clearedCurve,subst_coeffZero,subst_coeffScale]

def slopeBody : PTm 2 := linearQuadraticBody readV

theorem slope_coefficient (p k F R S d a h j : PTm n) :
    let q := pw p k
    let C := clearedCurve p k F R S a (coeffZero q F) d
    Γ ⊢[PRAAx] inst2 slopeBody j (slopeData p k F R S d a h) ≐
      coeffAdd q F (select (eqb j zero) (coeffScale q F (p * pred q) (inst2 readV (pred j) C))
        (coeffZero q F)) (select (eqb j two) (coeffZero q F) (coeffScale q F (p * two) h)) :=
  linear_quadratic_at _ _ _ _ _ _ _

theorem curve_slope_taylor (p k F R S X d L a h B : PTm n)
    (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hom : Γ ⊢[PRAAx] wordHomogeneous (pw p k) F d L one B) :
    let q := pw p k
    let N := wordLength d L
    Γ ⊢[PRAAx] curveSlope p k F R S X d L a h B ≐
      taylorAt slopeBody q F R S N (succ d) (jetAct q F R S N X B) (slopeData p k F R S d a h) := by
  have deg := word_homogeneous_act _ _ R S _ _ _ X _ hom
  have low := word_linear_vanish _ _ _ _ _ deg
  refine (jet_add_congr _ _ _ (.eqRefl _)
    (jet_act_scaled_coeff _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq)).eqSymm).eqTrans ?_
  exact taylor_linear_quadratic _ _ _ _ _ _ _ _ _ _ _ _ hq hF hR low (le_refl _)

#print axioms slope_coefficient
#print axioms curve_slope_taylor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
