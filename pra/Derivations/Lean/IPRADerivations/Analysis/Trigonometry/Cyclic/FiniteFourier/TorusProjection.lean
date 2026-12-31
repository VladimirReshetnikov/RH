import IPRADerivations.Analysis.Trigonometry.Cyclic.FiniteFourier.TorusAverage
import IPRADerivations.Analysis.RationalArithmetic.Distances.MetricTactics
import IPRADerivations.Foundations.FirstNonzeroSum
import IPRADerivations.Core.LogicTactics

/-! # Finite Fourier projection onto a zero test

The sum over all D^N characters is exactly D^N when all frequencies
vanish. A single nonzero frequency gives cancellation within 2⁻ᵗ.
The precision depends on D, N and t alone. -/

set_option autoImplicit false
set_option maxHeartbeats 380000

namespace LeanProofs.IPRA.Analysis.FiniteFourier

open_ipra
open LeanProofs.IPRA.Foundations.FirstNonzeroSum (mark mark_eq)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterRootPhaseCutoffs (phasePrecisionFloor)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumTorusCycles
  (cycle trivialFrequencies diagonal)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumTorusAverage (subst_precision)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumTorusOffDiagonal (precision paid)
open GaussianRationalNaturalScale (naturalPoint natural_point_zero)
open GaussianRationalHorner (real_fraction_congr)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalMetric (distanceBounded)
open GaussianCoefficientNameBounds (unit unit_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def phase (D N t : PTm n) := phasePrecisionFloor (precision D N t)

ipra_subst phase [phasePrecisionFloor,subst_precision]

theorem projection (D N w k i t : PTm n) (hp : Γ ⊢[PRAAx] le one D)
    (hz : Γ ⊢[PRAAx] (k ≐ zero) ⟶ trivialFrequencies D N w)
    (hn : Γ ⊢[PRAAx] neg (k ≐ zero) ⟶ lt i N ⋏ le one (rem (entry w i) D)) :
    Γ ⊢[PRAAx] distanceBounded (cycle (phase D N t) D N w)
      (naturalPoint (pw D N * mark k)) one (unit t) := by
  ipra_rcases eq_or_ne k zero as e | e with [hp,hz,hn]
  · have a := diagonal (phase D N t) D N w hp (hz.impE e)
    have b := (mark_eq (Γ := (k ≐ zero) :: Γ) k).eqTrans (eqb_of_eq e)
    have u := real_fraction_congr
      ((congrMul (.eqRefl (pw D N)) b).eqTrans (Common.mul_one_right _)) (.eqRefl one)
    exact distance_congr a.eqSymm u.eqSymm (.eqRefl _) (.eqRefl _)
      (MetricTactics.distance_refl (unit_positive t))
  · have c := hn.impE e
    have a := paid D N w i t _ hp c.andE₁ c.andE₂ (le_refl (phase D N t))
    have b := (mark_eq (Γ := neg (k ≐ zero) :: Γ) k).eqTrans (eqb_of_ne e)
    have u := (real_fraction_congr ((congrMul (.eqRefl (pw D N)) b).eqTrans (mul_zero _))
      (.eqRefl one)).eqTrans natural_point_zero
    exact distance_congr (.eqRefl _) u.eqSymm (.eqRefl _) (.eqRefl _)
      (MetricTactics.distance_zero_of_bounded (unit_positive t) a)

#print axioms projection

end LeanProofs.IPRA.Analysis.FiniteFourier
