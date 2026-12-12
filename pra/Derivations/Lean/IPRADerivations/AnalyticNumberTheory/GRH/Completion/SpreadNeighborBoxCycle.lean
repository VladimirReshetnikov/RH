import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborBoxFrequencies
import IPRADerivations.Analysis.RationalArithmetic.Distances.MetricTactics

/-! Evaluate one finite product of additive cycles on the
quadratic differences. At a solution the observation is exact.
At every other word it is within 2⁻ᵗ of zero. -/

set_option autoImplicit false
set_option maxHeartbeats 175000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborBox

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)
open GaussianRationalNaturalScale (naturalPoint natural_point_zero subst_naturalPoint)
open GaussianGammaFactorialValues (natural_congr)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalMetric (distanceBounded)
open GaussianCoefficientNameBounds (unit unit_positive)
open TerminalVacuumTorusCycles (cycle diagonal)
open TerminalVacuumTorusAverage (subst_cycle subst_precision)
open TerminalVacuumTorusOffDiagonal (precision paid)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def phase (D M t : PTm n) := phasePrecisionFloor (precision D M t)
def mark (k : PTm n) := sg (eqb k zero)
def kernel (T V : PTm 2) (M N R t w x : PTm n) :=
  let D := modulus T V M N R x
  cycle (phase D M t) D M (frequencies T V M N R D w x)

ipra_subst phase [phasePrecisionFloor,subst_precision]
ipra_subst mark [sg]
ipra_subst kernel [subst_modulus,subst_cycle,subst_phase,subst_frequencies]

theorem at_word (T V : PTm 2) (M N R t w x : PTm n) :
    let D := modulus T V M N R x
    Γ ⊢[PRAAx] distanceBounded (kernel T V M N R t w x)
      (naturalPoint (pw D M * mark (residueCost T V M N R w x))) one (unit t) := by
  intro D
  have hd : Γ ⊢[PRAAx] le two D := le_add_right _ _
  have hp := le_trans Common.one_le_two hd
  let k := residueCost T V M N R w x
  ipra_rcases eq_or_ne k zero as e | e with [hd,hp]
  · have a := diagonal (phase D M t) D M _ hp (silent T V M N R D w x hd e)
    have b : (k ≐ zero) :: Γ ⊢[PRAAx] mark k ≐ one :=
      (congrMonus (.eqRefl _) (congrMonus (.eqRefl _) (eqb_of_eq e))).eqTrans (sg_succ zero)
    have u := natural_congr ((congrMul (.eqRefl (pw D M)) b).eqTrans (Common.mul_one_right _))
    exact distance_congr a.eqSymm u.eqSymm (.eqRefl _) (.eqRefl _) (MetricTactics.distance_refl (unit_positive t))
  · have c := heard T V M N R D w x hd e
    have a := paid D M _ _ t _ hp c.andE₁ c.andE₂ (le_refl (phase D M t))
    have b : neg (k ≐ zero) :: Γ ⊢[PRAAx] mark k ≐ zero :=
      (congrMonus (.eqRefl _) (congrMonus (.eqRefl _) (eqb_of_ne e))).eqTrans sg_zero
    have u := (natural_congr ((congrMul (.eqRefl (pw D M)) b).eqTrans (mul_zero _))).eqTrans natural_point_zero
    exact distance_congr (.eqRefl _) u.eqSymm (.eqRefl _) (.eqRefl _)
      (MetricTactics.distance_zero_of_bounded (unit_positive t) a)

#print axioms at_word

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborBox
