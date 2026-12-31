import IPRADerivations.Analysis.RationalArithmetic.Distances.GaussianRationalDistanceOrder
import IPRADerivations.Analysis.RationalArithmetic.Scaling.GaussianRationalNaturalScale
import IPRADerivations.Core.InductTactics

/-! # Distance from the indicator of a formula

A computable bit decides the formula. An estimate against its value
therefore proves a disjunction, with the same error in either case. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianRationalMetric

open_ipra
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (real_fraction_congr)
open GaussianRationalNaturalScale (naturalPoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def indicatorDistance (p : Fm PTm n) (w a b : PTm n) :=
  (p ⋏ distanceBounded w (naturalPoint one) a b) ⋎
  (neg p ⋏ distanceBounded w (naturalPoint zero) a b)

theorem indicator_distance (p : Fm PTm n) (z w a b : PTm n) (hz : Γ ⊢[PRAAx] le z one)
    (he : Γ ⊢[PRAAx] Fm.iff (le one z) p)
    (hd : Γ ⊢[PRAAx] distanceBounded w (naturalPoint z) a b) :
    Γ ⊢[PRAAx] indicatorDistance p w a b := by
  ipra_cases (zero_or_succ z) as [r,s] with [hz,he,hd]
  · refine .orI₂ (.andI (.impI ?_) (distance_congr (.eqRefl _)
      (real_fraction_congr r (.eqRefl one)) (.eqRefl _) (.eqRefl _) hd))
    exact lt_irrefl zero _ (le_congr (.eqRefl one) r.wk (he.wk.iffMpr Prf.hyp0))
  · have h := Common.one_le_of_pos s
    exact .orI₁ (.andI (he.iffMp h) (distance_congr (.eqRefl _)
      (real_fraction_congr (le_antisymm hz h) (.eqRefl one)) (.eqRefl _) (.eqRefl _) hd))

#print axioms indicator_distance

end LeanProofs.IPRA.Analysis.GaussianRationalMetric
