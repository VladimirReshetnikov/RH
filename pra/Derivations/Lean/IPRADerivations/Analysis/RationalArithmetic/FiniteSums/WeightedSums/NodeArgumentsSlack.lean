import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.WeightedSums.WindowLogSlack

/-! # Replacing a factor inside a relative error bound

At dyadic precision `s+1`, the error in the factor and the original
relative error add up to the tolerance at precision `s`. The difference
of the factors may have either sign. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.Analysis.NodeArgumentsSlack

open_ipra
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator)
open GaussianPositiveRealArithmetic (positive positive_congr positive_add positive_multiply)
open GaussianRationalHorner (qadd qmul canonical)
open GaussianRationalMetric (distanceBounded qsub bounded)
open KernelNodesWeighted (relative relative_congr)
open RationalGaussianEmbedding (axis)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The norm bound on the nonnegative axis as a real slack -/

/-- `T ≥ 0` and `|T| ≤ 1/L` give `1/L - T ≥ 0`. -/
theorem slack_of_bounded (T L : PTm n) (hL : Γ ⊢[PRAAx] le one L) (hc : Γ ⊢[PRAAx] canonical T)
    (hT : Γ ⊢[PRAAx] positive T) (hb : Γ ⊢[PRAAx] bounded T one L) :
    Γ ⊢[PRAAx] positive (qsub (radiusPoint one L) T) :=
  GaussianPositiveRadiusBound.slack_radius T one L hL hc hT hb

/-- `1/2^s = 1/2^(s+1) + 1/2^(s+1)`. -/
theorem half_precision (s : PTm n) :
    Γ ⊢[PRAAx] radiusPoint one (unit s) ≐
      qadd (radiusPoint one (unit (succ s))) (radiusPoint one (unit (succ s))) := by
  ipra_gauss_eq with [unit_positive (Γ := Γ) s, unit_positive (Γ := Γ) (succ s), pw_succ (Γ := Γ) two s]
    using [radiusPoint, radiusNumerator, unit]

/-! ### The slack identities -/

/-- `wE + 2e w - a = (wE' + e w - a) + w (e - (E' - E))`. -/
theorem slack_left (a w E E' e : PTm n) :
    Γ ⊢[PRAAx] qsub (qadd (qmul w E) (qmul (qadd e e) w)) a ≐
      qadd (qsub (qadd (qmul w E') (qmul e w)) a) (qmul w (qsub e (qsub E' E))) := by
  ipra_gauss_eq

/-- `a + 2e w - wE = (a + e w - wE') + w (e - (E - E'))`. -/
theorem slack_right_close (a w E E' e : PTm n) :
    Γ ⊢[PRAAx] qsub (qadd a (qmul (qadd e e) w)) (qmul w E) ≐
      qadd (qsub (qadd a (qmul e w)) (qmul w E')) (qmul w (qsub e (qsub E E'))) := by
  ipra_gauss_eq

/-- `|a - w E'| ≤ w/2^(s+1)`, `w ≥ 0`, `E' - E` real with `|E' - E| ≤ 1/2^(s+1)` give
`|a - w E| ≤ w/2^s` (two-sided, on the real axis). -/
theorem relative_of_close (a w E E' s : PTm n) (hw : Γ ⊢[PRAAx] positive w)
    (row : Γ ⊢[PRAAx] relative a (qmul w E') w (radiusPoint one (unit (succ s))))
    (hax : Γ ⊢[PRAAx] axis (qsub E' E))
    (hb : Γ ⊢[PRAAx] distanceBounded E' E one (unit (succ s))) :
    Γ ⊢[PRAAx] relative a (qmul w E) w (radiusPoint one (unit s)) := by
  let e := radiusPoint one (unit (succ s))
  have slacks := WindowLogSlack.two_sided E' E one _ (unit_positive (succ s)) hax hb
  have left : Γ ⊢[PRAAx] positive (qsub (qadd (qmul w E) (qmul (qadd e e) w)) a) :=
    positive_congr (slack_left a w E E' e).eqSymm (positive_add _ _ row.andE₁ (positive_multiply _ _ hw slacks.andE₁))
  have right : Γ ⊢[PRAAx] positive (qsub (qadd a (qmul (qadd e e) w)) (qmul w E)) :=
    positive_congr (slack_right_close a w E E' e).eqSymm
      (positive_add _ _ row.andE₂ (positive_multiply _ _ hw slacks.andE₂))
  exact relative_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (half_precision s).eqSymm (.andI left right)

/-- `|a - w E'| ≤ w/2^(s+1)`, `w ≥ 0`, `0 ≤ E' - E ≤ 1/2^(s+1)` give `|a - w E| ≤ w/2^s`
(two-sided, on the real axis). -/
theorem relative_of_longer (a w E E' s : PTm n) (hw : Γ ⊢[PRAAx] positive w)
    (row : Γ ⊢[PRAAx] relative a (qmul w E') w (radiusPoint one (unit (succ s))))
    (hT : Γ ⊢[PRAAx] positive (qsub E' E))
    (hb : Γ ⊢[PRAAx] bounded (qsub E' E) one (unit (succ s))) :
    Γ ⊢[PRAAx] relative a (qmul w E) w (radiusPoint one (unit s)) :=
  relative_of_close a w E E' s hw row hT.andE₁ hb

#print axioms relative_of_close
#print axioms slack_of_bounded
#print axioms relative_of_longer

end LeanProofs.IPRA.Analysis.NodeArgumentsSlack
