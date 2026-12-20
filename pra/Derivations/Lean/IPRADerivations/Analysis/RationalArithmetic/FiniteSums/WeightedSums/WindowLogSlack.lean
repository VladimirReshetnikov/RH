import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.WeightedSums.KernelNodesWeighted

/-! # Real slacks and relative errors

A real difference of norm at most `A/B` lies between `-A/B` and `A/B`.
A lower bound on the weight turns such an absolute error into a
relative error. Approximate product identities supply one useful
lower bound. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.Analysis.WindowLogSlack

open_ipra
open RationalSupMetric (numeratorOf)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator)
open GaussianPositiveRadiusBound (positive_radius)
open GaussianPositiveRealArithmetic (positive positive_congr sign_congr positive_add positive_multiply)
open GaussianRationalHorner (qzero qadd qmul canonical)
open GaussianRationalMetric (qsub qnegative bounded distanceBounded qsub_canonical)
open GaussianRationalSyntheticDivision (qadd_congr qsub_congr qone)
open GaussianRationalDistanceOrder (reversed_difference distance_symmetric)
open RationalGaussianEmbedding (axis axis_negative axis_congr)
open KernelNodesWeighted (relative sign_negative)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### One-sided and two-sided slacks of a norm bound -/

export GaussianPositiveRadiusBound (slack_radius)

/-- `a - b` real and `|a - b| ≤ A/B` give `A/B - (a - b) ≥ 0` and `A/B - (b - a) ≥ 0`. -/
theorem two_sided (a b A B : PTm n) (hB : Γ ⊢[PRAAx] le one B) (hax : Γ ⊢[PRAAx] axis (qsub a b))
    (hd : Γ ⊢[PRAAx] distanceBounded a b A B) :
    Γ ⊢[PRAAx] positive (qsub (radiusPoint A B) (qsub a b)) ⋏ positive (qsub (radiusPoint A B) (qsub b a)) := by
  let X := qsub a b
  let Y := qsub b a
  let r := radiusPoint A B
  have hr : Γ ⊢[PRAAx] positive r := positive_radius A B hB
  have rX : Γ ⊢[PRAAx] qnegative X ≐ Y := reversed_difference a b
  have rY : Γ ⊢[PRAAx] qnegative Y ≐ X := reversed_difference b a
  ipra_rcases le_total (numeratorOf (fstT X)).neg (numeratorOf (fstT X)).pos as hpos | hneg with *
  · have hX : _ ⊢[PRAAx] positive X := .andI hax hpos
    exact .andI (slack_radius X A B hB (qsub_canonical _ _) hX hd)
      (positive_congr (qadd_congr (.eqRefl _) rY.eqSymm) (positive_add _ _ hr hX))
  · have hY : _ ⊢[PRAAx] positive Y := .andI (axis_congr rX (axis_negative _ hax))
      (sign_congr ((fst_pair _ _).eqSymm.eqTrans (congrFst rX)) (sign_negative _ hneg))
    exact .andI (positive_congr (qadd_congr (.eqRefl _) rX.eqSymm) (positive_add _ _ hr hY))
      (slack_radius Y A B hB (qsub_canonical _ _) hY (distance_symmetric a b A B hB hd))

/-! ### From an absolute error to a relative one -/

/-- The two slack identities of `relative_of_absolute`, with `e = 1/2^s`, `ε = 1/(2^s Θ)`,
`θ = 1/Θ`, `X = a - wZ`:
`wZ + e w - a = (ε - X) + e (w - θ)` and `a + e w - wZ = (ε + X) + e (w - θ)`. -/
theorem relative_identities (a w Z s Θ : PTm n) (hΘ : Γ ⊢[PRAAx] le one Θ) :
    Γ ⊢[PRAAx] (qsub (qadd (qmul w Z) (qmul (radiusPoint one (unit s)) w)) a ≐
        qadd (qsub (radiusPoint one (unit s*Θ)) (qsub a (qmul w Z)))
          (qmul (radiusPoint one (unit s)) (qsub w (radiusPoint one Θ)))) ⋏
      (qsub (qadd a (qmul (radiusPoint one (unit s)) w)) (qmul w Z) ≐
        qadd (qsub (radiusPoint one (unit s*Θ)) (qsub (qmul w Z) a))
          (qmul (radiusPoint one (unit s)) (qsub w (radiusPoint one Θ)))) := by
  refine .andI ?_ ?_ <;> ipra_gauss_eq with [unit_positive (Γ := Γ) s, hΘ] using [radiusPoint, radiusNumerator]

/-- `w ≥ 0`, `w - 1/Θ ≥ 0`, `a - wZ` real and `|a - wZ| ≤ 1/(2^s Θ)` give `|a - wZ| ≤ w/2^s`
(two-sided, on the real axis). -/
theorem relative_of_absolute (a w Z s Θ : PTm n) (hΘ : Γ ⊢[PRAAx] le one Θ)
    (hlow : Γ ⊢[PRAAx] positive (qsub w (radiusPoint one Θ)))
    (hax : Γ ⊢[PRAAx] axis (qsub a (qmul w Z)))
    (hd : Γ ⊢[PRAAx] distanceBounded a (qmul w Z) one (unit s*Θ)) :
    Γ ⊢[PRAAx] relative a (qmul w Z) w (radiusPoint one (unit s)) := by
  have slacks := two_sided a (qmul w Z) one (unit s*Θ) (by ipra_pos : Γ ⊢[PRAAx] le one (unit s*Θ)) hax hd
  have tail := positive_multiply _ _ (positive_radius one (unit s) (unit_positive s)) hlow
  have ids := relative_identities a w Z s Θ hΘ
  exact .andI (positive_congr ids.andE₁.eqSymm (positive_add _ _ slacks.andE₁ tail))
    (positive_congr ids.andE₂.eqSymm (positive_add _ _ slacks.andE₂ tail))

/-! ### A lower bound for a weight from a product close to one -/

/-- `w - 1/(2B) = (1/B) (w (B - Z) + (1/4 - (w₀ - wZ)) + (1/4 - (1 - w₀)))`. -/
theorem lower_identity (w w0 Z B : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] qsub w (radiusPoint one (two*B)) ≐
      qmul (radiusPoint one B)
        (qadd (qadd (qmul w (qsub (radiusPoint B one) Z))
            (qsub (radiusPoint one (num 4)) (qsub w0 (qmul w Z))))
          (qsub (radiusPoint one (num 4)) (qsub qone w0))) := by
  ipra_gauss_eq with [hB] using [radiusPoint, radiusNumerator]

/-- `w ≥ 0`, `Z` real with `|Z| ≤ B`, `|w₀ - wZ| ≤ 1/4` and `|w₀ - 1| ≤ 1/4` (both differences
real) give `w ≥ 1/(2B)`. -/
theorem lower_of_product (w w0 Z B : PTm n) (hB : Γ ⊢[PRAAx] le one B) (hw : Γ ⊢[PRAAx] positive w)
    (hZa : Γ ⊢[PRAAx] axis Z) (hZc : Γ ⊢[PRAAx] canonical Z) (hZ : Γ ⊢[PRAAx] bounded Z B one)
    (ha : Γ ⊢[PRAAx] axis (qsub w0 (qmul w Z))) (hd : Γ ⊢[PRAAx] distanceBounded w0 (qmul w Z) one (num 4))
    (ha' : Γ ⊢[PRAAx] axis (qsub w0 qone)) (hd' : Γ ⊢[PRAAx] distanceBounded w0 qone one (num 4)) :
    Γ ⊢[PRAAx] positive (qsub w (radiusPoint one (two*B))) := by
  have h4 : Γ ⊢[PRAAx] le one (num 4) := by ipra_le 3
  have z0 : Γ ⊢[PRAAx] qsub Z qzero ≐ Z := GaussianRationalReconstruction.qsub_zero_right Z hZc
  exact positive_congr (lower_identity w w0 Z B hB).eqSymm (positive_multiply _ _ (positive_radius one B hB)
    (positive_add _ _ (positive_add _ _ (positive_multiply _ _ hw (positive_congr (qsub_congr (.eqRefl _) z0)
      (two_sided Z qzero B one (le_refl one) (axis_congr z0.eqSymm hZa)
        (GaussianRationalReciprocal.bound_congr z0.eqSymm (.eqRefl _) (.eqRefl _) hZ)).andE₁))
      (two_sided w0 (qmul w Z) one (num 4) h4 ha hd).andE₁)
      (two_sided w0 qone one (num 4) h4 ha' hd').andE₂))

#print axioms slack_radius
#print axioms two_sided
#print axioms relative_of_absolute
#print axioms lower_of_product

end LeanProofs.IPRA.Analysis.WindowLogSlack
