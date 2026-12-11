import IPRADerivations.Analysis.Polynomials.Horner.GaussianContractiveHornerTail
import IPRADerivations.Analysis.RationalArithmetic.Distances.MetricTactics

/-!
# The finite Horner tail with the full ratio of a small point

`GaussianContractiveHornerTail.finite_tail` bounds the part of a table `C` of the degree `N` above
the degree `d`, at a point `t·w` with `|w| ≤ p/(p+1)`, by `A·(p+1)·(p/(p+1))^(d+1)`, from a common
cap `A` of the coefficients of the table dilated by `t`. The factor per degree is `p/(p+1) ≥ 1/2`
whatever the size of `w`.

Here the point satisfies `|w| ≤ 1/J`, `J ≥ 2`, and the factor per degree is `1/J`:

* `finite_tail_ratio`:
  `|C(t·w) − (C(t·w) up to the degree d)| ≤ 2·A/J^(d+1)`.

The high part is `horner (dilated C N t) w (N ∸ d) · w^(d+1)`
(`GaussianFiniteLogarithmCompositionTail.tail_identity`); its first factor is at most `2·A` since
`|w| ≤ 1/2` (`GaussianContractiveHornerTail.prefix_bound`), its second factor is at most
`1/J^(d+1)`. No constant contains the degree `N` of the table.

Hypotheses (not proved here): the length of the table, `d ≤ N`, the common cap of the dilated
coefficients, `2 ≤ J` and the bound of `w`.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianContractiveHornerRatioTail

open_ipra
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianEuclideanResidualRadius (coefficientBounds)
open GaussianRationalHorner (evaluate qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bounded_product bounded_power bound_congr)
open GaussianFiniteLogarithmCompositionTail (tail_identity)
open GaussianRationalPowerExpansion (partialSum)
open GaussianRationalPolynomialDilation (dilated dilated_length dilation_evaluation expansion_entries)
open GaussianContractiveHornerTail (prefix_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- **The tail of a table above the degree `d` at a point `t·w`, `|w| ≤ 1/J`, `J ≥ 2`**:
at most `2·A/J^(d+1)`, from the common cap `A` of the coefficients of the table dilated by `t`. -/
theorem finite_tail_ratio (C N d t w A J : PTm n)
    (hLen : Γ ⊢[PRAAx] length C ≐ succ N) (hd : Γ ⊢[PRAAx] le d N)
    (hC : Γ ⊢[PRAAx] coefficientBounds (dilated C N t) A)
    (hJ : Γ ⊢[PRAAx] le two J) (hw : Γ ⊢[PRAAx] bounded w one J) :
    Γ ⊢[PRAAx] distanceBounded (evaluate C (qmul t w)) (partialSum C N (qmul t w) (succ d))
      (A*succ one*pw one (succ d)) (pw J (succ d)) := by
  let Q := dilated C N t
  have hQ := dilated_length (Γ := Γ) C N t
  have hJ1 : Γ ⊢[PRAAx] le one J := by ipra_le!
  have hw2 : Γ ⊢[PRAAx] bounded w one (succ one) := by ipra_radius_mono hw
  have hj : Γ ⊢[PRAAx] le (monus N d) (length Q) := by
    ipra_rw [hQ]
    ipra_le! with [Common.monus_le_self N d]
  have prod := bounded_product _ _ _ _ _ _ (le_refl one) (by ipra_metric_pos)
    (prefix_bound Q w A one (monus N d) hC hw2 hj) (bounded_power w one J (succ d) hJ1 hw)
  have htail : Γ ⊢[PRAAx] distanceBounded (evaluate Q w) (partialSum Q N w (succ d))
      (A*succ one*pw one (succ d)) (pw J (succ d)) :=
    bound_congr (tail_identity Q N d w hQ hd).eqSymm (.eqRefl _) (one_mul _) prod
  have hlow : Γ ⊢[PRAAx] partialSum Q N w (succ d) ≐ partialSum C N (qmul t w) (succ d) :=
    GaussianRationalSumSegments.prefix_entries_congr _ _ (succ N) (succ d)
      (expansion_entries C N t w) (by ipra_le!)
  exact GaussianRationalDistanceOrder.distance_congr (dilation_evaluation C N t w hLen) hlow
    (.eqRefl _) (.eqRefl _) htail

#print axioms finite_tail_ratio

end LeanProofs.IPRA.Analysis.GaussianContractiveHornerRatioTail
