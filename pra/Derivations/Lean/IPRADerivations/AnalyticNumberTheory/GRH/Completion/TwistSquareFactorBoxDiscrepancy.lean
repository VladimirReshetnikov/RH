import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistSquareFactorBoxMajorant
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalPowerDifference
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics

/-!
# Finite sampling discrepancy in the square-pair majorant

The error is measured only at occupied box addresses. Its contribution
is bounded by the box size times the per-entry radius.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistSquareFactorBoxDiscrepancy

open_ipra
open LeanProofs.IPRA.Analysis
open TwistSquarePairBox (boxSize subst_boxSize)
open TwistSquarePairIndex (pairSize backward subst_pairSize subst_backward)
open TwistSquarePairReindex (squareRows boxRows box_empty square_reindex_sum)
open TwistSquareFactorBoxMajorant (occupiedRows square_sum_bound_occupied)
open GaussianRationalHorner (qzero positive_product)
open GaussianRationalMetric (bounded distanceBounded subst_distanceBounded)
open GaussianRationalDistanceOrder
  (distance_congr distance_radius_mono distance_radius_mono_same norm_from_distance_same)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalFiniteSum (sum)
open GaussianPositiveRealArithmetic (positiveTerms)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def occupiedDistance (f g : PTm 2) (N x y A D : PTm n) : Fm PTm n := .all
  (lt (var 0) (boxSize (Syn.shift N)) ⟶
   lt (backward (Syn.shift N) (var 0)) (pairSize (Syn.shift N)) ⟶
     distanceBounded (inst2 (boxRows f) (var 0) (pairT (Syn.shift N) (Syn.shift x)))
       (inst2 (boxRows g) (var 0) (pairT (Syn.shift N) (Syn.shift y))) (Syn.shift A) (Syn.shift D))
ipra_subst occupiedDistance [Syn.subst_shift, Syn.shift_subst]

private theorem occupied_at (f g : PTm 2) (N x y A D i : PTm n)
    (h : Γ ⊢[PRAAx] occupiedDistance f g N x y A D)
    (hi : Γ ⊢[PRAAx] lt i (boxSize N)) (inside : Γ ⊢[PRAAx] lt (backward N i) (pairSize N)) :
    Γ ⊢[PRAAx] distanceBounded (inst2 (boxRows f) i (pairT N x))
      (inst2 (boxRows g) i (pairT N y)) A D := by
  refine .impE (.impE ?_ hi) inside
  simpa [occupiedDistance] using h.allE i

theorem square_sum_distance (f g : PTm 2) (N x y A D : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] occupiedDistance f g N x y A D) :
    Γ ⊢[PRAAx] distanceBounded (sum (squareRows f) (pairSize N) (pairT N x))
      (sum (squareRows g) (pairSize N) (pairT N y)) (boxSize N*A) D := by
  refine distance_congr (square_reindex_sum f N x hN).eqSymm (square_reindex_sum g N y hN).eqSymm
    (.eqRefl _) (.eqRefl _) ?_
  ipra_qsum_dist A D [hi] with [h, hD] using [subst_occupiedDistance, subst_boxSize]
  let B := Syn.shift N
  let i : PTm (n+1) := var 0
  ipra_cases (lt_or_le (backward B i) (pairSize B)) as [inside, outside] with [h, hD, hi]
  · exact occupied_at f g B (Syn.shift x) (Syn.shift y) (Syn.shift A) (Syn.shift D) i h hi inside
  · exact distance_congr (box_empty f B (Syn.shift x) i outside).eqSymm
      (box_empty g B (Syn.shift y) i outside).eqSymm (.eqRefl _) (.eqRefl _)
        (distance_radius_mono_same hD (zero_le _) (distance_refl_zero qzero _ hD))

/-- The product budget and one uniform occupied-row error bound pay the whole square branch. -/
theorem square_sum_bound_with_error (f g scaleWeight factor : PTm 2) (N y z s x C E A D J F : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hE : Γ ⊢[PRAAx] le one E)
    (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] le one F)
    (scale : Γ ⊢[PRAAx] bounded (sum scaleWeight two s) C E)
    (factorBound : Γ ⊢[PRAAx] bounded (sum factor (two*N) x) A D)
    (scaleRows : Γ ⊢[PRAAx] positiveTerms scaleWeight two s)
    (factorRows : Γ ⊢[PRAAx] positiveTerms factor (two*N) x)
    (support : Γ ⊢[PRAAx] occupiedRows g scaleWeight factor N z s x)
    (error : Γ ⊢[PRAAx] occupiedDistance f g N y z J F) :
    let T := ((E*D)*D)*D
    let P := ((C*A)*A)*A
    Γ ⊢[PRAAx] bounded (sum (squareRows f) (pairSize N) (pairT N y))
      (boxSize N*J*T+P*F) (F*T) := by
  intro T P
  have hT : Γ ⊢[PRAAx] le one T :=
    positive_product _ D (positive_product _ D (positive_product E D hE hD) hD) hD
  have combined := positive_product F T hF hT
  have near := square_sum_distance f g N y z J F hN hF error
  have base : Γ ⊢[PRAAx] bounded (sum (squareRows g) (pairSize N) (pairT N z)) P T :=
    square_sum_bound_occupied g scaleWeight factor N z s x C E A D hN hE hD
      scale factorBound scaleRows factorRows support
  exact norm_from_distance_same combined
    (distance_radius_mono _ _ _ F _ _ hF combined (le_congr (by ipra_ring) (.eqRefl _) (le_refl _)) near)
    (GaussianCoefficientNameBounds.bounded_radius_mono _ _ T _ _ hT combined
      (le_congr (by ipra_ring) (.eqRefl _) (le_refl _)) base)

#print axioms square_sum_bound_with_error

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistSquareFactorBoxDiscrepancy
