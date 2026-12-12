import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourMellinPlainEndpoint
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-! The two products at the ends of the logarithmic grid are small.
Subtracting the unweighted integral then gives the squared reciprocal. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourMellinLogBoundary

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianFastValueCut (distance_difference_same)
open GaussianMonicResidualRadius (bounded_difference_same_den)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same)
open GaussianRationalHorner (canonical qadd qmul qzero)
open GaussianRationalMetric (bounded distanceBounded qnegative qsub)
open GaussianRationalReciprocal (bound_congr bounded_product_one_left qone)
open GaussianRationalRoundedPower (multiply_distance_bound)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReconstructionRoots (distance_zero_iff)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem endpoint_bound (X Y L M A T m : PTm n)
    (hT : Γ ⊢[PRAAx] le one T) (tail : Γ ⊢[PRAAx] le (A*unit m) T)
    (upper : Γ ⊢[PRAAx] bounded Y (num 4) T) (lower : Γ ⊢[PRAAx] bounded X (num 6) one)
    (logTop : Γ ⊢[PRAAx] bounded M A one) (logLow : Γ ⊢[PRAAx] bounded L (num 16) (unit m)) :
    Γ ⊢[PRAAx] bounded (qsub (qmul Y M) (qmul X L)) (num 100) (unit m) := by
  let U := unit m
  have hU := unit_positive (Γ := Γ) m
  have top : Γ ⊢[PRAAx] bounded (qmul Y M) (num 4) U :=
    bounded_radius_mono _ _ _ _ _ hT hU
      (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left (num 4) tail))
      (bound_congr (GaussianRationalPowerAlgebra.qmul_commutative _ _) (.eqRefl _) (.eqRefl _)
        (bounded_product_one_left hT logTop upper))
  have low := bounded_product_one_left hU lower logLow
  exact bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (bounded_difference_same_den _ _ _ _ _ hU top low)

theorem squared_inverse (J P Q c I m : PTm n)
    (canon : Γ ⊢[PRAAx] canonical J) (canInv : Γ ⊢[PRAAx] canonical I)
    (inv : Γ ⊢[PRAAx] bounded I one one)
    (cancel : Γ ⊢[PRAAx] qmul I c ≐ qone)
    (ends : Γ ⊢[PRAAx] bounded P (num 100) (unit m))
    (fold : Γ ⊢[PRAAx] distanceBounded P (qadd (qmul c J) Q) one (unit m))
    (plain : Γ ⊢[PRAAx] distanceBounded Q (qnegative I) (num 10) (unit m)) :
    Γ ⊢[PRAAx] distanceBounded J (qmul I I) (num 111) (unit m) := by
  let U := unit m
  let A := qadd (qmul c J) Q
  have hU := unit_positive (Γ := Γ) m
  have gone := (distance_zero_iff P (num 100) U hU).iffMpr ends
  have sum := distance_triangle_same A P qzero _ _ U hU (distance_symmetric _ _ _ _ hU fold) gone
  have left : Γ ⊢[PRAAx] qsub A Q ≐ qmul c J := by dsimp only [A]; ipra_gauss_eq
  have right : Γ ⊢[PRAAx] qsub qzero (qnegative I) ≐ I := by ipra_gauss_eq with [canInv]
  have near := distance_congr left right (.eqRefl _) (.eqRefl _)
    (distance_difference_same A Q qzero (qnegative I) (one+num 100) (num 10) U hU sum plain)
  have solve : Γ ⊢[PRAAx] qmul I (qmul c J) ≐ J :=
    (GaussianReciprocalHorner.qmul_associative I c J).eqSymm.eqTrans
      ((qmul_congr cancel (.eqRefl _)).eqTrans
        ((GaussianRationalPowerAlgebra.qmul_commutative _ _).eqTrans (GaussianReciprocalHorner.qmul_one_right J canon)))
  exact distance_congr solve (.eqRefl _) (by ipra_ring) (.eqRefl _) (multiply_distance_bound I _ _ _ U hU inv near)

#print axioms endpoint_bound
#print axioms squared_inverse

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourMellinLogBoundary
