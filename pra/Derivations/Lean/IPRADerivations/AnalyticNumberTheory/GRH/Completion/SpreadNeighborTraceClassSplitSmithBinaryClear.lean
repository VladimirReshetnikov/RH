import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithBinaryInstance

/-! The conic coordinates have denominator dividing the square of the target prime. -/

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Binary

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalHorner (qmul qadd qzero canonical ofGaussian subst_qmul subst_qadd)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalSyntheticDivision (qone qmul_congr qadd_congr qsub_congr)
open GaussianRationalNaturalScale (naturalPoint natural_point_mul natural_point_add natural_point_one subst_naturalPoint)
open ComplexLogarithmRemainder (oneCode)
open SpreadCodedKroneckerDeterminant
open SpreadMatrixTrace (same row read chain flip pre post assoc subst_same)
open SpreadCodedMatrixAlgebra
open SpreadCodedAdaptedNeighbor (integerCells_rightMap)
open SpreadNeighborSplitChart
open SpreadNeighborSplitWeak (width)
open SpreadCodedLatticeGeometry (diagSplit subst_diagSplit splitDiagVal splitDiagVal_lt splitDiagVal_mid
  splitDiagVal_tail subst_splitDiagVal rightMap_diagSplit_right_at)
open SpreadCodedTowerHenselSeed (qmul_naturalPoint_ofGaussian_oneCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A B D N X Y U V L R K H J i j a b c p k q l u x y w : PTm n}
variable {C P F G W E Z M t m d r : PTm n}
open GaussianRationalNaturalScale (natural_point_zero)
open GaussianRationalHorner (subst_qzero)
open GaussianRationalSyntheticDivision (subst_qone qone_canonical)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalFiberVandermonde (delta subst_delta)
open Denominator (prime_pos first_place second_place)
open SpreadCodedTraceFamily (codedRealify integerCells_codedRealify omegaBlock integerCells_omegaBlock
  unrealify0 unrealify1 unrealify0_canonical unrealify1_canonical unrealify1_integer
  subst_codedRealify okMul0 okMul1 matZero)
open GaussianRationalSyntheticDivision (qmul_zero_right qmul_zero_left)
variable {Q : PTm n}

open Denominator (base_clear clear_copy clear_post clear_pre)
open SpreadCodedTraceFamily (unrealify0_at unrealify1_at subst_unrealify0 subst_unrealify1)
open Slim (basis basis_light)

private theorem lower (h : Γ ⊢[PRAAx] lt i u) : Γ ⊢[PRAAx] lt i (two*u) := by ipra_le! with [h]
private theorem upper (h : Γ ⊢[PRAAx] lt i u) : Γ ⊢[PRAAx] lt (u+i) (two*u) := by ipra_le! with [h]

theorem extract (h : Γ ⊢[PRAAx] integerCells (clearMap X q (two*u)) (two*u)) :
    Γ ⊢[PRAAx] integerCells (clearMap (unrealify0 X u) q u) u ⋏
      integerCells (clearMap (unrealify1 X u) q u) u := by
  have d : Γ ⊢[PRAAx] same (clearMap (unrealify0 X u) q u)
      (unrealify0 (clearMap X q (two*u)) u) u u := by
    unfold same row
    ipra_enter [hi,hj] using [subst_unrealify0,subst_clearMap,subst_cell]
    have a := lower hi
    have b := lower hj
    exact (matScale_at _ _ _ _ _ _ hi hj).eqTrans
      ((qmul_congr (.eqRefl _) (unrealify0_at _ _ _ _ hi hj)).eqTrans
        ((matScale_at _ _ _ _ _ _ a b).eqSymm.eqTrans (unrealify0_at _ _ _ _ hi hj).eqSymm))
  have g : Γ ⊢[PRAAx] same (clearMap (unrealify1 X u) q u)
      (unrealify1 (clearMap X q (two*u)) u) u u := by
    unfold same row
    ipra_enter [hi,hj] using [subst_unrealify1,subst_clearMap,subst_cell]
    have a := upper hi
    have b := lower hj
    exact (matScale_at _ _ _ _ _ _ hi hj).eqTrans
      ((qmul_congr (.eqRefl _) (unrealify1_at _ _ _ _ hi hj)).eqTrans
        ((matScale_at _ _ _ _ _ _ a b).eqSymm.eqTrans (unrealify1_at _ _ _ _ hi hj).eqSymm))
  exact .andI (copy_cells d (SpreadCodedTraceFamily.unrealify0_integer h)) (copy_cells g (unrealify1_integer h))

theorem coordinate_int (s e : PTm n) (hu : Γ ⊢[PRAAx] le one (halfRank s e))
    (a : Γ ⊢[PRAAx] integerCells (clearMap A q (halfRank s e)) (halfRank s e))
    (b : Γ ⊢[PRAAx] integerCells (clearMap B q (halfRank s e)) (halfRank s e)) :
    Γ ⊢[PRAAx] isIntCell (qmul (naturalPoint (q*q)) (coordinate s e A B)) := by
  have d := clear_product (clear_pre (dual_pair s e).andE₁ a) (clear_post b (basis_light s e).andE₁)
  exact isIntCell_congr (matScale_at _ _ _ _ _ _ hu hu) (integerCells_at d hu hu)

theorem clear_coordinates (s e : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hu : Γ ⊢[PRAAx] le one (halfRank s e)) (h : Γ ⊢[PRAAx] isometry s e p zero q one X Y) :
    let B := imag s e p zero q one X
    let d := naturalPoint (q*q)
    Γ ⊢[PRAAx] isIntCell (qmul d (coordinate s e (real s e q one p zero Y) B)) ⋏
      isIntCell (qmul d (coordinate s e (imag s e q one p zero Y) B)) := by
  have a := extract (clear_copy (raw_same _ _ _ _ _ _ _) (base_clear s e p hq hu h.andE₁))
  have b := extract (clear_copy (raw_same s e q one p zero Y)
    (clear_post (cleared_bases s e hq hu).andE₁
      (integerCells_rightMap h.andE₂.andE₁.andE₁ (zero_bases s e p).andE₂)))
  exact .andI (coordinate_int s e hu b.andE₁ a.andE₂) (coordinate_int s e hu b.andE₂ a.andE₂)

#print axioms extract
#print axioms coordinate_int
#print axioms clear_coordinates

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Binary
