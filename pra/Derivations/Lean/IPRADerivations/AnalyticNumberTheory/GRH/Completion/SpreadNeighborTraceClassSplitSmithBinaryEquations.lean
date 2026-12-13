import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithBinarySingle

/-! Two coefficient equations from the two-sided inverse over the quadratic order. -/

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

open SpreadCodedTraceFamily (codedRealify_mul codedRealify_inj okMul0_canonical okMul1_canonical
  kron_matId matZero_canonical)

theorem product_eqs (h : Γ ⊢[PRAAx] same
    (rightMap (codedRealify A B u) (codedRealify G H u) (two*u) (two*u) (two*u))
    (matId (two*u)) (two*u) (two*u)) :
    Γ ⊢[PRAAx] same (okMul0 A B G H u) (matId u) u u ⋏
      same (okMul1 A B G H u) (matZero u u) u u := by
  have g := chain (doubled_real (Γ := Γ) (matId u) u) (kron_matId two u)
  exact codedRealify_inj (okMul0_canonical _ _ _ _ _) (okMul1_canonical _ _ _ _ _)
    (matId_canonical _) (matZero_canonical _ _)
    (chain (flip (codedRealify_mul _ _ _ _ _)) (chain h (flip g)))

def inverses (A B G H u : PTm n) :=
  inversePair (codedRealify A B u) (codedRealify G H u) (two*u)

ipra_subst inverses [subst_inversePair,subst_codedRealify]

theorem equations (h : Γ ⊢[PRAAx] inverses A B G H u) :
    Γ ⊢[PRAAx] same (okMul0 A B G H u) (matId u) u u ⋏
      same (okMul1 G H A B u) (matZero u u) u u :=
  .andI (product_eqs h.andE₁).andE₁ (product_eqs h.andE₂).andE₂

#print axioms product_eqs
#print axioms equations

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Binary
