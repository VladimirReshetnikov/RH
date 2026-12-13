import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithBinaryBarrier

/-! The progression modulo four forces an even second coordinate. -/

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


theorem second_even (hQ : Γ ⊢[PRAAx] le one Q) (prog : Γ ⊢[PRAAx] rem q (progression Q) ≐ one)
    (h : Γ ⊢[PRAAx] norm i j ≐ q) :
    Γ ⊢[PRAAx] par j ≐ zero := by
  have p := Common.pos_of_one_le (le_trans (Common.one_le_succ _) (progression_large hQ))
  have e := (div_mod_at (x := q) p).andE₁.eqTrans (congrAdd (.eqRefl _) prog)
  let r := num 9239*Q*quo q (progression Q)
  have f : Γ ⊢[PRAAx] q ≐ num 4*r + one := e.eqTrans (by unfold r progression; ipra_ring)
  ipra_cases (par_cases j) as [s,t] with [h,f]
  · exact s
  ipra_cases (par_cases i) as [u,v] with [h,f,t]
  · have k := (congrAdd (congrMul (even_of u) (even_of u))
      (congrMul (.eqRefl (num 9239)) (odd_square t))).eqSymm.eqTrans (h.eqTrans f)
    have w := Common.mul_cancel_eq (Common.succ_pos one)
      (show (par i ≐ zero) :: (par j ≐ one) :: Γ ⊢[PRAAx]
        two*(two*r) ≐ two*(two*(half i*half i + num 18478*eighth j + num 2309) + one) by ipra_lc -natEq k)
    exact even_ne_odd _ w
  · have w := (odd_pair v t).eqSymm.eqTrans (h.eqTrans f)
    exact even_ne_odd (k := num 4*(eighth i + num 9239*eighth j + num 1155)) (m := two*r)
      _ (Prf.eqTrans (by ipra_ring) (w.eqTrans (by ipra_ring)))

#print axioms second_even

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Binary
