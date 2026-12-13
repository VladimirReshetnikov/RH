import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithBinaryDichotomy

/-! An odd square represented by this form has odd first coordinate and even second coordinate. -/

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


theorem order_parity (o : Γ ⊢[PRAAx] par q ≐ one)
    (h : Γ ⊢[PRAAx] norm x y ≐ q*q) :
    Γ ⊢[PRAAx] par x ≐ one ⋏ par y ≐ zero := by
  have odd := (congrAp1 parF h).eqTrans ((par_sq _).eqTrans o)
  have f : Γ ⊢[PRAAx] par y ≐ zero := by
    ipra_cases (par_cases y) as [e,g] with [h,o,odd]
    · exact e
    ipra_cases (par_cases x) as [i,j] with [h,o,odd,g]
    · have t := (congrAdd (congrMul (even_of i) (even_of i)) (congrMul (.eqRefl (num 9239)) (odd_square g))).eqSymm.eqTrans (h.eqTrans (odd_square o))
      have v := Common.mul_cancel_eq (Common.succ_pos one)
        (show (par x ≐ zero) :: (par y ≐ one) :: Γ ⊢[PRAAx]
          two*(two*(two*eighth q)) ≐
          two*(two*(half x*half x + num 18478*eighth y + num 2309) + one)
          by ipra_lc -natEq t)
      exact even_ne_odd _ v
    · have r := odd_pair j g
      have d := r.eqTrans (show _ ⊢[PRAAx] _ ≐ two*(num 4*(eighth x + num 9239*eighth y + num 1155))
        by ipra_ring)
      exact .botE _ (succ_ne_zero (odd.eqSymm.eqTrans ((congrAp1 parF d).eqTrans (par_double _))))
  have r := congrMul (.eqRefl (num 9239)) (congrMul (even_of f) (even_of f))
  have t := r.eqTrans (show Γ ⊢[PRAAx] _ ≐ two*(num 18478*(half y*half y)) by ipra_ring)
  have v := (congrAp1 parF (congrAdd (.eqRefl (x*x)) t)).eqTrans (par_add_two _ _)
  exact .andI (((par_sq x).eqSymm.eqTrans v.eqSymm).eqTrans odd) f

#print axioms order_parity

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Binary
