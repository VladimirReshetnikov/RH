import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitCubeTable

/-! Exact natural entries of two-term products and diagonal trace values. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint natural_point_zero natural_point_one
  natural_point_add natural_point_mul)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open SpreadNeighborSplitWeak (liftTable lift_at natural_chart subst_liftTable)
open SpreadNeighborTraceForm (pull subst_pull)
open SpreadCodedPAdicIntegrality
open SpreadCodedMatrixAlgebra
open SpreadNeighborOrdinaryBlock (block block00 block01 block10 block11 lt_two_cases)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q i j k x y : PTm n}

open GaussianRationalHorner (qmul qmul_canonical)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr qzero_add)
open GaussianRationalMatrixFiniteSums (scalarBody scalarData scalar_body_at)
open GaussianRationalConjugation (point_congr)
open SpreadOrthogonalProjector (adjoint_at)
open SpreadCodedTowerHenselSeed (point_naturalPoint)

theorem dot_two {A B a b c d : PTm n}
    (hi : Γ ⊢[PRAAx] lt i two) (hj : Γ ⊢[PRAAx] lt j two)
    (ha : Γ ⊢[PRAAx] cell A i zero ≐ naturalPoint a)
    (hb : Γ ⊢[PRAAx] cell A i one ≐ naturalPoint b)
    (hc : Γ ⊢[PRAAx] cell B zero j ≐ naturalPoint c)
    (hd : Γ ⊢[PRAAx] cell B one j ≐ naturalPoint d) :
    Γ ⊢[PRAAx] cell (rightMap A B two two two) i j ≐ naturalPoint (a*c+b*d) := by
  have t := (scalar_body_at A B i j zero (Γ := Γ)).eqTrans (qmul_congr ha hc)
  have z := (GaussianRationalFiniteSum.sum_succ scalarBody zero (scalarData A B i j) (Γ := Γ)).eqTrans
    (qadd_congr (GaussianRationalFiniteSum.sum_zero _ _) t)
  have r := z.eqTrans ((qzero_add _ (qmul_canonical _ _)).eqTrans (natural_point_mul a c))
  have v := (scalar_body_at A B i j one (Γ := Γ)).eqTrans
    ((qmul_congr hb hd).eqTrans (natural_point_mul b d))
  exact (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans
    ((GaussianRationalFiniteSum.sum_succ scalarBody one _).eqTrans
      ((qadd_congr r v).eqTrans (natural_point_add _ _)))

theorem binary_norm {A a b : PTm n} (hj : Γ ⊢[PRAAx] lt j two)
    (ha : Γ ⊢[PRAAx] cell A zero j ≐ naturalPoint a)
    (hb : Γ ⊢[PRAAx] cell A one j ≐ naturalPoint b) :
    Γ ⊢[PRAAx] cell (pull block A two) j j ≐
      naturalPoint (a*(two*a+one*b)+b*(one*a+num 4620*b)) :=
  dot_two hj hj
    ((adjoint_at A two two zero j lo hj).eqTrans ((point_congr ha).eqTrans (point_naturalPoint _)))
    ((adjoint_at A two two one j hi hj).eqTrans ((point_congr hb).eqTrans (point_naturalPoint _)))
    (dot_two lo hj block00 block01 ha hb)
    (dot_two hi hj block10 block11 ha hb)

#print axioms binary_norm

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
