import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithNeighbor
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadCodedShellBounds

/-! Both split diagonal scalings are integral at every prime
away from p. The other prime may divide the discriminant. -/

set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open SpreadCodedMatrixAlgebra
open SpreadCodedKroneckerDeterminant
open SpreadOrthogonalProjector (adjoint adjoint_at subst_adjoint)
open SpreadMatrixTrace (same read chain pre post flip subst_same)
open GaussianRationalHorner (qmul subst_qmul qadd subst_qadd qzero subst_qzero canonical
  canonical_congr qmul_canonical qadd_canonical)
open GaussianRationalSyntheticDivision (qone subst_qone qmul_congr qadd_congr qsub_congr)
open GaussianRationalMetric (qsub subst_qsub qsub_canonical)
open GaussianRationalFiberVandermonde (table subst_table table_lookup delta subst_delta delta_canonical)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalConjugation (point point_add point_sub point_mul point_congr point_zero point_one)
open SpreadCodedCyclotomicGramInverse (point_delta delta_symm_eq isIntCell_delta primeBlock
  primeInv primeInv_at primeBlock_cell_eq_sub subst_primeBlock subst_primeInv)
open SpreadNeighborSplitChart

variable {n : ℕ} {Γ : List (Fm PTm n)} {p u t i j k w : PTm n} {A B C X Y : PTm n}

open SpreadNeighborOrdinaryBlock (lt_two_cases)
open RationalArithmetic (select select_zero select_one)
variable {a b x y r : PTm n} {L R H K T : PTm n}
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open SpreadNeighborTraceForm (pull subst_pull)
open SpreadNeighborSplitWeak (model modelRow supported subst_supported fixed)
open SpreadCodedPAdicIntegrality
open SpreadNeighborSplitWeak (width modulus gram neighbor tower_determinant hensel_of_model)
open SpreadCodedCyclotomicGramInverse (towerLattice)
open SpreadCodedTowerHenselSeed (matIntegral_of_integerCells henselLiftOfApprox towerLatticeInv)
open GaussianScalarDeterminant (scalarDet)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalHorner (ofGaussian)
open GaussianReciprocalHorner (qmul_one_right qmul_associative)
open GaussianRationalPowerAlgebra (qmul_commutative commute_nested)
open ComplexLogarithmRemainder (oneCode)
open SpreadCodedTowerHenselSeed (qmul_naturalPoint_ofGaussian_oneCode)
open SpreadNeighborSplitWeak (factor middle blocks)
open SpreadCodedLatticeGeometry (splitDiagVal_lt splitDiagVal_mid splitDiagVal_tail
  qDivisible_mul_prime qDivisible_mul_inv_prime)
open SpreadCodedLatticeGeometry (diagSplit subst_diagSplit diagSplit_at splitDiagEntry_eq splitDiagEntry_ne)
open SpreadCodedTowerHenselSeed (qIntegral_of_isIntCell)
open GaussianRationalHorner (ofGaussian_canonical ofGaussian_represents)
open LeanProofs.IPRA.AnalyticNumberTheory.Euler (rem_one)
variable {q : PTm n}

theorem reciprocal_integral (hp : Γ ⊢[PRAAx] le one p) (hq : Γ ⊢[PRAAx] prime q)
    (hd : Γ ⊢[PRAAx] neg (dvd q p)) :
    Γ ⊢[PRAAx] qIntegral q (ofGaussian oneCode p) := by
  refine qDivisible_of_represents hq (ofGaussian_canonical _ _ hp) hp hd ?_ ?_
    (ofGaussian_represents _ _ hp)
  all_goals exact (congrAp2 remF (.eqRefl _) (pw_zero q)).eqTrans (rem_one _)

theorem diagonal_integral (k u : PTm n) (hq : Γ ⊢[PRAAx] prime q)
    (ha : Γ ⊢[PRAAx] qIntegral q a) (hb : Γ ⊢[PRAAx] qIntegral q b) :
    Γ ⊢[PRAAx] matIntegral q (diagSplit a b qone k u) u u := by
  unfold matIntegral matDivisible matDivisibleRow
  ipra_enter [hi, hj] with [hq, ha, hb] using [subst_prime, subst_qIntegral, subst_diagSplit, subst_qone]
  let k' := Syn.shift (Syn.shift k)
  let i := (var 1 : PTm (n+2))
  have v := diagSplit_at (Syn.shift (Syn.shift a)) (Syn.shift (Syn.shift b)) qone
    k' (Syn.shift (Syn.shift u)) i (var 0) hi hj
  refine .orE (eq_or_ne i (var 0)) ?_
    (qDivisible_congr _ _ (v.wk.eqTrans (splitDiagEntry_ne _ _ _ _ _ _ Prf.hyp0)).eqSymm
      (qDivisible_qzero _ _ hq.wk))
  refine qDivisible_congr _ _ (v.wk.eqTrans (splitDiagEntry_eq _ _ _ _ _ _ Prf.hyp0)).eqSymm ?_
  refine .orE (lt_or_le i k') ?_ (.orE (lt_or_le i (k'+k')) ?_ ?_)
  · exact qIntegral_congr _ (splitDiagVal_lt _ _ _ _ _ Prf.hyp0).eqSymm ha.wk.wk
  · exact qIntegral_congr _ (splitDiagVal_mid _ _ _ _ _ Prf.hyp1 Prf.hyp0).eqSymm hb.wk.wk.wk
  · exact qIntegral_congr _ (splitDiagVal_tail _ _ _ _ _ Prf.hyp0).eqSymm
      (qIntegral_qone _ hq.wk.wk.wk)

#print axioms reciprocal_integral
#print axioms diagonal_integral

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
