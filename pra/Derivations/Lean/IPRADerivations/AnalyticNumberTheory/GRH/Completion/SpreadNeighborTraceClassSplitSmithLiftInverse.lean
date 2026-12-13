import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithAllPrimes

/-! The approximate isometry at the split prime is invertible modulo
p. Its explicit two-sided inverse modulo p is the original chart,
independently of the requested precision. -/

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

theorem inverse_mod (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] matIntegral p X u u)
    (a : Γ ⊢[PRAAx] same (rightMap X Y u u u) (matId u) u u)
    (b : Γ ⊢[PRAAx] same (rightMap Y X u u u) (matId u) u u)
    (d : Γ ⊢[PRAAx] matDivisible p r (matSub A Y u u) u u) :
    Γ ⊢[PRAAx] matDivisible p r (matSub (rightMap X A u u u) (matId u) u u) u u ⋏
      matDivisible p r (matSub (rightMap A X u u u) (matId u) u u) u u := by
  refine .andI ?_ ?_
  · have h := matDivisible_congr_exp (zero_add r) (matDivisible_rightMap hp hx d)
    exact matDivisible_of_same (flip (chain (rightMap_sub_right _ _ _ _ _ _)
      (matSub_congr (same_refl _ _ _) a))) h
  · have h := matDivisible_congr_exp (add_zero r) (matDivisible_rightMap hp d hx)
    exact matDivisible_of_same (flip (chain (rightMap_sub_left _ _ _ _ _ _)
      (matSub_congr (same_refl _ _ _) b))) h

theorem inverse_at_split (s e r : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hk : Γ ⊢[PRAAx] le k (halfRank s e))
    (a : Γ ⊢[PRAAx] rem p (progression (modulus s e)) ≐ one) :
    let N := width s e
    let F := localMap s e p k p r
    let U := towerChart s e p k
    Γ ⊢[PRAAx] matDivisible p one (matSub (rightMap U F N N N) (matId N) N N) N N ⋏
      matDivisible p one (matSub (rightMap F U N N N) (matId N) N N) N N := by
  have h := integral_lift s e r hp hk a
  ipra_rcases h as ⟨x,_,b,_,_,_,d⟩
  dsimp only [localMap]
  have z : Γ ⊢[PRAAx] p ≐ p := .eqRefl p
  ipra_rw [select_one _ _ _ (eqb_of_eq z)] using
    [subst_matDivisible, subst_matSub, subst_rightMap]
  exact inverse_mod hp (matIntegral_of_integerCells hp x) b
    (integral_frame s e p hk).andE₂.andE₂.andE₂ d

#print axioms inverse_mod
#print axioms inverse_at_split

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
