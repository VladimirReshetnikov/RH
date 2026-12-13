import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithTransition

/-! A single primitive recursive isometry approximation for every
prime and precision. Use Hensel at the neighbor prime and exact
rational coordinates away from it. -/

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

open GaussianCoefficientNormOrder (qsub_self)
variable {q : PTm n}

theorem divisible_of_equal_cells (r : PTm n) (hq : Γ ⊢[PRAAx] prime q)
    (h : Γ ⊢[PRAAx] same A B u u) :
    Γ ⊢[PRAAx] matDivisible q r (matSub A B u u) u u := by
  unfold matDivisible matDivisibleRow
  ipra_enter [hi,hj] with [hq,h] using [subst_prime, subst_same, subst_matSub]
  have e := (matSub_at _ _ _ _ _ _ hi hj).eqTrans
    ((qsub_congr (read h hi hj) (.eqRefl _)).eqTrans (qsub_self _))
  exact qDivisible_congr _ _ e.eqSymm (qDivisible_qzero _ _ hq)

private theorem choose_local (hq : Γ ⊢[PRAAx] prime q)
    (hx : Γ ⊢[PRAAx] matIntegral p X u u)
    (hd : Γ ⊢[PRAAx] matDivisible p r (matSub (pull A X u) B u u) u u)
    (hy : Γ ⊢[PRAAx] neg (q ≐ p) ⟶ matIntegral q Y u u)
    (he : Γ ⊢[PRAAx] same (pull A Y u) B u u) :
    let F := select (eqb q p) Y X
    Γ ⊢[PRAAx] matIntegral q F u u ⋏ matDivisible q r (matSub (pull A F u) B u u) u u := by
  dsimp only
  refine .orE (eq_or_ne q p) ?_ ?_
  · have e : ((q ≐ p) :: Γ) ⊢[PRAAx] q ≐ p := Prf.hyp0
    ipra_rw [select_one _ _ _ (eqb_of_eq e)] using [subst_matIntegral, subst_matDivisible,
      subst_matSub, subst_pull]
    exact .andI (matDivisible_congr_prime e.eqSymm hx.wk) (matDivisible_congr_prime e.eqSymm hd.wk)
  · have e : (neg (q ≐ p) :: Γ) ⊢[PRAAx] neg (q ≐ p) := Prf.hyp0
    ipra_rw [select_zero _ _ _ (eqb_of_ne e)] using [subst_matIntegral, subst_matDivisible,
      subst_matSub, subst_pull]
    exact .andI (.impE hy.wk e) (divisible_of_equal_cells r hq.wk he.wk)

def localMap (s e p k q r : PTm n) :=
  let U := towerChart s e p k
  let G' := neighbor s e U p k
  select (eqb q p) (inbound s e p k)
    (henselLiftOfApprox p (num 9239 * modulus s e) one (towerLatticeInv s e)
      G' (towerLattice s e) (towerBack s e p k) (width s e) r)

theorem all_primes (s e r : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hk : Γ ⊢[PRAAx] le k (halfRank s e))
    (a : Γ ⊢[PRAAx] rem p (progression (modulus s e)) ≐ one)
    (hq : Γ ⊢[PRAAx] prime q) :
    let N := width s e
    let G' := neighbor s e (towerChart s e p k) p k
    let F := localMap s e p k q r
    Γ ⊢[PRAAx] matIntegral q F N N ⋏
      matDivisible q r (matSub (pull G' F N) (towerLattice s e) N N) N N := by
  have h := integral_lift s e r hp hk a
  ipra_rcases h as ⟨_,_,_,_,d,t,_⟩
  have u := le_trans (le_succ_self one) hp.andE₁
  refine choose_local hq t d (.impI ?_) (return_isometry s e u hk)
  exact (transition_away s e u.wk hk.wk hq.wk
    (.impI (.impE Prf.hyp1 (prime_eq_of_dvd hp.wk.wk hq.andE₁.wk.wk Prf.hyp0)))).andE₂

#print axioms divisible_of_equal_cells
#print axioms all_primes

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
