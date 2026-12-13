import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithChart
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithModel

/-! At every scheduled prime and every admissible rank, the
integral chart gives a split neighbor and a p-integral isometry
modulo each power of p. The initial inverse is globally integral. -/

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

theorem chart_support (s e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hk : Γ ⊢[PRAAx] le k (halfRank s e))
    (a : Γ ⊢[PRAAx] rem p (progression (modulus s e)) ≐ one) :
    Γ ⊢[PRAAx] model p one k (gram s e (towerChart s e p k)) (width s e) := by
  have v := valid_tower (Γ := Γ) s e
  unfold valid compatible at v
  ipra_rcases v as ⟨l,r,_,_,_,_,d⟩
  have b := tower_data s e hp
  let X := shear p (modulus s e)
  let W := invRoot p (modulus s e)
  have h := unimodular_columns hp (tower_room s e hp a).andE₁ a
  exact model_of_bases hp hk b.andE₁ b.andE₂.andE₂ (residual_pair s e).andE₂.andE₁ l r d
    (qDivisible_congr _ _ (binary_norm lo (four00 X (X*W+one) one W)
      (four10 X (X*W+one) one W)).eqSymm (value_zero hp (cube_pos hp) (cube_power p) h.andE₁))
    (qDivisible_congr _ _ (binary_norm hi (four01 X (X*W+one) one W)
      (four11 X (X*W+one) one W)).eqSymm (value_zero hp (cube_pos hp) (cube_power p) h.andE₂))

theorem integral_lift (s e r : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hk : Γ ⊢[PRAAx] le k (halfRank s e))
    (a : Γ ⊢[PRAAx] rem p (progression (modulus s e)) ≐ one) :
    let U := towerChart s e p k
    let F := towerBack s e p k
    let N := width s e
    let G' := neighbor s e U p k
    let K := towerLattice s e
    let Fr := henselLiftOfApprox p (num 9239 * modulus s e) one (towerLatticeInv s e) G' K F N r
    Γ ⊢[PRAAx] integerCells U N ⋏ integerCells F N ⋏ same (rightMap U F N N N) (matId N) N N ⋏
      matIntegral p G' N N ⋏ matDivisible p r (matSub (pull G' Fr N) K N N) N N ⋏
      matIntegral p Fr N N ⋏ matDivisible p one (matSub Fr F N N) N N := by
  have v := integral_frame s e p hk
  ipra_rcases v as ⟨u,f,g,_⟩
  exact .andI u (.andI f (.andI g
    (hensel_of_model s e _ p k one _ r hp (le_refl one) (tower_room s e hp a).andE₂
      (matIntegral_of_integerCells hp u) (integer_canonical f) (matIntegral_of_integerCells hp f)
      g (chart_support s e hp hk a))))

#print axioms chart_support
#print axioms integral_lift

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
