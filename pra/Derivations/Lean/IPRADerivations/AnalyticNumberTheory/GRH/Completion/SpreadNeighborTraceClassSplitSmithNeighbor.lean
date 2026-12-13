import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithRescale

/-! The split neighbor in the unimodular chart is an ordinary integral
matrix. The chart is integral independently of the congruence on p. -/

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

open SpreadNeighborOrdinaryConductor (bases exponents bases_guard)
open SpreadCodedCyclotomicGramInverse (towerAlpha towerBeta)
open SpreadCodedTowerHenselSeed (general_lattice_inverse_pair)
open SpreadNeighborSplitWeak (tower_width)

theorem tower_integer (s e : PTm n) :
    Γ ⊢[PRAAx] integerCells (towerLattice s e) (width s e) := by
  have h := general_lattice_inverse_pair (Γ := Γ) bases (exponents towerAlpha towerBeta)
    (num 5) (pairT s e) (bases_guard (num 5) _)
  exact integer_resize (tower_width s e) h.andE₂.andE₁

theorem gram_integer (s e p : PTm n) (hk : Γ ⊢[PRAAx] le k (halfRank s e)) :
    Γ ⊢[PRAAx] integerCells (gram s e (towerChart s e p k)) (width s e) := by
  have h := (integral_frame s e p hk).andE₁
  exact map_integer (adjoint_integer h) (map_integer (tower_integer s e) h)

theorem neighbor_integer (s e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hk : Γ ⊢[PRAAx] le k (halfRank s e))
    (a : Γ ⊢[PRAAx] rem p (progression (modulus s e)) ≐ one) :
    Γ ⊢[PRAAx] integerCells (neighbor s e (towerChart s e p k) p k) (width s e) :=
  scaled_integer hp (gram_integer s e p hk) (chart_support s e hp hk a)

#print axioms tower_integer
#print axioms gram_integer
#print axioms neighbor_integer

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
