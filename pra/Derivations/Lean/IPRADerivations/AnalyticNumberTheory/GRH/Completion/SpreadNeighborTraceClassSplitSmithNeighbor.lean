import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithRescale

/-! The split neighbor in the unimodular chart is an ordinary integral
matrix. The chart is integral independently of the congruence on p. -/

set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianIntegerCells (integerCells_pull)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalRightMapRank (subst_rightMap)
open SpreadCodedMatrixAlgebra
open SpreadCodedKroneckerDeterminant
open SpreadOrthogonalProjector (subst_adjoint)
open SpreadMatrixTrace (subst_same)
open GaussianRationalHorner (subst_qmul subst_qadd subst_qzero)
open GaussianRationalSyntheticDivision (subst_qone)
open GaussianRationalMetric (subst_qsub)
open GaussianRationalFiberVandermonde (subst_table subst_delta)
open SpreadCodedCyclotomicGramInverse (subst_primeBlock subst_primeInv)
open SpreadNeighborSplitChart

variable {n : ℕ} {Γ : List (Fm PTm n)} {p u t i j k w : PTm n} {A B C X Y : PTm n}

variable {a b x y r : PTm n} {L R H K T : PTm n}
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open SpreadNeighborTraceForm (subst_pull)
open SpreadNeighborSplitWeak (subst_supported)
open SpreadCodedPAdicIntegrality
open SpreadNeighborSplitWeak (width modulus gram neighbor)
open SpreadCodedCyclotomicGramInverse (towerLattice)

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
  exact integerCells_pull (tower_integer s e) h

theorem neighbor_integer (s e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hk : Γ ⊢[PRAAx] le k (halfRank s e))
    (a : Γ ⊢[PRAAx] rem p (progression (modulus s e)) ≐ one) :
    Γ ⊢[PRAAx] integerCells (neighbor s e (towerChart s e p k) p k) (width s e) :=
  scaled_integer hp (gram_integer s e p hk) (chart_support s e hp hk a)

#print axioms tower_integer
#print axioms gram_integer
#print axioms neighbor_integer

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
