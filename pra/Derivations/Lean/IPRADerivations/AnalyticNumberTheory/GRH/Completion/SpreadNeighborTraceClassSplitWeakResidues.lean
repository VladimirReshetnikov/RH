import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitWeakFinite

/-!
# Split charts from ordinary residue tables

A program evaluated at row, column and datum supplies natural lifts of
the entries. Only the two finite congruence tests remain on these programs.
-/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitWeak

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianRationalHorner (qmul ofGaussian)
open GaussianRationalSyntheticDivision (qone qmul_congr subst_qone)
open GaussianRationalPowerAlgebra (qmul_commutative commute_nested)
open GaussianRationalNaturalScale (naturalPoint)
open ComplexLogarithmRemainder (oneCode)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open SpreadNeighborTraceForm (pull subst_pull)
open SpreadCodedPAdicIntegrality
open SpreadCodedLatticeGeometry

variable {n : ℕ} {Γ : List (Fm PTm n)}

open GaussianRationalConjugation (point)
open GaussianScalarDeterminant (scalarDet)
open SpreadCodedSplitNeighborDeterminant
open SpreadCodedKroneckerDeterminant (detDisc)
open SpreadCodedMatrixAlgebra
open SpreadCodedTowerHenselSeed (towerLatticeInv henselLiftOfApprox
  tower_conductor_hensel_at_precision_of_room)
open SpreadCodedCyclotomicGramInverse (towerLattice ordinary_tower_discriminant_coprime_of_room)
open SpreadNeighborPullAdjoint (self_adjoint_pull)
open SpreadOrthogonalProjector (adjoint)
open SpreadMatrixTrace (same chain pre flip)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)

open GaussianRationalRightMapRank (rightMap)
open GaussianRationalFiberVandermonde (table table_lookup subst_table)
open GaussianRationalHorner (canonical_congr ofGaussian_canonical)
open GaussianRationalNaturalScale (subst_naturalPoint)
open SpreadCodedKroneckerDeterminant (isIntCell_natural isIntCell_congr)
open SpreadCodedTowerHenselSeed (qIntegral_of_isIntCell)

def liftTable (A : PTm 3) (x N : PTm n) : PTm n := table (naturalPoint A) N N x

ipra_subst liftTable [subst_table]

theorem lift_at (A : PTm 3) (x N i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (liftTable A x N) i j ≐ naturalPoint (inst3 A i j x) := by
  refine (table_lookup (naturalPoint A) N N x i j hi hj).eqTrans ?_
  simp only [inst3, subst_naturalPoint]
  exact .eqRefl _

theorem natural_chart (A : PTm 3) (x N : PTm n) {p : PTm n} (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] canonicalCells (liftTable A x N) N N ⋏ matIntegral p (liftTable A x N) N N := by
  refine .andI ?_ ?_
  · unfold canonicalCells canonicalRow
    ipra_enter [hi, hj] using [subst_liftTable]
    exact canonical_congr (lift_at A _ _ _ _ hi hj)
      (ofGaussian_canonical _ _ (le_refl one))
  · unfold matIntegral matDivisible matDivisibleRow
    ipra_enter [hi, hj] with [hp] using [subst_prime, subst_liftTable]
    exact qIntegral_of_isIntCell hp
      (isIntCell_congr (lift_at A _ _ _ _ hi hj).eqSymm (isIntCell_natural _))

theorem hensel_of_tables (A B : PTm 3) (x s e p k r : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (room : Γ ⊢[PRAAx] le (succ (num 4 * phi (modulus s e))) p)
    (inv : let N := width s e
           Γ ⊢[PRAAx] matDivisible p one
             (matSub (rightMap (liftTable A x N) (liftTable B x N) N N N) (matId N) N N) N N)
    (h : Γ ⊢[PRAAx] model p one k (gram s e (liftTable A x (width s e))) (width s e)) :
    let N := width s e
    let G' := neighbor s e (liftTable A x N) p k
    let K := towerLattice s e
    let F := liftTable B x N
    let Fr := henselLiftOfApprox p (num 9239 * modulus s e) one (towerLatticeInv s e) G' K F N r
    Γ ⊢[PRAAx] matIntegral p G' N N ⋏ matDivisible p r (matSub (pull G' Fr N) K N N) N N ⋏
      matIntegral p Fr N N ⋏ matDivisible p one (matSub Fr F N N) N N := by
  have a := natural_chart A x (width s e) hp
  have b := natural_chart B x (width s e) hp
  exact hensel_of_finite_chart s e _ p k one _ r hp (le_refl one) room
    a.andE₂ b.andE₁ b.andE₂ inv h

#print axioms hensel_of_tables

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitWeak
