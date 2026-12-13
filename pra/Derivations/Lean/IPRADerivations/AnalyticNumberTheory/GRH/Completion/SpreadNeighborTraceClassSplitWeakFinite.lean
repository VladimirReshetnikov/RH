import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitWeakHensel
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitWeakApprox

/-!
# Finite charts suffice for the ordinary tower

Taking m = 1 only requires the split support modulo p³ and the inverse
chart modulo p. The conclusion is the computed lift at arbitrary r.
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

theorem hensel_of_finite_chart (s e U p k m F r : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (room : Γ ⊢[PRAAx] le (succ (num 4 * phi (modulus s e))) p)
    (hu : Γ ⊢[PRAAx] matIntegral p U (width s e) (width s e))
    (hc : Γ ⊢[PRAAx] canonicalCells F (width s e) (width s e))
    (hf : Γ ⊢[PRAAx] matIntegral p F (width s e) (width s e))
    (inv : Γ ⊢[PRAAx] matDivisible p m (matSub (rightMap U F (width s e) (width s e) (width s e))
      (matId (width s e)) (width s e) (width s e)) (width s e) (width s e))
    (h : Γ ⊢[PRAAx] model p m k (gram s e U) (width s e)) :
    let N := width s e
    let G' := neighbor s e U p k
    let K := towerLattice s e
    let Fr := henselLiftOfApprox p (num 9239 * modulus s e) m (towerLatticeInv s e) G' K F N r
    Γ ⊢[PRAAx] matIntegral p G' N N ⋏ matDivisible p r (matSub (pull G' Fr N) K N N) N N ⋏
      matIntegral p Fr N N ⋏ matDivisible p m (matSub Fr F N N) N N := by
  have first := approximate_seed hp (canonical_of_self_adjoint (tower_lattice_self_adjoint s e))
    (tower_integral s e hp) hu hf inv h
  exact tower_lift s e U p k m F r hp hm room first.andE₁ hc hf first.andE₂

#print axioms hensel_of_finite_chart

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitWeak
