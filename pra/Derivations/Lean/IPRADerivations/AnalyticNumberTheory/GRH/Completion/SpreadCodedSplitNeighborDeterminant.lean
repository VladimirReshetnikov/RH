import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianMatrixIsometry
import IPRADerivations.Analysis.LinearAlgebra.Determinants.SpecialMatrices.GaussianSplitDeterminant
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadCodedTowerHenselSeed

/-!
# Split neighbors of cyclotomic tower lattices

Apply the determinant and integrality laws from `GaussianSplitDeterminant`
to the tower lattice and the associated Hensel lifting problem.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedSplitNeighborDeterminant

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open GaussianRationalHorner (ofGaussian)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalSyntheticDivision (qone)
open GaussianScalarDeterminant (scalarDet)
open SpreadCodedCyclotomicGramInverse
  (towerLattice towerAlpha towerBeta tower_dimension_eq ordinary_tower_discriminant_coprime_of_room)
open SpreadCodedKroneckerDeterminant (detDisc)
open SpreadCodedLatticeGeometry (diagSplit subst_diagSplit splitNeighborForm)
open SpreadCodedMatrixAlgebra (matSub canonicalCells)
open SpreadCodedPAdicIntegrality (matIntegral matDivisible)
open SpreadCodedTowerHenselSeed
  (self_adjoint_congr_dim general_lattice_inverse_pair towerLatticeInv henselLiftOfApprox
   tower_conductor_hensel_at_precision_of_room)
open SpreadMatrixTrace (same)
open SpreadNeighborOrdinaryConductor (bases exponents bases_guard)
open SpreadNeighborTraceForm (pull)
open SpreadOrthogonalProjector (adjoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

section TowerSplitNeighborPackages

theorem tower_lattice_self_adjoint (s e : PTm n) :
    let q := num 18480 * (num 3 * pw (num 3) e * pw two s)
    let N := two * phi q
    Γ ⊢[PRAAx] same (adjoint (towerLattice s e) N N) (towerLattice s e) N N := by
  let x0 := pairT s e
  have hN := tower_dimension_eq (Γ := Γ) s e
  have hPair := general_lattice_inverse_pair (Γ := Γ) bases (exponents towerAlpha towerBeta) (num 5) x0
    (bases_guard (Γ := Γ) (num 5) x0)
  exact self_adjoint_congr_dim hN hPair.andE₂.andE₂.andE₂.andE₁

theorem tower_split_neighbor_package_of_room (s e p k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hRoom : Γ ⊢[PRAAx] le (succ (num 4 * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))) p)
    (hk : Γ ⊢[PRAAx] le (k + k) (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hForm : Γ ⊢[PRAAx]
      splitNeighborForm p k (towerLattice s e) (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))) :
    let q := num 18480 * (num 3 * pw (num 3) e * pw two s)
    let K := towerLattice s e
    let N := two * phi q
    let G' := pull K (diagSplit (naturalPoint p) (ofGaussian ComplexLogarithmRemainder.oneCode p) qone k N) N
    Γ ⊢[PRAAx]
      matIntegral p G' N N ⋏
      (same (adjoint G' N N) G' N N ⋏
       (scalarDet G' N ≐ scalarDet K N ⋏
        (detDisc G' N ≐ detDisc K N ⋏
         neg (rem (detDisc G' N) p ≐ zero)))) := by
  let q := num 18480 * (num 3 * pw (num 3) e * pw two s)
  let K := towerLattice s e
  let N := two * phi q
  have hp1 : Γ ⊢[PRAAx] le one p := le_trans (le_succ_self one) hp.andE₁
  have hPkg := coded_split_neighbor_package p k K N hp hk hForm (tower_lattice_self_adjoint s e)
  have hCopK := ordinary_tower_discriminant_coprime_of_room s e p hp hRoom
  have hCopG' := coded_split_neighbor_discriminant_coprime p k K N p hp1 hk hCopK
  exact .andI hPkg.andE₁
    (.andI hPkg.andE₂.andE₁
      (.andI hPkg.andE₂.andE₂.andE₁
        (.andI hPkg.andE₂.andE₂.andE₂ hCopG')))

theorem tower_split_neighbor_hensel_of_room (s e p k m F r : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one m)
    (hRoom : Γ ⊢[PRAAx] le (succ (num 4 * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))) p)
    (hk : Γ ⊢[PRAAx] le (k + k) (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hForm : Γ ⊢[PRAAx]
      splitNeighborForm p k (towerLattice s e) (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hFcan : Γ ⊢[PRAAx]
      canonicalCells F (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hFint : Γ ⊢[PRAAx]
      matIntegral p F (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hInit : Γ ⊢[PRAAx]
      matDivisible p m
        (matSub
          (pull
            (pull (towerLattice s e)
              (diagSplit (naturalPoint p) (ofGaussian ComplexLogarithmRemainder.oneCode p) qone k
                (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
              (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
            F (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
          (towerLattice s e)
          (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
          (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))) :
    let q := num 18480 * (num 3 * pw (num 3) e * pw two s)
    let K := towerLattice s e
    let A := towerLatticeInv s e
    let N := two * phi q
    let d := num 9239 * q
    let G' := pull K (diagSplit (naturalPoint p) (ofGaussian ComplexLogarithmRemainder.oneCode p) qone k N) N
    let Fr := henselLiftOfApprox p d m A G' K F N r
    Γ ⊢[PRAAx]
      matDivisible p r (matSub (pull G' Fr N) K N N) N N ⋏
      (matIntegral p Fr N N ⋏
       (matDivisible p m (matSub Fr F N N) N N ⋏
        (matIntegral p G' N N ⋏
         (scalarDet G' N ≐ scalarDet K N ⋏
          neg (rem (detDisc G' N) p ≐ zero))))) := by
  let q := num 18480 * (num 3 * pw (num 3) e * pw two s)
  let K := towerLattice s e
  let N := two * phi q
  let G' := pull K (diagSplit (naturalPoint p) (ofGaussian ComplexLogarithmRemainder.oneCode p) qone k N) N
  have hPkg := tower_split_neighbor_package_of_room s e p k hp hRoom hk hForm
  have hLift := tower_conductor_hensel_at_precision_of_room s e p m G' F r hp hm hRoom
    hPkg.andE₂.andE₁ hFcan hFint hInit
  exact .andI hLift.andE₁
    (.andI hLift.andE₂.andE₁
      (.andI hLift.andE₂.andE₂
        (.andI hPkg.andE₁
          (.andI hPkg.andE₂.andE₂.andE₁ hPkg.andE₂.andE₂.andE₂.andE₂))))

end TowerSplitNeighborPackages

#print axioms tower_split_neighbor_package_of_room
#print axioms tower_split_neighbor_hensel_of_room

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedSplitNeighborDeterminant

