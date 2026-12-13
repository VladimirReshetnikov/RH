import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithAssembly
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithTower
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitCubeDiscriminant

/-! The chart and the return matrix are integer tables with exact
inverse identities for every admissible rank. These identities
and the determinant norm do not require a primality guard. -/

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

def towerChart (s e p k : PTm n) := program (shear p (modulus s e)) (invRoot p (modulus s e))
  (halfRank s e) k (towerBases s e)

def towerBack (s e p k : PTm n) := inverse (shear p (modulus s e)) (invRoot p (modulus s e))
  (halfRank s e) k (towerBases s e)

theorem integral_frame (s e p : PTm n) (hk : Γ ⊢[PRAAx] le k (halfRank s e)) :
    let U := towerChart s e p k
    let F := towerBack s e p k
    let N := width s e
    Γ ⊢[PRAAx] integerCells U N ⋏ integerCells F N ⋏
      same (rightMap U F N N N) (matId N) N N ⋏
      same (rightMap F U N N N) (matId N) N N :=
  assemble (shear p (modulus s e)) (invRoot p (modulus s e)) hk (valid_tower s e)

theorem tower_unit (s e p : PTm n) (hk : Γ ⊢[PRAAx] le k (halfRank s e)) :
    let D := scalarDet (towerChart s e p k) (width s e)
    Γ ⊢[PRAAx] qmul (point D) D ≐ qone :=
  unit_of_bases (shear p (modulus s e)) (invRoot p (modulus s e)) hk (valid_tower s e)

theorem discriminant (s e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hk : Γ ⊢[PRAAx] le k (halfRank s e))
    (a : Γ ⊢[PRAAx] rem p (progression (modulus s e)) ≐ one) :
    let G' := neighbor s e (towerChart s e p k) p k
    let N := width s e
    Γ ⊢[PRAAx] scalarDet G' N ≐ scalarDet (towerLattice s e) N ⋏
      detDisc G' N ≐ detDisc (towerLattice s e) N ⋏ neg (rem (detDisc G' N) p ≐ zero) := by
  have h : Γ ⊢[PRAAx] halfRank s e + halfRank s e ≐ width s e := by
    unfold halfRank width
    ipra_ring
  exact tower_determinant s e (towerChart s e p k) p k hp (tower_room s e hp a).andE₂
    (le_congr (.eqRefl _) h (by ipra_le! with [hk])) (tower_unit s e p hk)

#print axioms integral_frame
#print axioms tower_unit
#print axioms discriminant

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
