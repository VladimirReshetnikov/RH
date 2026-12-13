import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithAdapted

/-! For the binary trace form B and the quadratic generator Ω, the
symmetrization of BΩ equals B. In an integral chart this doubles
each diagonal entry. -/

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
open GaussianRationalNaturalScale (naturalPoint natural_point_one)
open SpreadCodedAdaptedNeighbor (adaptedSplitForm adaptedSplitInv adaptedSplitForm_eq_pull
  adapted_split_neighbor_gram_inv adapted_split_neighbor_det_nonzero)
open SpreadCodedShellBounds (tower_lattice_inverse_pair_exact)
open SpreadCodedTraceFamily (omegaBlock omegaMat omegaBlock_add_bar block_omega_adjoint
  integerCells_omegaBlock omegaMat_integer)
open SpreadNeighborOrdinaryBlock (block)
open SpreadNeighborPullAdjoint (pull_adjoint)
open SpreadMatrixTrace (reverse_product)
open SpreadCodedTowerHenselSeed (self_adjoint_block)
open SpreadCodedAdaptedNeighbor (isIntCell_point adaptedTracePartner)

def mixedBlock : PTm n := rightMap block omegaBlock two two two

theorem symmetrize :
    Γ ⊢[PRAAx] same (matAdd mixedBlock (adjoint mixedBlock two two) two two) block two two := by
  have h := chain (reverse_product (Γ := Γ) block omegaBlock two two two)
    (chain (pre _ _ self_adjoint_block) block_omega_adjoint)
  exact chain (matAdd_congr (same_refl _ _ _) h)
    (chain (flip (rightMap_add_right _ _ _ _ _ _))
      (chain (pre _ _ omegaBlock_add_bar)
        (rightMap_id_right _ _ _ (integer_canonical integerCells_block))))

theorem symmetrize_pull (X : PTm n) :
    let A := pull mixedBlock X two
    Γ ⊢[PRAAx] same (matAdd A (adjoint A two two) two two) (pull block X two) two two := by
  intro A
  have h := pre (adjoint X two two) two (chain (flip (rightMap_add_left _ _ X _ _ _))
    (post X two (symmetrize (Γ := Γ))))
  exact chain (matAdd_congr (same_refl A _ _) (pull_adjoint _ _ _))
    (chain (flip (rightMap_add_right _ _ _ _ _ _)) h)

theorem mixed_double (hx : Γ ⊢[PRAAx] integerCells X two) (hi : Γ ⊢[PRAAx] lt i two) :
    let z := cell (pull mixedBlock X two) i i
    Γ ⊢[PRAAx] qadd z z ≐ cell (pull block X two) i i := by
  let A := pull mixedBlock X two
  have b := map_integer integerCells_block (integerCells_omegaBlock (Γ := Γ))
  have d := integerCells_at (map_integer (adjoint_integer hx) (map_integer b hx)) hi hi
  have e := (adjoint_at A two two i i hi hi).eqTrans (isIntCell_point d)
  exact (qadd_congr (.eqRefl _) e.eqSymm).eqTrans
    ((matAdd_at A (adjoint A two two) two two _ _ hi hi).eqSymm.eqTrans
      (read (symmetrize_pull X) hi hi))

#print axioms symmetrize
#print axioms symmetrize_pull
#print axioms mixed_double

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
