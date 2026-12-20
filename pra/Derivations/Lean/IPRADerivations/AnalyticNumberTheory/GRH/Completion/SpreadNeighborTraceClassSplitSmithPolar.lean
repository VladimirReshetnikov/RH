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
open GaussianIntegerCells (integerCells_rightMap integerCells_adjoint canonicalCells_of_integerCells)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open SpreadCodedMatrixAlgebra
open SpreadCodedKroneckerDeterminant
open SpreadOrthogonalProjector (adjoint adjoint_at subst_adjoint)
open SpreadMatrixTrace (same read chain pre post flip subst_same)
open GaussianRationalHorner (subst_qmul qadd subst_qadd subst_qzero)
open GaussianRationalSyntheticDivision (subst_qone qadd_congr)
open GaussianRationalMetric (subst_qsub)
open GaussianRationalFiberVandermonde (subst_table subst_delta)
open SpreadCodedCyclotomicGramInverse (subst_primeBlock subst_primeInv)
open SpreadNeighborSplitChart

variable {n : ℕ} {Γ : List (Fm PTm n)} {p u t i j k w : PTm n} {A B C X Y : PTm n}

variable {a b x y r : PTm n} {L R H K T : PTm n}
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open SpreadNeighborTraceForm (pull subst_pull)
open SpreadNeighborSplitWeak (subst_supported)
open SpreadCodedPAdicIntegrality
open SpreadCodedTraceFamily (omegaBlock omegaBlock_add_bar block_omega_adjoint integerCells_omegaBlock)
open SpreadNeighborOrdinaryBlock (block)
open SpreadNeighborPullAdjoint (pull_adjoint)
open SpreadMatrixTrace (reverse_product)
open SpreadCodedTowerHenselSeed (self_adjoint_block)
open SpreadCodedAdaptedNeighbor (isIntCell_point)

def mixedBlock : PTm n := rightMap block omegaBlock two two two

theorem symmetrize :
    Γ ⊢[PRAAx] same (matAdd mixedBlock (adjoint mixedBlock two two) two two) block two two := by
  have h := chain (reverse_product (Γ := Γ) block omegaBlock two two two)
    (chain (pre _ _ self_adjoint_block) block_omega_adjoint)
  exact chain (matAdd_congr (same_refl _ _ _) h)
    (chain (flip (rightMap_add_right _ _ _ _ _ _))
      (chain (pre _ _ omegaBlock_add_bar)
        (rightMap_id_right _ _ _ (canonicalCells_of_integerCells integerCells_block))))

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
  have b := integerCells_rightMap integerCells_block (integerCells_omegaBlock (Γ := Γ))
  have d := integerCells_at (integerCells_rightMap (integerCells_adjoint hx) (integerCells_rightMap b hx)) hi hi
  have e := (adjoint_at A two two i i hi hi).eqTrans (isIntCell_point d)
  exact (qadd_congr (.eqRefl _) e.eqSymm).eqTrans
    ((matAdd_at A (adjoint A two two) two two _ _ hi hi).eqSymm.eqTrans
      (read (symmetrize_pull X) hi hi))

#print axioms symmetrize
#print axioms symmetrize_pull
#print axioms mixed_double

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
