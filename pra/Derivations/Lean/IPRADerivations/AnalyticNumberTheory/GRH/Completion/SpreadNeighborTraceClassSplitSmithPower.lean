import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithBases

/-! For a prime power, retain the identity on the power-of-p
factor and diagonalize the residual prime block on the two sides. -/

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

open GaussianRationalSyntheticDivision (qmul_zero_right)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianScalarDiagonalDeterminant (diagonal)
open SpreadCodedCyclotomicGramInverse (ppForm)
open SpreadCodedTowerHenselSeed (diagonal_same_matScale_id diagonal_canonical)
open SpreadCodedSplitNeighborDeterminant (coded_isometry_refl)

def trivialBases (u : PTm n) : Bases n := ⟨matId u,matId u,matId u,matId u⟩

theorem diagonal_basis (c u : PTm n) :
    Γ ⊢[PRAAx] valid (diagonal c u u) u (trivialBases u) := by
  let A := diagonal c u u
  have b := id_integer (Γ := Γ) u
  have e := rightMap_id_left _ _ _ (matId_canonical (Γ := Γ) u)
  refine .andI b (.andI b (.andI b (.andI b (.andI e (.andI e ?_)))))
  have h : Γ ⊢[PRAAx] same (pairFrame A (matId u) (matId u) u) (matScale c (matId u) u u) u u :=
    chain (coded_isometry_refl A u (diagonal_canonical c u)) (diagonal_same_matScale_id c u)
  change Γ ⊢[PRAAx] diagonalOnly (pairFrame A (matId u) (matId u) u) u
  unfold diagonalOnly apartRow
  ipra_enter [hi,hj,ne] with [h] using [subst_same,subst_pairFrame,subst_matId,subst_matScale,subst_cell]
  exact (read h hi hj).eqTrans ((matScale_at _ _ _ _ _ _ hi hj).eqTrans
    ((qmul_congr (.eqRefl _) ((matId_at _ _ _ hi hj).eqTrans (delta_unequal _ _ ne))).eqTrans
      (qmul_zero_right _)))

def powerBases (p e : PTm n) :=
  join (pw p e) (pred p) (trivialBases (pw p e)) (blockBases p zero)

theorem valid_power (e : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] valid (ppForm p e) (pw p e * pred p) (powerBases p e) := by
  have t : Γ ⊢[PRAAx] lt zero (pred p) := by
    have h := Common.pos_of_one_le (le_trans Common.one_le_two hp)
    ipra_le! with [h,hp]
  exact valid_join (diagonal_basis (naturalPoint (pw p e)) (pw p e)) (valid_block hp t)

#print axioms diagonal_basis
#print axioms valid_power

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
