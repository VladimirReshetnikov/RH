import IPRADerivations.Core.Chain
import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianMatrixIsometry
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalTransposeRank
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalFullRowInverse

/-! # Two-sided inverses and commutation for Gaussian forms

A left inverse forces the transpose to have full rank. The resulting right
inverse agrees with the left inverse on canonical matrices. Apply this to the
inverse supplied by an isometry to recover the original form and prove that
an isometry preserving a second form commutes with its defining operator. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedTraceFamily

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (oneCode)
open GaussianIntegerCells (delta_symm_eq)
open GaussianMatrixTransport (cancel_front divide_clear)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalFiberVandermonde (delta_canonical)
open GaussianRationalFullRowInverse (inverse inverse_cell)
open GaussianRationalHorner (ofGaussian)
open GaussianRationalMatrixFiniteSums (scalarDot subst_scalarData scalar_body_at)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRankNullityCriterion (rank rank_bound)
open GaussianRationalRightInverseRank (identityCells identityRow)
open GaussianRationalRightMapRank (rightMap right_map_cell right_map_shape rank_right_map_le subst_rightMap)
open GaussianRationalRowIndependence (transpose transpose_shape transpose_lookup subst_transpose)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalTransposeRank (identity_rank)
open GaussianTranslatedNonconstant (recode_eq recode_congr)
open SpreadCodedMatrixAlgebra
  (matScale matId canonicalCells matId_at matScale_canonical rightMap_canonical
   rightMap_id_left rightMap_id_right rightMap_scale_left matScale_congr subst_matId)
open SpreadCodedSplitNeighborDeterminant (coded_isometry_symm)
open SpreadCodedTowerBoxes (coded_isometry_explicit_left_inverse)
open SpreadMatrixTrace (same row subst_same read flip chain pre post assoc)
open SpreadNeighborTraceForm (pull)
open SpreadOrthogonalProjector (adjoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem rightMap_transpose_id {L U N : PTm n}
    (hLU : Γ ⊢[PRAAx] same (rightMap L U N N N) (matId N) N N) :
    Γ ⊢[PRAAx] identityCells (rightMap (transpose U N N) (transpose L N N) N N N) N := by
  unfold identityCells identityRow
  ipra_enter [hi, hj] with [hLU] using [subst_cell, subst_rightMap, subst_transpose, subst_same, subst_matId]
  let L' := Syn.shift (Syn.shift L)
  let U' := Syn.shift (Syn.shift U)
  let N' := Syn.shift (Syn.shift N)
  refine (recode_congr ?_).eqTrans (recode_eq _ (delta_canonical (var 1) (var 0)))
  refine (right_map_cell (transpose U' N' N') (transpose L' N' N') N' N' N' (var 1) (var 0) hi hj).eqTrans ?_
  refine ipra_chain [?_, (right_map_cell L' U' N' N' N' (var 0) (var 1) hj hi).eqSymm, read hLU hj hi,
    matId_at N' (var 0) (var 1) hj hi, delta_symm_eq (var 0) (var 1)]
  unfold scalarDot
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hk] with [hi, hj] using [subst_scalarData, subst_transpose]
  have eU := transpose_lookup (Syn.shift U') (Syn.shift N') (Syn.shift N') (var 2) (var 0) hi hk
  have eL := transpose_lookup (Syn.shift L') (Syn.shift N') (Syn.shift N') (var 0) (var 1) hk hj
  exact ipra_chain [scalar_body_at _ _ _ _ (var 0), (qmul_congr eU eL).eqTrans (qmul_commutative _ _),
    (scalar_body_at _ _ _ _ (var 0)).eqSymm]

theorem left_inverse_is_right_inverse {L U N : PTm n}
    (hU : Γ ⊢[PRAAx] canonicalCells U N N)
    (hL : Γ ⊢[PRAAx] canonicalCells L N N)
    (hLU : Γ ⊢[PRAAx] same (rightMap L U N N N) (matId N) N N) :
    Γ ⊢[PRAAx] same (rightMap U L N N N) (matId N) N N := by
  have hId := rightMap_transpose_id hLU
  have hRkProd := identity_rank (rightMap (transpose U N N) (transpose L N N) N N N) N
    (right_map_shape _ _ _ _ _) hId
  have hRkT : Γ ⊢[PRAAx] rank (transpose U N N) N N ≐ N :=
    le_antisymm (rank_bound (transpose U N N) N N)
      (le_congr hRkProd (.eqRefl (rank (transpose U N N) N N))
        (rank_right_map_le _ _ _ _ _ (transpose_shape U N N)))
  let R := inverse U N N
  let R' := rightMap (matId N) R N N N
  have hUR : Γ ⊢[PRAAx] same (rightMap U (inverse U N N) N N N) (matId N) N N := by
    unfold same row
    ipra_enter [hi, hj] with [hRkT] using
      [subst_cell, subst_rightMap, subst_matId, GaussianRationalFullRowInverse.subst_inverse]
    exact (inverse_cell (Syn.shift (Syn.shift U)) (Syn.shift (Syn.shift N)) (Syn.shift (Syn.shift N))
      (var 1) (var 0) hRkT hi hj).eqTrans (matId_at _ _ _ hi hj).eqSymm
  have hUR' : Γ ⊢[PRAAx] same (rightMap U R' N N N) (matId N) N N :=
    ipra_chain chain [flip (assoc U (matId N) R N N N N), post R N (rightMap_id_right U N N hU), hUR]
  have hLR' : Γ ⊢[PRAAx] same L R' N N :=
    ipra_chain chain [flip (rightMap_id_right L N N hL), pre L N (flip hUR'),
      cancel_front hLU (rightMap_canonical _ _ _ _ _)]
  exact chain (pre U N hLR') hUR'

theorem coded_isometry_two_sided_inverse {G' G A F d N : PTm n}
    (hd : Γ ⊢[PRAAx] le one d)
    (hF : Γ ⊢[PRAAx] canonicalCells F N N)
    (hIso : Γ ⊢[PRAAx] same (pull G' F N) G N N)
    (hAG : Γ ⊢[PRAAx] same (rightMap A G N N N) (matScale (naturalPoint d) (matId N) N N) N N) :
    let F_L := matScale (ofGaussian oneCode d)
      (rightMap (rightMap A (adjoint F N N) N N N) G' N N N) N N
    Γ ⊢[PRAAx]
      same (rightMap F_L F N N N) (matId N) N N ⋏
      same (rightMap F F_L N N N) (matId N) N N := by
  intro F_L
  have hLeft := coded_isometry_explicit_left_inverse hd hIso hAG
  have hRight := left_inverse_is_right_inverse hF (matScale_canonical _ _ _ _) hLeft
  exact .andI hLeft hRight

theorem coded_isometry_reverse {G' G A F d N : PTm n}
    (hd : Γ ⊢[PRAAx] le one d)
    (hG' : Γ ⊢[PRAAx] canonicalCells G' N N)
    (hF : Γ ⊢[PRAAx] canonicalCells F N N)
    (hIso : Γ ⊢[PRAAx] same (pull G' F N) G N N)
    (hAG : Γ ⊢[PRAAx] same (rightMap A G N N N) (matScale (naturalPoint d) (matId N) N N) N N) :
    let F_L := matScale (ofGaussian oneCode d)
      (rightMap (rightMap A (adjoint F N N) N N N) G' N N N) N N
    Γ ⊢[PRAAx] same (pull G F_L N) G' N N := by
  intro F_L
  exact coded_isometry_symm G' G F F_L N hG' hIso
    (coded_isometry_two_sided_inverse hd hF hIso hAG).andE₂

theorem coded_commute_of_two_forms_general {G' G A U Ω d N : PTm n}
    (hd : Γ ⊢[PRAAx] le one d)
    (hU : Γ ⊢[PRAAx] canonicalCells U N N)
    (hΩ : Γ ⊢[PRAAx] canonicalCells Ω N N)
    (hAG : Γ ⊢[PRAAx] same (rightMap A G N N N) (matScale (naturalPoint d) (matId N) N N) N N)
    (hIso : Γ ⊢[PRAAx] same (pull G' U N) G N N)
    (hIsoΩ : Γ ⊢[PRAAx] same (pull (rightMap G' Ω N N N) U N) (rightMap G Ω N N N) N N) :
    Γ ⊢[PRAAx] same (rightMap U Ω N N N) (rightMap Ω U N N N) N N := by
  let invD := ofGaussian oneCode d
  let M := rightMap A (adjoint U N N) N N N
  let F_L := matScale invD (rightMap M G' N N N) N N
  have hUL := (coded_isometry_two_sided_inverse hd hU hIso hAG).andE₂
  have transport : Γ ⊢[PRAAx] same (rightMap (rightMap M G' N N N) (rightMap Ω U N N N) N N N)
      (rightMap A (rightMap G Ω N N N) N N N) N N :=
    ipra_chain chain [assoc M G' (rightMap Ω U N N N) N N N N,
      pre M N (flip (assoc G' Ω U N N N N)),
      assoc A (adjoint U N N) (rightMap (rightMap G' Ω N N N) U N N N) N N N N,
      pre A N hIsoΩ]
  have scaled : Γ ⊢[PRAAx] same (rightMap A (rightMap G Ω N N N) N N N)
      (matScale (naturalPoint d) Ω N N) N N :=
    ipra_chain chain [flip (assoc A G Ω N N N N), post Ω N hAG,
      rightMap_scale_left (naturalPoint d) (matId N) Ω N N N,
      matScale_congr (.eqRefl _) (rightMap_id_left Ω N N hΩ)]
  have hLeftΩ : Γ ⊢[PRAAx] same (rightMap F_L (rightMap Ω U N N N) N N N) Ω N N :=
    ipra_chain chain [rightMap_scale_left invD (rightMap M G' N N N) (rightMap Ω U N N N) N N N,
      matScale_congr (.eqRefl invD) (chain transport scaled), divide_clear hd hΩ]
  exact chain (flip (pre U N hLeftΩ)) (cancel_front hUL (rightMap_canonical Ω U N N N))

#print axioms left_inverse_is_right_inverse
#print axioms coded_isometry_two_sided_inverse
#print axioms coded_isometry_reverse
#print axioms coded_commute_of_two_forms_general

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedTraceFamily
