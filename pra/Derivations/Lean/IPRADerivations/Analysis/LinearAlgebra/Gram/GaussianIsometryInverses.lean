import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalCertifiedRowRank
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
open GaussianMatrixTransport (cancel_front divide_clear)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalFiberVandermonde (delta_canonical)
open GaussianRationalFullRowInverse (inverse inverse_cell)
open GaussianRationalHorner (ofGaussian)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalRankNullityCriterion (rank rank_bound)
open GaussianRationalRightInverseRank (identityCells identityRow)
open GaussianRationalRightMapRank (rightMap right_map_shape rank_right_map_le subst_rightMap)
open GaussianRationalRowIndependence (transpose transpose_shape subst_transpose)
open GaussianRationalTransposeRank (identity_rank)
open GaussianTranslatedNonconstant (recode_eq recode_congr)
open SpreadCodedMatrixAlgebra
  (matScale matId canonicalCells matId_at matScale_canonical rightMap_canonical rightMap_id_right
   rightMap_scale_left matScale_congr subst_matId)
open SpreadCodedSplitNeighborDeterminant (coded_isometry_symm)
open SpreadCodedTowerBoxes (coded_isometry_explicit_left_inverse)
open SpreadMatrixTrace (same row subst_same read flip chain pre post assoc)
open SpreadNeighborTraceForm (pull)
open SpreadOrthogonalProjector (adjoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem identity_of_same {A N : PTm n} (h : Γ ⊢[PRAAx] same A (matId N) N N) :
    Γ ⊢[PRAAx] identityCells A N := by
  unfold identityCells identityRow
  ipra_enter [hi,hj] with [h] using [subst_same, subst_matId]
  exact (recode_congr ((read h hi hj).eqTrans (matId_at _ _ _ hi hj))).eqTrans
    (recode_eq _ (delta_canonical _ _))

theorem left_inverse_is_right_inverse {L U N : PTm n}
    (hU : Γ ⊢[PRAAx] canonicalCells U N N)
    (hL : Γ ⊢[PRAAx] canonicalCells L N N)
    (hLU : Γ ⊢[PRAAx] same (rightMap L U N N N) (matId N) N N) :
    Γ ⊢[PRAAx] same (rightMap U L N N N) (matId N) N N := by
  have hId := GaussianRationalCertifiedRowRank.transpose_identity L U N N (identity_of_same hLU)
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
      (rightMap A (rightMap G Ω N N N) N N N) N N := by
    unfold M
    unfold pull at hIsoΩ
    ipra_gauss_mat_mul [hIsoΩ]
  have scaled := GaussianMatrixTransport.cancel_scaled_front hAG hΩ
  have hLeftΩ : Γ ⊢[PRAAx] same (rightMap F_L (rightMap Ω U N N N) N N N) Ω N N :=
    ipra_chain chain [rightMap_scale_left invD (rightMap M G' N N N) (rightMap Ω U N N N) N N N,
      matScale_congr (.eqRefl invD) (chain transport scaled), divide_clear hd hΩ]
  exact chain (flip (pre U N hLeftΩ)) (cancel_front hUL (rightMap_canonical Ω U N N N))

#print axioms left_inverse_is_right_inverse
#print axioms coded_isometry_two_sided_inverse
#print axioms coded_isometry_reverse
#print axioms coded_commute_of_two_forms_general

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedTraceFamily

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedAdaptedNeighbor

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (oneCode)
open GaussianRationalHorner (ofGaussian)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalRightMapRank (rightMap)
open SpreadCodedMatrixAlgebra (matScale matId canonicalCells matScale_canonical
  matScale_congr rightMap_scale_right rightMap_canonical)
open SpreadCodedTraceFamily (left_inverse_is_right_inverse)
open SpreadMatrixTrace (same chain flip)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem right_scaled_inv_of_left_scaled_inv {U V c N : PTm n}
    (hc : Γ ⊢[PRAAx] le one c)
    (hU : Γ ⊢[PRAAx] canonicalCells U N N)
    (hVU : Γ ⊢[PRAAx] same (rightMap V U N N N) (matScale (naturalPoint c) (matId N) N N) N N) :
    Γ ⊢[PRAAx] same (rightMap U V N N N) (matScale (naturalPoint c) (matId N) N N) N N := by
  let invC := ofGaussian oneCode c
  have hLeft := GaussianMatrixTransport.divide_left_inverse hc hVU
  have hRight := left_inverse_is_right_inverse hU (matScale_canonical invC V N N) hLeft
  have hBack := chain (matScale_congr (.eqRefl (naturalPoint c)) (rightMap_scale_right invC U V N N N))
    (GaussianMatrixTransport.clear_divide hc (rightMap_canonical U V N N N))
  exact chain (flip hBack) (matScale_congr (.eqRefl (naturalPoint c)) hRight)

#print axioms right_scaled_inv_of_left_scaled_inv

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedAdaptedNeighbor
