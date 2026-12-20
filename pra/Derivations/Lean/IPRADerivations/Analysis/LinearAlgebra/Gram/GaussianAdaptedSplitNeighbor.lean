import IPRADerivations.Core.Chain
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMatrixTransport
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.GaussianIntegerDescent
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.FactorVector
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianRealPoints
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianHermitianNewton
import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianIsometryInverses
import IPRADerivations.Analysis.LinearAlgebra.Determinants.SpecialMatrices.GaussianSplitDeterminant
import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianSplitNeighborBounds
import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianNaturalDiagonalEntries

/-! # Adapted split neighbors of integral Gaussian forms

First change basis by `U`, then scale two blocks by reciprocal factors.
If `V U = c I` and `A G = d I`, the adapted inverse has scale `c² d`.
The split preserves the determinant, so only the initial change of basis
contributes to the discriminant. Diagonal bounds then give search boxes
for integral isometries in both directions.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedAdaptedNeighbor

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianIntegerCell (intCell_eq_naturalPoint_of_positive isIntCell_mul_eq_naturalPoint isIntCell_sq isIntCell_qmul)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_mul')
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open ComplexLogarithmRemainder (oneCode)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianPositiveRealArithmetic (positive subst_positive)
open GaussianRationalConjugation (point point_one)
open GaussianRationalHorner (subst_canonical qzero qmul canonical ofGaussian)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalNaturalScale (naturalPoint natural_point_mul subst_naturalPoint)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalSyntheticDivision (qone qmul_congr subst_qone)
open GaussianScalarDeterminant (scalarDet)
open RationalSupMetric (numeratorOf)
open SpreadCodedHermitianNewton (pull_congr)
open SpreadCodedKroneckerDeterminant
  (isIntCell integerCells isIntCell_congr isIntCell_scalarDet isIntCell_natural isIntCell_qone detDisc)
open SpreadCodedLatticeGeometry
  (integerCells_scale_diagSplit pull_scale_natural diagSplit splitNeighborForm coded_split_neighbor
   subst_diagSplit)
open SpreadCodedMatrixAlgebra
  (matScale matId canonicalCells same_refl rightMap_canonical matScale_canonical matScale_congr adjoint_id
   adjoint_scale subst_matScale)
open SpreadCodedShellBounds
  (natVal diagSplit_self_adjoint diagSplit_mul_inv coded_gram_inv_definite
   coded_isometry_entry_bound_of_gram_inv)
open SpreadCodedSplitNeighborDeterminant (scalarDet_of_same scalarDet_pull coded_split_neighbor_det)
open SpreadCodedTowerBoxes
  (natVal_naturalPoint scalarDet_of_scaled_inv coded_det_nonzero_of_scaled_inv
   coded_automorphism_det_norm_one_of_scaled_inv split_neighbor_diag_upper_S
   split_neighbor_diag_upper_Sinv int_box_of_diag_caps)
open GaussianRealPoints (qmul_naturalPoint_ofGaussian_oneCode point_naturalPoint point_ofGaussian_oneCode)
open SpreadCodedTraceFamily
  (left_inverse_is_right_inverse coded_isometry_two_sided_inverse coded_isometry_reverse)
open SpreadMatrixTrace (same read chain flip pre star reverse_product)
open SpreadNeighborPullAdjoint (self_adjoint_pull)
open SpreadNeighborTraceForm (pull compose subst_pull)
open SpreadOrthogonalProjector (adjoint gram subst_adjoint)

open GaussianSmallTables (natural_congr)
open GaussianIntegerCells (integerCells_congr_same adjoint_adjoint_canonical)

export GaussianIntegerCell (isIntCell_point isIntCell_of_mul_pow_isIntCell_and_qIntegral)

export GaussianIntegerCells
  (integerCells_adjoint integerCells_rightMap integerCells_pull integerCells_of_matScale_pow_and_matIntegral)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Global Matrix Integrality and Local-to-Global Denominator Descent -/

section GlobalIntegrality

theorem prime_eq_of_dvd_prime {r p : PTm n}
    (hr : Γ ⊢[PRAAx] prime r) (hp : Γ ⊢[PRAAx] prime p) (hdvd : Γ ⊢[PRAAx] dvd r p) :
    Γ ⊢[PRAAx] r ≐ p :=
  prime_eq_of_dvd hp hr.andE₁ hdvd

theorem prime_dvd_pw_local {r p e : PTm n}
    (hr : Γ ⊢[PRAAx] prime r) (h : Γ ⊢[PRAAx] dvd r (pw p e)) :
    Γ ⊢[PRAAx] dvd r p :=
  LeanProofs.IPRA.AnalyticNumberTheory.FactorVector.prime_dvd_pw hr h

theorem adapted_split_neighbor_integerCells {G U p k N : PTm n}
    (hp : Γ ⊢[PRAAx] prime p)
    (hG : Γ ⊢[PRAAx] integerCells G N)
    (hU : Γ ⊢[PRAAx] integerCells U N)
    (hForm : Γ ⊢[PRAAx] splitNeighborForm p k (pull G U N) N) :
    Γ ⊢[PRAAx]
      integerCells (pull (pull G U N) (diagSplit (naturalPoint p) (ofGaussian oneCode p) qone k N) N) N := by
  let H := pull G U N
  let S := diagSplit (naturalPoint p) (ofGaussian oneCode p) qone k N
  let G' := pull H S N
  have hp1 : Γ ⊢[PRAAx] le one p := le_trans (le_succ_self one) hp.andE₁
  have a := isIntCell_natural (Γ := Γ) p
  have b := isIntCell_congr (qmul_naturalPoint_ofGaussian_oneCode hp1).eqSymm isIntCell_qone
  have hS := integerCells_scale_diagSplit k N (isIntCell_qmul a a) b (isIntCell_qmul a isIntCell_qone)
  have hPwTwo : Γ ⊢[PRAAx] pw p two ≐ p * p :=
    (pw_succ p one).eqTrans (congrMul (pw_one p) (.eqRefl p))
  have hScale := chain (pull_scale_natural H S N p)
    (matScale_congr (natural_congr hPwTwo.eqSymm) (same_refl G' N N))
  have hScaledInt : Γ ⊢[PRAAx] integerCells (matScale (naturalPoint (pw p two)) G' N N) N :=
    integerCells_congr_same (flip hScale) (integerCells_pull (integerCells_pull hG hU) hS)
  exact integerCells_of_matScale_pow_and_matIntegral hp
    (rightMap_canonical _ _ N N N) hScaledInt (coded_split_neighbor hp hForm)

end GlobalIntegrality

/-! ## Adapted Split-Neighbor Algebra, Two-Sided Inverses, and Coprime Discriminants -/

section AdaptedSplitNeighborAlgebra

def adaptedSplitBasis (U p k N : PTm n) : PTm n :=
  rightMap U (diagSplit (naturalPoint p) (ofGaussian oneCode p) qone k N) N N N

def adaptedSplitBasisInv (V p k N : PTm n) : PTm n :=
  rightMap (diagSplit (ofGaussian oneCode p) (naturalPoint p) qone k N) V N N N

def adaptedSplitForm (G U p k N : PTm n) : PTm n :=
  pull G (adaptedSplitBasis U p k N) N

def adaptedSplitInv (A V p k N : PTm n) : PTm n :=
  pull A (adjoint (adaptedSplitBasisInv V p k N) N N) N

ipra_subst adaptedSplitBasis
  [subst_rightMap, subst_diagSplit, subst_naturalPoint, subst_qone]
ipra_subst adaptedSplitBasisInv
  [subst_rightMap, subst_diagSplit, subst_naturalPoint, subst_qone]
ipra_subst adaptedSplitForm [subst_pull, subst_adaptedSplitBasis]
ipra_subst adaptedSplitInv [subst_pull, subst_adjoint, subst_adaptedSplitBasisInv]

theorem adaptedSplitBasis_inv_mul {U V p c k N : PTm n}
    (hp : Γ ⊢[PRAAx] le one p)
    (hVU : Γ ⊢[PRAAx] same (rightMap V U N N N) (matScale (naturalPoint c) (matId N) N N) N N) :
    Γ ⊢[PRAAx]
      same (rightMap (adaptedSplitBasisInv V p k N) (adaptedSplitBasis U p k N) N N N)
        (matScale (naturalPoint c) (matId N) N N) N N := by
  let S := diagSplit (naturalPoint p) (ofGaussian oneCode p) qone k N
  let Sinv := diagSplit (ofGaussian oneCode p) (naturalPoint p) qone k N
  have hSinvS := diagSplit_mul_inv ((qmul_commutative (ofGaussian oneCode p) (naturalPoint p)).eqTrans
    (qmul_naturalPoint_ofGaussian_oneCode hp)) k N
  refine ipra_chain chain [?_, GaussianMatrixTransport.scalar_between (naturalPoint c) Sinv S N N N,
    matScale_congr (.eqRefl _) hSinvS]
  dsimp only [S, Sinv, adaptedSplitBasis, adaptedSplitBasisInv]
  ipra_gauss_mat_mul [hVU]

theorem adaptedSplitBasis_mul_inv {U V p c k N : PTm n}
    (hp : Γ ⊢[PRAAx] le one p)
    (hc : Γ ⊢[PRAAx] le one c)
    (hVU : Γ ⊢[PRAAx] same (rightMap V U N N N) (matScale (naturalPoint c) (matId N) N N) N N) :
    Γ ⊢[PRAAx]
      same (rightMap (adaptedSplitBasis U p k N) (adaptedSplitBasisInv V p k N) N N N)
        (matScale (naturalPoint c) (matId N) N N) N N :=
  right_scaled_inv_of_left_scaled_inv hc
    (rightMap_canonical U _ N N N) (adaptedSplitBasis_inv_mul (k := k) hp hVU)

theorem adaptedSplitBasis_inv_mul_exact {U V p c k N : PTm n}
    (hp : Γ ⊢[PRAAx] le one p) (hc : Γ ⊢[PRAAx] le one c)
    (hVU : Γ ⊢[PRAAx] same (rightMap V U N N N) (matScale (naturalPoint c) (matId N) N N) N N) :
    let B := adaptedSplitBasis U p k N
    let BinvExact := matScale (ofGaussian oneCode c) (adaptedSplitBasisInv V p k N) N N
    Γ ⊢[PRAAx] same (rightMap BinvExact B N N N) (matId N) N N :=
  GaussianMatrixTransport.divide_left_inverse hc (adaptedSplitBasis_inv_mul (k := k) hp hVU)

theorem adaptedSplitBasis_mul_inv_exact {U V p c k N : PTm n}
    (hp : Γ ⊢[PRAAx] le one p) (hc : Γ ⊢[PRAAx] le one c)
    (hVU : Γ ⊢[PRAAx] same (rightMap V U N N N) (matScale (naturalPoint c) (matId N) N N) N N) :
    let B := adaptedSplitBasis U p k N
    let BinvExact := matScale (ofGaussian oneCode c) (adaptedSplitBasisInv V p k N) N N
    Γ ⊢[PRAAx] same (rightMap B BinvExact N N N) (matId N) N N :=
  left_inverse_is_right_inverse (rightMap_canonical U _ N N N)
    (matScale_canonical _ _ N N) (adaptedSplitBasis_inv_mul_exact (k := k) hp hc hVU)

theorem adaptedSplitForm_eq_pull (G U p k N : PTm n) :
    Γ ⊢[PRAAx]
      same (adaptedSplitForm G U p k N)
        (pull (pull G U N) (diagSplit (naturalPoint p) (ofGaussian oneCode p) qone k N) N) N N :=
  compose G U (diagSplit (naturalPoint p) (ofGaussian oneCode p) qone k N) N

theorem adaptedSplitForm_integerCells {G U p k N : PTm n}
    (hp : Γ ⊢[PRAAx] prime p)
    (hG : Γ ⊢[PRAAx] integerCells G N)
    (hU : Γ ⊢[PRAAx] integerCells U N)
    (hForm : Γ ⊢[PRAAx] splitNeighborForm p k (pull G U N) N) :
    Γ ⊢[PRAAx] integerCells (adaptedSplitForm G U p k N) N :=
  integerCells_congr_same (adaptedSplitForm_eq_pull G U p k N)
    (adapted_split_neighbor_integerCells hp hG hU hForm)

theorem adapted_split_neighbor_gram_inv {G A F U V d p c k bRows N : PTm n}
    (hp : Γ ⊢[PRAAx] le one p)
    (hc : Γ ⊢[PRAAx] le one c)
    (hVU : Γ ⊢[PRAAx] same (rightMap V U N N N) (matScale (naturalPoint c) (matId N) N N) N N)
    (hGsa : Γ ⊢[PRAAx] same (adjoint G N N) G N N)
    (hAgram : Γ ⊢[PRAAx] same A (gram F bRows N) N N)
    (hAG : Γ ⊢[PRAAx] same (rightMap A G N N N) (matScale (naturalPoint d) (matId N) N N) N N) :
    let G' := adaptedSplitForm G U p k N
    let A' := adaptedSplitInv A V p k N
    let F' := rightMap F (adjoint (adaptedSplitBasisInv V p k N) N N) bRows N N
    Γ ⊢[PRAAx]
      same (adjoint G' N N) G' N N ⋏
      same A' (gram F' bRows N) N N ⋏
      same (rightMap A' G' N N N) (matScale (naturalPoint (c * c * d)) (matId N) N N) N N := by
  intro G' A' F'
  let B := adaptedSplitBasis U p k N
  let Binv := adaptedSplitBasisInv V p k N
  let BinvAdj := adjoint Binv N N
  have hBinvCan : Γ ⊢[PRAAx] canonicalCells Binv N N := rightMap_canonical _ V N N N
  have hAdjAdj : Γ ⊢[PRAAx] same (adjoint BinvAdj N N) Binv N N := adjoint_adjoint_canonical hBinvCan
  have hBinvB := adaptedSplitBasis_inv_mul (k := k) hp hVU
  have hBBinv := adaptedSplitBasis_mul_inv (k := k) hp hc hVU
  refine .andI (self_adjoint_pull B hGsa) (.andI (GaussianMatrixTransport.pull_gram BinvAdj hAgram) ?_)
  have hAdjProd : Γ ⊢[PRAAx]
      same (rightMap BinvAdj (adjoint B N N) N N N) (matScale (naturalPoint c) (matId N) N N) N N :=
    ipra_chain chain [flip (reverse_product B Binv N N N), star hBBinv,
      adjoint_scale (naturalPoint c) (matId N) N N, matScale_congr (point_naturalPoint c) (adjoint_id N)]
  let L := rightMap Binv A N N N
  let R := rightMap G B N N N
  have hLR : Γ ⊢[PRAAx] same (rightMap L R N N N)
      (matScale (naturalPoint (d * c)) (matId N) N N) N N := by
    refine ipra_chain chain [?_, GaussianMatrixTransport.scalar_between (naturalPoint d) Binv B N N N,
      matScale_congr (.eqRefl _) hBinvB, flip (GaussianMatrixTransport.clear_twice (matId N) N d c)]
    unfold L R
    ipra_gauss_mat_mul [hAG]
  refine ipra_chain chain [?_, GaussianMatrixTransport.scalar_between (naturalPoint c) L R N N N,
    matScale_congr (.eqRefl _) hLR, flip (GaussianMatrixTransport.clear_twice (matId N) N c (d * c)),
    matScale_congr (natural_congr (by ipra_ring)) (same_refl (matId N) N N)]
  change Γ ⊢[PRAAx] same (rightMap (pull A BinvAdj N) (pull G B N) N N N) _ N N
  unfold pull L R
  ipra_gauss_mat_mul [hAdjAdj, hAdjProd]

theorem adapted_split_neighbor_isometry_bound {G A F U V X G0 d p c k bRows N i j : PTm n}
    (hd : Γ ⊢[PRAAx] le one d)
    (hp : Γ ⊢[PRAAx] le one p)
    (hc : Γ ⊢[PRAAx] le one c)
    (hVU : Γ ⊢[PRAAx] same (rightMap V U N N N) (matScale (naturalPoint c) (matId N) N N) N N)
    (hGsa : Γ ⊢[PRAAx] same (adjoint G N N) G N N)
    (hAgram : Γ ⊢[PRAAx] same A (gram F bRows N) N N)
    (hAG : Γ ⊢[PRAAx] same (rightMap A G N N N) (matScale (naturalPoint d) (matId N) N N) N N)
    (hXcan : Γ ⊢[PRAAx] canonicalCells X N N)
    (hIso : Γ ⊢[PRAAx] same (pull (adaptedSplitForm G U p k N) X N) G0 N N)
    (hi : Γ ⊢[PRAAx] lt i N)
    (hj : Γ ⊢[PRAAx] lt j N) :
    let A' := adaptedSplitInv A V p k N
    Γ ⊢[PRAAx]
      positive (qsub (qmul (cell A' i i) (cell G0 j j))
        (qmul (naturalPoint (c * c * d)) (qmul (point (cell X i j)) (cell X i j)))) := by
  have hInv := adapted_split_neighbor_gram_inv (d := d) (k := k) hp hc hVU hGsa hAgram hAG
  have hScale : Γ ⊢[PRAAx] le one (c * c * d) := by ipra_pos with [hc, hd]
  exact coded_isometry_entry_bound_of_gram_inv hScale hXcan
    hInv.andE₁ hInv.andE₂.andE₁ hInv.andE₂.andE₂ hIso hi hj

theorem adapted_split_neighbor_det_eq (G U p k N : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hk : Γ ⊢[PRAAx] le (k + k) N) :
    Γ ⊢[PRAAx]
      scalarDet (adaptedSplitForm G U p k N) N ≐
        qmul (point (scalarDet U N)) (qmul (scalarDet G N) (scalarDet U N)) :=
  ipra_chain [scalarDet_of_same _ _ N (adaptedSplitForm_eq_pull G U p k N),
    coded_split_neighbor_det p k (pull G U N) N hp hk, scalarDet_pull G U N]

section Consequences

variable {G A F U V G0 X d p c k bRows N M i j : PTm n}
variable
  (hd : Γ ⊢[PRAAx] le one d)
  (hp : Γ ⊢[PRAAx] le one p)
  (hc : Γ ⊢[PRAAx] le one c)
  (hVU : Γ ⊢[PRAAx] same (rightMap V U N N N) (matScale (naturalPoint c) (matId N) N N) N N)
  (hGsa : Γ ⊢[PRAAx] same (adjoint G N N) G N N)
  (hAgram : Γ ⊢[PRAAx] same A (gram F bRows N) N N)
  (hAG : Γ ⊢[PRAAx] same (rightMap A G N N N) (matScale (naturalPoint d) (matId N) N N) N N)

include hd hp hc hVU hGsa hAgram hAG

theorem adapted_split_neighbor_definite
    (hXcan : Γ ⊢[PRAAx] canonicalCells X N M)
    (hi : Γ ⊢[PRAAx] lt i N)
    (hj : Γ ⊢[PRAAx] lt j M)
    (hZero : Γ ⊢[PRAAx]
      cell (rightMap (adjoint X N M) (rightMap (adaptedSplitForm G U p k N) X N N M) M N M) j j ≐ qzero) :
    Γ ⊢[PRAAx] cell X i j ≐ qzero := by
  have hInv := adapted_split_neighbor_gram_inv (d := d) (k := k) hp hc hVU hGsa hAgram hAG
  have hScale : Γ ⊢[PRAAx] le one (c * c * d) := by ipra_pos with [hc, hd]
  exact coded_gram_inv_definite hScale hXcan hInv.andE₁ hInv.andE₂.andE₁ hInv.andE₂.andE₂ hi hj hZero

theorem adapted_split_neighbor_det_nonzero :
    Γ ⊢[PRAAx] neg (scalarDet (adaptedSplitForm G U p k N) N ≐ qzero) := by
  have hInv := adapted_split_neighbor_gram_inv (d := d) (k := k) hp hc hVU hGsa hAgram hAG
  have hScale : Γ ⊢[PRAAx] le one (c * c * d) := by ipra_pos with [hc, hd]
  exact coded_det_nonzero_of_scaled_inv hScale hInv.andE₂.andE₂

theorem adapted_split_neighbor_automorphism_det_norm_one
    (hAuto : Γ ⊢[PRAAx] same (pull (adaptedSplitForm G U p k N) X N) (adaptedSplitForm G U p k N) N N) :
    Γ ⊢[PRAAx] qmul (point (scalarDet X N)) (scalarDet X N) ≐ qone := by
  have hInv := adapted_split_neighbor_gram_inv (d := d) (k := k) hp hc hVU hGsa hAgram hAG
  have hScale : Γ ⊢[PRAAx] le one (c * c * d) := by ipra_pos with [hc, hd]
  exact coded_automorphism_det_norm_one_of_scaled_inv hScale hInv.andE₂.andE₂ hAuto

theorem adapted_split_neighbor_isometry_two_sided_inverse
    (hXcan : Γ ⊢[PRAAx] canonicalCells X N N)
    (hIso : Γ ⊢[PRAAx] same (pull G0 X N) (adaptedSplitForm G U p k N) N N) :
    let A' := adaptedSplitInv A V p k N
    let X_L := matScale (ofGaussian oneCode (c * c * d))
      (rightMap (rightMap A' (adjoint X N N) N N N) G0 N N N) N N
    Γ ⊢[PRAAx] same (rightMap X_L X N N N) (matId N) N N ⋏ same (rightMap X X_L N N N) (matId N) N N := by
  have hInv := adapted_split_neighbor_gram_inv (d := d) (k := k) hp hc hVU hGsa hAgram hAG
  have hScale : Γ ⊢[PRAAx] le one (c * c * d) := by ipra_pos with [hc, hd]
  exact coded_isometry_two_sided_inverse hScale hXcan hIso hInv.andE₂.andE₂

theorem adapted_split_neighbor_isometry_reverse
    (hG0can : Γ ⊢[PRAAx] canonicalCells G0 N N)
    (hXcan : Γ ⊢[PRAAx] canonicalCells X N N)
    (hIso : Γ ⊢[PRAAx] same (pull G0 X N) (adaptedSplitForm G U p k N) N N) :
    let A' := adaptedSplitInv A V p k N
    let X_L := matScale (ofGaussian oneCode (c * c * d))
      (rightMap (rightMap A' (adjoint X N N) N N N) G0 N N N) N N
    Γ ⊢[PRAAx] same (pull (adaptedSplitForm G U p k N) X_L N) G0 N N := by
  have hInv := adapted_split_neighbor_gram_inv (d := d) (k := k) hp hc hVU hGsa hAgram hAG
  have hScale : Γ ⊢[PRAAx] le one (c * c * d) := by ipra_pos with [hc, hd]
  exact coded_isometry_reverse hScale hG0can hXcan hIso hInv.andE₂.andE₂

end Consequences

private theorem detDisc_of_scalarDet_eq_naturalPoint {A m N : PTm n}
    (h : Γ ⊢[PRAAx] scalarDet A N ≐ naturalPoint m) :
    Γ ⊢[PRAAx] detDisc A N ≐ m := by
  change Γ ⊢[PRAAx] natVal (scalarDet A N) ≐ m
  ipra_rw [h] using [GaussianIntegerCell.subst_natVal]
  exact natVal_naturalPoint m

theorem adapted_split_neighbor_detDisc_eq {G U p k N : PTm n}
    (hp : Γ ⊢[PRAAx] le one p)
    (hk : Γ ⊢[PRAAx] le (k + k) N)
    (hGint : Γ ⊢[PRAAx] integerCells G N)
    (hUint : Γ ⊢[PRAAx] integerCells U N)
    (hGpos : Γ ⊢[PRAAx] positive (scalarDet G N)) :
    let uAbs := zabs (numeratorOf (fstT (scalarDet U N)))
    Γ ⊢[PRAAx]
      scalarDet (adaptedSplitForm G U p k N) N ≐ naturalPoint (uAbs * uAbs * detDisc G N) ⋏
      detDisc (adaptedSplitForm G U p k N) N ≐ uAbs * uAbs * detDisc G N := by
  intro uAbs
  let u := scalarDet U N
  have hUintDet := isIntCell_scalarDet hUint
  have hGdetNat : Γ ⊢[PRAAx] scalarDet G N ≐ naturalPoint (detDisc G N) :=
    intCell_eq_naturalPoint_of_positive (isIntCell_scalarDet hGint) hGpos
  have hDetNat : Γ ⊢[PRAAx]
      scalarDet (adaptedSplitForm G U p k N) N ≐ naturalPoint (uAbs * uAbs * detDisc G N) :=
    ipra_chain [adapted_split_neighbor_det_eq G U p k N hp hk,
      qmul_congr (isIntCell_point hUintDet) (qmul_congr hGdetNat (.eqRefl u)),
      (by ipra_gauss_eq : Γ ⊢[PRAAx] qmul u (qmul (naturalPoint (detDisc G N)) u) ≐
        qmul (qmul u u) (naturalPoint (detDisc G N))),
      qmul_congr (isIntCell_sq hUintDet) (.eqRefl _), natural_point_mul _ _]
  exact .andI hDetNat (detDisc_of_scalarDet_eq_naturalPoint hDetNat)

theorem adapted_split_neighbor_discriminant_coprime {G U V p c k N r : PTm n}
    (hp : Γ ⊢[PRAAx] le one p)
    (hk : Γ ⊢[PRAAx] le (k + k) N)
    (hr : Γ ⊢[PRAAx] prime r)
    (hGint : Γ ⊢[PRAAx] integerCells G N)
    (hUint : Γ ⊢[PRAAx] integerCells U N)
    (hVint : Γ ⊢[PRAAx] integerCells V N)
    (hVU : Γ ⊢[PRAAx] same (rightMap V U N N N) (matScale (naturalPoint c) (matId N) N N) N N)
    (hGpos : Γ ⊢[PRAAx] positive (scalarDet G N))
    (hCopG : Γ ⊢[PRAAx] neg (rem (detDisc G N) r ≐ zero))
    (hCopC : Γ ⊢[PRAAx] neg (rem c r ≐ zero)) :
    Γ ⊢[PRAAx] neg (rem (detDisc (adaptedSplitForm G U p k N) N) r ≐ zero) := by
  let uAbs := zabs (numeratorOf (fstT (scalarDet U N)))
  let vAbs := zabs (numeratorOf (fstT (scalarDet V N)))
  have hDetDisc := adapted_split_neighbor_detDisc_eq (p := p) (k := k) hp hk hGint hUint hGpos
  have hAbsProd : Γ ⊢[PRAAx] vAbs * uAbs ≐ pw c N :=
    isIntCell_mul_eq_naturalPoint (isIntCell_scalarDet hVint) (isIntCell_scalarDet hUint)
      (scalarDet_of_scaled_inv hVU)
  have hNoDvdU : Γ ⊢[PRAAx] neg (dvd r uAbs) := by
    refine .impI ?_
    have hrPos := Common.pos_of_two_le hr.andE₁
    have hDvdPw : (dvd r uAbs :: Γ) ⊢[PRAAx] dvd r (pw c N) :=
      dvd_congr ((mul_comm uAbs vAbs).eqTrans hAbsProd.wk) (dvd_mul' hrPos.wk vAbs Prf.hyp0)
    exact .impE hCopC.wk (prime_dvd_pw_local hr.wk hDvdPw)
  refine .impI ?_
  have hDvdProd : _ ⊢[PRAAx] dvd r (uAbs * uAbs * detDisc G N) :=
    dvd_congr hDetDisc.andE₂.wk Prf.hyp0
  refine .orE (euclid_lemma_at hr.wk hDvdProd) ?_ (.impE hCopG.wk.wk Prf.hyp0)
  exact .orE (euclid_lemma_at hr.wk.wk Prf.hyp0)
    (.impE hNoDvdU.wk.wk.wk Prf.hyp0) (.impE hNoDvdU.wk.wk.wk Prf.hyp0)

end AdaptedSplitNeighborAlgebra

/-! ## Explicit Adapted Diagonal Caps and Integer Search Boxes -/

section AdaptedSplitNeighborBoxes

theorem adaptedSplitInv_eq_pull_Sinv (A V p k N : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx]
      same (adaptedSplitInv A V p k N)
        (pull (pull A (adjoint V N N) N)
          (diagSplit (ofGaussian oneCode p) (naturalPoint p) qone k N) N) N N := by
  let Sinv := diagSplit (ofGaussian oneCode p) (naturalPoint p) qone k N
  have hAdj : Γ ⊢[PRAAx]
      same (adjoint (adaptedSplitBasisInv V p k N) N N) (rightMap (adjoint V N N) Sinv N N N) N N :=
    chain (reverse_product Sinv V N N N)
      (pre (adjoint V N N) N (diagSplit_self_adjoint (point_ofGaussian_oneCode hp) (point_naturalPoint p) point_one k N))
  exact chain (pull_congr (same_refl A N N) hAdj) (compose A (adjoint V N N) Sinv N)

theorem adapted_split_form_diag_cap {G U B_H p k N j : PTm n}
    (hp : Γ ⊢[PRAAx] le one p)
    (hj : Γ ⊢[PRAAx] lt j N)
    (hDiagEq : Γ ⊢[PRAAx] cell (pull G U N) j j ≐ naturalPoint (natVal (cell (pull G U N) j j)))
    (hDiagLe : Γ ⊢[PRAAx] le (natVal (cell (pull G U N) j j)) B_H) :
    let G' := adaptedSplitForm G U p k N
    Γ ⊢[PRAAx]
      positive (qsub (naturalPoint (p * p * B_H)) (cell G' j j)) ⋏
      canonical (cell G' j j) ⋏
      positive (cell G' j j) := by
  intro G'
  have hS := split_neighbor_diag_upper_S (G := pull G U N) (B := B_H) (k := k) hp hj hDiagEq hDiagLe
  have hCell := read (adaptedSplitForm_eq_pull G U p k N) hj hj
  dsimp only [G']
  ipra_rw [hCell] using [subst_positive, subst_qsub, subst_canonical]
  exact hS

theorem adapted_split_inv_diag_cap {A V B_AU p k N i : PTm n}
    (hp : Γ ⊢[PRAAx] le one p)
    (hi : Γ ⊢[PRAAx] lt i N)
    (hDiagEq : Γ ⊢[PRAAx]
      cell (pull A (adjoint V N N) N) i i ≐ naturalPoint (natVal (cell (pull A (adjoint V N N) N) i i)))
    (hDiagLe : Γ ⊢[PRAAx] le (natVal (cell (pull A (adjoint V N N) N) i i)) B_AU) :
    let A' := adaptedSplitInv A V p k N
    Γ ⊢[PRAAx]
      positive (qsub (naturalPoint (p * p * B_AU)) (cell A' i i)) ⋏
      canonical (cell A' i i) ⋏
      positive (cell A' i i) := by
  intro A'
  have hS := split_neighbor_diag_upper_Sinv (G := pull A (adjoint V N N) N) (B := B_AU)
    (k := k) hp hi hDiagEq hDiagLe
  have hCell := read (adaptedSplitInv_eq_pull_Sinv A V p k N hp) hi hi
  dsimp only [A']
  ipra_rw [hCell] using [subst_positive, subst_qsub, subst_canonical]
  exact hS

theorem base_to_adapted_integer_box {G A F U X B_A B_H d p k bRows N i j : PTm n}
    (hd : Γ ⊢[PRAAx] le one d)
    (hp : Γ ⊢[PRAAx] le one p)
    (hXcan : Γ ⊢[PRAAx] canonicalCells X N N)
    (hIntX : Γ ⊢[PRAAx] isIntCell (cell X i j))
    (hGsa : Γ ⊢[PRAAx] same (adjoint G N N) G N N)
    (hAgram : Γ ⊢[PRAAx] same A (gram F bRows N) N N)
    (hAG : Γ ⊢[PRAAx] same (rightMap A G N N N) (matScale (naturalPoint d) (matId N) N N) N N)
    (hIso : Γ ⊢[PRAAx] same (pull G X N) (adaptedSplitForm G U p k N) N N)
    (hi : Γ ⊢[PRAAx] lt i N)
    (hj : Γ ⊢[PRAAx] lt j N)
    (hPa : Γ ⊢[PRAAx] positive (cell A i i))
    (hCapA : Γ ⊢[PRAAx] positive (qsub (naturalPoint B_A) (cell A i i)))
    (hDiagH : Γ ⊢[PRAAx] cell (pull G U N) j j ≐ naturalPoint (natVal (cell (pull G U N) j j)))
    (hCapH : Γ ⊢[PRAAx] le (natVal (cell (pull G U N) j j)) B_H) :
    Γ ⊢[PRAAx]
      le (d * (zabs (numeratorOf (fstT (cell X i j))) * zabs (numeratorOf (fstT (cell X i j)))))
        (B_A * (p * p * B_H)) := by
  have hBound := coded_isometry_entry_bound_of_gram_inv hd hXcan hGsa hAgram hAG hIso hi hj
  have hCapG' := adapted_split_form_diag_cap (k := k) hp hj hDiagH hCapH
  exact int_box_of_diag_caps hIntX hPa hCapA hCapG'.andE₁ hBound

theorem adapted_to_base_integer_box {G A F U V X B_AU B_G d p c k bRows N i j : PTm n}
    (hd : Γ ⊢[PRAAx] le one d)
    (hp : Γ ⊢[PRAAx] le one p)
    (hc : Γ ⊢[PRAAx] le one c)
    (hVU : Γ ⊢[PRAAx] same (rightMap V U N N N) (matScale (naturalPoint c) (matId N) N N) N N)
    (hGsa : Γ ⊢[PRAAx] same (adjoint G N N) G N N)
    (hAgram : Γ ⊢[PRAAx] same A (gram F bRows N) N N)
    (hAG : Γ ⊢[PRAAx] same (rightMap A G N N N) (matScale (naturalPoint d) (matId N) N N) N N)
    (hXcan : Γ ⊢[PRAAx] canonicalCells X N N)
    (hIntX : Γ ⊢[PRAAx] isIntCell (cell X i j))
    (hIso : Γ ⊢[PRAAx] same (pull (adaptedSplitForm G U p k N) X N) G N N)
    (hi : Γ ⊢[PRAAx] lt i N)
    (hj : Γ ⊢[PRAAx] lt j N)
    (hDiagAU : Γ ⊢[PRAAx]
      cell (pull A (adjoint V N N) N) i i ≐ naturalPoint (natVal (cell (pull A (adjoint V N N) N) i i)))
    (hCapAU : Γ ⊢[PRAAx] le (natVal (cell (pull A (adjoint V N N) N) i i)) B_AU)
    (hCapG : Γ ⊢[PRAAx] positive (qsub (naturalPoint B_G) (cell G j j))) :
    Γ ⊢[PRAAx]
      le (c * c * d * (zabs (numeratorOf (fstT (cell X i j))) * zabs (numeratorOf (fstT (cell X i j)))))
        ((p * p * B_AU) * B_G) := by
  have hBound := adapted_split_neighbor_isometry_bound hd hp hc hVU hGsa hAgram hAG hXcan hIso hi hj
  have hCapA' := adapted_split_inv_diag_cap (k := k) hp hi hDiagAU hCapAU
  exact int_box_of_diag_caps hIntX hCapA'.andE₂.andE₂ hCapA'.andE₁ hCapG hBound

theorem adapted_automorphism_integer_box {G A F U V X B_AU B_H d p c k bRows N i j : PTm n}
    (hd : Γ ⊢[PRAAx] le one d)
    (hp : Γ ⊢[PRAAx] le one p)
    (hc : Γ ⊢[PRAAx] le one c)
    (hVU : Γ ⊢[PRAAx] same (rightMap V U N N N) (matScale (naturalPoint c) (matId N) N N) N N)
    (hGsa : Γ ⊢[PRAAx] same (adjoint G N N) G N N)
    (hAgram : Γ ⊢[PRAAx] same A (gram F bRows N) N N)
    (hAG : Γ ⊢[PRAAx] same (rightMap A G N N N) (matScale (naturalPoint d) (matId N) N N) N N)
    (hXcan : Γ ⊢[PRAAx] canonicalCells X N N)
    (hIntX : Γ ⊢[PRAAx] isIntCell (cell X i j))
    (hAuto : Γ ⊢[PRAAx] same (pull (adaptedSplitForm G U p k N) X N) (adaptedSplitForm G U p k N) N N)
    (hi : Γ ⊢[PRAAx] lt i N)
    (hj : Γ ⊢[PRAAx] lt j N)
    (hDiagAU : Γ ⊢[PRAAx]
      cell (pull A (adjoint V N N) N) i i ≐ naturalPoint (natVal (cell (pull A (adjoint V N N) N) i i)))
    (hCapAU : Γ ⊢[PRAAx] le (natVal (cell (pull A (adjoint V N N) N) i i)) B_AU)
    (hDiagH : Γ ⊢[PRAAx] cell (pull G U N) j j ≐ naturalPoint (natVal (cell (pull G U N) j j)))
    (hCapH : Γ ⊢[PRAAx] le (natVal (cell (pull G U N) j j)) B_H) :
    Γ ⊢[PRAAx]
      le (c * c * d * (zabs (numeratorOf (fstT (cell X i j))) * zabs (numeratorOf (fstT (cell X i j)))))
        ((p * p * B_AU) * (p * p * B_H)) := by
  have hBound := adapted_split_neighbor_isometry_bound hd hp hc hVU hGsa hAgram hAG hXcan hAuto hi hj
  have hCapA' := adapted_split_inv_diag_cap (k := k) hp hi hDiagAU hCapAU
  have hCapG' := adapted_split_form_diag_cap (k := k) hp hj hDiagH hCapH
  exact int_box_of_diag_caps hIntX hCapA'.andE₂.andE₂ hCapA'.andE₁ hCapG'.andE₁ hBound

end AdaptedSplitNeighborBoxes

#print axioms isIntCell_of_mul_pow_isIntCell_and_qIntegral
#print axioms adapted_split_neighbor_integerCells
#print axioms adaptedSplitBasis_inv_mul
#print axioms adaptedSplitBasis_mul_inv
#print axioms adapted_split_neighbor_gram_inv
#print axioms adapted_split_neighbor_det_eq
#print axioms adapted_split_neighbor_automorphism_det_norm_one
#print axioms adapted_split_neighbor_discriminant_coprime
#print axioms adapted_automorphism_integer_box

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedAdaptedNeighbor
