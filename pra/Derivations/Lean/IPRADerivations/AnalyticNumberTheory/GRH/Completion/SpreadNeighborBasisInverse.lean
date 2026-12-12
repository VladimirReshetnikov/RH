import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGeneratedDimension

/-! Compute the inverse of a scaled basis without a second basis
certificate. A chain has determinant one, so its adjugate is a
left inverse. The reciprocal removes the extra positive multiplier
from the basis of the stored prime-square trace form. -/

set_option autoImplicit false
set_option maxHeartbeats 150000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborBasisVolume

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalRightInverseRank (identityCells subst_identityCells)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalFiberVandermonde (delta_canonical subst_delta)
open GaussianRationalFiniteProduct (raw_one_left)
open GaussianRationalSyntheticDivision (qmul_congr qone)
open GaussianScalarDeterminant (scalarDet subst_scalarDet)
open GaussianTranslatedNonconstant (recode_congr recode_eq subst_recode)
open SourceCoefficientReductionSignedScalar (signed subst_signed)
open SpreadNeighborAdjugate (adjugate subst_adjugate identity)
open SpreadNeighborClearing (reciprocal)
open SpreadNeighborReciprocalScale (subst_reciprocal cell_recovered)
open SpreadNeighborDiscriminantMatrix (scale subst_scale scales scale_at diagonal diagonal_at subst_diagonal)
open SpreadNeighborTraceScale (times after entry subst_scaled)
open SpreadInducedAction (identity_of_same identity_at)
open SpreadMatrixTrace (same subst_same read)
open SpreadNeighborIdentity (normal)

variable {n : ℕ} {Γ : List (Fm PTm n)} {e N p X Y : PTm n}

def expanded (e p N : PTm n) := scale (signed p zero) (matrix e) N
def inverse (e p N : PTm n) := scale (reciprocal p) (adjugate (matrix e) N) N

ipra_subst expanded [subst_scale,subst_signed,subst_matrix]
ipra_subst inverse [subst_scale,subst_reciprocal,subst_matrix,subst_adjugate]

theorem unit (N : PTm n) : Γ ⊢[PRAAx] identityCells (diagonal qone N) N := by
  ipra_enter [hi,hj] using [subst_cell,subst_diagonal,subst_recode,subst_delta]
  have a := (diagonal_at qone hi hj).eqTrans ((raw_one_left _).eqTrans (recode_eq _ (delta_canonical _ _)))
  exact (recode_congr a).eqTrans (recode_eq _ (delta_canonical _ _))

theorem unscaled (h : Γ ⊢[PRAAx] chain e N) :
    Γ ⊢[PRAAx] identityCells (rightMap (adjugate (matrix e) N) (matrix e) N N N) N := by
  refine identity_of_same (identity _ _) ?_
  ipra_rw [partial_det h (le_refl _)] using [subst_identityCells,subst_diagonal]
  exact unit _

theorem cancel (h : Γ ⊢[PRAAx] identityCells (rightMap Y X N N N) N)
    (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] identityCells
      (rightMap (scale (reciprocal p) Y N) (scale (signed p zero) X N) N N N) N := by
  have a := after Y (scales (Γ := Γ) (signed p zero) X N)
  have b := times (scale (signed p zero) X N) (scales (Γ := Γ) (reciprocal p) Y N)
  ipra_enter [hi,hj] with [h,hp,a,b] using [subst_rightMap,subst_identityCells,subst_scale,
    subst_signed,subst_reciprocal,subst_scaled,subst_recode,subst_cell,subst_delta]
  have e := ((entry b hi hj).eqTrans (scale_at _ _ hi hj).eqSymm).eqTrans
    ((cell_recovered a hp hi hj).eqTrans (identity_at _ _ _ _ h hi hj))
  exact (recode_congr e).eqTrans (recode_eq _ (delta_canonical _ _))

theorem computed (u : Γ ⊢[PRAAx] chain e N) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] normal (inverse e p N) N ⋏
      identityCells (rightMap (inverse e p N) (expanded e p N) N N N) N :=
  .andI (SpreadNeighborRankWeights.Program.normal_of_scaled (scales _ _ _)) (cancel (unscaled u) hp)

#print axioms computed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborBasisVolume
