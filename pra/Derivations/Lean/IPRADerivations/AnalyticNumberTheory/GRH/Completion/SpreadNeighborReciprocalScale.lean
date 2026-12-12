import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborReplicatedDeterminant

/-! Remove a stored scalar from an ambient determinant. Scaling
the table back by its reciprocal recovers the original entries
up to canonical recoding, which suffices for the determinant. -/

set_option autoImplicit false
set_option maxHeartbeats 155000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborReciprocalScale

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalFiniteProduct (qprod)
open GaussianTranslatedNonconstant (recode)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalValueEquality (subst_valueEqual)
open GaussianScalarDeterminant (scalarDet scalar_det_congr)
open GaussianScalarDeterminantLastRowTransport (normalized_read_value)
open SourceCoefficientReductionSignedScalar (signed)
open SpreadNeighborClearing (reciprocal recover)
open SpreadNeighborDiscriminantMatrix (scale subst_scale scale_at scales)
open SpreadNeighborTraceScale (scaled subst_scaled entry)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X S N c i j a : PTm n}

theorem subst_reciprocal {m : ℕ} (σ : Fin n → PTm m) (d : PTm n) :
    Syn.subst σ (reciprocal d) = reciprocal (Syn.subst σ d) := by
  simp only [reciprocal,RationalGaussianEmbedding.subst_embed,
    RationalIntegerNormalization.subst_normalize,ZT.subst,ZT.ofNat,one,PTm.subst_succ,PTm.subst_zero]

theorem cell_recovered (h : Γ ⊢[PRAAx] scaled X S (signed c zero) N)
    (hc : Γ ⊢[PRAAx] le one c) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (scale (reciprocal c) X N) i j ≐ recode (cell S i j) :=
  (scale_at _ _ hi hj).eqTrans ((qmul_commutative _ _).eqTrans
    ((qmul_congr ((entry h hi hj).eqTrans (qmul_commutative _ _)) (.eqRefl _)).eqTrans
      (recover hc _)))

theorem cancel (h : Γ ⊢[PRAAx] scaled X S (signed c zero) N)
    (hc : Γ ⊢[PRAAx] le one c) (e : Γ ⊢[PRAAx] a ≐ reciprocal c) :
    Γ ⊢[PRAAx] qmul (qprod (var 1) N a) (scalarDet X N) ≐ scalarDet S N := by
  refine (SpreadNeighborBlockDeterminant.scale (scales _ _ _)).eqSymm.eqTrans ?_
  ipra_rw [e] using [subst_scale,GaussianScalarDeterminant.subst_scalarDet]
  apply scalar_det_congr
  ipra_enter [hi,hj] with [h,hc] using [subst_scaled,subst_scale,subst_reciprocal,subst_valueEqual,
    subst_cell,SourceCoefficientReductionSignedScalar.subst_signed]
  exact normalized_read_value (cell_recovered h hc hi hj)

#print axioms cancel

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborReciprocalScale
