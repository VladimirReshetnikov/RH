import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborAdjugateDual

/-! A single discriminant cap can be used at every rank. Scale
the adjugate by an integral factor which may vary with the class
and rank. The factor is signed so that both orientations work. -/

set_option autoImplicit false
set_option maxHeartbeats 155000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborAdjugate

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianScalarDeterminant (scalarDet subst_scalarDet)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open SourceCoefficientReductionSignedScalar (signed subst_signed)
open SpreadOrthogonalProjector (adjoint)
open SpreadNeighborIntegral (integral)
open SpreadNeighborDiscriminantDual (dual)
open SpreadNeighborDiscriminantMatrix (scale subst_scale scales integral_scaled adjoint_scales
  diagonal subst_diagonal diagonal_at)
open SpreadNeighborTraceScale (scaled subst_scaled times entry)
open SpreadMatrixTrace (same subst_same post chain)

variable {n : ℕ} {Γ : List (Fm PTm n)} {S N Δ R M a b : PTm n}

def factor (m : PTm n) := signed (fstT m) (sndT m)

def cleared (S N m : PTm n) := scale (factor m) (traceDual S N) N

ipra_subst factor [subst_signed]
ipra_subst cleared [subst_scale,subst_factor,subst_traceDual]

theorem left (S N : PTm n) :
    Γ ⊢[PRAAx] same (rightMap (adjoint (traceDual S N) N N) S N N N)
      (diagonal (scalarDet S N) N) N N :=
  chain (post S N (SpreadNeighborIdentity.double (canonical_entries S N))) (identity S N)

theorem scaled_result {X : PTm n} (h : Γ ⊢[PRAAx] scaled X M a N)
    (s : Γ ⊢[PRAAx] same M (diagonal b N) N N) (d : Γ ⊢[PRAAx] qmul a b ≐ signed Δ zero) :
    Γ ⊢[PRAAx] same X (diagonal (signed Δ zero) N) N N := by
  ipra_enter [hi,hj] with [h,s,d] using [subst_scaled,subst_same,subst_diagonal,subst_cell,
    subst_signed,subst_qmul]
  refine (entry h hi hj).eqTrans ((qmul_congr (.eqRefl _) ((SpreadMatrixTrace.read s hi hj).eqTrans
    (diagonal_at _ hi hj))).eqTrans ?_)
  exact (qmul_associative _ _ _).eqSymm.eqTrans ((qmul_congr d (.eqRefl _)).eqTrans
    (diagonal_at _ hi hj).eqSymm)

theorem multiple {m : PTm n} (h : Γ ⊢[PRAAx] integral S N)
    (d : Γ ⊢[PRAAx] qmul (factor m) (scalarDet S N) ≐ signed Δ zero) :
    Γ ⊢[PRAAx] dual (cleared S N m) S Δ N := by
  refine .andI (integral_scaled (scales _ _ _) (SpreadNeighborDiscriminantScalar.integer_signed _ _)
    (integral_dual h)) ?_
  exact scaled_result (times S (adjoint_scales _ _ _ _)) (left S N) d

#print axioms multiple

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborAdjugate
