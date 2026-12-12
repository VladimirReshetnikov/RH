import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborCramerClearing
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarDeterminantColumnScaling

/-! The determinant of a trace form whose entries have been
multiplied by p² obtains the factor p^N · p^N, also for N = 0. -/

set_option autoImplicit false
set_option maxHeartbeats 125000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborDeterminantScaling

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalFiniteProduct (qprod subst_qprod product_zero product_succ)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianScalarDeterminant (scalarDet)
open GaussianScalarDeterminantColumnScaling (determinant_scale_columns)
open SourceCoefficientReductionSignedScalar (signed signed_mul signed_congr signed_one subst_signed)
open SpreadNeighborTraceScale (scaled subst_scaled entry)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X S N p D : PTm n}

theorem natural_mul (a b : PTm n) :
    Γ ⊢[PRAAx] qmul (signed a zero) (signed b zero) ≐ signed (a*b) zero :=
  (signed_mul _ _ _ _).eqTrans (signed_congr (by ipra_ring))

theorem constant (D N : PTm n) :
    Γ ⊢[PRAAx] qprod (var 1) N (signed D zero) ≐ signed (pw D N) zero := by
  ipra_induct N using [subst_qprod,subst_signed]
  · ipra_rw [product_zero,pw_zero] using [subst_signed]
    exact signed_one.eqSymm
  · ipra_step [ih] using [subst_qprod,subst_signed]
    ipra_rw [product_succ,pw_succ] using [subst_signed]
    exact (qmul_congr ih (.eqRefl _)).eqTrans (natural_mul _ _)

theorem determinant (h : Γ ⊢[PRAAx] scaled X S (signed D zero) N) :
    Γ ⊢[PRAAx] scalarDet X N ≐ qmul (signed (pw D N) zero) (scalarDet S N) := by
  refine (determinant_scale_columns (var 1) S X N (signed D zero) ?_).eqTrans
    (qmul_congr (constant _ _) (.eqRefl _))
  ipra_enter [hi,hj] with [h] using [subst_scaled,subst_signed,subst_qmul,subst_cell]
  exact entry h hi hj

theorem square (h : Γ ⊢[PRAAx] scaled X S (signed (p*p) zero) N) :
    Γ ⊢[PRAAx] scalarDet X N ≐
      qmul (signed (pw p N * pw p N) zero) (scalarDet S N) :=
  (determinant h).eqTrans (qmul_congr
    (SourceCoefficientReductionSignedScalar.signed_congr_parts (pw_mul_bases _ _ _) (.eqRefl _))
    (.eqRefl _))

#print axioms square

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborDeterminantScaling
