import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.GaussianConstantProduct
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianNaturalMultiples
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
open GaussianRationalFiniteProduct (qprod product_index_congr)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianScalarDeterminant (scalarDet)
open GaussianScalarDeterminantColumnScaling (determinant_scale_columns)
open SourceCoefficientReductionSignedScalar (signed subst_signed)
open SpreadNeighborTraceScale (scaled subst_scaled entry)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X S N p D : PTm n}

theorem natural_mul (a b : PTm n) :
    Γ ⊢[PRAAx] qmul (signed a zero) (signed b zero) ≐ signed (a*b) zero :=
  GaussianNaturalMultiples.signed_prod a b

theorem constant (D N : PTm n) :
    Γ ⊢[PRAAx] qprod (var 1) N (signed D zero) ≐ signed (pw D N) zero :=
  (product_index_congr (var 1) (.eqRefl N) (GaussianNaturalMultiples.signed_natural D)).eqTrans
    ((GaussianConstantProduct.natural_product D N).eqTrans
      (GaussianNaturalMultiples.signed_natural _).eqSymm)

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
