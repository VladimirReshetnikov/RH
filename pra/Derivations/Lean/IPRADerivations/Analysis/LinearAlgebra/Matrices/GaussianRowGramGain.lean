import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRowGramGain
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianUnitaryGain

/-! # Gaussian squared operator bounds from the row Gram matrix

Realification commutes with both factors in AA*. Equal row Gram
matrices therefore transfer the bound without an explicit unitary
change of coordinates or an assumption on the input dimensions. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.GaussianMatrixEnergy

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadOrthogonalProjector (adjoint)
open GaussianRationalRightMapRank (rightMap)
open GaussianRationalRowIndependence (transpose)
open RationalArgmin (rationalLE)
open RationalGaussianEmbedding (scalarZero)
open RationalGramPullback (metricGram_congr_matEq)
open RationalLoewnerAndFischer (loewnerLe_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixTranspose (transpose_transpose)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B m k s R : PTm n}

theorem squaredGain_adjoint (hr : Γ ⊢[PRAAx] rationalLE scalarZero R)
    (h : Γ ⊢[PRAAx] squaredGain A m k R) :
    Γ ⊢[PRAAx] squaredGain (adjoint A m k) k m R :=
  loewnerLe_congr_matEq (metricGram_congr_matEq (matEq_refl _ _ _) (transpose_realified A m k))
    (matEq_refl _ _ _) (RationalOperator.squaredGain_transpose hr h)

theorem squaredGain_of_adjoint (hr : Γ ⊢[PRAAx] rationalLE scalarZero R)
    (h : Γ ⊢[PRAAx] squaredGain (adjoint A m k) k m R) :
    Γ ⊢[PRAAx] squaredGain A m k R := by
  have ht := loewnerLe_congr_matEq (metricGram_congr_matEq (matEq_refl _ _ _)
    (matEq_symm (transpose_realified A m k))) (matEq_refl _ _ _) h
  exact loewnerLe_congr_matEq (metricGram_congr_matEq (matEq_refl _ _ _) (transpose_transpose _ _ _))
    (matEq_refl _ _ _) (RationalOperator.squaredGain_transpose hr ht)

theorem realified_row_gram (A m k : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (realified A m k) (transpose (realified A m k) (m*two) (k*two))
      (m*two) (k*two) (m*two)) (realified (rightMap A (adjoint A m k) m k m) m m) (m*two) (m*two) :=
  matEq_trans (matMul_congr_right _ _ _ _ (transpose_realified A m k)) (realified_product _ _ _ _ _)

theorem squaredGain_of_row_gram (hr : Γ ⊢[PRAAx] rationalLE scalarZero R)
    (e : Γ ⊢[PRAAx] rightMap A (adjoint A m k) m k m ≐ rightMap B (adjoint B m s) m s m)
    (h : Γ ⊢[PRAAx] squaredGain B m s R) : Γ ⊢[PRAAx] squaredGain A m k R := by
  refine RationalOperator.squaredGain_of_row_gram hr ?_ h
  refine matEq_trans (realified_row_gram A m k) ?_
  ipra_rw [e] using [subst_matEq,subst_realified]
  exact matEq_symm (realified_row_gram B m s)

#print axioms squaredGain_adjoint
#print axioms squaredGain_of_adjoint
#print axioms realified_row_gram
#print axioms squaredGain_of_row_gram

end LeanProofs.IPRA.Analysis.GaussianMatrixEnergy
