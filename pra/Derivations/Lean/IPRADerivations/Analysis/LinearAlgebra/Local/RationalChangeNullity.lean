import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralSplitting
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRightRank

/-! # Identifying the width of an integral kernel after a change of columns -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalIntegralSplitting

open_ipra
open RationalIndependentColumns (selectedRank rank_nullity)
open RationalIntegralProjection (rank rank_metric rank_change)
open RationalMatrixAlgebra (matMul)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem rank_change_left (G F W b m : PTm n)
    (sg : Γ ⊢[PRAAx] symmetric G b) (pg : Γ ⊢[PRAAx] positivePivots G b)
    (nz : Γ ⊢[PRAAx] nonzero (determinant W m)) :
    Γ ⊢[PRAAx] selectedRank G F b m ≐ rank (matMul F W b m m) b m :=
  (rank_metric G F b m sg pg).eqTrans (rank_change F W b m nz).eqSymm

theorem change_nullity (G F W b m : PTm n)
    (sg : Γ ⊢[PRAAx] symmetric G b) (pg : Γ ⊢[PRAAx] positivePivots G b)
    (nz : Γ ⊢[PRAAx] nonzero (determinant W m)) :
    Γ ⊢[PRAAx] RationalIndependentColumns.nullity G F b m ≐ nullity (matMul F W b m m) b m := by
  have rankEq := rank_change_left G F W b m sg pg nz
  have width := (construct (Γ := Γ) (matMul F W b m m) b m).andE₁
  have dims := (rank_nullity F m sg pg).eqTrans (congrAdd rankEq (.eqRefl _))
  exact add_right_cancel ((add_comm _ _).eqTrans (dims.eqSymm.eqTrans width))

#print axioms rank_change_left
#print axioms change_nullity

end LeanProofs.IPRA.Analysis.RationalIntegralSplitting
