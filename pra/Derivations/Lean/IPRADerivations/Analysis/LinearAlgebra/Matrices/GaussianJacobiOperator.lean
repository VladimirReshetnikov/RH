import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianJacobiGram
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRowGramGain

/-! # Invariance of squared operator bounds under the Jacobi iteration -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.GaussianJacobi

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadOrthogonalProjector (adjoint subst_adjoint)
open LeanProofs.IPRA.Foundations.Table (sameCells sameList)
open GaussianMatrixEnergy (squaredGain squaredGain_of_row_gram)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRightMapCode (right_map_ext)
open RationalArgmin (rationalLE)
open RationalGaussianEmbedding (scalarZero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {T m k Q R : PTm n}

theorem representative_row_gram_code (T m k : PTm n) (hq : Γ ⊢[PRAAx] le one Q) :
    let U := representative T m k Q
    Γ ⊢[PRAAx] rightMap U (adjoint U m k) m k m ≐ rightMap T (adjoint T m k) m k m := by
  dsimp only
  apply right_map_ext
  unfold sameCells sameList
  ipra_enter [hr,ht] with [hq] using [subst_rightMap,subst_adjoint,subst_representative]
  exact representative_row_gram _ _ hq hr ht

theorem squaredGain_representative (hq : Γ ⊢[PRAAx] le one Q)
    (hr : Γ ⊢[PRAAx] rationalLE scalarZero R) (h : Γ ⊢[PRAAx] squaredGain T m k R) :
    Γ ⊢[PRAAx] squaredGain (representative T m k Q) m k R :=
  squaredGain_of_row_gram hr (representative_row_gram_code T m k hq) h

theorem squaredGain_of_representative (hq : Γ ⊢[PRAAx] le one Q)
    (hr : Γ ⊢[PRAAx] rationalLE scalarZero R)
    (h : Γ ⊢[PRAAx] squaredGain (representative T m k Q) m k R) : Γ ⊢[PRAAx] squaredGain T m k R :=
  squaredGain_of_row_gram hr (representative_row_gram_code T m k hq).eqSymm h

#print axioms representative_row_gram_code
#print axioms squaredGain_representative
#print axioms squaredGain_of_representative

end LeanProofs.IPRA.Analysis.GaussianJacobi
