import IPRADerivations.Analysis.Integration.Gaussian.Bounds.GaussianMatrixObservation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianFixedMatrixSum

/-! # Gaussian samples preserve a common pair of fixed spaces

Only the node matrices must satisfy the transport test. Their
weights and the common grid scale can be arbitrary. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianGridMatrix

open_ipra
open GaussianFixedColumns (carries eachCarries carries_scale carries_weighted)
open GaussianMatrixEnergy (scaledBody)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F : PTm 2} {x P Q k m : PTm n}

theorem Grid.carries_weightedSample (q : Grid n) (J : PTm n) (H : PTm 2) (z : PTm n)
    (h : Γ ⊢[PRAAx] eachCarries F (q.size J) x P Q k m) :
    Γ ⊢[PRAAx] carries (q.sample (scaledBody F H) J (pairT (pairT z x) (pairT k m)) k m) P Q k m :=
  carries_scale q.factor (carries_weighted H z h)

#print axioms Grid.carries_weightedSample

end LeanProofs.IPRA.Analysis.GaussianGridMatrix
