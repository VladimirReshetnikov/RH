import IPRADerivations.Analysis.LinearAlgebra.Gram.Frobenius.GaussianIsometryPairing
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianIsometryLift

/-! # Lifting identities from a compression

If compression by an isometry sends X to Y and the Gram matrix
of X to that of Y, the range of the isometry is invariant under X.
The proof also works when the matrices are singular. -/

set_option autoImplicit false
set_option maxHeartbeats 540000

namespace LeanProofs.IPRA.Analysis.GaussianIsometryLift

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianRationalRightMapRank (rightMap)
open SpreadCodedMatrixAlgebra (matId rightMap_canonical)
open SpreadIsometryPairing (absorb_left)
open SpreadMatrixTrace (same chain flip pre post assoc right_map_code star reverse_product)
open SpreadNeighborPullAdjoint (absorb)
open SpreadOrthogonalProjector (adjoint gram)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X Y J m k : PTm n}

theorem gram_composition (X J r m k : PTm n) :
    Γ ⊢[PRAAx] same (gram (rightMap X J r m k) r k)
      (rightMap (adjoint J m k) (rightMap (gram X r m) J m m k) k m k) k k := by
  let T := adjoint J m k
  let U := adjoint X r m
  exact ipra_chain chain with flip [post (rightMap X J r m k) k (reverse_product X J r m k),
    assoc T U _ k m r k,pre T k (flip (assoc U X J m r m k))]

theorem intertwine_of_compression (iso : Γ ⊢[PRAAx] gram J m k ≐ matId k)
    (c : Γ ⊢[PRAAx] same (rightMap (adjoint J m k) (rightMap X J m m k) k m k) Y k k)
    (g : Γ ⊢[PRAAx] same (rightMap (adjoint J m k) (rightMap (gram X m m) J m m k) k m k)
      (gram Y k k) k k) :
    Γ ⊢[PRAAx] same (rightMap J Y m k k) (rightMap X J m m k) m k :=
  lift_of_equal_gram iso (right_map_code (flip (chain (gram_composition X J m m k) g))) c
    (rightMap_canonical _ _ _ _ _)

theorem adjoint_intertwine
    (h : Γ ⊢[PRAAx] same (rightMap J (adjoint Y k k) m k k)
      (rightMap (adjoint X m m) J m m k) m k) :
    Γ ⊢[PRAAx] same (rightMap (adjoint J m k) X k m m)
      (rightMap Y (adjoint J m k) k k m) k m :=
  ipra_chain chain with flip [← absorb (adjoint J m k) X k m m,
    ← reverse_product (adjoint X m m) J m m k,← star h,
    reverse_product J (adjoint Y k k) m k k,absorb_left Y (adjoint J m k) k k m]

#print axioms gram_composition
#print axioms intertwine_of_compression
#print axioms adjoint_intertwine

end LeanProofs.IPRA.Analysis.GaussianIsometryLift
