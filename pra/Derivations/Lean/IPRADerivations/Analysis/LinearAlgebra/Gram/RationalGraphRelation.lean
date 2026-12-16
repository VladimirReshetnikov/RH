import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGraphChange

/-! # Relative changes between two coordinate frames

A solution of K U = V transports all four coordinate maps from the
frame K to the frame V. Only K needs to be invertible to compute U. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates

open_ipra
open RationalMatrixAlgebra
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_right)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {K U V d : PTm n}

def compose (x : Coordinates n) (K p h d r : PTm n) : Coordinates n :=
  ⟨matMul x.pos K p d d, matMul x.negPart K h d d,
    matMul x.constraint K r d d, matMul x.dual K r d d⟩

theorem change_compose (x : Coordinates n) (K p h d r : PTm n) :
    Γ ⊢[PRAAx] x.change (x.compose K p h d r) K p h d r :=
  .andI (matEq_refl _ p d) (.andI (matEq_refl _ h d) (.andI (matEq_refl _ r d) (matEq_refl _ r d)))

theorem compose_change (x : Coordinates n) (p h r : PTm n)
    (eq : Γ ⊢[PRAAx] matEq (matMul K U d d d) V d d) :
    Γ ⊢[PRAAx] (x.compose K p h d r).change (x.compose V p h d r) U p h d r := by
  have move (A m : PTm n) :
      Γ ⊢[PRAAx] matEq (matMul (matMul A K m d d) U m d d) (matMul A V m d d) m d :=
    matEq_trans (matMul_assoc A K U m d d d) (matMul_congr_right A m d d eq)
  exact .andI (move x.pos p) (.andI (move x.negPart h) (.andI (move x.constraint r) (move x.dual r)))

theorem relative_change (x : Coordinates n) (V p h r : PTm n)
    (nz : Γ ⊢[PRAAx] nonzero (determinant K d)) :
    Γ ⊢[PRAAx] (x.compose K p h d r).change (x.compose V p h d r)
      (matMul (ratInv K d) V d d d) p h d r :=
  x.compose_change p h r (matEq_trans (matEq_symm (matMul_assoc K (ratInv K d) V d d d d))
    (matEq_trans (matMul_congr_left V d d d (ratInv_mul_right K d nz)) (matMul_id_left V d d)))

#print axioms change_compose
#print axioms compose_change
#print axioms relative_change

end LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates
