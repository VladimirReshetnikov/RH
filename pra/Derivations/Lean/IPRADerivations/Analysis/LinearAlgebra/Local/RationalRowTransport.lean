import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSquareTest
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSquareInverse

/-! # Transport between local row lattice bases

If `F X = A G` with `A` integral at `p`, then `X` carries columns
passing the test `G` to columns passing the test `F`. In coordinates
given by square bases of the two row lattices, this says that the
matrix representing `X` is integral at `p`. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalLocalLattice

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalActionScale (integral_readout)
open RationalFullRankSolver (fullColumns leftInverse left_inverse)
open RationalIndependentColumns (right_of_equal_width)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {p F G X A b s d t : PTm n}

theorem row_basis_inverse_integral (hp : Γ ⊢[PRAAx] prime p)
    (hg : Γ ⊢[PRAAx] fullColumns G d t) :
    Γ ⊢[PRAAx] integralRect p (matMul G (leftInverse (rowBasis p G d t) t t) d t t) d t :=
  integral_of_row_basis hp hg
    (integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _)
      (right_of_equal_width (.eqRefl _) (left_inverse _ _ _ (row_basis_full hp hg)))
      (integralRect_identityMat _ _ hp))

theorem transport_columns {Y k : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] matEq (matMul F X b s t) (matMul A G b d t) b t)
    (ha : Γ ⊢[PRAAx] integralRect p A b d)
    (hy : Γ ⊢[PRAAx] integralRect p (matMul G Y d t k) d k) :
    Γ ⊢[PRAAx] integralRect p (matMul F (matMul X Y s t k) b s k) b k :=
  integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _)
    (matEq_trans (matEq_symm (matMul_assoc F X Y b s t k)) (matMul_congr_left Y b t k h))
    (integral_readout hp ha hy)

theorem row_transport (hp : Γ ⊢[PRAAx] prime p)
    (hf : Γ ⊢[PRAAx] fullColumns F b s) (hg : Γ ⊢[PRAAx] fullColumns G d t)
    (h : Γ ⊢[PRAAx] matEq (matMul F X b s t) (matMul A G b d t) b t)
    (ha : Γ ⊢[PRAAx] integralRect p A b d) :
    Γ ⊢[PRAAx] integralRect p (matMul (matMul (rowBasis p F b s) X s s t)
      (leftInverse (rowBasis p G d t) t t) s t t) s t :=
  integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _)
    (matMul_assoc _ _ _ _ _ _ _)
    (row_basis_integral hp hf (transport_columns hp h ha (row_basis_inverse_integral hp hg)))

/-- Restrict transport to the columns of U when E preserves their span.
Only the original ambient action needs a change of test matrix. -/
theorem restricted_transport {U E Y Z k : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hf : Γ ⊢[PRAAx] fullColumns (matMul Y U b k s) b s)
    (hg : Γ ⊢[PRAAx] fullColumns (matMul Z U d k s) d s)
    (act : Γ ⊢[PRAAx] matEq (matMul U X k s s) (matMul E U k k s) k s)
    (h : Γ ⊢[PRAAx] matEq (matMul Y E b k k) (matMul A Z b d k) b k)
    (ha : Γ ⊢[PRAAx] integralRect p A b d) :
    let V := rowBasis p (matMul Y U b k s) b s
    let W := rowBasis p (matMul Z U d k s) d s
    Γ ⊢[PRAAx] integralRect p (matMul (matMul V X s s s) (leftInverse W s s) s s s) s s := by
  refine row_transport hp hf hg ?_ ha
  exact matEq_trans (matMul_assoc Y U X b k s s)
    (matEq_trans (matMul_congr_right Y b k s act)
      (matEq_trans (matEq_symm (matMul_assoc Y E U b k k s))
        (matEq_trans (matMul_congr_left U b k s h) (matMul_assoc A Z U b d k s))))

#print axioms restricted_transport
#print axioms row_basis_inverse_integral
#print axioms transport_columns
#print axioms row_transport

end LeanProofs.IPRA.Analysis.RationalLocalLattice
