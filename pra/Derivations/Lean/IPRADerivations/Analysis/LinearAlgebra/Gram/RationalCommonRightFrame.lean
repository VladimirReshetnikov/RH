import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCancelCommonFrame

/-! # Common right multiplication of local frames

The change of frame for A X and B X is the conjugate by X of the
change for A and B. It stays integral at primes where X and its
inverse are integral, and agrees with the old change wherever X
is the identity. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 46000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalMatrixAlgebra
open RationalNonzero (nonzero_of_rationalEq)
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_right)
open RationalPrimeValuation (nonzero nonzero_multiply nonzero_one)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {m A B X A' B' p γ : PTm n}

theorem transport_common_right (γ : PTm n)
    (na : Γ ⊢[PRAAx] nonzero (determinant A m))
    (nx : Γ ⊢[PRAAx] nonzero (determinant X m))
    (l : Γ ⊢[PRAAx] matEq A' (matMul A X m m m) m m)
    (r : Γ ⊢[PRAAx] matEq B' (matMul B X m m m) m m) :
    Γ ⊢[PRAAx] matEq (transport A' B' γ m) (transport X X (transport A B γ m) m) m m := by
  have prod := nonzero_of_rationalEq (nonzero_multiply na nx) (determinant_matMul A X m)
  have nz := nonzero_of_rationalEq prod (determinant_congr_matEq _ _ m l)
  refine RationalKernelProduct.cancel_left nz (matEq_trans ?_
    (matEq_trans (matMul_congr_right γ m m m r)
      (matEq_symm (matEq_trans (matMul_congr_left _ m m m l) ?_))))
  · unfold transport frame
    ipra_mat_mul [ratInv_mul_right A' m nz]
  · unfold transport frame
    ipra_mat_mul [ratInv_mul_right X m nx,ratInv_mul_right A m na]

theorem transport_common_right_id (γ : PTm n)
    (na : Γ ⊢[PRAAx] nonzero (determinant A m))
    (l : Γ ⊢[PRAAx] matEq A' (matMul A (identityMat m) m m m) m m)
    (r : Γ ⊢[PRAAx] matEq B' (matMul B (identityMat m) m m m) m m) :
    Γ ⊢[PRAAx] matEq (transport A' B' γ m) (transport A B γ m) m m :=
  matEq_trans (transport_common_right γ na
    (nonzero_of_rationalEq nonzero_one (determinant_identityMat m)) l r) (transport_identity _ _)

theorem transport_common_right_integral
    (hp : Γ ⊢[PRAAx] prime p)
    (na : Γ ⊢[PRAAx] nonzero (determinant A m))
    (nx : Γ ⊢[PRAAx] nonzero (determinant X m))
    (l : Γ ⊢[PRAAx] matEq A' (matMul A X m m m) m m)
    (r : Γ ⊢[PRAAx] matEq B' (matMul B X m m m) m m)
    (ix : Γ ⊢[PRAAx] integralRect p X m m)
    (inv : Γ ⊢[PRAAx] integralRect p (ratInv X m) m m)
    (old : Γ ⊢[PRAAx] integralRect p (transport A B γ m) m m) :
    Γ ⊢[PRAAx] integralRect p (transport A' B' γ m) m m :=
  integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _)
    (transport_common_right γ na nx l r)
    (integralRect_matMul _ _ _ _ _ _ hp (integralRect_matMul _ _ _ _ _ _ hp inv old) ix)

variable {L R T : PTm 2} {D K C t u x v w : PTm n}

theorem change_common_right (γ : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (nt : Γ ⊢[PRAAx] validPoint L m D t) (nx : Γ ⊢[PRAAx] validPoint R m K x)
    (l : Γ ⊢[PRAAx] pointProduct L R T m D K C t x v)
    (r : Γ ⊢[PRAAx] pointProduct L R T m D K C u x w) :
    let P := point R p K m x
    Γ ⊢[PRAAx] matEq (changeAt T p m C γ v w) (transport P P (changeAt L p m D γ t u) m) m m :=
  transport_common_right γ (valid_at hp nt) (valid_at hp nx) (point_product_at l hp) (point_product_at r hp)

theorem change_common_right_id (γ : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (nt : Γ ⊢[PRAAx] validPoint L m D t)
    (l : Γ ⊢[PRAAx] pointProduct L R T m D K C t x v)
    (r : Γ ⊢[PRAAx] pointProduct L R T m D K C u x w)
    (unit : Γ ⊢[PRAAx] matEq (point R p K m x) (identityMat m) m m) :
    Γ ⊢[PRAAx] matEq (changeAt T p m C γ v w) (changeAt L p m D γ t u) m m :=
  transport_common_right_id γ (valid_at hp nt)
    (matEq_trans (point_product_at l hp) (matMul_congr_right _ m m m unit))
    (matEq_trans (point_product_at r hp) (matMul_congr_right _ m m m unit))

theorem change_common_right_integral (hp : Γ ⊢[PRAAx] prime p)
    (nt : Γ ⊢[PRAAx] validPoint L m D t) (nx : Γ ⊢[PRAAx] validPoint R m K x)
    (l : Γ ⊢[PRAAx] pointProduct L R T m D K C t x v)
    (r : Γ ⊢[PRAAx] pointProduct L R T m D K C u x w)
    (ix : Γ ⊢[PRAAx] integralRect p (point R p K m x) m m)
    (inv : Γ ⊢[PRAAx] integralRect p (ratInv (point R p K m x) m) m m)
    (old : Γ ⊢[PRAAx] integralRect p (changeAt L p m D γ t u) m m) :
    Γ ⊢[PRAAx] integralRect p (changeAt T p m C γ v w) m m :=
  transport_common_right_integral hp (valid_at hp nt) (valid_at hp nx)
    (point_product_at l hp) (point_product_at r hp) ix inv old

#print axioms transport_common_right
#print axioms transport_common_right_id
#print axioms transport_common_right_integral
#print axioms change_common_right
#print axioms change_common_right_id
#print axioms change_common_right_integral

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
