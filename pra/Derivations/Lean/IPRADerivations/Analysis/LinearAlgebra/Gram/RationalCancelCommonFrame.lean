import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPointProduct
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSameChange
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelCoordinates

/-! # Cancelling a common left factor in a change of frame

The local change is A⁻¹ γ B. Common left multiplication preserves
the identity transport, and more generally replaces γ by δ whenever
the common factor W satisfies W γ = δ W. The cutoff and decoder of
the product may differ from those of either input. -/

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 58000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalMatrixAlgebra
open RationalNonzero (nonzero_of_rationalEq)
open RationalPositiveDefiniteInverse (ratInv_mul_right)
open RationalPrimeValuation (nonzero nonzero_multiply)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem transport_cancel_common {m W A B A' B' γ δ : PTm n}
    (nw : Γ ⊢[PRAAx] nonzero (determinant W m))
    (na : Γ ⊢[PRAAx] nonzero (determinant A m))
    (l : Γ ⊢[PRAAx] matEq A' (matMul W A m m m) m m)
    (r : Γ ⊢[PRAAx] matEq B' (matMul W B m m m) m m)
    (move : Γ ⊢[PRAAx] matEq (matMul W γ m m m) (matMul δ W m m m) m m) :
    Γ ⊢[PRAAx] matEq (transport A' B' δ m) (transport A B γ m) m m := by
  have prod := nonzero_of_rationalEq (nonzero_multiply nw na) (determinant_matMul W A m)
  have nz := nonzero_of_rationalEq prod (determinant_congr_matEq _ _ m l)
  refine RationalKernelProduct.cancel_left nz (matEq_trans ?_
    (matEq_trans (matMul_congr_right δ m m m r)
      (matEq_symm (matEq_trans (matMul_congr_left _ m m m l) ?_))))
  · unfold transport frame
    ipra_mat_mul [ratInv_mul_right A' m nz]
  · unfold transport frame
    ipra_mat_mul [ratInv_mul_right A m na,move]

/-- At every prime, the third point is the product of the first two. -/
def pointProduct (L R T : PTm 2) (m D B C x t v : PTm n) :=
  let s := fun a : PTm n => Syn.shift a
  Fm.all (prime (var 0) ⟶ matEq (point T (var 0) (s C) (s m) (s v))
    (matMul (point L (var 0) (s D) (s m) (s x)) (point R (var 0) (s B) (s m) (s t))
      (s m) (s m) (s m)) (s m) (s m))

ipra_subst pointProduct [subst_prime,subst_matEq,subst_point,subst_matMul]

variable {L R T V : PTm 2} {m D B C x t u v w p E a H U h z : PTm n}

theorem point_product_at (f : Γ ⊢[PRAAx] pointProduct L R T m D B C x t v)
    (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] matEq (point T p C m v) (matMul (point L p D m x) (point R p B m t) m m m) m m := by
  ipra_elim f at p with [hp] using [pointProduct,subst_prime,subst_matEq,subst_point,subst_matMul]

theorem point_product_rows (L R : PTm 2) (m D B x t : PTm n) :
    Γ ⊢[PRAAx] pointProduct L R (productRows L R) m D B (D+B) x t (productArgs m D B x t) := by
  unfold pointProduct
  ipra_enter [_hp] using [subst_prime,subst_matEq,subst_point,subst_matMul,subst_productArgs]
  ipra_scope p _ Δ shifting [m,D,B,x,t]
  have e := product_code_at (Γ := Δ) L R p m' D' B' x' t'
  dsimp only [productCode] at e
  ipra_rw [← pointCode_point] at e using [subst_matEq]
  exact e

/-- Read the iterated product (x t) y as x (t y), preserving the
decoder and cutoff chosen for the iterated product. -/
theorem point_product_assoc {S R' T' : PTm 2} {F G J y : PTm n}
    (l : Γ ⊢[PRAAx] pointProduct L R T m D B C x t v)
    (r : Γ ⊢[PRAAx] pointProduct R S R' m B F G t y u)
    (out : Γ ⊢[PRAAx] pointProduct T S T' m C F J v y w) :
    Γ ⊢[PRAAx] pointProduct L R' T' m D G J x u w := by
  unfold pointProduct
  ipra_enter [hp] with [l,r,out] using [subst_prime,subst_matEq,subst_point,subst_matMul,
    subst_pointProduct]
  exact matEq_trans (point_product_at out hp)
    (matEq_trans (matMul_congr_left _ _ _ _ (point_product_at l hp))
      (matEq_trans (matMul_assoc _ _ _ _ _ _ _)
        (matMul_congr_right _ _ _ _ (matEq_symm (point_product_at r hp)))))

theorem change_cancel_common
    (hp : Γ ⊢[PRAAx] prime p)
    (nx : Γ ⊢[PRAAx] validPoint L m D x) (nt : Γ ⊢[PRAAx] validPoint R m B t)
    (l : Γ ⊢[PRAAx] pointProduct L R T m D B C x t v)
    (r : Γ ⊢[PRAAx] pointProduct L R T m D B C x u w) :
    Γ ⊢[PRAAx] matEq (changeAt T p m C (identityMat m) v w)
      (changeAt R p m B (identityMat m) t u) m m :=
  transport_cancel_common (valid_at hp nx) (valid_at hp nt) (point_product_at l hp)
    (point_product_at r hp) (matEq_trans (matMul_id_right _ m m) (matEq_symm (matMul_id_left _ m m)))

theorem marked_common_left
    (nx : Γ ⊢[PRAAx] validPoint L (U*h) D x) (nt : Γ ⊢[PRAAx] validPoint R (U*h) B t)
    (l : Γ ⊢[PRAAx] pointProduct L R T (U*h) D B C x t v)
    (r : Γ ⊢[PRAAx] pointProduct L R T (U*h) D B C x u w)
    (f : Γ ⊢[PRAAx] markedSend R V E a H U h B z (identityMat (U*h)) t u) :
    Γ ⊢[PRAAx] markedSend T V E a H U h C z (identityMat (U*h)) v w := by
  refine marked_same_change ?_ f
  unfold sameChange
  ipra_enter [hp] with [nx,nt,l,r] using [subst_prime,subst_matEq,subst_changeAt,
    subst_identityMat,subst_validPoint,subst_pointProduct]
  exact change_cancel_common hp nx nt l r

theorem marked_product_left
    (nx : Γ ⊢[PRAAx] validPoint L (U*h) D x) (nt : Γ ⊢[PRAAx] validPoint R (U*h) B t)
    (f : Γ ⊢[PRAAx] markedSend R V E a H U h B z (identityMat (U*h)) t u) :
    Γ ⊢[PRAAx] markedSend (productRows L R) V E a H U h (D+B) z (identityMat (U*h))
      (productArgs (U*h) D B x t) (productArgs (U*h) D B x u) :=
  marked_common_left nx nt (point_product_rows _ _ _ _ _ _ _) (point_product_rows _ _ _ _ _ _ _) f

#print axioms transport_cancel_common
#print axioms point_product_at
#print axioms point_product_rows
#print axioms point_product_assoc
#print axioms change_cancel_common
#print axioms marked_common_left
#print axioms marked_product_left

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
