import IPRADerivations.Algebra.QuadraticIntegerColumn
import IPRADerivations.Algebra.QuadraticTwoSided
import IPRADerivations.DiophantineNumberTheory.QuadraticHermitianTrace

/-! # Matrix products for the Hermitian trace pairing

The Hermitian expression is the entry of X* R Y with X and Y
read from the two vector parameters. The matrix may be arbitrary.
Symmetry enters only in the subsequent trace identity.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.DiophantineNumberTheory.QuadraticTracePairing

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal
  (image image_of_products liftZ subst_args)
open LeanProofs.IPRA.QBody (integerMatrix column conjugateTranspose conjArgs conjugate_dot
  integer_column twoSided terms termArgs mulArgs outer_term qt_trans)
open LeanProofs.IPRA.ZB (action actionArgs subst_actionArgs)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem hermitian_product (R a b : ZB) (N p T x y i j : PTm n) :
    Γ ⊢[PRAAx] QT.eqFm (hermitian R a b N p T x y)
      (twoSided (conjugateTranspose (column a b)) (integerMatrix R) (column a b)
        (-ZT.ofNat T) (ZT.ofNat one) N N i j (conjArgs (ZT.ofNat one) x) p y) := by
  let d := -ZT.ofNat T
  let e : ZT n := ZT.ofNat one
  let X := integerMatrix R
  let Y := column a b
  let A := conjugateTranspose Y
  let u := actionArgs N p y
  let v := conjArgs e x
  let z := termArgs d e i j v (mulArgs d e N p y)
  let S := terms A (X.mul Y)
  refine qt_trans ?_ (image_of_products A.re A.im (action R a) (action R b)
    S.re S.im d e N (pairT i v) u z (.allImpI ?_))
  · apply QT.derive d e
    have h (f : ZB) := QT.toQ_eq d e (conjugate_dot (Γ := Γ) a b (action R f) e N i x u)
    simp only [hermitian,image,d,e,QT.toQ_add,QT.toQ_mul]
    exact congrArg₂ (· + ·) (h a) (congrArg (QT.toQ Γ d e generator * ·) (h b))
  · simp only [z,u,termArgs,mulArgs,Syn.shift,subst_args,subst_pairT,subst_actionArgs]
    ipra_scope k sh Δ
    refine qt_trans (outer_term A X Y (liftZ d) (liftZ e)
      (sh N) (sh i) (sh j) (sh v) (sh p) (sh y) k) ?_
    apply QT.derive (liftZ d) (liftZ e)
    rw [QT.toQ_mul,QT.toQ_mul,QT.toQ_eq _ _
      (integer_column R a b _ _ (sh N) k (sh j) (sh p) (sh y)),_root_.mul_comm]
    rfl

#print axioms hermitian_product

end LeanProofs.IPRA.DiophantineNumberTheory.QuadraticTracePairing
