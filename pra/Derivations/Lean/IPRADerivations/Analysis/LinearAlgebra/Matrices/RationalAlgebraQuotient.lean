import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalStarFixed

/-! # Algebra elements modulo iPRA proofs of column equality

The algebra law in the type fixes the multiplication and the unit.
The additive group is the existing quotient of rectangular matrices.
Equality here gives a derivation in the original context Γ. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.Analysis.RationalAlgebraQuotient

open_ipra
open RationalMatrixAlgebra (matEq matEq_matMul)
open RationalMatrixQuotient (Rect)
open RationalStarAlgebraTraceForm (isCommRatAlg algMul regRep_congr_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d : PTm n}
variable (c : Γ ⊢[PRAAx] isCommRatAlg E e d)

def Element (_ : Γ ⊢[PRAAx] isCommRatAlg E e d) := Rect Γ d one

def view (X : PTm n) : Element c := RationalMatrixQuotient.view Γ d one X

theorem sound {X Y : PTm n} (h : Γ ⊢[PRAAx] matEq X Y d one) :
    view c X = view c Y := RationalMatrixQuotient.sound h

theorem derive {X Y : PTm n} (h : view c X = view c Y) :
    Γ ⊢[PRAAx] matEq X Y d one := RationalMatrixQuotient.derive h

@[elab_as_elim] theorem ind {motive : Element c → Prop}
    (h : ∀ X, motive (view c X)) (x : Element c) : motive x :=
  Quotient.ind h x

instance : AddCommGroup (Element c) := inferInstanceAs (AddCommGroup (Rect Γ d one))
instance : One (Element c) := ⟨view c e⟩
instance : Mul (Element c) :=
  ⟨Quotient.map₂ (algMul E d) fun _ _ h _ _ k =>
    matEq_matMul (regRep_congr_matEq (E := E) h) k⟩

theorem view_unit : view c e = 1 := rfl
theorem view_mul (X Y : PTm n) : view c (algMul E d X Y) = view c X * view c Y := rfl

#print axioms sound
#print axioms derive
#print axioms view_mul

end LeanProofs.IPRA.Analysis.RationalAlgebraQuotient
