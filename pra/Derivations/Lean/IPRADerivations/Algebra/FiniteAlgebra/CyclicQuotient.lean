import IPRADerivations.Algebra.FiniteAlgebra.CyclicReduction

/-! # Cyclic vectors modulo derivable equality of canonical codes

The dimension is an iPRA term. The quotient uses proofs in the
current context, so equality returns an iPRA derivation even for
parameters with free variables. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra.CyclicRing

open_ipra
open LeanProofs.IPRA.Analysis.RationalAlgebra (minusOne)

variable {n : ℕ} (Γ : List (Fm PTm n)) (d : PTm n)

def vectorSetoid : Setoid (PTm n) where
  r X Y := Γ ⊢[PRAAx] reduce d X ≐ reduce d Y
  iseqv := ⟨fun _ => .eqRefl _, Prf.eqSymm, Prf.eqTrans⟩

def Carrier : Type := Quotient (vectorSetoid Γ d)
def ofVector (X : PTm n) : Carrier Γ d := Quotient.mk _ X

theorem of_eq {X Y : PTm n} :
    ofVector Γ d X = ofVector Γ d Y ↔ (Γ ⊢[PRAAx] reduce d X ≐ reduce d Y) :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

theorem of_congr {X Y : PTm n} (h : Γ ⊢[PRAAx] X ≐ Y) :
    ofVector Γ d X = ofVector Γ d Y := by
  refine (of_eq Γ d).2 ?_
  ipra_congr_app reduce [.eqRefl d,h] using [subst_reduce]

theorem of_exact {X Y : PTm n} (hx : Γ ⊢[PRAAx] reduce d X ≐ X)
    (hy : Γ ⊢[PRAAx] reduce d Y ≐ Y) (h : ofVector Γ d X = ofVector Γ d Y) :
    Γ ⊢[PRAAx] X ≐ Y :=
  hx.eqSymm.eqTrans (((of_eq Γ d).1 h).eqTrans hy)

theorem vector_ind {motive : Carrier Γ d → Prop}
    (h : ∀ X, motive (ofVector Γ d X)) (a : Carrier Γ d) : motive a :=
  Quotient.ind h a

instance : Zero (Carrier Γ d) := ⟨ofVector Γ d (rationalZero d)⟩
instance : One (Carrier Γ d) := ⟨ofVector Γ d (rationalBasis d zero)⟩

private theorem add_map {X X' Y Y' : PTm n}
    (hx : Γ ⊢[PRAAx] reduce d X ≐ reduce d X') (hy : Γ ⊢[PRAAx] reduce d Y ≐ reduce d Y') :
    Γ ⊢[PRAAx] reduce d (rationalAdd d X Y) ≐ reduce d (rationalAdd d X' Y') := by
  refine (rational_product_add_right (cyclicTensor d) d (rationalBasis d zero) X Y).eqTrans
    (Prf.eqTrans ?_ (rational_product_add_right _ _ _ X' Y').eqSymm)
  change Γ ⊢[PRAAx] rationalAdd d (reduce d X) (reduce d Y) ≐ rationalAdd d (reduce d X') (reduce d Y')
  ipra_congr_app rationalAdd [.eqRefl d,hx,hy] using [subst_rationalAdd]

private theorem mul_map {X X' Y Y' : PTm n}
    (hx : Γ ⊢[PRAAx] reduce d X ≐ reduce d X') (hy : Γ ⊢[PRAAx] reduce d Y ≐ reduce d Y') :
    Γ ⊢[PRAAx] reduce d (times d X Y) ≐ reduce d (times d X' Y') := by
  refine (reduce_times d X Y).eqTrans (Prf.eqTrans ?_ (reduce_times d X' Y').eqSymm)
  ipra_congr_app times [.eqRefl d,hx,hy] using [subst_times]

private theorem scale_map (a : PTm n) {X Y : PTm n} (h : Γ ⊢[PRAAx] reduce d X ≐ reduce d Y) :
    Γ ⊢[PRAAx] reduce d (rationalScale d a X) ≐ reduce d (rationalScale d a Y) := by
  refine (rational_product_scale_right (cyclicTensor d) d (rationalBasis d zero) a X).eqTrans
    (Prf.eqTrans ?_ (rational_product_scale_right _ _ _ a Y).eqSymm)
  change Γ ⊢[PRAAx] rationalScale d a (reduce d X) ≐ rationalScale d a (reduce d Y)
  ipra_congr_app rationalScale [.eqRefl d,.eqRefl a,h] using [subst_rationalScale]

instance : Add (Carrier Γ d) :=
  ⟨Quotient.map₂ (rationalAdd d) fun _ _ h _ _ k => add_map Γ d h k⟩
instance : Mul (Carrier Γ d) :=
  ⟨Quotient.map₂ (times d) fun _ _ h _ _ k => mul_map Γ d h k⟩
instance : Neg (Carrier Γ d) :=
  ⟨Quotient.map (rationalScale d minusOne) fun _ _ h => scale_map Γ d minusOne h⟩

def scale (a : PTm n) : Carrier Γ d → Carrier Γ d :=
  Quotient.map (rationalScale d a) fun _ _ h => scale_map Γ d a h

theorem of_zero : ofVector Γ d (rationalZero d) = 0 := rfl
theorem of_one : ofVector Γ d (rationalBasis d zero) = 1 := rfl
theorem of_add (X Y : PTm n) :
    ofVector Γ d (rationalAdd d X Y) = ofVector Γ d X + ofVector Γ d Y := rfl
theorem of_times (X Y : PTm n) :
    ofVector Γ d (times d X Y) = ofVector Γ d X * ofVector Γ d Y := rfl
theorem of_neg (X : PTm n) :
    ofVector Γ d (rationalScale d minusOne X) = -ofVector Γ d X := rfl
theorem of_scale (a X : PTm n) :
    ofVector Γ d (rationalScale d a X) = scale Γ d a (ofVector Γ d X) := rfl
theorem of_reduce (X : PTm n) : ofVector Γ d (reduce d X) = ofVector Γ d X :=
  (of_eq Γ d).2 (reduce_twice d X)

#print axioms of_eq
#print axioms of_congr
#print axioms of_exact
#print axioms vector_ind
#print axioms of_zero
#print axioms of_one
#print axioms of_add
#print axioms of_times
#print axioms of_neg
#print axioms of_scale
#print axioms of_reduce

end LeanProofs.IPRA.Algebra.FiniteAlgebra.CyclicRing
