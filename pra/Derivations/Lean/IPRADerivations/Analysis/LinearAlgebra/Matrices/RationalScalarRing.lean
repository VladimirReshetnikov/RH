import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalOrderLaws

/-! # The ring of rational scalars modulo provable equality

For a fixed iPRA context, polynomial computations on matrix entries
can be checked by Lean's ring tactics. The quotient relation itself is
derivability of rational equality, so an equality gives an iPRA proof
even when the two input codes are different. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Analysis.RationalScalarRing

open_ipra
open RationalAlgebra (add_associative add_commutative multiply_associative multiply_commutative multiply_add)
open RationalArgmin (rationalEq)
open RationalArithmetic (add multiply negative)
open RationalDivision (subtract reciprocal rationalEq_refl rationalEq_symm rationalEq_trans
  rationalEq_add_congr rationalEq_multiply_congr rationalEq_negative_congr rationalEq_of_eq
  rationalEq_add_zero_left rationalEq_add_zero_right rationalEq_multiply_one_left rationalEq_multiply_one_right
  multiply_zero_left multiply_zero_right subtract_self multiply_reciprocal_right)
open RationalGaussianEmbedding (scalarZero scalarOne)
open RationalPrimeValuation (nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {a b : PTm n}

def relation (Γ : List (Fm PTm n)) : Setoid (PTm n) where
  r a b := Γ ⊢[PRAAx] rationalEq a b
  iseqv := ⟨rationalEq_refl, rationalEq_symm, rationalEq_trans⟩

def Scalar (Γ : List (Fm PTm n)) := Quotient (relation Γ)

def value (Γ : List (Fm PTm n)) (a : PTm n) : Scalar Γ := Quotient.mk (relation Γ) a

theorem sound (h : Γ ⊢[PRAAx] rationalEq a b) : value Γ a = value Γ b := Quotient.sound h

theorem exactEq (h : Γ ⊢[PRAAx] a ≐ b) : value Γ a = value Γ b := sound (rationalEq_of_eq h)

theorem derive (h : value Γ a = value Γ b) : Γ ⊢[PRAAx] rationalEq a b := Quotient.exact h

@[elab_as_elim] theorem ind {motive : Scalar Γ → Prop}
    (h : ∀ a, motive (value Γ a)) (x : Scalar Γ) : motive x := Quotient.ind h x

instance : Zero (Scalar Γ) := ⟨value Γ scalarZero⟩
instance : One (Scalar Γ) := ⟨value Γ scalarOne⟩
instance : Add (Scalar Γ) :=
  ⟨Quotient.map₂ add fun _ _ h _ _ k => rationalEq_add_congr h k⟩
instance : Mul (Scalar Γ) :=
  ⟨Quotient.map₂ multiply fun _ _ h _ _ k => rationalEq_multiply_congr h k⟩
instance : Neg (Scalar Γ) := ⟨Quotient.map negative fun _ _ h => rationalEq_negative_congr h⟩

instance additive : AddCommGroup (Scalar Γ) where
  add_assoc x y z := by
    induction x using ind
    induction y using ind
    induction z using ind
    exact exactEq (add_associative _ _ _)
  add_comm x y := by
    induction x using ind
    induction y using ind
    exact exactEq (add_commutative _ _)
  add_zero x := by
    induction x using ind
    exact sound (rationalEq_add_zero_right _)
  zero_add x := by
    induction x using ind
    exact sound (rationalEq_add_zero_left _)
  neg_add_cancel x := by
    induction x using ind with | h a =>
    exact exactEq ((add_commutative (negative a) a).eqTrans (subtract_self a))
  nsmul := nsmulRec
  zsmul := zsmulRec

theorem commute (x y : Scalar Γ) : x*y = y*x := by
  induction x using ind
  induction y using ind
  exact exactEq (multiply_commutative _ _)

theorem distribute (x y z : Scalar Γ) : x * (y+z) = x*y + x*z := by
  induction x using ind
  induction y using ind
  induction z using ind
  exact exactEq (multiply_add _ _ _)

instance commutative : CommRing (Scalar Γ) where
  mul_comm := commute
  mul_assoc x y z := by
    induction x using ind
    induction y using ind
    induction z using ind
    exact exactEq (multiply_associative _ _ _)
  mul_one x := by
    induction x using ind
    exact sound (rationalEq_multiply_one_right _)
  one_mul x := by
    induction x using ind
    exact sound (rationalEq_multiply_one_left _)
  mul_zero x := by
    induction x using ind
    exact exactEq (multiply_zero_right _)
  zero_mul x := by
    induction x using ind
    exact exactEq (multiply_zero_left _)
  left_distrib := distribute
  right_distrib x y z := by rw [commute _ z, distribute, commute z x, commute z y]
  npow := npowRec

theorem value_zero : value Γ scalarZero = 0 := rfl
theorem value_one : value Γ scalarOne = 1 := rfl
theorem value_add (a b : PTm n) : value Γ (add a b) = value Γ a + value Γ b := rfl
theorem value_mul (a b : PTm n) : value Γ (multiply a b) = value Γ a * value Γ b := rfl
theorem value_neg (a : PTm n) : value Γ (negative a) = -value Γ a := rfl
theorem value_sub (a b : PTm n) : value Γ (subtract a b) = value Γ a - value Γ b := rfl

theorem value_inverse (h : Γ ⊢[PRAAx] nonzero a) : value Γ a * value Γ (reciprocal a) = 1 :=
  exactEq (multiply_reciprocal_right _ h)

#print axioms sound
#print axioms exactEq
#print axioms derive
#print axioms ind
#print axioms additive
#print axioms commute
#print axioms distribute
#print axioms commutative
#print axioms value_zero
#print axioms value_one
#print axioms value_add
#print axioms value_mul
#print axioms value_neg
#print axioms value_sub
#print axioms value_inverse

end LeanProofs.IPRA.Analysis.RationalScalarRing
