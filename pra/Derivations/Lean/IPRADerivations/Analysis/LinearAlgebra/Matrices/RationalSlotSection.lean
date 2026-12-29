import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSlotInsertionColumn
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixProducts

/-! # Restriction to one tensor coordinate

A section of D keeps the coordinates on either side of the middle
slot fixed. Right multiplication by a matrix in that slot acts on
each section by the same matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 875000
set_option maxRecDepth 18300

namespace LeanProofs.IPRA.Analysis.RationalTensorPower

open_ipra


open GaussianPolynomialDeterminantTerms (cell)
open RationalArgmin (rationalEq)
open RationalDivision (rationalEq_of_eq rationalEq_trans)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (stdCol colOfMat_at matMul_stdCol)

variable {n : ℕ} {Γ : List (Fm PTm n)} {a b m r t i l j : PTm n}

def slotSection (D l a m b r t : PTm n) :=
  matMul D (slotInsertion a m b r t) l (a*(m*b)) m

ipra_subst slotSection [subst_matMul,subst_slotInsertion,subst_ap2]

theorem slotSection_mul (D A l a m b r t : PTm n) :
    let N := a*(m*b)
    Γ ⊢[PRAAx] matEq (slotSection (matMul D (slotBlock A a m b) l N N) l a m b r t)
      (matMul (slotSection D l a m b r t) A l m m) l m :=
  matEq_trans (matMul_replace_right D l (slotInsertion_intertwine A a m b r t))
    (matEq_symm (matMul_assoc _ _ _ _ _ _ _))

theorem slotSection_at (D : PTm n) (hr : Γ ⊢[PRAAx] lt r a) (ht : Γ ⊢[PRAAx] lt t b)
    (hi : Γ ⊢[PRAAx] lt i l) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] rationalEq (cell (slotSection D l a m b r t) i j)
      (cell D i (r*(m*b)+(j*b+t))) := by
  let N := a*(m*b)
  let Y := slotSection D l a m b r t
  have hj' := Order.mul_add_lt_mul hr (Order.mul_add_lt_mul hj ht)
  have e := ipra_chain matEq_trans with matEq_symm [← matMul_stdCol Y l m j hj,
    matMul_replace_right D l (slotInsertion_stdCol hr hj ht),
    matMul_stdCol D l N _ hj']
  exact ipra_chain rationalEq_trans [rationalEq_of_eq (colOfMat_at Y j l i hi).eqSymm,
    matEq_at e hi (le_refl one), rationalEq_of_eq (colOfMat_at D _ l i hi)]

#print axioms slotSection_mul
#print axioms slotSection_at

end LeanProofs.IPRA.Analysis.RationalTensorPower
