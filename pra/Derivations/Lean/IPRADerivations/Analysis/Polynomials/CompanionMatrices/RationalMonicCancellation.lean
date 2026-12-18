import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicNeutral
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicProductIdentity
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicInverseCheck

/-! Cancel a forward determinant factor by solving the rational
multiplication system. The inverse is computed from the first
column of the solver, with no inverse supplied as input. -/

set_option autoImplicit false
set_option maxHeartbeats 390000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.Analysis.RationalMonicCancellation

open_ipra
open RationalMonicCommutation (commute)
open RationalMonicProductIdentity (equal_products)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianPolynomialMonicCompanion (rowShape)
open RationalGaussianEmbedding (scalarOne)
open RationalMonicScalarNorm (multiplicationMatrix)
open RationalMonicSplitProduct (productRemainder product_remainder_shape)
open RationalMonicAction (action product)
open RationalCompanionMatrix (unit)
open RationalSquareComposition (same lift mul assoc trans symm refl compose)
open RationalMonicInverseCheck (witness fixes)
open RationalMonicRepresentation (regular represented)
open RationalMonicNeutral (constant_one right)
open RationalMonicConstant (constant)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem inverse_action (F D m : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (hd : Γ ⊢[PRAAx] rowShape D m zero)
    (reg : Γ ⊢[PRAAx] regular (multiplicationMatrix F D m) m) :
    Γ ⊢[PRAAx] same (mul (action F D m) (action F (witness F D m) m) m) (lift (unit m) m) m := by
  let U := witness F D m
  have a := RationalMonicUnit.identity F (productRemainder F D U m) m (fixes F D m hm len hf hd reg)
  have b := constant_one F m hm
  have c := RationalMonicUnit.identity F (constant scalarOne m) m (RationalColumnComposition.restrict b)
  exact trans (symm (product F D U m hm len hf)) (trans a (trans (symm c) b))

private theorem remove_unit (F X m : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (hx : Γ ⊢[PRAAx] rowShape X m zero) :
    Γ ⊢[PRAAx] same (mul (action F X m) (lift (unit m) m) m) (action F X m) m := by
  have a : Γ ⊢[PRAAx] same (lift (multiplicationMatrix F X m) m) (action F X m) m :=
    represented F X m hm hf hx
  have t := compose (symm a) (refl (lift (unit m) m) m)
  exact trans t (trans (right (multiplicationMatrix F X m) m) a)

theorem undo_action (F D X m : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (hd : Γ ⊢[PRAAx] rowShape D m zero)
    (hx : Γ ⊢[PRAAx] rowShape X m zero)
    (reg : Γ ⊢[PRAAx] regular (multiplicationMatrix F D m) m) :
    Γ ⊢[PRAAx] same (action F (productRemainder F (witness F D m) (productRemainder F D X m) m) m)
      (action F X m) m := by
  let U := witness F D m
  let Y := productRemainder F D X m
  have a := trans (product F U Y m hm len hf) (commute F U Y m)
  have b := trans (product F D X m hm len hf) (commute F D X m)
  have t := trans a (compose b (refl (action F U m) m))
  have j := assoc (Γ := Γ) (action F X m) (action F D m) (action F U m) m
  have e := compose (refl (action F X m) m) (inverse_action F D m hm len hf hd reg)
  exact trans (trans t j) (trans e (remove_unit F X m hm hf hx))

theorem undo (F D G H m : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (hd : Γ ⊢[PRAAx] rowShape D m zero)
    (reg : Γ ⊢[PRAAx] regular (multiplicationMatrix F D m) m) :
    let X := productRemainder F G H m
    Γ ⊢[PRAAx] X ≐ productRemainder F (witness F D m) (productRemainder F D X m) m := by
  intro X
  exact equal_products F G H (witness F D m) (productRemainder F D X m) m
    (symm (undo_action F D X m hm len hf hd (product_remainder_shape _ _ _ _) reg))

#print axioms inverse_action
#print axioms undo

end LeanProofs.IPRA.Analysis.RationalMonicCancellation
