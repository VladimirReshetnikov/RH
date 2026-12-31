import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalCayleyPair
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedPieceUnit

/-! # Two Cayley factors over a prescribed invertible residue matrix

Take the entrywise natural lift and correct its modular inverse.
The factorization of this rational matrix retains the specified
residue, even if adding the identity to the residue gives a singular
matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 37000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra
open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalLocalCayley (factored subst_factored two_transforms parameter sideInverse
  pivot scalar inverseScalar shiftInv transform regular_transform)
open RationalMatrixAlgebra (identityMat integralRect integralRect_matMul matEq matMul
  unimodular subst_unimodular)
open RationalMatrixValuation (correctedInverse subst_correctedInverse eqAt)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m A : PTm n}

def liftInverse (p m Y : PTm n) :=
  let q := pw p one
  let R := frameInverse q m m (localPack p one m m Y)
  correctedInverse p Y (rationalLift q m m R) m m

def cayleyLift (p m A : PTm n) :=
  let Y := rationalLift p m m A
  let V := liftInverse p m Y
  localPack p one m m Y ≐ A ⋏ unimodular p Y V m ⋏ factored p Y V m

ipra_subst liftInverse [subst_correctedInverse,subst_rationalLift,subst_frameInverse,subst_localPack]
ipra_subst cayleyLift [subst_rationalLift,subst_liftInverse,subst_localPack,subst_unimodular,
  subst_factored]

theorem unit_lift (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] lt A (size p m m)) (frame : Γ ⊢[PRAAx] frameTest p m m A ≐ one) :
    let Y := rationalLift p m m A
    Γ ⊢[PRAAx] localPack p one m m Y ≐ A ⋏ unimodular p Y (liftInverse p m Y) m := by
  have cap : Γ ⊢[PRAAx] lt A (size (pw p one) m m) := by
    ipra_rw [Common.pw_one] using [subst_size]
    exact ha
  have read := localPack_rationalLift_self hp cap
  ipra_rw [Common.pw_one] at read using [subst_localPack,subst_rationalLift]
  refine .andI read (unimodular_of_frameTest hp (le_refl one)
    (integral_rationalLift p m m A hp) ?_)
  ipra_rw [Common.pw_one,read] using [subst_frameTest]
  exact frame

theorem cayley_lift (hp : Γ ⊢[PRAAx] prime p)
    (odd : Γ ⊢[PRAAx] lt two p) (room : Γ ⊢[PRAAx] lt (two*m+one) p)
    (ha : Γ ⊢[PRAAx] lt A (size p m m)) (frame : Γ ⊢[PRAAx] frameTest p m m A ≐ one) :
    Γ ⊢[PRAAx] cayleyLift p m A := by
  have h := unit_lift hp ha frame
  exact ipra_and [h.andE₁,h.andE₂,two_transforms hp odd room h.andE₂]

theorem product_mod_prime {F G Y l k : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (f : Γ ⊢[PRAAx] integralRect p F m l) (g : Γ ⊢[PRAAx] integralRect p G l k)
    (y : Γ ⊢[PRAAx] integralRect p Y m k) (e : Γ ⊢[PRAAx] matEq (matMul F G m l k) Y m k)
    (h : Γ ⊢[PRAAx] localPack p one m k Y ≐ A) :
    Γ ⊢[PRAAx] mul p m l k (localPack p one m l F) (localPack p one l k G) ≐ A := by
  have prod := localPack_mul one hp f g
  ipra_rw [Common.pw_one] at prod using [subst_mul]
  exact ipra_chain [← prod,localPack_eq_of_modAt hp (integralRect_matMul _ _ _ _ _ _ hp f g)
    y (eqAt hp e),h]

/-- Multiply the reduced factors in the packed matrix ring itself. -/
theorem cayley_product (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] cayleyLift p m A) :
    let Y := rationalLift p m m A
    let u := pivot p Y m
    let B := scalar u m
    let H := inverseScalar two m
    let I := identityMat m
    let F := transform (parameter Y B (shiftInv p u Y m) m)
      (sideInverse Y B (inverseScalar u m) H m) m
    let G := transform (parameter B I (shiftInv p u I m) m) (sideInverse B I I H m) m
    Γ ⊢[PRAAx] mul p m m m (localPack p one m m F) (localPack p one m m G) ≐ A := by
  have pair := h.andE₂.andE₂
  have f := (regular_transform hp pair.andE₁).andE₁
  have g := (regular_transform hp pair.andE₂.andE₁).andE₁
  exact product_mod_prime hp f g h.andE₂.andE₁.andE₁ pair.andE₂.andE₂ h.andE₁

#print axioms subst_liftInverse
#print axioms subst_cayleyLift
#print axioms unit_lift
#print axioms cayley_lift
#print axioms product_mod_prime
#print axioms cayley_product

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
