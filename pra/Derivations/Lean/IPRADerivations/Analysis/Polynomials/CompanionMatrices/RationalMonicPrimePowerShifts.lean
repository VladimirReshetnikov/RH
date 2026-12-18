import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTorsionShifts
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicDifference
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicTorsion

/-! # Shifts of a primitive p-power root in a monic domain

Given a root ζ of exact order p^(h+1), compute the coefficients
of 1 − ζ^j and bound its local norm valuation. The order test
only compares reduced powers with the unit in the quotient.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalMonicCyclicAction

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianPolynomialMonicCompanion (rowShape)
open RationalArgmin (rationalEq)
open RationalCyclicAction (difference power torsion_radius)
open RationalMatrixValuation (radius_bound exponent_of_radius_level uniform_radius_level)
open RationalDivision (rationalEq_symm rationalEq_trans)
open RationalGaussianEmbedding (scalarOne subst_scalarOne)
open RationalMatrixAlgebra (identityMat matEq_refl determinant_congr_matEq)
open RationalMatrixTraceAndProjectors (matSub_congr_matEq)
open RationalMonicDomain (domain)
open RationalMonicIteration (iterate subst_iterate shape)
open RationalMonicScalarNorm (multiplicationMatrix norm)
open RationalPrimeValuation (nonzero value congr_value)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p F W m j J T h : PTm n}

def primitiveAt (p F W m h : PTm n) :=
  isOne (iterate F W m scalarOne (pw p (succ h))) m ⋏
  neg (isOne (iterate F W m scalarOne (pw p h)) m)

def rootShift (F W m j : PTm n) := oneMinus F (iterate F W m scalarOne j) m

ipra_subst primitiveAt [subst_isOne,subst_iterate,subst_scalarOne]
ipra_subst rootShift [subst_oneMinus,subst_iterate,subst_scalarOne]

theorem shift_norm (j : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (hw : Γ ⊢[PRAAx] rowShape W m zero) :
    Γ ⊢[PRAAx] rationalEq (norm F (rootShift F W m j) m)
      (determinant (difference (power (multiplicationMatrix F W m) m j) m) m) :=
  rationalEq_trans (difference_norm hm hf (shape _ _ _ _ _))
    (determinant_congr_matEq _ _ _
      (matSub_congr_matEq (matEq_refl (identityMat m) m m) (power_action j hm len hf hw)))

theorem primitive_radius (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m) (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (hw : Γ ⊢[PRAAx] rowShape W m zero) (field : Γ ⊢[PRAAx] domain F m)
    (root : Γ ⊢[PRAAx] primitiveAt p F W m h)
    (hj : Γ ⊢[PRAAx] le one j) (order : Γ ⊢[PRAAx] le (val p j) h) :
    let x := norm F (rootShift F W m j) m
    Γ ⊢[PRAAx] nonzero x ⋏
      ZT.eq (ZT.ofNat (pred p*pw p h) * value p x) (ZT.ofNat (m*pw p (val p j))) := by
  have per := period_of_residue hm len hf hw root.andE₁
  have free := free_of_residue hm len hf (shape _ _ _ _ _) field root.andE₂
  have act := power_action (pw p h) hm len hf hw
  have eq := determinant_congr_matEq _ _ _
    (matSub_congr_matEq (matEq_refl (identityMat m) m m) act)
  have nz := (congr_value _ _ _ hp free (rationalEq_symm eq)).andE₁
  have s := torsion_radius h hp per nz hj order
  have a := congr_value _ _ _ hp s.andE₁ (shift_norm j hm len hf hw)
  refine .andI a.andE₁ (ZT.derive ?_)
  rw [ZT.toZ_mul,ZT.toZ_eq a.andE₂,← ZT.toZ_mul,ZT.toZ_eq s.andE₂]

theorem primitive_shifts (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m) (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (hw : Γ ⊢[PRAAx] rowShape W m zero) (field : Γ ⊢[PRAAx] domain F m)
    (root : Γ ⊢[PRAAx] primitiveAt p F W m h)
    (hT : Γ ⊢[PRAAx] le one T) (level : Γ ⊢[PRAAx] le (T*J) (pw p h))
    (hj : Γ ⊢[PRAAx] le one j) (hJ : Γ ⊢[PRAAx] le j J) :
    let x := norm F (rootShift F W m j) m
    Γ ⊢[PRAAx] nonzero x ⋏ zle (ZT.ofNat T * value p x) (ZT.ofNat m) := by
  have size := uniform_radius_level h hp level hj hJ
  have a := primitive_radius hp hm len hf hw field root hj (exponent_of_radius_level h hp hT size)
  exact .andI a.andE₁ (radius_bound h hp size a.andE₂)

#print axioms primitive_radius
#print axioms shift_norm
#print axioms primitive_shifts

end LeanProofs.IPRA.Analysis.RationalMonicCyclicAction
