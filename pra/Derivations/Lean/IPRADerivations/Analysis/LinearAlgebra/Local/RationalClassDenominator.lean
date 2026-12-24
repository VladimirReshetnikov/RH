import IPRADerivations.Analysis.LinearAlgebra.Local.RationalAdjugateColumn
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealClassList
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalImageTransport
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalNaturalCongruence
import IPRADerivations.AnalyticNumberTheory.Primes.Elementary.Primes

/-! # A common denominator for the bounded ideal representatives

A full integral lattice contains every integral column scaled by
a multiple of its index. The factorial of the class bound therefore
sends the unit into every active representative. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (factorial_positive factorial_quotient)
open RationalCosetCode (latticeMem code_zero_of_product)
open RationalGaugeMinimum (image_adjugate)
open RationalImageTransport (integer_scale)
open RationalIntegralAdjugate (weight)
open RationalIntegralBlocks (integerRect integer_mul)
open RationalMatrixAlgebra (matEq_symm matEq_trans)
open RationalMatrixScaling (scaleMat)
open RationalMatrixValuation (nat_scale_mul nat_scale_congr)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A X C j : PTm n}

def classDenominator (d D : PTm n) := Products.fact (classBound d D)

ipra_subst classDenominator [Products.fact,subst_classBound]

theorem classDenominator_pos (d D : PTm n) :
    Γ ⊢[PRAAx] le one (classDenominator d D) :=
  factorial_positive _

theorem lattice_of_index_dvd (ia : Γ ⊢[PRAAx] integerRect A d d)
    (pa : Γ ⊢[PRAAx] le one (weight A d)) (hd : Γ ⊢[PRAAx] le one d)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (h : Γ ⊢[PRAAx] dvd (weight A d) C) :
    Γ ⊢[PRAAx] latticeMem A d (scaleMat (natCode C) X d one) := by
  let k := quo C (weight A d)
  have ib := RationalIntegralAdjugate.integral ia pa
  refine code_zero_of_product ia pa hd (integer_scale C ix)
    (integer_mul ib (integer_scale k ix)) (matEq_symm ?_)
  exact ipra_chain matEq_trans [
    image_adjugate (scaleMat (natCode k) X d one) ia pa,
    nat_scale_mul (weight A d) k X d one,
    nat_scale_congr X d one (factor_of_dvd h).eqSymm]

theorem ideal_denominator (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (h : Γ ⊢[PRAAx] dvd (weight A d) C) :
    Γ ⊢[PRAAx] latticeMem A d (scaleMat (natCode C) e d one) :=
  lattice_of_index_dvd a.andE₁ a.andE₂.andE₁ ord.andE₂.andE₂.andE₂.andE₂ ord.andE₂.andE₂.andE₁ h

theorem class_denominator (ord : Γ ⊢[PRAAx] orderData E e d D)
    (hit : Γ ⊢[PRAAx] classBit E e d D j ≐ one) :
    Γ ⊢[PRAAx] latticeMem (classBasis d D j) d (scaleMat (natCode (classDenominator d D)) e d one) := by
  ipra_rcases class_entry ord hit as ⟨_,a,bound⟩
  exact ideal_denominator ord a (dvd_of_multiple (factorial_quotient _ _ a.andE₂.andE₁ bound).eqSymm)

#print axioms subst_classDenominator
#print axioms classDenominator_pos
#print axioms lattice_of_index_dvd
#print axioms ideal_denominator
#print axioms class_denominator

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
