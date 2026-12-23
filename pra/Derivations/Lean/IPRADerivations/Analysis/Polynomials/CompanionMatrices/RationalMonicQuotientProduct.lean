import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalFullRank
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicNormValuation
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicQuotientAction

/-! # Divide by the first factor of a nonzero norm product

Regularity of the first factor follows from nonvanishing of the
product even when the middle exponent vanishes. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.Analysis.RationalMonicAction

open_ipra
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianPolynomialMonicCompanion (rowShape)
open RationalMonicPowerProduct (element product_eq)
open RationalMonicScalarNorm (norm)
open RationalPrimeValuation (nonzero)
open RationalPrimeFactors (factors)
open RationalScalarRows (rows)
open RationalSquareComposition (mul same)

variable {n : ℕ} {Γ : List (Fm PTm n)} (F D G Z m u : PTm n)

theorem outer_nonzero
    (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (hd : Γ ⊢[PRAAx] rowShape D m zero)
    (hg : Γ ⊢[PRAAx] rowShape G m zero) (hz : Γ ⊢[PRAAx] rowShape Z m zero)
    (hn : Γ ⊢[PRAAx] nonzero (norm F (element F D G Z m u) m)) :
    Γ ⊢[PRAAx] nonzero (norm F D m) ⋏ nonzero (norm F Z m) := by
  have h := (RationalPrimeValuation.nonzero_iff_of_rationalEq
    (product_eq F D G Z m u hm len hf hd hg hz)).iffMp hn
  have e := factors _ _ h
  exact .andI (factors _ _ e.andE₁).andE₁ e.andE₂

theorem first_nonzero
    (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (hd : Γ ⊢[PRAAx] rowShape D m zero)
    (hg : Γ ⊢[PRAAx] rowShape G m zero) (hz : Γ ⊢[PRAAx] rowShape Z m zero)
    (hn : Γ ⊢[PRAAx] nonzero (norm F (element F D G Z m u) m)) :
    Γ ⊢[PRAAx] nonzero (norm F D m) :=
  (outer_nonzero F D G Z m u hm len hf hd hg hz hn).andE₁

theorem quotient_list_of_product (X : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (hx : Γ ⊢[PRAAx] rowShape X m zero)
    (hd : Γ ⊢[PRAAx] rowShape D m zero) (hg : Γ ⊢[PRAAx] rowShape G m zero)
    (hz : Γ ⊢[PRAAx] rowShape Z m zero)
    (hn : Γ ⊢[PRAAx] nonzero (norm F (element F D G Z m u) m)) :
    Γ ⊢[PRAAx] same (action F X m)
      (mul (action F D m) (action F (rows (quotientList F X D m) m) m) m) m :=
  quotient_list F X D m hm len hf hx hd (RationalFullRank.full_of_nonzero _ _
    (first_nonzero F D G Z m u hm len hf hd hg hz hn))

#print axioms outer_nonzero
#print axioms first_nonzero
#print axioms quotient_list_of_product

end LeanProofs.IPRA.Analysis.RationalMonicAction
