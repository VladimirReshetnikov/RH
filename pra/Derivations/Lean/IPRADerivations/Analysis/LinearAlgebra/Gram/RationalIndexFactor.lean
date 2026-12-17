import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalDiscriminantBounds
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalSmith

/-! # Retain all three integral factors of a nonzero rational product -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open GaussianRationalL1 (scalarAbs)
open PairedDiscriminants (magnitude)
open RationalAbsoluteProduct (abs_split)
open RationalArgmin (rationalEq denominator_positive)
open RationalArithmetic (multiply)
open RationalDivision (rationalEq_symm rationalEq_refl)
open RationalLocalSmith (nonzero_multiply_iff)
open RationalPrimeValuation (nonzero)
open RationalPrimeValuationOrder (nonzero_of_rationalEq)
open RationalSplitFractions (split_eq)
open RationalSupMetric (denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {J A T U : PTm n}

theorem index_exact (nz : Γ ⊢[PRAAx] nonzero J)
    (eq : Γ ⊢[PRAAx] rationalEq J (multiply (multiply A T) U))
    (ha : Γ ⊢[PRAAx] denominatorOf A ≐ one)
    (ht : Γ ⊢[PRAAx] denominatorOf T ≐ one)
    (hu : Γ ⊢[PRAAx] denominatorOf U ≐ one) :
    Γ ⊢[PRAAx] le one (magnitude U) ⋏
      magnitude A * magnitude T * magnitude U * denominatorOf J ≐ magnitude J := by
  have pos : Γ ⊢[PRAAx] le one (magnitude U) :=
    ((nonzero_multiply_iff _ _).iffMp (nonzero_of_rationalEq nz (rationalEq_symm eq))).andE₂
  have clear := split_eq (A := magnitude A) (C := magnitude T) (Y := magnitude U) (Z := magnitude J)
    (denominator_positive A) (denominator_positive T) (denominator_positive U) (denominator_positive J)
    (abs_split eq) (rationalEq_refl (scalarAbs A)) (rationalEq_refl (scalarAbs T))
    (rationalEq_refl (scalarAbs U)) (rationalEq_refl (scalarAbs J))
  have den := congrMul (.eqRefl (magnitude J)) (congrMul (congrMul ha ht) hu)
  refine .andI pos ?_
  exact clear.eqSymm.eqTrans (den.eqTrans (by ipra_ring))

theorem drop_factor {i p d j : PTm n} (ok : Γ ⊢[PRAAx] le one p ⋏ i*p*d ≐ j) :
    Γ ⊢[PRAAx] le (i*d) j :=
  le_congr (congrMul (Common.mul_one_right _) (.eqRefl _)) ok.andE₂
    (mul_le_mul_right d (mul_le_mul_left i ok.andE₁))

theorem index_factor (nz : Γ ⊢[PRAAx] nonzero J)
    (eq : Γ ⊢[PRAAx] rationalEq J (multiply (multiply A T) U))
    (ha : Γ ⊢[PRAAx] denominatorOf A ≐ one)
    (ht : Γ ⊢[PRAAx] denominatorOf T ≐ one)
    (hu : Γ ⊢[PRAAx] denominatorOf U ≐ one) :
    Γ ⊢[PRAAx] le (magnitude A * magnitude T * denominatorOf J) (magnitude J) := by
  exact drop_factor (index_exact nz eq ha ht hu)

#print axioms index_exact
#print axioms index_factor

end LeanProofs.IPRA.Analysis.RationalMetricGraph
