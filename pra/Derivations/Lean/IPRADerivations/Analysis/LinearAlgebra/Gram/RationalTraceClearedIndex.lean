import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceMinorBound
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderScale

/-! # Keep the denominator of a frame minor in the section index

If the volume formula reads k |S| = δ |C|, the usual index
equation holds with k times the section determinant. Its last
pairing factor is unchanged.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open GaussianRationalL1 (scalarAbs)
open GaussianRationalSyntheticBounds (natCode natCode_multiply natCode_congr)
open PairedDiscriminants (magnitude)
open RationalAbsoluteProduct (abs_mul)
open RationalAlgebra (multiply_associative)
open RationalArgmin (rationalEq denominator_positive)
open RationalArithmetic (multiply)
open RationalBorderScale (abs_natCode)
open RationalDivision (rationalEq_trans rationalEq_multiply_congr rationalEq_refl
  rationalEq_symm rationalEq_of_eq)
open RationalLocalSmith (nonzero_multiply_iff)
open RationalPrimeValuation (nonzero)
open RationalSplitFractions (split_eq)
open RationalSupMetric (denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {J D E S U C H δ k i j P M : PTm n}

theorem scaled_abs (k J : PTm n) :
    Γ ⊢[PRAAx] rationalEq (scalarAbs (multiply (natCode k) J))
      (multiply (natCode k) (scalarAbs J)) :=
  rationalEq_trans (abs_mul _ _) (rationalEq_multiply_congr (abs_natCode k) (rationalEq_refl _))

theorem cleared_index
    (gram : Γ ⊢[PRAAx] rationalEq D (multiply (multiply U U) H))
    (lift : Γ ⊢[PRAAx] rationalEq (scalarAbs S) (multiply (scalarAbs J) (scalarAbs U)))
    (chart : Γ ⊢[PRAAx] rationalEq (multiply (natCode k) (scalarAbs S))
      (multiply (natCode δ) (scalarAbs C)))
    (ambient : Γ ⊢[PRAAx] rationalEq
      (multiply (multiply (scalarAbs C) (scalarAbs C)) (scalarAbs H)) (scalarAbs E)) :
    Γ ⊢[PRAAx] indexEquation (multiply (natCode k) J) D E δ := by
  have scaled := scaled_abs (Γ := Γ) k S
  refine lift_index gram (rationalEq_trans scaled ?_) (rationalEq_trans scaled chart) ambient
  exact rationalEq_trans (rationalEq_multiply_congr (rationalEq_refl _) lift)
    (rationalEq_trans (rationalEq_of_eq (multiply_associative _ _ _).eqSymm)
      (rationalEq_multiply_congr (rationalEq_symm (scaled_abs _ _)) (rationalEq_refl _)))

theorem scaled_factor (k : PTm n)
    (fac : Γ ⊢[PRAAx] i*j*P*denominatorOf J ≐ magnitude J) :
    let A := multiply (natCode k) J
    Γ ⊢[PRAAx] i*(k*j)*P*denominatorOf A ≐ magnitude A := by
  intro A
  have unit := (natCode_multiply (Γ := Γ) one k).eqTrans (natCode_congr (one_mul _))
  have abs := rationalEq_trans (scaled_abs (Γ := Γ) k J)
    (rationalEq_multiply_congr (rationalEq_of_eq unit.eqSymm) (rationalEq_refl _))
  have eq := split_eq (A := one) (C := k) (Y := magnitude J) (Z := magnitude A)
    (le_refl one) (le_refl one) (denominator_positive J) (denominator_positive A)
    abs (rationalEq_refl _) (rationalEq_refl _) (rationalEq_refl _) (rationalEq_refl _)
  ipra_rw [← fac] at eq
  apply Common.mul_cancel_eq (Common.pos_of_one_le (denominator_positive J))
  exact (show Γ ⊢[PRAAx] denominatorOf J*(i*(k*j)*P*denominatorOf A) ≐
    one*k*(i*j*P*denominatorOf J)*denominatorOf A by ipra_ring).eqTrans
      (eq.eqSymm.eqTrans (by ipra_ring))

theorem cleared_section_bound (hk : Γ ⊢[PRAAx] le one k) (nz : Γ ⊢[PRAAx] nonzero J)
    (eq : Γ ⊢[PRAAx] indexEquation (multiply (natCode k) J) D E δ)
    (fac : Γ ⊢[PRAAx] i*j*P*denominatorOf J ≐ magnitude J)
    (cap : Γ ⊢[PRAAx] le (pw δ two * magnitude E) (pw M two * pw P two * denominatorOf E)) :
    Γ ⊢[PRAAx] le (pw (i*(k*j)) two * magnitude D) (pw M two * denominatorOf D) := by
  have pos := RationalBorderMetric.nonzero_of_abs hk (abs_natCode k)
  exact section_minor_bound ((nonzero_multiply_iff _ _).iffMpr (.andI pos nz))
    eq (scaled_factor k fac) cap

#print axioms cleared_index
#print axioms cleared_section_bound

end LeanProofs.IPRA.Analysis.RationalMetricGraph
