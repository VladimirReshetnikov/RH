import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFlatBlock
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassRowMember
import IPRADerivations.Foundations.BoundedSumTerms

/-! # The contribution of one class to the rectangular count

Trim the zero tail at the class's own word bound. The remaining
sum is the zero-coset count in the lattice of that class. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.BoundedSumTerms
open RationalGaugeMinimum (balanceBound)
open RationalBlockTriangular (zeroMat)

variable {Γ : List (Fm PTm 1)} {E e d D i : PTm 1}

theorem flatBlock_active (v : PTm 1) (ord : Γ ⊢[PRAAx] orderData E e d D)
    (on : Γ ⊢[PRAAx] classBit E e d D i ≐ one) :
    Γ ⊢[PRAAx] inst2 flatBlock i (flatBlockData E e d D v) ≐
      rescaledCount E e d D (balanceBound d D e) v (classBasis d D i) (zeroMat d one) := by
  have bound := rowLimit_le_wordLimit v ord on
  rw [rescaled_rows]
  refine (flatBlock_at E e d D v i).eqTrans
    ((sum_cut_of_terms _ bound ?_).eqTrans (sum_congr_of_terms _ _ _ _ _ ?_))
  · intro k
    ipra_enter [hk] with [bound]
    have inside := lt_congr (.eqRefl _) (eq_add_of_le bound).eqSymm (Order.add_lt_add_left _ hk)
    exact (flatCell_at E i inside).eqTrans (classRow_tail E (le_add_right _ _))
  · intro k
    ipra_enter [hk] with [bound,on]
    exact (flatCell_at E i (lt_of_lt_of_le hk bound)).eqTrans (classRow_member on hk)

theorem flatBlock_inactive {n : ℕ} {Δ : List (Fm PTm n)} {E e d D i : PTm n}
    (v : PTm n) (off : Δ ⊢[PRAAx] classBit E e d D i ≐ zero) :
    Δ ⊢[PRAAx] inst2 flatBlock i (flatBlockData E e d D v) ≐ zero := by
  refine (flatBlock_at E e d D v i).eqTrans (sum_zero_of_bounded _ _ _ ?_)
  ipra_enter [hk] with [off] using [subst_flatCellData,subst_classBit,subst_wordLimit]
  exact (flatCell_at _ _ hk).eqTrans (classRow_inactive _ _ off)

#print axioms flatBlock_active
#print axioms flatBlock_inactive

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
