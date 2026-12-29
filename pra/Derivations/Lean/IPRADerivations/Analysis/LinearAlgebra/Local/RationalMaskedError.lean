import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalUniformError
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFactoredMask

/-! # Rational errors under a common Boolean mask

Only the selected entries need an error bound. A Boolean factor in
a natural multiplicity can also be moved outside the weighted term. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalMatrixAlgebra

open_ipra
open LeanProofs.IPRA.Foundations.BooleanBits (Bit band)
open GaussianEuclideanDistanceName (fraction_order)
open RationalAbsoluteProduct (abs_sub_le)
open RationalAlgebra (multiply_congr)
open RationalArithmetic (multiply)
open RationalDivision (multiply_zero_left rationalEq_refl)
open RationalFiniteSum (near subst_near)
open RationalGaussianEmbedding (scalarZero)
open RationalOrderLaws (rationalLE_of_add_nonneg)
open RationalSignedInteger (natCode natCode_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {b t X Y T : PTm n}

theorem near_mask (ht : Γ ⊢[PRAAx] le one T) (hb : Γ ⊢[PRAAx] Bit b)
    (h : Γ ⊢[PRAAx] b ≐ one ⟶ near X Y T) :
    Γ ⊢[PRAAx] near (condVal b X scalarZero) (condVal b Y scalarZero) T := by
  ipra_cases hb as [off,on] with [ht,h]
  · ipra_rw [condVal_zero (tVal := X) off,condVal_zero (tVal := Y) off] using [subst_near]
    have pos := fraction_order zero one one T (le_refl one) ht
      (le_congr (mul_zero T).eqSymm (.eqRefl _) (zero_le _))
    have e := rationalLE_of_add_nonneg (a := scalarZero) pos (rationalEq_refl _)
    exact abs_sub_le e e
  ipra_rw [condVal_one (tVal := X) on,condVal_one (tVal := Y) on] using [subst_near]
  exact h.impE on

theorem natCode_band_weight (b W : PTm n) (ht : Γ ⊢[PRAAx] Bit t) :
    Γ ⊢[PRAAx] multiply (natCode (band b t)) W ≐ condVal t (multiply (natCode b) W) scalarZero := by
  ipra_cases ht as [off,on]
  · exact ipra_chain [multiply_congr (natCode_congr (mul_eq_zero_of_right (a := b) off)) (.eqRefl W),
      multiply_zero_left W,← condVal_zero off]
  have e := (congrMul (.eqRefl b) on).eqTrans (Common.mul_one_right b)
  exact ipra_chain [multiply_congr (natCode_congr e) (.eqRefl W),← condVal_one on]

#print axioms near_mask
#print axioms natCode_band_weight

end LeanProofs.IPRA.Analysis.RationalMatrixAlgebra
