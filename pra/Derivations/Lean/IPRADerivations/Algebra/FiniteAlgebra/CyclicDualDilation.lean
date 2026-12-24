import IPRADerivations.Algebra.FiniteAlgebra.CyclicDilation
import IPRADerivations.Algebra.FiniteAlgebra.CyclicReduction
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.CofactorInverse

/-! # Moving a unit dilation across the constant coefficient

Dilation fixes the coefficient at zero. Applying it to a product
moves the inverse dilation of the first factor to the second factor.
Only the in-range entries of the inputs matter. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Euler (rem_small)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
  (inverseResidue subst_inverseResidue inverse_residue_mul)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry entry_congr)
open CyclicRing (times)

variable {n : ℕ} {Γ : List (Fm PTm n)} {d u i : PTm n}

theorem dilate_at_zero (u X : PTm n) (hd : Γ ⊢[PRAAx] le two d) :
    Γ ⊢[PRAAx] entry (dilate d u X) zero ≐ entry X zero := by
  have hz : Γ ⊢[PRAAx] lt zero d := le_trans Common.one_le_two hd
  have e := (congrAp2 remF (mul_zero u) (.eqRefl d)).eqTrans (rem_small hd hz)
  exact (dilate_at u X hz).eqTrans (entry_congr (.eqRefl X) e)

theorem dilate_inverse_at (T : PTm n) (hd : Γ ⊢[PRAAx] le two d)
    (hu : Γ ⊢[PRAAx] gcd u d ≐ one) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] entry (dilate d u (dilate d (inverseResidue u d) T)) i ≐ entry T i := by
  have hp := le_trans Common.one_le_two hd
  have unit := (congrAp2 remF (mul_comm u (inverseResidue u d)) (.eqRefl d)).eqTrans
    (inverse_residue_mul u d (Common.pos_of_one_le hp) hu)
  have ix := (Division.rem_mul_congr_all unit (.eqRefl (rem i d))).eqTrans
    ((congrAp2 remF (one_mul i) (.eqRefl d)).eqTrans (rem_small hd hi))
  exact ipra_chain [entry_congr (dilate_comp u (inverseResidue u d) T hp) (.eqRefl i),
    dilate_at (u * inverseResidue u d) T hi, entry_congr (.eqRefl T) ix]

theorem cyclic_dual_dilation (T X : PTm n) (hd : Γ ⊢[PRAAx] le two d)
    (hu : Γ ⊢[PRAAx] gcd u d ≐ one) :
    Γ ⊢[PRAAx] entry (times d T (dilate d u X)) zero ≐
      entry (times d (dilate d (inverseResidue u d) T) X) zero := by
  have hz : Γ ⊢[PRAAx] lt zero d := le_trans Common.one_le_two hd
  let Y := dilate d (inverseResidue u d) T
  have h := rational_coordinate_congr_left (Γ := Γ) (cyclicTensor d) d
    (dilate d u Y) T (dilate d u X) zero (by
      unfold Y
      ipra_bind j hj with [hd,hu] shifting [T] using
        [subst_dilate,subst_inverseResidue,↓Gcd.subst_gcd]
      exact dilate_inverse_at T' hd hu hj)
  exact ipra_chain [
    rational_product_at (cyclicTensor d) d T (dilate d u X) zero hz, ← h,
    ← rational_product_at (cyclicTensor d) d (dilate d u Y) (dilate d u X) zero hz,
    ← entry_congr (dilate_product Y X hd hu) (.eqRefl zero),
    dilate_at_zero u (times d Y X) hd]

#print axioms dilate_at_zero
#print axioms dilate_inverse_at
#print axioms cyclic_dual_dilation

end LeanProofs.IPRA.Algebra.FiniteAlgebra
