import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedFrameBounds
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedBasisChange

/-! # Recovering frames through right factors -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N b k X E J U V : PTm n}

theorem frameTest_factor (hp : Γ ⊢[PRAAx] le one p)
    (hj : Γ ⊢[PRAAx] frameTest p N k J ≐ one) (e : Γ ⊢[PRAAx] mul p N b k E U ≐ J) :
    Γ ⊢[PRAAx] frameTest p b k U ≐ one :=
  frameTest_of (mul_lt k N b (frameInverse p N k J) E hp)
    ((mul_assoc _ _ _ _ _ _ _ hp).eqTrans ((mul_eq _ _ _ _ (.eqRefl _) e).eqTrans (frameInverse_spec hj).andE₂))

theorem factor_width (hp : Γ ⊢[PRAAx] le two p)
    (hj : Γ ⊢[PRAAx] frameTest p N k J ≐ one) (e : Γ ⊢[PRAAx] mul p N b k E U ≐ J) :
    Γ ⊢[PRAAx] le k b :=
  width_le_height hp (frameInverse_spec (frameTest_factor (le_trans Common.one_le_two hp) hj e)).andE₂

theorem recover_factor (hp : Γ ⊢[PRAAx] le two p)
    (he : Γ ⊢[PRAAx] lt E (size p N b)) (hu : Γ ⊢[PRAAx] lt U (size p b b))
    (hj : Γ ⊢[PRAAx] frameTest p N b J ≐ one) (e : Γ ⊢[PRAAx] mul p N b b E U ≐ J) :
    Γ ⊢[PRAAx] mul p N b b J (frameInverse p b b U) ≐ E := by
  have r := frameTest_factor (le_trans Common.one_le_two hp) hj e
  exact (mul_eq _ _ _ _ e.eqSymm (.eqRefl _)).eqTrans
    (mul_restore hp (reverse_inverse hp hu (frameInverse_spec r).andE₂) he)

theorem recover_shared_frame (hp : Γ ⊢[PRAAx] le two p)
    (he : Γ ⊢[PRAAx] lt E (size p N b)) (hu : Γ ⊢[PRAAx] lt U (size p b b))
    (hj : Γ ⊢[PRAAx] frameTest p N b J ≐ one) (e : Γ ⊢[PRAAx] mul p N b b E U ≐ J)
    (v : Γ ⊢[PRAAx] mul p N k b V X ≐ J) :
    Γ ⊢[PRAAx] mul p N k b V (mul p k b b X (frameInverse p b b U)) ≐ E :=
  (mul_assoc _ _ _ _ _ _ _ (le_trans Common.one_le_two hp)).eqSymm.eqTrans
    ((mul_eq _ _ _ _ v (.eqRefl _)).eqTrans (recover_factor hp he hu hj e))

#print axioms frameTest_factor
#print axioms factor_width
#print axioms recover_factor
#print axioms recover_shared_frame

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
