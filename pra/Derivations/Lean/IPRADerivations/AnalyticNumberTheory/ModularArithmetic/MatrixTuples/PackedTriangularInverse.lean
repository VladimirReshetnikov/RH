import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSupportedUnits
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedHorizontalParts

/-! # Inverting a diagonal block of a triangular frame

Restrict a left inverse to the first block. A one-sided inverse of a
square matrix is two-sided, by solving the zero-target equation for
the inverse itself. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N m t D Z T L : PTm n}

theorem reverse_inverse (hp : Γ ⊢[PRAAx] le two p)
    (hd : Γ ⊢[PRAAx] lt D (size p m m))
    (e : Γ ⊢[PRAAx] mul p m m m L D ≐ unit p m) :
    Γ ⊢[PRAAx] mul p m m m D L ≐ unit p m := by
  have r := frameInverse_spec (frame_of_trivial_target (le_trans Common.one_le_two hp)
    (trivial_target_zero m hp e))
  have a := (frame_recovers hp r.andE₂ hd).eqSymm.eqTrans
    ((mul_eq _ _ _ _ (.eqRefl _) e).eqTrans (mul_unit hp r.andE₁))
  exact (mul_eq _ _ _ _ a (.eqRefl _)).eqTrans r.andE₂

theorem triangular_frame (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] N ≐ m+t)
    (e : Γ ⊢[PRAAx] frameTest p N N (triangular p N m t D Z T) ≐ one) :
    Γ ⊢[PRAAx] frameTest p m m D ≐ one := by
  have h := le_trans Common.one_le_two hp
  have r := frameInverse_spec e
  have a := (horizontal_inverse_parts hp hn (vertical_lt m D zero h hn)
    (vertical_lt t Z T h hn) r.andE₁ r.andE₂).andE₁.andE₁
  have b := horizontal_parts h hn (upperPart_lt m t N
    (frameInverse p N N (triangular p N m t D Z T)) h)
  refine frameTest_of b.andE₁ (Prf.eqTrans ?_ a)
  refine (add_zero h (mul_lt _ _ _ _ _ h)).eqSymm.eqTrans ?_
  exact (add_eq _ _ _ (.eqRefl _) (mul_zero _ _ _ _ h).eqSymm).eqTrans
    ((mul_horizontal_vertical _ _ _ _ h hn b.andE₁).eqSymm.eqTrans
      (mul_eq _ _ _ _ b.andE₂.andE₂ (.eqRefl _)))

#print axioms reverse_inverse
#print axioms triangular_frame

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
