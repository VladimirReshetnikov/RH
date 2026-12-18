import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalScaledLower
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.NaturalProducts

/-! # Averaged bounds with multiplicative loss and additive error

The allowance for the additive error is independent of the main
term. The two terms can be paid at a stronger common scale. -/

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 15500

namespace LeanProofs.IPRA.Analysis.RationalEnergyComparison

open_ipra
open GaussianRationalSyntheticBounds (natCode natCode_multiply natCode_add natCode_nonnegative
  natCode_order add_monotone)
open RationalArgmin (rationalLE rationalLE_congr transitive)
open RationalArithmetic (add multiply multiply_monotone)
open RationalAlgebra (multiply_congr multiply_add)
open RationalNaturalProducts (multiply_interchange)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D d J k t a X Y ε : PTm n}

theorem average_scale (pos : Γ ⊢[PRAAx] le one J) (hd : Γ ⊢[PRAAx] le one D)
    (room : Γ ⊢[PRAAx] le (d*t) (D*(J*a)))
    (h : Γ ⊢[PRAAx] rationalLE (multiply (natCode D) (multiply (natCode J) Y)) (natCode t)) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode d) Y) (natCode a) := by
  apply cancel_scale pos
  apply cancel_scale hd
  have step := multiply_monotone _ _ _ (natCode_nonnegative d) h
  refine transitive (rationalLE_congr ((multiply_interchange _ _ _).eqTrans
    (multiply_congr (.eqRefl _) (multiply_interchange _ _ _))) (natCode_multiply _ _) step) ?_
  exact rationalLE_congr (.eqRefl _) ((natCode_multiply _ _).eqSymm.eqTrans
    (multiply_congr (.eqRefl _) (natCode_multiply _ _).eqSymm)) (natCode_order _ _ room)

theorem average_product (pos : Γ ⊢[PRAAx] le one J) (hd : Γ ⊢[PRAAx] le one D)
    (room : Γ ⊢[PRAAx] le (k*d) D)
    (lower : Γ ⊢[PRAAx] rationalLE (multiply (natCode J) Y) (multiply (natCode k) X))
    (upper : Γ ⊢[PRAAx] rationalLE (multiply (natCode D) X) (natCode (J*a))) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode d) Y) (natCode a) := by
  have lo := rationalLE_congr (.eqRefl _) (multiply_interchange _ _ _)
    (multiply_monotone _ _ _ (natCode_nonnegative D) lower)
  have hi := rationalLE_congr (.eqRefl _) (natCode_multiply _ _)
    (multiply_monotone _ _ _ (natCode_nonnegative k) upper)
  refine average_scale pos hd ?_ (transitive lo hi)
  exact le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_right (J*a) room)

theorem average_allowance (pos : Γ ⊢[PRAAx] le one J) (hd : Γ ⊢[PRAAx] le one D)
    (room : Γ ⊢[PRAAx] le (two*k*d) D)
    (lower : Γ ⊢[PRAAx] rationalLE (multiply (natCode J) Y) (multiply (natCode k) (add X ε)))
    (upper : Γ ⊢[PRAAx] rationalLE (multiply (natCode D) X) (natCode (J*a)))
    (error : Γ ⊢[PRAAx] rationalLE (multiply (natCode D) ε) (natCode (J*a))) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode d) Y) (natCode a) := by
  have sum := rationalLE_congr (multiply_add _ _ _).eqSymm (natCode_add _ _)
    (add_monotone _ _ _ _ upper error)
  have lo := rationalLE_congr (.eqRefl _) (multiply_interchange _ _ _)
    (multiply_monotone _ _ _ (natCode_nonnegative D) lower)
  have hi := rationalLE_congr (.eqRefl _) (natCode_multiply _ _)
    (multiply_monotone _ _ _ (natCode_nonnegative k) sum)
  refine average_scale pos hd ?_ (transitive lo hi)
  exact le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_right (J*a) room)

#print axioms average_product
#print axioms average_allowance

end LeanProofs.IPRA.Analysis.RationalEnergyComparison
