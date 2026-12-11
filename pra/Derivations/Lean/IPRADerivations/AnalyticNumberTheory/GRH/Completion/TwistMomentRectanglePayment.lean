import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Arithmetic.DyadicCharacterIntervals
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistMomentRectangle

/-!
# Energy and square bounds for the dyadic character rectangles

The signed rectangle magnitude uses the same packed shifted rows as the
signed square-energy inequality. When a rectangle has height `R`, length
`L`, and square bound `m L R`, the guards `m ≤ 2R`, `L ≤ m`, and `m ≤ B²`
bound its magnitude by `2RB`. A square endpoint of side `h` with square
bound `m h²` has magnitude at most `hB`.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistMomentRectanglePayment

open_ipra
open DyadicCharacterIntervals (rectangleAbs shiftedWindow)
open TwistMomentRectangle (signedSum squareEnergy signed_prefix_square_of_energy)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The rectangle magnitude is the absolute value of the signed fold of its shifted rows. -/
theorem rectangle_abs_eq_signed_sum (f g : PTm 2) (s R L x : PTm n) :
    Γ ⊢[PRAAx] rectangleAbs f g s R L x ≐
      zabs (signedSum ⟨shiftedWindow f, shiftedWindow g⟩ R (pairT L (pairT s x))) :=
  .eqRefl _

/-- A complete energy bound for the actual shifted windows bounds the rectangle square. -/
theorem rectangle_square_of_energy (f g : PTm 2) (s R L m x : PTm n)
    (hR : Γ ⊢[PRAAx] le R m)
    (hE : Γ ⊢[PRAAx] le (squareEnergy ⟨shiftedWindow f, shiftedWindow g⟩ m (pairT L (pairT s x)))
      (m*L)) :
    let A := rectangleAbs f g s R L x
    Γ ⊢[PRAAx] le (A*A) (m*L*R) := by
  have read := rectangle_abs_eq_signed_sum (Γ := Γ) f g s R L x
  exact le_congr (congrMul read.eqSymm read.eqSymm) (mul_comm R (m*L))
    (signed_prefix_square_of_energy _ R m (pairT L (pairT s x)) (m*L) hR hE)

/-- At height `R` within a factor of two of `m`, the rectangle magnitude
is bounded by `2RB` using its square bound. -/
theorem average_payment (f g : PTm 2) (s R L m B x : PTm n)
    (hmR : Γ ⊢[PRAAx] le m (two*R)) (hL : Γ ⊢[PRAAx] le L m)
    (hmB : Γ ⊢[PRAAx] le m (B*B))
    (hSq : Γ ⊢[PRAAx] le (rectangleAbs f g s R L x*rectangleAbs f g s R L x) (m*L*R)) :
    Γ ⊢[PRAAx] le (rectangleAbs f g s R L x) (two*R*B) := by
  have size := mul_le_mul_right R (Common.mul_le_mul hmR (le_trans hL hmB))
  apply Common.le_of_sq_le
  ipra_le! with [hSq, size]

/-- A square endpoint rectangle at any start has magnitude at most `hB`. -/
theorem endpoint_payment (f g : PTm 2) (s h m B x : PTm n)
    (hmB : Γ ⊢[PRAAx] le m (B*B))
    (hSq : Γ ⊢[PRAAx] le (rectangleAbs f g s h h x*rectangleAbs f g s h h x) (m*h*h)) :
    Γ ⊢[PRAAx] le (rectangleAbs f g s h h x) (h*B) := by
  apply Common.le_of_sq_le
  ipra_le! with [hSq, hmB]

#print axioms rectangle_abs_eq_signed_sum
#print axioms rectangle_square_of_energy
#print axioms average_payment
#print axioms endpoint_payment

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistMomentRectanglePayment
