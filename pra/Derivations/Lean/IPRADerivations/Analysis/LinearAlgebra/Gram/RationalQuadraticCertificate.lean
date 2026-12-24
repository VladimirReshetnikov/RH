import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalQuadraticField
import IPRADerivations.Core.OrderTactics
import IPRADerivations.DiophantineNumberTheory.FourSquaresTwice

/-! # Quadratic trace tables computed from the discriminant

For d + 1 = 4c the four-square witnesses for 2c − 1 supply the frame.
The discriminant equation alone implies the size conditions on c and d. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalQuadratic

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.FourSquares (oddWitness odd_four_squares)
open RationalBlockAlgebraDeterminant (isRatField)
open RationalMetricGraph (TraceOrder)
open RationalStarAlgebraTraceForm (stdCol)

variable {n : ℕ} {Γ : List (Fm PTm n)} {c d : PTm n}

def certificate (c d : PTm n) : TraceOrder n :=
  tables c d (oddWitness c 0) (oddWitness c 1) (oddWitness c 2) (oddWitness c 3)

theorem certificate_valid (disc : Γ ⊢[PRAAx] d+one ≐ two*two*c) :
    Γ ⊢[PRAAx] (certificate c d).valid := by
  have hc := OrderTactics.one_le_of_mul_right (le_congr (.eqRefl _) disc (le_add_left one d))
  have low : Γ ⊢[PRAAx] le (two*c) d := by ipra_le 2 * sl hc + 1 with natEq disc
  have hd := le_trans (le_congr (Common.mul_one_right two) (.eqRefl _) (mul_le_mul_left two hc)) low
  exact order disc (odd_four_squares hc) low hd

theorem certificate_field (disc : Γ ⊢[PRAAx] d+one ≐ two*two*c) :
    Γ ⊢[PRAAx] isRatField (basis c) (stdCol two zero) two :=
  field (d := d) (x := oddWitness c 0) (y := oddWitness c 1)
    (z := oddWitness c 2) (t := oddWitness c 3) (certificate_valid disc)

#print axioms certificate_valid
#print axioms certificate_field

end LeanProofs.IPRA.Analysis.RationalQuadratic
