import IPRADerivations.Algebra.DividedPowers.QuadraticWeight
import IPRADerivations.Algebra.FiniteSeries.MonicUnitAction
import IPRADerivations.Algebra.FiniteSeries.CoordinateEvaluation

/-! # Quadratic correction after packed evaluation

A base coefficient β may be an unreduced code. Evaluation at X
already gives a fixed representative, and transports −pβ/2. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Coefficients

variable [Coefficients] [CoordinateCoefficients] [MonicCoefficients]
  {n : ℕ} {Γ : List (Fm PTm n)} (c : TableContext Γ)

theorem packed_eval_fixed (X D β : PTm n) :
    FixedCoefficient c (inst2 packedEvalBody β (packedEvalData c.q c.F c.R c.S X D)) := by
  have eval := monic_eval_at (Γ := Γ) c.q c.F c.R c.S X D β
  refine (MonicCoefficients.monic_unit_action _ _ _ _ _ c.hq c.hF c.hR).eqTrans ?_
  exact (scalar_right_congr _ _ _ eval).eqTrans
    ((monic_eval_reduced _ _ _ _ _ _ _ (table_modulus_pos c)).eqTrans eval.eqSymm)

theorem packed_quadratic_balance [ModularCoefficients] (X D p δ α β : PTm n)
    (hn : Γ ⊢[PRAAx] le one c.N) (odd : Γ ⊢[PRAAx] rem c.q two ≐ one)
    (square : Γ ⊢[PRAAx] coeffMul c.q c.F c.R c.S α α ≐
      coeffScale c.q c.F (pred c.q) (coeffScalar c.q c.F c.R c.S δ)) :
    let x := packedEvalData c.q c.F c.R c.S X D
    let B := inst2 packedEvalBody β x
    let H := inst2 packedEvalBody (quadraticWeight c.q D p β) x
    let e := quadraticShift c.q c.F δ B
    let w := quadraticCorrection c.q c.F δ B
    let L := coeffScale c.q c.F
    Γ ⊢[PRAAx] L (pred c.q) e ≐ L two w ⋏
      coeffAdd c.q c.F (L p w) (coeffMul c.q c.F c.R c.S (coeffPower c.q c.F c.R c.S α two) H) ≐
        L δ H := by
  intro x B H e w L
  have scale := monic_eval_scales c.q c.F c.R c.S X D (table_modulus_pos c)
  have map := map_quadratic_weight packedEvalBody c.q D c.F x p β scale
  have bal := quadratic_balance c p δ α B hn odd (packed_eval_fixed c X D β) square
  refine .andI bal.andE₁ ?_
  refine (sum_congr _ _ (.eqRefl _) (mul_pair_congr _ _ _ _ (.eqRefl _) map)).eqTrans ?_
  exact bal.andE₂.eqTrans (scalar_right_congr _ _ _ map.eqSymm)

#print axioms packed_eval_fixed
#print axioms packed_quadratic_balance

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
