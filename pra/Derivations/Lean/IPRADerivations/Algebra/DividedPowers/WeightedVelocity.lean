import IPRADerivations.Algebra.DividedPowers.RationalVelocity
import IPRADerivations.Algebra.DividedPowers.WeightHom

/-! # Velocity after passing to ordinary coefficients

The weight homomorphism fixes the constant coefficient a and
commutes with both coordinate rescalings. -/

set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

open TableRing

variable [ModularCoefficients] (c : TableContext Γ) (w : PTm 2) (t : PTm n)

theorem weight_map_velocity (a x y : PTm n)
    (hw : Γ ⊢[PRAAx] inst2 w zero t ≐ one)
    (hm : ∀ X Y, let W := jetWeights w c.q c.F c.N t
      Γ ⊢[PRAAx] W (tableMul c.q c.F c.R c.S c.N X Y) ≐ jetMul c.q c.F c.R c.S c.N (W X) (W Y)) :
    let A := jetConst c.q c.F c.N a
    let W := jetWeights w c.q c.F c.N t
    weightMap c w t (ofTable c (velocity c.q c.F c.R c.S c.N A x y)) =
      2 * ofJet c (W y) + ofJet c A * ofJet c (W x) := by
  intro A W
  have e := congrArg (weightHom c w t hw hm) (of_table_velocity c c.N A x y (le_refl _))
  rw [map_add, map_mul, map_ofNat, map_mul] at e
  exact e.trans (congrArg (fun b => 2 * ofJet c (W y) + b * ofJet c (W x)) (weight_map_const c w t a hw))

theorem weight_map_velocity_rescale (a z x y : PTm n)
    (hw : Γ ⊢[PRAAx] inst2 w zero t ≐ one)
    (hm : ∀ X Y, let W := jetWeights w c.q c.F c.N t
      Γ ⊢[PRAAx] W (tableMul c.q c.F c.R c.S c.N X Y) ≐ jetMul c.q c.F c.R c.S c.N (W X) (W Y)) :
    let A := jetConst c.q c.F c.N a
    let W := jetWeights w c.q c.F c.N t
    let D := jetRescale c.q c.F c.R c.S c.N z
    weightMap c w t (ofTable c (velocity c.q c.F c.R c.S c.N A (D x) (D y))) =
      2 * ofJet c (D (W y)) + ofJet c A * ofJet c (D (W x)) := by
  intro A W D
  exact (weight_map_velocity c w t a (D x) (D y) hw hm).trans
    (congrArg₂ (fun X Y => 2 * Y + ofJet c A * X) (weight_map_rescale c w t z x)
      (weight_map_rescale c w t z y))

#print axioms weight_map_velocity
#print axioms weight_map_velocity_rescale

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
