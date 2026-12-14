import IPRADerivations.Algebra.DividedPowers.OrdinaryInverse
import IPRADerivations.Algebra.DividedPowers.TableRestriction
import IPRADerivations.Algebra.FiniteSeries.Indeterminate
import IPRADerivations.Algebra.FiniteSeries.ScaleResidue
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Halving

/-! # The polynomial for a rational action on the translated parameter

With T the indeterminate and U the polynomial recovering x from T,
the source velocity is 2T + aU. Use the same inverse of B in both
target coordinates, then recover the second coordinate by halving
the difference between the target velocity and a times its first
coordinate. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (halfUnit subst_halfUnit twice_half_mod)
open Coefficients
open TableRing (atLength)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def inverseTwo (q F R S N : PTm n) :=
  jetScale q F N (halfUnit q) (jetUnit q F R S N)
omit [Coefficients] in
ipra_subst inverseTwo [subst_jetScale, subst_halfUnit, subst_jetUnit]

def rationalAction (q F R S d a U A B C : PTm n) :=
  let N := succ d
  let T := indeterminateJet q F R S N
  let I := inverseUnit q F R S N B
  let e := jetConst q F N a
  let add := jetAdd q F N
  let mul := jetMul q F R S N
  let v := add (add T T) (mul e U)
  let V := mul (mul I I) (mul C v)
  mul (inverseTwo q F R S N) (add V (jetScale q F N (pred q) (mul e (mul I A))))
omit [Coefficients] in
ipra_subst rationalAction [subst_jetMul, subst_jetAdd, subst_jetScale, subst_jetConst,
  subst_indeterminateJet, subst_inverseUnit, subst_inverseTwo]

variable [ModularCoefficients] (c : TableContext Γ)

theorem inverse_two (odd : Γ ⊢[PRAAx] rem c.q two ≐ one) :
    ofJet c (inverseTwo c.q c.F c.R c.S c.N) * 2 = 1 := by
  have pos := table_modulus_pos c
  have dbl : Γ ⊢[PRAAx] halfUnit c.q + halfUnit c.q ≐ two * halfUnit c.q := by ipra_ring
  have eq := (congrAp2 remF dbl (.eqRefl c.q)).eqTrans (twice_half_mod c.q pos odd)
  rw [_root_.mul_two, ← of_jet_add, ← of_jet_one c]
  refine of_jet_congr c ((jet_scale_add _ _ _ _ _ _ pos).eqSymm.eqTrans ?_)
  exact (jet_scale_residue _ _ _ _ _ _ pos eq).eqTrans (jet_unit_one _ _ _ _ _ c.hq c.hF c.hR)

theorem of_jet_rational_action (a U A B C : PTm n) :
    let N := succ c.N
    let j := ofJet (atLength c N)
    let T := j (indeterminateJet c.q c.F c.R c.S N)
    let e := j (jetConst c.q c.F N a)
    let I := j (inverseUnit c.q c.F c.R c.S N B)
    let H := j (inverseTwo c.q c.F c.R c.S N)
    j (rationalAction c.q c.F c.R c.S c.N a U A B C) =
      H * (I ^ 2 * (j C * (2 * T + e * j U)) - e * (I * j A)) := by
  dsimp only
  rw [pow_two, _root_.two_mul, sub_eq_add_neg]
  rfl

#print axioms subst_inverseTwo
#print axioms subst_rationalAction
#print axioms inverse_two
#print axioms of_jet_rational_action

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
