import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.GeometricFixedPoint
import IPRADerivations.Combinatorics.WeightedTests.SpreadMassLocalDensity

/-! Cleared geometric factors for bounded prime-ideal exponents. At base A, the sum of inverse powers through h is represented by geom A h divided by A^h. -/

set_option autoImplicit false
set_option maxHeartbeats 590000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadZeta

open_ipra
open LeanProofs.IPRA.Analysis

variable {n : ℕ} {Γ : List (Fm PTm n)}

export ModularArithmetic.GeometricResidues (powers geom subst_geom geometric)

def factor (i d : PTm n) := pw (i+two) (d+two)

ipra_subst factor

theorem room (i f d T : PTm n) (ht : Γ ⊢[PRAAx] le one T)
    (hf : Γ ⊢[PRAAx] le (f*T*T) (pw two d)) :
    Γ ⊢[PRAAx] le (f*(i+pred T+two)*(i+pred T+two)) (factor i d) := by
  have h : Γ ⊢[PRAAx] le (i+pred T+two) (T*(i+two)) := by
    ipra_le! with [ht,Common.pos_of_one_le ht,mul_le_mul_left i ht]
  have e := le_trans hf (pw_le_pw d (le_add_left two i))
  exact le_trans (Common.mul_le_mul (mul_le_mul_left f h) h)
    (le_congr (by ipra_ring) (by unfold factor; ipra_pow_eq)
      (mul_le_mul_right (i+two) (mul_le_mul_right (i+two) e)))

theorem row (i f d h T : PTm n) (ht : Γ ⊢[PRAAx] le one T)
    (hf : Γ ⊢[PRAAx] le (f*T*T) (pw two d)) :
    let A := factor i d
    Γ ⊢[PRAAx] le ((i+T)*(i+T+two)*pw (geom A h) f)
      ((i+T+one)*(i+T+one)*pw (pw A h) f) := by
  intro A
  have ha : Γ ⊢[PRAAx] le one A := pw_one_le (by ipra_le!) _
  have loss := SpreadMassLocalDensity.loss A f (i+pred T) ha (room i f d T ht hf)
  have g := pw_le_pw f (geometric A h ha)
  ipra_rw [Common.pos_of_one_le ht]
  apply Common.mul_cancel_le (pw_one_le ha f)
  exact le_trans (le_congr (by ipra_ring) (.eqRefl _)
    (mul_le_mul_right (pw (geom A h) f) loss))
    (le_congr (by ipra_pow_eq) (by ipra_pow_eq) (mul_le_mul_left ((i+pred T+two)*(i+pred T+two)) g))

#print axioms room
#print axioms row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadZeta
