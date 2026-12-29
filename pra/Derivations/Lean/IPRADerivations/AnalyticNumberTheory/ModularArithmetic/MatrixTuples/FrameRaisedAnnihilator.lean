import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.FrameRaisedReduction

/-! # A local obstruction for lifted raising paths in prime dimension

The moves may be chosen independently. The terminal translation is
invertible and preserves the line after reduction. Check the rows
and the reductions of the individual moves at the small prime. -/

set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} {Q p m i B D R x y k j d z : PTm n} {A U H : PTm 2}

theorem changeBase_right_inverse (hp : Γ ⊢[PRAAx] le two p)
    (hQ : Γ ⊢[PRAAx] le two Q) (div : Γ ⊢[PRAAx] dvd p Q)
    (inv : Γ ⊢[PRAAx] mul Q m m m B R ≐ unit Q m) :
    Γ ⊢[PRAAx] mul p m m m (changeBase Q p m m B) (changeBase Q p m m R) ≐ unit p m :=
  ipra_chain [← changeBase_mul _ _ _ _ _ (le_trans Common.one_le_two hp)
    (le_trans Common.one_le_two hQ) div, changeBase_eq Q p m m inv, changeBase_unit _ hp hQ]

theorem raisingSteps_no_power_annihilator
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] prime m) (hi : Γ ⊢[PRAAx] lt i m)
    (hQ : Γ ⊢[PRAAx] le two Q) (div : Γ ⊢[PRAAx] dvd p Q)
    (steps : Γ ⊢[PRAAx] raisingSteps A U Q p m i y x k)
    (bv : let V := basisColumn p m i one
      Γ ⊢[PRAAx] mul p m m one (changeBase Q p m m B) V ≐ mul p m one one V D)
    (inv : Γ ⊢[PRAAx] mul Q m m m B R ≐ unit Q m)
    (hj : Γ ⊢[PRAAx] le two j) (deg : Γ ⊢[PRAAx] m ≐ j*d)
    (lead : Γ ⊢[PRAAx] inst2 H zero z ≐ one) :
    let C := mul Q m m m (matrixWord A Q m y k) B
    Γ ⊢[PRAAx] neg (matrixPower Q m (horner H Q m C z (succ d)) j ≐ zero) := by
  have h := le_trans Common.one_le_two hp.andE₁
  have u := le_trans Common.one_le_two hQ
  have r := raisingSteps_reduce hp.andE₁ hi u div steps
  have nz := raisedWord_no_power_annihilator hp hm hi r.andE₁ bv
    (changeBase_right_inverse hp.andE₁ hQ div inv) hj deg lead
  have e := (changeBase_mul m m m (matrixWord A Q m y k) B h u div).eqTrans
    (mul_eq _ _ _ _ r.andE₂ (.eqRefl _))
  ipra_enter [kill] with [hp,hQ,div,e,nz]
  exact nz.impE (reduce_power_annihilator hp.andE₁ hQ div e kill)

#print axioms changeBase_right_inverse
#print axioms raisingSteps_no_power_annihilator

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
