import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.FrameLiftedPath
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.FrameRaisedAnnihilator
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedResidualIntertwine

/-! # Proper powers on a path with a compatible terminal map

The terminal map B is invertible and fits in a square Δ B = C Δ
for the line scale Δ. Reduction gives its action on the distinguished
line without any separate action data. Each row of the nonempty path
is an independent input to the forward incidence test. -/

set_option autoImplicit false
set_option maxHeartbeats 940000
set_option maxRecDepth 17500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} {Q p m i x k B C R j d z : PTm n} {U H : PTm 2}

theorem lineScale_preserves (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] lt i m)
    (hQ : Γ ⊢[PRAAx] le two Q) (div : Γ ⊢[PRAAx] dvd p Q)
    (square : let Δ := lineScale Q m i p
      Γ ⊢[PRAAx] mul Q m m m Δ B ≐ mul Q m m m C Δ) :
    let V := basisColumn p m i one
    let W := mul p m m one (changeBase Q p m m B) V
    Γ ⊢[PRAAx] W ≐ mul p m one one V (mul p one m one (coordinateRow p m i) W) := by
  have h := le_trans Common.one_le_two hp
  exact residual_intertwine hp (basisColumn_lt _ _ _ h) (basisColumn_retraction hp hi)
    (changeBase_intertwine h (le_trans Common.one_le_two hQ) div
      (changeBase_lineScale m i hp hQ div) square)

theorem liftedPath_no_power_annihilator
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] prime m) (hi : Γ ⊢[PRAAx] lt i m)
    (hQ : Γ ⊢[PRAAx] le two Q) (div : Γ ⊢[PRAAx] dvd p Q)
    (steps : Γ ⊢[PRAAx] formSteps U p m i x k)
    (square : let Δ := lineScale Q m i p
      Γ ⊢[PRAAx] mul Q m m m Δ B ≐ mul Q m m m C Δ)
    (inv : Γ ⊢[PRAAx] mul Q m m m B R ≐ unit Q m)
    (hj : Γ ⊢[PRAAx] le two j) (deg : Γ ⊢[PRAAx] m ≐ j*d)
    (lead : Γ ⊢[PRAAx] inst2 H zero z ≐ one) :
    let W := mul Q m m m (liftedPath U Q p m i x k) B
    Γ ⊢[PRAAx] neg (matrixPower Q m (horner H Q m W z (succ d)) j ≐ zero) :=
  raisingSteps_no_power_annihilator hp hm hi hQ div (formSteps_lift hp.andE₁ hQ div steps)
    (lineScale_preserves hp.andE₁ hi hQ div square) inv hj deg lead

#print axioms lineScale_preserves
#print axioms liftedPath_no_power_annihilator

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
